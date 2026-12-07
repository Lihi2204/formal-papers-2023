module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Jasper Nalbach, Erika Ábrahám,
   Christopher W. Brown, "Exploiting Strict Constraints in the Cylindrical Algebraic Covering",
   arXiv:2306.16757, https://arxiv.org/abs/2306.16757. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16757.StrictCovering
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Formalization-Note Witnesses (`arXiv:2306.16757`)

This module provides explicit counterexample witnesses documenting the exact boundaries of
Definition 3, Theorem 3's proof sketch, and mixed open/closed Boolean flag propagation in
`Papers.arxiv_2306_16757.StrictCovering`:

1. `exists_mixed_flaggedCell_not_unsat`: an explicit 3D (`m = 2`) witness showing that mixed
   open/closed flag propagation is unsound on lower-dimensional base cells (`¬ IsOpen C` and
   `C ≠ {s}`), matching `main.tex:549`;
2. `exists_isCoveringProjOperator_not_calc_ext`: Definition 3 alone, without specifying a
   delineating projection operator, does not force Theorem 3;
3. `exists_boundary_cell_not_subset_closure`: an explicit polynomial in `ℚ[x₁, x₂]` refuting
   the proof-sketch subclaim (`main.tex:584`) that `(s, s') ∈ bound(S(P, (s, s₀)))` implies
   `S(P, (s, s')) ⊆ cl(S(P, (s, s₀)))`.
-/

public section

open Set Topology MvPolynomial

namespace Papers.arxiv_2306_16757

private theorem snoc1_zero (s : Fin 1 → ℝ) (t : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) s t 0 = s 0 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) t s 0

private theorem snoc1_one (s : Fin 1 → ℝ) (t : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) s t 1 = t :=
  Fin.snoc_last (α := fun _ ↦ ℝ) t s

/-- **Counterexample showing mixed-flag propagation fails in dimension `m ≥ 2` on lower-dimensional
base cells.**
For `m = 2, n = 3, k = 3` at `s = (0, 0)`, with `p = z²(z - 1) + x₂²(1 - x₁)` and mixed flags
`closed = ![true, false, false]`, the parent flagged cells cover `{s} × ℝ` and are UNSAT for
`φ := (x₁ - 2 = 0 ∧ x₂ = 0 ∧ z = 0)`, yet `(2, 0)` belongs to `S(collinsCoveringProj P, s)` and
extends to the satisfying point `(2, 0, 0)`. Thus the openness/singleton condition in
`isUnsat_flaggedCell_propagation` cannot be dropped for `m ≥ 2`, matching `main.tex:549`. -/
theorem exists_mixed_flaggedCell_not_unsat :
    ∃ (φ : Formula 3) (P : Fin 3 → Finset (MvPolynomial (Fin 3) ℚ))
      (s : Fin 2 → ℝ) (s' : Fin 3 → ℝ) (closed : Fin 3 → Bool),
      (cylinderSet ({s} : Set (Fin 2 → ℝ)) ⊆
        ⋃ j, flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) ∧
      (∀ j, IsUnsat φ (le_refl 3)
        (flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) ∧
      ¬ IsUnsat φ (Nat.le_of_succ_le (le_refl 3))
        (flaggedCell (decide (∀ j, closed j = true)) (collinsCoveringProj P) s) := by
  classical
  let p : MvPolynomial (Fin 3) ℚ := X 2 ^ 2 * (X 2 - 1) + X 1 ^ 2 * (1 - X 0)
  let P : Fin 3 → Finset (MvPolynomial (Fin 3) ℚ) := ![{p}, {X 2, X 2 - 1, X 1}, {X 2, X 1}]
  let s : Fin 2 → ℝ := ![0, 0]
  let s' : Fin 3 → ℝ := ![2, 1 / 2, -1]
  let closed : Fin 3 → Bool := ![true, false, false]
  let φ : Formula 3 :=
    .and (.atom ⟨X 0 - C 2, .eq⟩) (.and (.atom ⟨X 1, .eq⟩) (.atom ⟨X 2, .eq⟩))
  have heval_p (w : Fin 3 → ℝ) :
      evalRat w p = w 2 ^ 2 * (w 2 - 1) + w 1 ^ 2 * (1 - w 0) := by
    simp only [p, evalRat_add, evalRat_mul, evalRat_pow, evalRat_sub, evalRat_one, evalRat_X]
  have hsnoc2 (u : ℝ) : Fin.snoc (α := fun _ ↦ ℝ) s u = ![0, 0, u] := by
    funext k
    fin_cases k <;> simp [Fin.snoc, s]
  have hP0 : P 0 = {p} := rfl
  have hP1 : P 1 = {X 2, X 2 - 1, X 1} := rfl
  have hP2 : P 2 = {X 2, X 1} := rfl
  have hc0 : closed 0 = true := rfl
  have hc1 : closed 1 = false := rfl
  have hc2 : closed 2 = false := rfl
  have hv0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
  have hv1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
  have hv2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl
  -- 1. Covering of `{s} × ℝ` by the mixed flagged cells.
  have hS2_sub : (fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Iio 0 ⊆
      maxSignInvariantCell (P 2 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 2)) := by
    have hcell : IsCell ((fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Iio 0) :=
      isCell_of_isConnected (isConnected_Iio.image _ (continuous_pi fun k ↦ by
        fin_cases k
        · exact continuous_const
        · exact continuous_const
        · exact continuous_id).continuousOn)
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (s' 2) ∈
        (fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Iio 0 :=
      ⟨-1, by norm_num, (hsnoc2 (-1)).symm⟩
    have hinv : IsSignInvariantFor (P 2 : Set _)
        ((fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Iio 0) := by
      rw [isSignInvariantFor_iff]
      intro q hq
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      rw [hP2] at hq
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl <;>
        simp [evalRat_X, hv1, hv2, sign_eq_neg_one_iff.2 ha, sign_eq_neg_one_iff.2 hb]
    exact subset_maxSignInvariantCell hcell hmem hinv
  have hS1_sub : (fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Ioo 0 1 ⊆
      maxSignInvariantCell (P 1 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)) := by
    have hcell : IsCell ((fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Ioo 0 1) :=
      isCell_of_isConnected ((isConnected_Ioo (by norm_num : (0 : ℝ) < 1)).image _
        (continuous_pi fun k ↦ by
          fin_cases k <;>
            [exact continuous_const; exact continuous_const; exact continuous_id]).continuousOn)
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (s' 1) ∈
        (fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Ioo 0 1 :=
      ⟨1 / 2, by norm_num, (hsnoc2 (1 / 2)).symm⟩
    have hinv : IsSignInvariantFor (P 1 : Set _)
        ((fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Ioo 0 1) := by
      rw [isSignInvariantFor_iff]
      intro q hq
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      rcases hx with ⟨a, ⟨ha0, ha1⟩, rfl⟩
      rcases hy with ⟨b, ⟨hb0, hb1⟩, rfl⟩
      rw [hP1] at hq
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · simp [evalRat_X, hv2, sign_eq_one_iff.2 ha0, sign_eq_one_iff.2 hb0]
      · simp [evalRat_sub, evalRat_one, evalRat_X, hv2,
          sign_eq_neg_one_iff.2 (sub_neg.2 ha1), sign_eq_neg_one_iff.2 (sub_neg.2 hb1)]
      · simp [evalRat_X, hv1]
    exact subset_maxSignInvariantCell hcell hmem hinv
  let K : Set (Fin 3 → ℝ) :=
    ((fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Ioi 1) ∪
    ((fun t : ℝ ↦ (![0, t, 2] : Fin 3 → ℝ)) '' Icc 0 1) ∪
    ((fun z : ℝ ↦ (![0, 1, z] : Fin 3 → ℝ)) '' Icc 0 2) ∪
    ((fun u : ℝ ↦ (![0, u, 0] : Fin 3 → ℝ)) '' Ioc 0 1)
  have hK_sub : K ⊆
      maxSignInvariantCell (P 0 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) := by
    have hK0 : IsConnected ((fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Ioi 1) :=
      isConnected_Ioi.image _ (continuous_pi fun k ↦ by
        fin_cases k
        · exact continuous_const
        · exact continuous_const
        · exact continuous_id).continuousOn
    have hK1 : IsConnected ((fun t : ℝ ↦ (![0, t, 2] : Fin 3 → ℝ)) '' Icc 0 1) :=
      (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).image _ (continuous_pi fun k ↦ by
        fin_cases k
        · exact continuous_const
        · exact continuous_id
        · exact continuous_const).continuousOn
    have hK2 : IsConnected ((fun z : ℝ ↦ (![0, 1, z] : Fin 3 → ℝ)) '' Icc 0 2) :=
      (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 2)).image _ (continuous_pi fun k ↦ by
        fin_cases k
        · exact continuous_const
        · exact continuous_const
        · exact continuous_id).continuousOn
    have hK3 : IsConnected ((fun u : ℝ ↦ (![0, u, 0] : Fin 3 → ℝ)) '' Ioc 0 1) :=
      (isConnected_Ioc (by norm_num : (0 : ℝ) < 1)).image _ (continuous_pi fun k ↦ by
        fin_cases k
        · exact continuous_const
        · exact continuous_id
        · exact continuous_const).continuousOn
    have hK01 : IsConnected (((fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Ioi 1) ∪
        ((fun t : ℝ ↦ (![0, t, 2] : Fin 3 → ℝ)) '' Icc 0 1)) :=
      ⟨⟨![0, 0, 2], Or.inl ⟨2, by norm_num, rfl⟩⟩,
        hK0.2.union' ⟨![0, 0, 2], ⟨2, by norm_num, rfl⟩, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
          hK1.2⟩
    have hK012 : IsConnected ((((fun t : ℝ ↦ (![0, 0, t] : Fin 3 → ℝ)) '' Ioi 1) ∪
        ((fun t : ℝ ↦ (![0, t, 2] : Fin 3 → ℝ)) '' Icc 0 1)) ∪
        ((fun z : ℝ ↦ (![0, 1, z] : Fin 3 → ℝ)) '' Icc 0 2)) :=
      ⟨⟨![0, 0, 2], Or.inl (Or.inl ⟨2, by norm_num, rfl⟩)⟩,
        hK01.2.union'
          ⟨![0, 1, 2], Or.inr ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩,
            ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
          hK2.2⟩
    have hK_cell : IsCell K :=
      isCell_of_isConnected
        ⟨⟨![0, 0, 2], Or.inl (Or.inl (Or.inl ⟨2, by norm_num, rfl⟩))⟩,
          hK012.2.union'
            ⟨![0, 1, 0], Or.inr ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩,
              ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
            hK3.2⟩
    have hK_pos : ∀ w ∈ K, 0 < evalRat w p := by
      rintro w (((⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨u, hu, rfl⟩)
      · rw [heval_p]; dsimp only; rw [hv0, hv1, hv2]
        have heq : t ^ 2 * (t - 1) + 0 ^ 2 * (1 - 0) = t ^ 2 * (t - 1) := by ring
        rw [heq]
        exact mul_pos (sq_pos_of_pos (by linarith [mem_Ioi.1 ht])) (sub_pos.2 ht)
      · rw [heval_p]; dsimp only; rw [hv0, hv1, hv2]
        have heq : (2 : ℝ) ^ 2 * (2 - 1) + t ^ 2 * (1 - 0) = 4 + t ^ 2 := by ring
        rw [heq]
        linarith [sq_nonneg t]
      · rw [heval_p]; dsimp only; rw [hv0, hv1, hv2]
        have heq : z ^ 2 * (z - 1) + 1 ^ 2 * (1 - 0) = z ^ 2 * (z - 1) + 1 := by ring
        rw [heq]
        rcases le_or_gt z 1 with hz1 | hz1
        · have hz0 : 0 ≤ z := hz.1
          nlinarith [sq_nonneg z]
        · have hz0 : 0 < z ^ 2 := sq_pos_of_pos (by linarith)
          nlinarith
      · rw [heval_p]; dsimp only; rw [hv0, hv1, hv2]
        have heq : (0 : ℝ) ^ 2 * (0 - 1) + u ^ 2 * (1 - 0) = u ^ 2 := by ring
        rw [heq]
        exact sq_pos_of_pos hu.1
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (s' 0) ∈ K :=
      Or.inl (Or.inl (Or.inl ⟨2, by norm_num, (hsnoc2 2).symm⟩))
    have hinv : IsSignInvariantFor (P 0 : Set _) K := by
      rw [isSignInvariantFor_iff]
      intro q hq
      rw [hP0] at hq
      simp only [Finset.coe_singleton, mem_singleton_iff] at hq
      subst hq
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      rw [sign_eq_one_iff.2 (hK_pos x hx), sign_eq_one_iff.2 (hK_pos y hy)]
    exact subset_maxSignInvariantCell hK_cell hmem hinv
  have hcov : cylinderSet ({s} : Set (Fin 2 → ℝ)) ⊆
      ⋃ j, flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) := by
    intro w hw
    have hw_init : Fin.init w = s := mem_singleton_iff.1 (mem_cylinderSet.1 hw)
    have hw0 : w 0 = 0 := by
      have h0 : Fin.init w 0 = s 0 := congrFun hw_init 0
      simpa [Fin.init_def, s] using h0
    have hw1 : w 1 = 0 := by
      have h1 : Fin.init w 1 = s 1 := congrFun hw_init 1
      simpa [Fin.init_def, s] using h1
    have hw_eq : w = ![0, 0, w 2] := by
      funext k
      fin_cases k <;> [exact hw0; exact hw1; rfl]
    rcases lt_trichotomy (w 2) 0 with hneg | h0 | hpos
    · refine mem_iUnion.2 ⟨2, ?_⟩
      rw [hc2, flaggedCell_false]
      exact hS2_sub ⟨w 2, hneg, hw_eq.symm⟩
    · refine mem_iUnion.2 ⟨0, ?_⟩
      rw [hc0, flaggedCell_true]
      have hw000 : w = ![0, 0, 0] := by rw [hw_eq, h0]
      rw [hw000]
      have hlim : Filter.Tendsto (fun n : ℕ ↦ (![0, 1 / ((n : ℝ) + 1), 0] : Fin 3 → ℝ))
          Filter.atTop (𝓝 ![0, 0, 0]) := by
        rw [tendsto_pi_nhds]
        intro k
        fin_cases k
        · exact tendsto_const_nhds
        · exact tendsto_one_div_add_atTop_nhds_zero_nat
        · exact tendsto_const_nhds
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hK_sub ?_)
      exact Or.inr ⟨1 / ((n : ℝ) + 1), ⟨by positivity, by
        have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact div_le_one_of_le₀ this (by positivity)⟩, rfl⟩
    · rcases lt_trichotomy (w 2) 1 with hlt1 | h1 | hgt1
      · refine mem_iUnion.2 ⟨1, ?_⟩
        rw [hc1, flaggedCell_false]
        exact hS1_sub ⟨w 2, ⟨hpos, hlt1⟩, hw_eq.symm⟩
      · refine mem_iUnion.2 ⟨0, ?_⟩
        rw [hc0, flaggedCell_true]
        have hw001 : w = ![0, 0, 1] := by rw [hw_eq, h1]
        rw [hw001]
        have hlim : Filter.Tendsto (fun n : ℕ ↦ (![0, 0, 1 + 1 / ((n : ℝ) + 1)] : Fin 3 → ℝ))
            Filter.atTop (𝓝 ![0, 0, 1]) := by
          rw [tendsto_pi_nhds]
          intro k
          fin_cases k
          · exact tendsto_const_nhds
          · exact tendsto_const_nhds
          · rw [show (![0, 0, 1] : Fin 3 → ℝ) ⟨2, by decide⟩ = (1 : ℝ) + 0 by norm_num]
            have hidx : ∀ a : ℝ, (![0, 0, a] : Fin 3 → ℝ) ⟨2, by decide⟩ = a := fun _ ↦ rfl
            simp only [hidx]
            exact tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hK_sub ?_)
        exact Or.inl (Or.inl (Or.inl ⟨1 + 1 / ((n : ℝ) + 1),
          lt_add_of_pos_right 1 (by positivity), rfl⟩))
      · refine mem_iUnion.2 ⟨0, ?_⟩
        rw [hc0, flaggedCell_true]
        exact subset_closure (hK_sub (Or.inl (Or.inl (Or.inl ⟨w 2, hgt1, hw_eq.symm⟩))))
  -- 2. Each parent flagged cell is UNSAT for `φ`.
  have hunsat : ∀ j, IsUnsat φ (le_refl 3)
      (flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) := by
    intro j
    rw [isUnsat_full_iff]
    intro w hw hholds
    simp only [φ, Formula.holds_and, Formula.holds_atom, Constraint.holds_iff,
      ConstraintRel.holds_eq, evalRat_sub, evalRat_C, evalRat_X, Rat.cast_ofNat,
      sub_eq_zero] at hholds
    rcases hholds with ⟨hw0, hw1, hw2⟩
    have hw_eq : w = ![2, 0, 0] := by
      funext k
      fin_cases k <;> assumption
    subst hw_eq
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hc0, flaggedCell_true] at hw
      let U : Set (Fin 3 → ℝ) := {z | 1 < z 0 ∧ z 2 < 1}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          (isOpen_lt (continuous_apply 2) continuous_const)
      have h200_U : (![2, 0, 0] : Fin 3 → ℝ) ∈ U := by norm_num [U, hv0, hv2]
      obtain ⟨z, hzU, hzS⟩ := mem_closure_iff.1 hw U hU_open h200_U
      have hz_pos : 0 < evalRat z p := by
        have hsc := mem_signClass.1 (maxSignInvariantCell_subset_signClass _ _ hzS) p
          (by rw [hP0]; exact Finset.mem_singleton_self p)
        have h0_pos : 0 < evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) p := by
          rw [hsnoc2, heval_p, hv0, hv1, hv2]
          norm_num [s']
        exact sign_eq_one_iff.1 (hsc.trans (sign_eq_one_iff.2 h0_pos))
      have hz_le : evalRat z p ≤ 0 := by
        rw [heval_p]
        have h1 : z 2 - 1 < 0 := sub_neg.2 hzU.2
        have h2 : 1 - z 0 < 0 := sub_neg.2 hzU.1
        nlinarith [sq_nonneg (z 2), sq_nonneg (z 1)]
      exact not_lt_of_ge hz_le hz_pos
    · rw [hc1, flaggedCell_false] at hw
      have hsc := mem_signClass.1 (maxSignInvariantCell_subset_signClass _ _ hw)
        (X 2) (by rw [hP1]; simp)
      have h0_pos : 0 < evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)) (X 2) := by
        rw [hsnoc2, evalRat_X, hv2]
        norm_num [s']
      have hz_pos : 0 < evalRat (![2, 0, 0] : Fin 3 → ℝ) (X 2) :=
        sign_eq_one_iff.1 (hsc.trans (sign_eq_one_iff.2 h0_pos))
      rw [evalRat_X, hv2] at hz_pos
      norm_num at hz_pos
    · rw [hc2, flaggedCell_false] at hw
      have hsc := mem_signClass.1 (maxSignInvariantCell_subset_signClass _ _ hw)
        (X 2) (by rw [hP2]; simp)
      have h0_neg : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (s' 2)) (X 2) < 0 := by
        rw [hsnoc2, evalRat_X, hv2]
        norm_num [s']
      have hz_neg : evalRat (![2, 0, 0] : Fin 3 → ℝ) (X 2) < 0 :=
        sign_eq_neg_one_iff.1 (hsc.trans (sign_eq_neg_one_iff.2 h0_neg))
      rw [evalRat_X, hv2] at hz_neg
      norm_num at hz_neg
  -- 3. `(2, 0)` lies in `S(collinsCoveringProj P, (0, 0))` and extends to `(2, 0, 0)`.
  refine ⟨φ, P, s, s', closed, hcov, hunsat, ?_⟩
  have hdec : decide (∀ j, closed j = true) = false := by
    refine decide_eq_false fun h ↦ ?_
    have h1 := h 1
    simp [hc1] at h1
  rw [hdec, flaggedCell_false]
  intro hbad
  have hline : (fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) '' univ ⊆
      maxSignInvariantCell (collinsCoveringProj P : Set _) s := by
    have hcell : IsCell ((fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) '' univ) :=
      isCell_of_isConnected (isConnected_univ.image _ (continuous_pi fun k ↦ by
        fin_cases k <;> [exact continuous_id; exact continuous_const]).continuousOn)
    have hs_mem : s ∈ (fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) '' univ :=
      ⟨0, mem_univ 0, rfl⟩
    have hinv : IsSignInvariantFor (collinsCoveringProj P : Set _)
        ((fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) '' univ) := by
      have hmap_const (f : MvPolynomial (Fin 3) ℚ) (hf : f ∈ Finset.univ.biUnion P) (t : ℝ) :
          (MvPolynomial.finSuccEquiv' ℚ (Fin.last 2) f).map
              (eval₂Hom (Rat.castHom ℝ) ![t, 0]) =
            (MvPolynomial.finSuccEquiv' ℚ (Fin.last 2) f).map
              (eval₂Hom (Rat.castHom ℝ) ![0, 0]) := by
        have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
        have hX2 : MvPolynomial.finSuccEquiv' ℚ 2 (X 2) = Polynomial.X :=
          MvPolynomial.finSuccEquiv'_X_self (Fin.last 2)
        have hX1 : MvPolynomial.finSuccEquiv' ℚ 2 (X 1) = Polynomial.C (X 1) :=
          MvPolynomial.finSuccEquiv'_X_succAbove (Fin.last 2) 1
        have hX0 : MvPolynomial.finSuccEquiv' ℚ 2 (X 0) = Polynomial.C (X 0) :=
          MvPolynomial.finSuccEquiv'_X_succAbove (Fin.last 2) 0
        have hev1 (u : ℝ) : (eval₂Hom (Rat.castHom ℝ) ![u, 0]) (X 1) = 0 := by simp
        rw [hlast]
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hf
        rcases hf with ⟨j, hj⟩
        rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · rw [hP0, Finset.mem_singleton] at hj
          subst hj
          simp [p, hX2, hX1, hX0, hev1]
        · rw [hP1] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> simp [hX2, hX1, hev1]
        · rw [hP2] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [hX2, hX1, hev1]
      have ha_const (a : MvPolynomial (Fin 2) ℚ) (ha : a ∈ collinsCoveringProj P) (t : ℝ) :
          evalRat ![t, 0] a = evalRat ![0, 0] a := by
        rw [collinsCoveringProj_eq] at ha
        have hmem := Finset.mem_collinsProjection.1 ha
        have hr_const (u : Polynomial (MvPolynomial (Fin 2) ℚ))
            (hu : u ∈ lastVarFamily (Finset.univ.biUnion P))
            (r : Polynomial (MvPolynomial (Fin 2) ℚ)) (hr : r ∈ u.reducta) :
            r.map (eval₂Hom (Rat.castHom ℝ) ![t, 0]) =
              r.map (eval₂Hom (Rat.castHom ℝ) ![0, 0]) := by
          obtain ⟨d, rfl⟩ := Polynomial.mem_reducta.1 hr
          rw [← Polynomial.reductum_map, ← Polynomial.reductum_map]
          rcases mem_lastVarFamily_iff.1 hu with ⟨f, hf, rfl⟩
          rw [hmap_const f hf t]
        rcases hmem with ⟨u, hu, r, hr, i, -, rfl⟩ | ⟨u, hu, r, hr, j, -, rfl⟩ |
            ⟨u, hu, r, hr, v, hv, w, hw, j, -, rfl⟩
        · rw [evalRat_eq_eval₂, evalRat_eq_eval₂]
          change (eval₂Hom (Rat.castHom ℝ) ![t, 0]) (r.coeff i) =
            (eval₂Hom (Rat.castHom ℝ) ![0, 0]) (r.coeff i)
          rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, hr_const u hu r hr]
        · rw [evalRat_eq_eval₂, evalRat_eq_eval₂]
          change (eval₂Hom (Rat.castHom ℝ) ![t, 0]) _ = (eval₂Hom (Rat.castHom ℝ) ![0, 0]) _
          rw [← Polynomial.psc_map_map, ← Polynomial.psc_map_map,
            ← Polynomial.derivative_map, ← Polynomial.derivative_map, hr_const u hu r hr]
        · rw [evalRat_eq_eval₂, evalRat_eq_eval₂]
          change (eval₂Hom (Rat.castHom ℝ) ![t, 0]) _ = (eval₂Hom (Rat.castHom ℝ) ![0, 0]) _
          rw [← Polynomial.psc_map_map, ← Polynomial.psc_map_map,
            hr_const u hu r hr, hr_const v hv w hw]
      rw [isSignInvariantFor_iff]
      intro a ha
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      rcases hx with ⟨tx, -, rfl⟩
      rcases hy with ⟨ty, -, rfl⟩
      rw [ha_const a ha tx, ha_const a ha ty]
    exact subset_maxSignInvariantCell hcell hs_mem hinv
  have h20_mem : (![2, 0] : Fin 2 → ℝ) ∈
      maxSignInvariantCell (collinsCoveringProj P : Set _) s :=
    hline ⟨2, mem_univ 2, rfl⟩
  have h200_holds : φ.Holds ![2, 0, 0] := by
    simp [φ, Formula.holds_and, Formula.holds_atom, Constraint.holds_iff, evalRat_sub,
      evalRat_C, evalRat_X]
  refine (isUnsat_iff.1 hbad) (![2, 0] : Fin 2 → ℝ) h20_mem (![2, 0, 0] : Fin 3 → ℝ) ?_ h200_holds
  funext k
  fin_cases k <;> simp [projCoords_apply]

/-- **Counterexample showing Definition 3 alone does not force Theorem 3.**
There exists a function `proj` satisfying `IsCoveringProjOperator` (Definition 3,
`main.tex:485-487`), a QFNRA formula `φ` in `2` variables, finite sets `P₀, P₁ ⊆ ℚ[x₁, x₂]`,
`s ∈ ℝ¹`, and `s'₀, s'₁ ∈ ℝ` such that `{s} × ℝ ⊆ cl(S(P₀, (s, s'₀))) ∪ cl(S(P₁, (s, s'₁)))`
and both closures are UNSAT for `φ`, yet `cl(S(proj(P, s, s'), s))` is NOT UNSAT for `φ`. -/
theorem exists_isCoveringProjOperator_not_calc_ext :
    ∃ (proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
        (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)),
      IsCoveringProjOperator proj ∧
      ∃ (φ : Formula 2) (P : Fin 2 → Finset (MvPolynomial (Fin 2) ℚ))
        (s : Fin 1 → ℝ) (s' : Fin 2 → ℝ),
        cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
          ⋃ j, closure (maxSignInvariantCell (P j : Set _)
            (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) ∧
        (∀ j, IsUnsat φ (le_refl 2)
          (closure (maxSignInvariantCell (P j : Set _)
            (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))))) ∧
        ¬ IsUnsat φ (Nat.le_of_succ_le (le_refl 2))
          (closure (maxSignInvariantCell (proj P s s' : Set _) s)) := by
  classical
  let proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ) :=
    fun P s s' ↦
      if cylinderSet ({s} : Set (Fin _ → ℝ)) ⊆
          ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))
      then collinsCoveringProj P
      else ∅
  have hproj : IsCoveringProjOperator proj := by
    rw [isCoveringProjOperator_iff]
    intro m k P s s' hcov
    simp only [proj, hcov, ite_true]
    exact isCoveringProjOperator_iff.1 isCoveringProjOperator_collinsCoveringProj P s s' hcov
  let φ : Formula 2 := .atom ⟨X 0, .gt⟩
  let Q : Finset (MvPolynomial (Fin 2) ℚ) := {X 0, X 1}
  let P : Fin 2 → Finset (MvPolynomial (Fin 2) ℚ) := fun _ ↦ Q
  let s : Fin 1 → ℝ := fun _ ↦ 0
  let s' : Fin 2 → ℝ := ![-1, 1]
  have hS0 : maxSignInvariantCell (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (-1)) =
      {z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} := by
    have hcell : IsCell ({z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} : Set (Fin 2 → ℝ)) := by
      have himg : ({z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} : Set (Fin 2 → ℝ)) =
          (fun t : ℝ ↦ ![0, t]) '' Iio 0 := by
        ext z
        simp only [mem_ofPred_eq, mem_image, mem_Iio]
        constructor
        · rintro ⟨h0, h1⟩
          refine ⟨z 1, h1, ?_⟩
          funext k
          fin_cases k
          · exact h0.symm
          · rfl
        · rintro ⟨t, ht, rfl⟩
          exact ⟨rfl, ht⟩
      rw [himg]
      refine isCell_of_isConnected
        (isConnected_Iio.image _ (continuous_pi fun k ↦ ?_).continuousOn)
      fin_cases k
      · exact continuous_const
      · exact continuous_id
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (-1) ∈ {z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} := by
      simp only [mem_ofPred_eq, snoc1_zero, snoc1_one, s]
      norm_num
    have hinv : IsSignInvariantFor (Q : Set _) {z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} := by
      rw [isSignInvariantFor_iff]
      intro p hp
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      simp only [Q, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · simp only [evalRat_X, hx.1, hy.1]
      · simp only [evalRat_X, sign_eq_neg_one_iff.2 hx.2, sign_eq_neg_one_iff.2 hy.2]
    refine Subset.antisymm (fun z hz ↦ ?_) (subset_maxSignInvariantCell hcell hmem hinv)
    have hsc := mem_signClass.1
      (maxSignInvariantCell_subset_signClass (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (-1)) hz)
    have h0 := hsc (X 0) (by simp [Q])
    have h1 := hsc (X 1) (by simp [Q])
    simp only [evalRat_X, snoc1_zero, snoc1_one, s] at h0 h1
    exact ⟨sign_eq_zero_iff.1 (h0.trans (sign_eq_zero_iff.2 rfl)),
      sign_eq_neg_one_iff.1 (h1.trans (sign_eq_neg_one_iff.2 (by norm_num)))⟩
  have hS1 : maxSignInvariantCell (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s 1) =
      {z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} := by
    have hcell : IsCell ({z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} : Set (Fin 2 → ℝ)) := by
      have himg : ({z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} : Set (Fin 2 → ℝ)) =
          (fun t : ℝ ↦ ![0, t]) '' Ioi 0 := by
        ext z
        simp only [mem_ofPred_eq, mem_image, mem_Ioi]
        constructor
        · rintro ⟨h0, h1⟩
          refine ⟨z 1, h1, ?_⟩
          funext k
          fin_cases k
          · exact h0.symm
          · rfl
        · rintro ⟨t, ht, rfl⟩
          exact ⟨rfl, ht⟩
      rw [himg]
      refine isCell_of_isConnected
        (isConnected_Ioi.image _ (continuous_pi fun k ↦ ?_).continuousOn)
      fin_cases k
      · exact continuous_const
      · exact continuous_id
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s 1 ∈ {z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} := by
      simp only [mem_ofPred_eq, snoc1_zero, snoc1_one, s]
      norm_num
    have hinv : IsSignInvariantFor (Q : Set _) {z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} := by
      rw [isSignInvariantFor_iff]
      intro p hp
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      simp only [Q, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · simp only [evalRat_X, hx.1, hy.1]
      · simp only [evalRat_X, sign_eq_one_iff.2 hx.2, sign_eq_one_iff.2 hy.2]
    refine Subset.antisymm (fun z hz ↦ ?_) (subset_maxSignInvariantCell hcell hmem hinv)
    have hsc := mem_signClass.1
      (maxSignInvariantCell_subset_signClass (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s 1) hz)
    have h0 := hsc (X 0) (by simp [Q])
    have h1 := hsc (X 1) (by simp [Q])
    simp only [evalRat_X, snoc1_zero, snoc1_one, s] at h0 h1
    exact ⟨sign_eq_zero_iff.1 (h0.trans (sign_eq_zero_iff.2 rfl)),
      sign_eq_one_iff.1 (h1.trans (sign_eq_one_iff.2 (by norm_num)))⟩
  have hcl0_sub : closure (maxSignInvariantCell (P 0 : Set _)
      (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0))) ⊆ {z : Fin 2 → ℝ | z 0 = 0} := by
    have hEq : maxSignInvariantCell (P 0 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) =
        {z : Fin 2 → ℝ | z 0 = 0 ∧ z 1 < 0} := hS0
    rw [hEq]
    exact closure_minimal (fun z hz ↦ hz.1) (isClosed_eq (continuous_apply 0) continuous_const)
  have hcl1_sub : closure (maxSignInvariantCell (P 1 : Set _)
      (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1))) ⊆ {z : Fin 2 → ℝ | z 0 = 0} := by
    have hEq : maxSignInvariantCell (P 1 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)) =
        {z : Fin 2 → ℝ | z 0 = 0 ∧ 0 < z 1} := hS1
    rw [hEq]
    exact closure_minimal (fun z hz ↦ hz.1) (isClosed_eq (continuous_apply 0) continuous_const)
  have hnot_open_cov : ¬ (cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) := by
    intro h
    have h00 : Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
        ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
      h (by simp only [snoc_mem_cylinderSet, mem_singleton_iff])
    rcases mem_iUnion.1 h00 with ⟨j, hj⟩
    fin_cases j
    · change Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
        maxSignInvariantCell (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (-1)) at hj
      rw [hS0] at hj
      have : (0 : ℝ) < 0 := by simpa only [mem_ofPred_eq, snoc1_one] using hj.2
      exact lt_irrefl _ this
    · change Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
        maxSignInvariantCell (Q : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s 1) at hj
      rw [hS1] at hj
      have : (0 : ℝ) < 0 := by simpa only [mem_ofPred_eq, snoc1_one] using hj.2
      exact lt_irrefl _ this
  refine ⟨proj, hproj, φ, P, s, s', ?_, ?_, ?_⟩
  · intro z hz
    have hz0 : z 0 = 0 := by
      have hinit : Fin.init z = s := mem_singleton_iff.1 (mem_cylinderSet.1 hz)
      simpa only [Fin.init, Fin.castSucc_zero, s] using congrFun hinit 0
    rcases le_or_gt (z 1) 0 with hle | hgt
    · refine mem_iUnion.2 ⟨0, ?_⟩
      rw [show P 0 = Q from rfl, show s' 0 = -1 from rfl, hS0]
      have hlim : Filter.Tendsto (fun n : ℕ ↦ ![0, z 1 - 1 / ((n : ℝ) + 1)])
          Filter.atTop (𝓝 z) := by
        rw [tendsto_pi_nhds]
        intro k
        fin_cases k
        · change Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (𝓝 (z 0))
          simpa only [hz0] using tendsto_const_nhds
        · change Filter.Tendsto (fun n : ℕ ↦ z 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (z 1))
          have hsub := tendsto_const_nhds (x := z 1) |>.sub
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [sub_zero] using hsub
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ⟨rfl, ?_⟩)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change z 1 - 1 / ((n : ℝ) + 1) < 0
      linarith
    · refine mem_iUnion.2 ⟨1, ?_⟩
      rw [show P 1 = Q from rfl, show s' 1 = 1 from rfl, hS1]
      exact subset_closure ⟨hz0, hgt⟩
  · intro j
    rw [isUnsat_full_iff]
    intro z hz hholds
    have hz0 : z 0 = 0 := by
      fin_cases j
      · exact hcl0_sub hz
      · exact hcl1_sub hz
    have hgt : 0 < z 0 := by
      simpa only [φ, Formula.holds_atom, Constraint.holds_iff, ConstraintRel.holds_gt,
        evalRat_X] using hholds
    exact lt_irrefl (0 : ℝ) (hz0 ▸ hgt)
  · intro hunsat
    have hproj_eq : proj P s s' = ∅ := by simp only [proj, hnot_open_cov, ↓reduceIte]
    have huniv : maxSignInvariantCell (proj P s s' : Set _) s = univ := by
      rw [hproj_eq]
      refine Subset.antisymm (subset_univ _)
        (subset_maxSignInvariantCell (isCell_of_isConnected isConnected_univ) (mem_univ s) ?_)
      rw [isSignInvariantFor_iff]
      intro p hp
      simp only [Finset.coe_empty, mem_empty_iff_false] at hp
    have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
        closure (maxSignInvariantCell (proj P s s' : Set _) s) := by
      rw [huniv, closure_univ]
      exact mem_univ _
    have hholds : φ.Holds ![1, 0] := by
      simp only [φ, Formula.holds_atom, Constraint.holds_iff, ConstraintRel.holds_gt, evalRat_X,
        Matrix.cons_val_zero]
      norm_num
    refine (isUnsat_iff.1 hunsat) (fun _ ↦ 1) h1 ![1, 0] ?_ hholds
    funext k
    fin_cases k
    simp only [projCoords_apply]
    rfl

/-- **Counterexample refuting the proof-sketch subclaim (`main.tex:584`).**
For `p(x₁, x₂) = (4 x₂ - x₁²)(x₁² + x₂² - 1) ∈ ℚ[x₁, x₂]`, the point `(0, 0)` lies in
`bound(S({p}, (0, 1/2)))`, yet `S({p}, (0, 0))` contains `(2, 1) ∉ cl(S({p}, (0, 1/2)))`.
In particular, `S({p}, (0, 0)) ⊈ cl(S({p}, (0, 1/2)))` and
`S({p}, (0, 0)) ⊈ bound(S({p}, (0, 1/2)))`. -/
theorem exists_boundary_cell_not_subset_closure :
    ∃ (P : Finset (MvPolynomial (Fin 2) ℚ)) (s : Fin 1 → ℝ) (s₁ s₂ : ℝ),
      Fin.snoc (α := fun _ ↦ ℝ) s s₂ ∈
        frontier (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s s₁)) ∧
      ¬ (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s s₂) ⊆
          closure (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s s₁))) := by
  let p : MvPolynomial (Fin 2) ℚ :=
    (C 4 * X 1 - X 0 ^ 2) * (X 0 ^ 2 + X 1 ^ 2 - 1)
  let P : Finset (MvPolynomial (Fin 2) ℚ) := {p}
  let s : Fin 1 → ℝ := fun _ ↦ 0
  have heval (z : Fin 2 → ℝ) :
      evalRat z p = (4 * z 1 - z 0 ^ 2) * (z 0 ^ 2 + z 1 ^ 2 - 1) := by
    simp only [p, evalRat_mul, evalRat_sub, evalRat_add, evalRat_pow, evalRat_C, evalRat_one,
      evalRat_X, Rat.cast_ofNat]
  refine ⟨P, s, 1 / 2, 0, ?_, ?_⟩
  · -- Show `(0, 0) ∈ frontier (S({p}, (0, 1/2)))`.
    have hp_mid : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) p = -(3 / 2 : ℝ) := by
      rw [heval, snoc1_zero, snoc1_one]
      simp only [s]
      norm_num
    have hseg : ∀ t ∈ Ioo (0 : ℝ) 1,
        Fin.snoc (α := fun _ ↦ ℝ) s t ∈
          maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) := by
      have hcont_seg : Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) s t) := by
        simpa only [Function.comp_def, id_eq] using
          continuous_finSnoc.comp (continuous_const.prodMk (continuous_id (X := ℝ)))
      have hcell : IsCell ((fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) s t) '' Ioo (0 : ℝ) 1) :=
        isCell_of_isConnected
          ((isConnected_Ioo (by norm_num : (0 : ℝ) < 1)).image _ hcont_seg.continuousOn)
      have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2) ∈
          (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) s t) '' Ioo (0 : ℝ) 1 :=
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hinv : IsSignInvariantFor (P : Set _)
          ((fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) s t) '' Ioo (0 : ℝ) 1) := by
        rw [isSignInvariantFor_iff]
        intro q hq
        refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
        simp only [P, Finset.coe_singleton, mem_singleton_iff] at hq
        subst hq
        rcases hx with ⟨a, ⟨ha0, ha1⟩, rfl⟩
        rcases hy with ⟨b, ⟨hb0, hb1⟩, rfl⟩
        have hpa : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s a) p < 0 := by
          rw [heval, snoc1_zero, snoc1_one]
          have : a ^ 2 < 1 := by nlinarith
          simp only [s]
          nlinarith
        have hpb : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s b) p < 0 := by
          rw [heval, snoc1_zero, snoc1_one]
          have : b ^ 2 < 1 := by nlinarith
          simp only [s]
          nlinarith
        rw [sign_eq_neg_one_iff.2 hpa, sign_eq_neg_one_iff.2 hpb]
      intro t ht
      exact subset_maxSignInvariantCell hcell hmem hinv ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · have hlim : Filter.Tendsto (fun n : ℕ ↦ Fin.snoc (α := fun _ ↦ ℝ) s (1 / ((n : ℝ) + 2)))
          Filter.atTop (𝓝 (Fin.snoc (α := fun _ ↦ ℝ) s 0)) := by
        have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
          have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
            one_add_one_eq_two] using h1
        exact (continuous_finSnoc.tendsto (s, (0 : ℝ))).comp
          ((tendsto_const_nhds (x := s)).prodMk_nhds hzero)
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hseg _ ⟨?_, ?_⟩)
      · positivity
      · have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact (div_lt_one (by positivity)).2 h2
    · intro hint
      have hmem : Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
          maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) :=
        interior_subset hint
      have hsign := mem_signClass.1
        (maxSignInvariantCell_subset_signClass (P : Set _)
          (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) hmem) p (Finset.mem_singleton_self p)
      have hp0 : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s 0) p = 0 := by
        rw [heval, snoc1_zero, snoc1_one]
        simp only [s]
        norm_num
      rw [hp0, hp_mid, sign_eq_zero_iff.2 rfl, sign_eq_neg_one_iff.2 (by norm_num)] at hsign
      exact absurd hsign (by decide)
  · -- Show `(2, 1) ∈ S({p}, (0, 0))` while `(2, 1) ∉ closure (S({p}, (0, 1/2)))`.
    intro hsub
    have hparab : ∀ t : ℝ,
        ![t, t ^ 2 / 4] ∈ maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s 0) := by
      have hcell : IsCell ((fun t : ℝ ↦ (![t, t ^ 2 / 4] : Fin 2 → ℝ)) '' univ) := by
        refine isCell_of_isConnected
          (isConnected_univ.image _ (continuous_pi fun k ↦ ?_).continuousOn)
        fin_cases k
        · exact continuous_id
        · exact (continuous_pow 2).div_const 4
      have hmem : Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
          (fun t : ℝ ↦ (![t, t ^ 2 / 4] : Fin 2 → ℝ)) '' univ := by
        refine ⟨0, mem_univ 0, ?_⟩
        funext k
        fin_cases k
        · change (0 : ℝ) = Fin.snoc (α := fun _ ↦ ℝ) s 0 0
          rw [snoc1_zero]
        · change (0 : ℝ) ^ 2 / 4 = Fin.snoc (α := fun _ ↦ ℝ) s 0 1
          rw [snoc1_one]
          norm_num
      have hinv : IsSignInvariantFor (P : Set _)
          ((fun t : ℝ ↦ (![t, t ^ 2 / 4] : Fin 2 → ℝ)) '' univ) := by
        rw [isSignInvariantFor_iff]
        intro q hq
        refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
        simp only [P, Finset.coe_singleton, mem_singleton_iff] at hq
        subst hq
        rcases hx with ⟨a, _, rfl⟩
        rcases hy with ⟨b, _, rfl⟩
        have hpa : evalRat ![a, a ^ 2 / 4] p = 0 := by
          rw [heval]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hpb : evalRat ![b, b ^ 2 / 4] p = 0 := by
          rw [heval]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [hpa, hpb]
      intro t
      exact subset_maxSignInvariantCell hcell hmem hinv ⟨t, mem_univ t, rfl⟩
    have h21_mem : (![2, 1] : Fin 2 → ℝ) ∈
        maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s 0) := by
      simpa only [show (2 : ℝ) ^ 2 / 4 = 1 by norm_num] using hparab 2
    have h21_cl : (![2, 1] : Fin 2 → ℝ) ∈
        closure (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2))) :=
      hsub h21_mem
    -- On `S({p}, (0, 1/2))`, `x₀² + x₁² - 1` is continuous and nowhere zero, hence stays `< 0`.
    have hdisk : maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) ⊆
        {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 ≤ 1} := by
      have hne0 : ∀ z ∈ maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)),
          z 0 ^ 2 + z 1 ^ 2 - 1 ≠ 0 := by
        intro z hz hzero
        have hsign := mem_signClass.1
          (maxSignInvariantCell_subset_signClass (P : Set _)
            (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) hz) p (Finset.mem_singleton_self p)
        have hpz : evalRat z p = 0 := by rw [heval, hzero, mul_zero]
        have hp_mid : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) p = -(3 / 2 : ℝ) := by
          rw [heval, snoc1_zero, snoc1_one]
          simp only [s]
          norm_num
        rw [hpz, hp_mid, sign_eq_zero_iff.2 rfl, sign_eq_neg_one_iff.2 (by norm_num)] at hsign
        exact absurd hsign (by decide)
      have hcont : ContinuousOn (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 + z 1 ^ 2 - 1)
          (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2))) :=
        ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sub continuous_const)
          |>.continuousOn
      have hinv_disk : TauCeti.SignInvariant (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 + z 1 ^ 2 - 1)
          (maxSignInvariantCell (P : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2))) :=
        (isCell_maxSignInvariantCell (P : Set _)
          (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2))).isPreconnected.signInvariant hcont hne0
      intro z hz
      have hsz := TauCeti.signInvariant_def.1 hinv_disk z hz _ (mem_maxSignInvariantCell_self _ _)
      have hmid_neg : (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) 0 ^ 2 +
          (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2)) 1 ^ 2 - 1 < 0 := by
        rw [snoc1_zero, snoc1_one]
        simp only [s]
        norm_num
      have hz_neg : z 0 ^ 2 + z 1 ^ 2 - 1 < 0 :=
        sign_eq_neg_one_iff.1 (hsz.trans (sign_eq_neg_one_iff.2 hmid_neg))
      change z 0 ^ 2 + z 1 ^ 2 ≤ 1
      linarith
    have hcl_disk : closure (maxSignInvariantCell (P : Set _)
        (Fin.snoc (α := fun _ ↦ ℝ) s (1 / 2))) ⊆
        {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 ≤ 1} :=
      closure_minimal hdisk
        (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
          continuous_const)
    have h21_le : (2 : ℝ) ^ 2 + 1 ^ 2 ≤ 1 := hcl_disk h21_cl
    norm_num at h21_le

end Papers.arxiv_2306_16757
