module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, George Orfanides, Tim
   Hoheisel, "Difference of Submodular Minimization via DC Programming", arXiv:2305.11046 (v1),
   https://arxiv.org/abs/2305.11046. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11046.Decomposition

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.LocalExtr
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Counterexamples on Rounding, Local vs. Strong Local Minima, and Non-Positivity

Formalization of Appendix E (`appendix-proofs.tex:434-476`) and the Appendix F supermodular
non-positivity counterexample (`appendix-proofs.tex:663-668`) of El Halabi, Orfanides, and
Hoheisel (`arXiv:2305.11046v1`) under standard Lean axioms:

1. **Rounding failure at a continuous local minimum and DCA/CDCA fixed point**
   (`exRoundG`, `exRoundH`, `exRoundF`, `exRoundXHat` on `Fin 3`): for all `0 ≤ ε < α`,
   `exRoundXHat = (1, 1/2, 0)` is a local minimum of `f_L = g_L - h_L` with value `0` (while
   `min F = -2α` at `{2}`), yet none of the four level-set prefixes along its unique nonincreasing
   order (and hence `roundSet`) is an `ε`-local minimum of `F`; for every `0 < ρ`, both DCA and
   CDCA fix `exRoundXHat`, while restarting from the best single-element neighbor of `∅` reaches
   the global optimum `{2}` immediately.
2. **Arbitrary gap between DCA multi-permutation local minima and strong local minima**
   (`exStrongG`, `exStrongH`, `exStrongF` on `Fin d` for all `4 ≤ d` and `0 < α`): `{0}` has
   objective `0`, is a `0`-local minimum, and beats every prefix `chainPrefix (σ i) ℓ` across
   `(d - 3) * (d - 3)!` out of `(d - 2)!` tie-breaking permutations for each of `i = 1, 2` (and all
   `(d - 2)!` choices for `i ≥ 3`), whereas every `0`-strong local minimum contains `{1, 2}` and
   achieves the global minimum `-α`.
3. **Necessity of non-positivity in supermodular local-to-global bounds**
   (`exSupG`, `exSupH`, `exSupF` on `Fin 4` for `0 < α`): `F` is normalized and supermodular with
   `F Finset.univ = 4α > 0`, `{1}` is a `0`-strong local minimum with `min(F {1}, F (univ \ {1})) =
   0`, while the global minimum is `F {3} = -2α`.

## Main declarations

* `Papers.arxiv_2305_11046.exRoundCover`, `Papers.arxiv_2305_11046.exRoundG`,
  `Papers.arxiv_2305_11046.exRoundH`, `Papers.arxiv_2305_11046.exRoundF`,
  `Papers.arxiv_2305_11046.exRoundXHat`,
  `Papers.arxiv_2305_11046.isLocalMin_lovaszExtension_exRoundF`,
  `Papers.arxiv_2305_11046.not_isEpsLocalMin_exRoundF_chainPrefix`,
  `Papers.arxiv_2305_11046.not_isEpsLocalMin_exRoundF_roundSet`,
  `Papers.arxiv_2305_11046.subdifferential_dsH_exRoundXHat`,
  `Papers.arxiv_2305_11046.dca_cdca_fixedPoint_exRoundXHat`,
  `Papers.arxiv_2305_11046.exRoundF_neighbor_restart_from_empty`.
* `Papers.arxiv_2305_11046.exStrongCoverG`, `Papers.arxiv_2305_11046.exStrongCoverH`,
  `Papers.arxiv_2305_11046.exStrongG`, `Papers.arxiv_2305_11046.exStrongH`,
  `Papers.arxiv_2305_11046.exStrongF`, `Papers.arxiv_2305_11046.isEpsLocalMin_exStrongF_zero`,
  `Papers.arxiv_2305_11046.exStrongF_zero_le_chainPrefix`,
  `Papers.arxiv_2305_11046.exists_good_perm_family_exStrongF`,
  `Papers.arxiv_2305_11046.card_valid_perm_exStrongF`,
  `Papers.arxiv_2305_11046.card_good_perm_exStrongF_one`,
  `Papers.arxiv_2305_11046.card_good_perm_exStrongF_two`,
  `Papers.arxiv_2305_11046.good_perm_pair_ratio_exStrongF`,
  `Papers.arxiv_2305_11046.exStrongF_eq_neg_alpha_of_isEpsStrongLocalMin`.
* `Papers.arxiv_2305_11046.exSupCover`, `Papers.arxiv_2305_11046.exSupG`,
  `Papers.arxiv_2305_11046.exSupH`, `Papers.arxiv_2305_11046.exSupF`,
  `Papers.arxiv_2305_11046.exSupF_necessity_of_nonpositivity`.

## Source correspondence

Formalizes Appendix E (`appendix-proofs.tex:434-476`) and the final example of Appendix F
(`appendix-proofs.tex:663-668`) of El Halabi–Orfanides–Hoheisel (`arXiv:2305.11046v1`):

* `appendix-proofs.tex` (`\label{ex:localMinRound}`, lines 437–451): `exRoundCover`, `exRoundG`,
  `exRoundH`, `exRoundF`, `exRoundXHat`, `isPolymatroidFn_exRoundG`, `isPolymatroidFn_exRoundH`,
  `lovaszExtension_exRoundG`, `lovaszExtension_exRoundH`, `sInf_range_exRoundF`,
  `isLocalMin_lovaszExtension_exRoundF`, `not_isEpsLocalMin_exRoundF_chainPrefix`,
  `not_isEpsLocalMin_exRoundF_roundSet`, `subdifferential_dsH_exRoundXHat`,
  `dca_cdca_fixedPoint_exRoundXHat`, `exRoundF_neighbor_restart_from_empty`.
* `appendix-proofs.tex` (`\label{ex:strongLocalMin}`, lines 462–470): `exStrongCoverG`,
  `exStrongCoverH`, `exStrongG`, `exStrongH`, `exStrongF`, `isPolymatroidFn_exStrongG`,
  `isPolymatroidFn_exStrongH`, `isEpsLocalMin_exStrongF_zero`, `exStrongF_chainPrefix_mem_values`,
  `exStrongF_zero_le_chainPrefix`, `exists_good_perm_family_exStrongF`,
  `card_valid_perm_exStrongF`, `card_good_perm_exStrongF_one`, `card_good_perm_exStrongF_two`,
  `good_perm_pair_ratio_exStrongF`, `exStrongF_eq_neg_alpha_of_isEpsStrongLocalMin`.
* `appendix-proofs.tex` (unlabelled example, lines 665–667): `exSupCover`, `exSupG`, `exSupH`,
  `exSupF`, `isPolymatroidFn_exSupG`, `isPolymatroidFn_exSupH`, `isSupermodular_exSupF`,
  `isEpsStrongLocalMin_exSupF`, `sInf_range_exSupF`, `exSupF_necessity_of_nonpositivity`.

## Formalization Notes

In `appendix-proofs.tex` line 446, the proof text writes the unique
subgradient of `h` at `x^k = (1, 0.5, 0)` as `ρ x^k + 1` (the `α = 1` specialization); for general
`α > ε ≥ 0`, the unique subgradient is `ρ x^k + α 1` (`subdifferential_dsH_exRoundXHat`), and the
conclusion that both DCA and CDCA fix `x^k` for every `ρ > 0` holds unchanged because `g_L(x) =
α ⟨x, 1⟩` cancels `α 1` identically (`dca_cdca_fixedPoint_exRoundXHat`).
-/

public section
noncomputable section

open Filter Set Topology Optimization
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_11046

/-! ### Rounding failure at a continuous local minimum (`Fin 3`) -/

section RoundingExample

/-- Nested cover family `U_0 = {0}`, `U_1 = {0, 1}`, `U_2 = {0, 1, 2}` on `Fin 3`. -/
def exRoundCover (i : Fin 3) : Finset (Fin 3) :=
  Finset.univ.filter (· ≤ i)

/-- Definitional formula for `exRoundCover`. -/
theorem exRoundCover_def (i : Fin 3) :
    exRoundCover i = Finset.univ.filter (· ≤ i) := by
  rfl

@[simp, grind =]
theorem mem_exRoundCover_iff {i j : Fin 3} :
    j ∈ exRoundCover i ↔ j ≤ i := by
  simp [exRoundCover_def]

/-- Modular cardinality term `G(X) = α |X|` on `Fin 3`. -/
def exRoundG (α : ℝ) (X : Finset (Fin 3)) : ℝ :=
  α * (X.card : ℝ)

/-- Set-cover submodular term `H(X) = α |⋃_{i ∈ X} U_i|` on `Fin 3`. -/
def exRoundH (α : ℝ) (X : Finset (Fin 3)) : ℝ :=
  α * weightedSetCover exRoundCover (fun _ ↦ 1) X

/-- Difference-of-submodular objective `F(X) = G(X) - H(X)` on `Fin 3`. -/
def exRoundF (α : ℝ) (X : Finset (Fin 3)) : ℝ :=
  exRoundG α X - exRoundH α X

/-- Continuous stationary and locally minimal point `(1, 1/2, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
def exRoundXHat : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 1 / 2, 0]

/-- Definitional formula for `exRoundG`. -/
theorem exRoundG_def (α : ℝ) (X : Finset (Fin 3)) :
    exRoundG α X = α * (X.card : ℝ) := by
  rfl

/-- Definitional formula for `exRoundH`. -/
theorem exRoundH_def (α : ℝ) (X : Finset (Fin 3)) :
    exRoundH α X = α * weightedSetCover exRoundCover (fun _ ↦ 1) X := by
  rfl

/-- Definitional formula for `exRoundF`. -/
theorem exRoundF_def (α : ℝ) (X : Finset (Fin 3)) :
    exRoundF α X = exRoundG α X - exRoundH α X := by
  rfl

/-- Definitional formula for `exRoundXHat`. -/
theorem exRoundXHat_def :
    exRoundXHat = WithLp.toLp 2 ![1, 1 / 2, 0] := by
  rfl

@[simp, grind =]
theorem exRoundG_apply (α : ℝ) (X : Finset (Fin 3)) :
    exRoundG α X = α * (X.card : ℝ) := by
  rfl

@[simp, grind =]
theorem exRoundH_apply (α : ℝ) (X : Finset (Fin 3)) :
    exRoundH α X = α * weightedSetCover exRoundCover (fun _ ↦ 1) X := by
  rfl

@[simp, grind =]
theorem exRoundF_apply (α : ℝ) (X : Finset (Fin 3)) :
    exRoundF α X = exRoundG α X - exRoundH α X := by
  rfl

/-- Normalization of `exRoundF α` at the empty set. -/
theorem exRoundF_empty (α : ℝ) : exRoundF α ∅ = 0 := by
  simp

/-- For `0 ≤ α`, `exRoundG α` is a normalized monotone submodular function. -/
theorem isPolymatroidFn_exRoundG {α : ℝ} (hα : 0 ≤ α) :
    IsPolymatroidFn (exRoundG α) := by
  have heq : exRoundG α = fun X : Finset (Fin 3) ↦ α • ∑ _ ∈ X, (1 : ℝ) := by
    ext X; simp [smul_eq_mul]
  rw [heq]
  exact (isPolymatroidFn_finsetSum fun _ ↦ zero_le_one).smul hα

/-- For `0 ≤ α`, `exRoundH α` is a normalized monotone submodular function. -/
theorem isPolymatroidFn_exRoundH {α : ℝ} (hα : 0 ≤ α) :
    IsPolymatroidFn (exRoundH α) :=
  (isPolymatroidFn_weightedSetCover exRoundCover fun _ ↦ zero_le_one).smul hα

private lemma weightedSetCover_exRoundCover_eq (X : Finset (Fin 3)) :
    weightedSetCover exRoundCover (fun _ ↦ 1) X = ((X.biUnion exRoundCover).card : ℝ) := by
  rw [weightedSetCover_def, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Explicit Lovász extension of `exRoundG α`: `g_L(x) = α (x_0 + x_1 + x_2)`. -/
theorem lovaszExtension_exRoundG (α : ℝ) (x : Fin 3 → ℝ) :
    lovaszExtension (exRoundG α) x = α * (x 0 + x 1 + x 2) := by
  obtain ⟨σ, hxσ⟩ := exists_equiv_antitone x
  rw [lovaszExtension_eq_sum_greedyVec (exRoundG α) hxσ]
  have hgv : ∀ e : Fin 3, greedyVec (exRoundG α) σ e = α := fun e ↦ by
    obtain ⟨i, rfl⟩ := σ.surjective e
    rw [greedyVec_sigma, exRoundG_apply, exRoundG_apply, card_chainPrefix, card_chainPrefix,
      Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hgv]
  rw [Fin.sum_univ_three]
  ring

/-- Explicit Lovász extension of `exRoundH α`:
`h_L(x) = α (max(x_0, max(x_1, x_2)) + max(x_1, x_2) + x_2)`. -/
theorem lovaszExtension_exRoundH (α : ℝ) (x : Fin 3 → ℝ) :
    lovaszExtension (exRoundH α) x =
      α * (max (x 0) (max (x 1) (x 2)) + max (x 1) (x 2) + x 2) := by
  obtain ⟨σ, hxσ⟩ := exists_equiv_antitone x
  let e3 : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := (finCongr (Fintype.card_fin 3)).symm
  let e4 : Fin 4 ≃ Fin (Fintype.card (Fin 3) + 1) :=
    (finCongr (congrArg (· + 1) (Fintype.card_fin 3))).symm
  rw [lovaszExtension_eq_sum_greedyVec (exRoundH α) hxσ,
    ← Equiv.sum_comp (e3.trans σ) fun e ↦ x e * greedyVec (exRoundH α) σ e, Fin.sum_univ_three]
  simp only [Equiv.trans_apply, greedyVec_sigma]
  have h01 : x (σ (e3 1)) ≤ x (σ (e3 0)) := hxσ (by decide : e3 0 ≤ e3 1)
  have h12 : x (σ (e3 2)) ≤ x (σ (e3 1)) := hxσ (by decide : e3 1 ≤ e3 2)
  have hc0 : (e3 0).castSucc = e4 0 := by decide
  have hs0 : (e3 0).succ = e4 1 := by decide
  have hc1 : (e3 1).castSucc = e4 1 := by decide
  have hs1 : (e3 1).succ = e4 2 := by decide
  have hc2 : (e3 2).castSucc = e4 2 := by decide
  have hs2 : (e3 2).succ = e4 3 := by decide
  have hp0 : chainPrefix σ (e4 0) = ∅ := by simp [show e4 0 = 0 by decide]
  have hp1 : chainPrefix σ (e4 1) = {σ (e3 0)} := by
    simpa [hs0, hc0, hp0] using chainPrefix_succ σ (e3 0)
  have hp2 : chainPrefix σ (e4 2) = insert (σ (e3 1)) {σ (e3 0)} := by
    simpa [hs1, hc1, hp1] using chainPrefix_succ σ (e3 1)
  have hp3 : chainPrefix σ (e4 3) = Finset.univ := by simp [show e4 3 = Fin.last _ by decide]
  rw [hc0, hs0, hc1, hs1, hc2, hs2, hp0, hp1, hp2, hp3]
  simp only [exRoundH_apply, weightedSetCover_exRoundCover_eq]
  have hinj01 : σ (e3 0) ≠ σ (e3 1) := fun h ↦ absurd (e3.injective (σ.injective h)) (by decide)
  have hinj02 : σ (e3 0) ≠ σ (e3 2) := fun h ↦ absurd (e3.injective (σ.injective h)) (by decide)
  have hinj12 : σ (e3 1) ≠ σ (e3 2) := fun h ↦ absurd (e3.injective (σ.injective h)) (by decide)
  have fin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> decide
  have c_emp : ((∅ : Finset (Fin 3)).biUnion exRoundCover).card = 0 := by decide
  have c_0 : (({0} : Finset (Fin 3)).biUnion exRoundCover).card = 1 := by decide
  have c_1 : (({1} : Finset (Fin 3)).biUnion exRoundCover).card = 2 := by decide
  have c_2 : (({2} : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  have c_10 : (({1, 0} : Finset (Fin 3)).biUnion exRoundCover).card = 2 := by decide
  have c_01 : (({0, 1} : Finset (Fin 3)).biUnion exRoundCover).card = 2 := by decide
  have c_20 : (({2, 0} : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  have c_02 : (({0, 2} : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  have c_21 : (({2, 1} : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  have c_12 : (({1, 2} : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  have c_u : ((Finset.univ : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  rcases fin3 (σ (e3 0)) with h0 | h0 | h0 <;>
    rcases fin3 (σ (e3 1)) with h1 | h1 | h1 <;>
    rcases fin3 (σ (e3 2)) with h2 | h2 | h2
  all_goals simp only [h0, h1, h2] at hinj01 hinj02 hinj12 h01 h12 ⊢
  all_goals
    try exact absurd rfl hinj01
    try exact absurd rfl hinj02
    try exact absurd rfl hinj12
  · rw [max_eq_left h12, max_eq_left h01]
    simp only [c_emp, c_0, c_10, c_u, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  · rw [max_eq_right h12, max_eq_left h01]
    simp only [c_emp, c_0, c_20, c_u, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  · rw [max_eq_left (h12.trans h01), max_eq_right h01]
    simp only [c_emp, c_1, c_01, c_u, Nat.cast_zero, Nat.cast_ofNat]; ring
  · rw [max_eq_left h01, max_eq_right (h12.trans h01)]
    simp only [c_emp, c_1, c_21, c_u, Nat.cast_zero, Nat.cast_ofNat]; ring
  · rw [max_eq_right (h12.trans h01), max_eq_right h01]
    simp only [c_emp, c_2, c_02, c_u, Nat.cast_zero, Nat.cast_ofNat]; ring
  · rw [max_eq_right h01, max_eq_right (h12.trans h01)]
    simp only [c_emp, c_2, c_12, c_u, Nat.cast_zero, Nat.cast_ofNat]; ring

private lemma chainPrefix_refl_fin_three :
    chainPrefix (Equiv.refl (Fin 3)) 0 = ∅ ∧
      chainPrefix (Equiv.refl (Fin 3)) 1 = {0} ∧
      chainPrefix (Equiv.refl (Fin 3)) 2 = {0, 1} ∧
      chainPrefix (Equiv.refl (Fin 3)) 3 = Finset.univ := by
  have hp0 : chainPrefix (Equiv.refl (Fin 3)) 0 = ∅ := chainPrefix_zero _
  have hp1 : chainPrefix (Equiv.refl (Fin 3)) 1 = {0} := by
    simpa [hp0] using chainPrefix_succ (Equiv.refl (Fin 3)) 0
  have hp2 : chainPrefix (Equiv.refl (Fin 3)) 2 = {0, 1} := by
    have h := chainPrefix_succ (Equiv.refl (Fin 3)) 1
    have hins : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
    simpa [hp1, hins] using h
  exact ⟨hp0, hp1, hp2, chainPrefix_last _⟩

private lemma exRoundF_evals (α : ℝ) :
    exRoundF α {0} = 0 ∧ exRoundF α {1} = -α ∧ exRoundF α {2} = -2 * α ∧
      exRoundF α {0, 1} = 0 ∧ exRoundF α {0, 2} = -α ∧
      exRoundF α {1, 2} = -α ∧ exRoundF α Finset.univ = 0 := by
  simp only [exRoundF_def, exRoundG_def, exRoundH_def, weightedSetCover_exRoundCover_eq]
  have c0 : (({0} : Finset (Fin 3)).biUnion exRoundCover).card = 1 := by decide
  have c1 : (({1} : Finset (Fin 3)).biUnion exRoundCover).card = 2 := by decide
  have c2 : (({2} : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  have c01a : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have c01b : (({0, 1} : Finset (Fin 3)).biUnion exRoundCover).card = 2 := by decide
  have c02a : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have c02b : (({0, 2} : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  have c12a : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have c12b : (({1, 2} : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  have cua : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  have cub : ((Finset.univ : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  rw [c0, c1, c2, c01a, c01b, c02a, c02b, c12a, c12b, cua, cub]
  simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Global minimum of `exRoundF α` (`0 ≤ α`) is `-2 * α`, attained at `{2}`. -/
theorem isMinOn_exRoundF_singleton_two {α : ℝ} (hα : 0 ≤ α) :
    exRoundF α {2} = -2 * α ∧ IsMinOn (exRoundF α) Set.univ ({2} : Finset (Fin 3)) := by
  have h2 := (exRoundF_evals α).2.2.1
  refine ⟨h2, fun X _ ↦ ?_⟩
  change exRoundF α {2} ≤ exRoundF α X
  rw [h2]
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  · rw [exRoundF_def, exRoundG_def, exRoundH_def, weightedSetCover_exRoundCover_eq]
    have hcard_ge : (1 : ℝ) ≤ (X.card : ℝ) := Nat.one_le_cast.2 (Finset.card_pos.2 hne)
    have hcard_le : ((X.biUnion exRoundCover).card : ℝ) ≤ 3 := by
      have hle : (X.biUnion exRoundCover).card ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
      exact_mod_cast hle
    nlinarith

/-- Minimum value `sInf (Set.range (exRoundF α)) = -2 * α` on `Fin 3` and on `hypercubeSet (Fin 3)`
for `0 ≤ α`. -/
theorem sInf_range_exRoundF {α : ℝ} (hα : 0 ≤ α) :
    sInf (Set.range (exRoundF α)) = -2 * α ∧
      sInf ((fun x : EuclideanSpace ℝ (Fin 3) ↦
        lovaszExtension (exRoundF α) x.ofLp) '' hypercubeSet (Fin 3)) = -2 * α := by
  obtain ⟨h2, hmin⟩ := isMinOn_exRoundF_singleton_two hα
  have hsInf : sInf (Set.range (exRoundF α)) = -2 * α := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨-2 * α, by rintro _ ⟨X, rfl⟩; exact h2 ▸ hmin (Set.mem_univ X)⟩ ⟨{2}, h2⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨X, rfl⟩
      exact h2 ▸ hmin (Set.mem_univ X)
  exact ⟨hsInf, (sInf_lovaszExtension_hypercubeSet_eq_sInf_range (exRoundF_empty α)).trans hsInf⟩

/-- `exRoundXHat = (1, 1/2, 0)` belongs to `hypercubeSet (Fin 3)`. -/
theorem exRoundXHat_mem_hypercubeSet : exRoundXHat ∈ hypercubeSet (Fin 3) := by
  rw [mem_hypercubeSet_iff]
  intro i
  (fin_cases i <;> simp [exRoundXHat_def]); norm_num

/-- Whenever `x 2 ≤ x 1` and `x 1 ≤ x 0`, `lovaszExtension (exRoundF α) x = 0`. -/
theorem lovaszExtension_exRoundF_eq_zero_of_antitone (α : ℝ) {x : Fin 3 → ℝ}
    (h10 : x 1 ≤ x 0) (h21 : x 2 ≤ x 1) :
    lovaszExtension (exRoundF α) x = 0 := by
  have hsub : exRoundF α = fun X ↦ exRoundG α X - exRoundH α X := rfl
  rw [hsub, lovaszExtension_sub_left, lovaszExtension_exRoundG, lovaszExtension_exRoundH,
    max_eq_left h21, max_eq_left h10, sub_self]

/-- On the `ℓ_∞`-neighborhood `{x | ∀ i, |x_i - xHat_i| < 1/4}`, `f_L` vanishes identically, so
`exRoundXHat` is a local minimum of `f_L` with value `0`. -/
theorem isLocalMin_lovaszExtension_exRoundF (α : ℝ) :
    lovaszExtension (exRoundF α) exRoundXHat.ofLp = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        (∀ i : Fin 3, |x.ofLp i - exRoundXHat.ofLp i| < 1 / 4) →
          lovaszExtension (exRoundF α) x.ofLp = 0) ∧
      IsLocalMin (fun x : EuclideanSpace ℝ (Fin 3) ↦ lovaszExtension (exRoundF α) x.ofLp)
        exRoundXHat := by
  have hval : lovaszExtension (exRoundF α) exRoundXHat.ofLp = 0 :=
    lovaszExtension_exRoundF_eq_zero_of_antitone α
      (by simp [exRoundXHat_def]; norm_num) (by simp [exRoundXHat_def])
  have hnbhd : ∀ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : Fin 3, |x.ofLp i - exRoundXHat.ofLp i| < 1 / 4) →
        lovaszExtension (exRoundF α) x.ofLp = 0 := by
    intro x hx
    have h0 := abs_lt.1 (hx 0)
    have h1 := abs_lt.1 (hx 1)
    have h2 := abs_lt.1 (hx 2)
    simp only [exRoundXHat_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    exact lovaszExtension_exRoundF_eq_zero_of_antitone α (by linarith) (by linarith)
  refine ⟨hval, hnbhd, ?_⟩
  have hmin_ball : IsMinOn
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ lovaszExtension (exRoundF α) x.ofLp)
      (Metric.ball exRoundXHat (1 / 4)) exRoundXHat := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcoord : ∀ i : Fin 3, |x.ofLp i - exRoundXHat.ofLp i| < 1 / 4 := fun i ↦ by
      have hle : |x.ofLp i - exRoundXHat.ofLp i| ≤ ‖x - exRoundXHat‖ := by
        simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using
          PiLp.norm_apply_le (x - exRoundXHat) i
      exact hle.trans_lt hx
    change lovaszExtension (exRoundF α) exRoundXHat.ofLp ≤
      lovaszExtension (exRoundF α) x.ofLp
    rw [hnbhd x hcoord, hval]
  exact hmin_ball.isLocalMinOn.isLocalMin (Metric.ball_mem_nhds exRoundXHat (by norm_num))

/-- The identity permutation is the unique permutation sorting `exRoundXHat` nonincreasingly. -/
theorem eq_refl_of_antitone_exRoundXHat {σ : Fin 3 ≃ Fin 3}
    (hσ : Antitone (exRoundXHat.ofLp ∘ σ)) :
    σ = Equiv.refl (Fin 3) := by
  have hstrict : ∀ i j : Fin 3, exRoundXHat.ofLp j ≤ exRoundXHat.ofLp i → i ≤ j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [exRoundXHat_def] at hij ⊢ <;> linarith
  have hmono : StrictMono σ := fun i j hij ↦
    lt_of_le_of_ne (hstrict (σ i) (σ j) (hσ hij.le)) fun heq ↦ hij.ne (σ.injective heq)
  have h0 : σ 0 < σ 1 := hmono (by decide : (0 : Fin 3) < 1)
  have h1 : σ 1 < σ 2 := hmono (by decide : (1 : Fin 3) < 2)
  have hs0 : σ 0 = 0 := by omega
  have hs1 : σ 1 = 1 := by omega
  have hs2 : σ 2 = 2 := by omega
  refine Equiv.ext fun i ↦ ?_
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact hs0
  · exact hs1
  · exact hs2

/-- For `0 ≤ ε < α`, none of the four prefix sets `∅, {0}, {0, 1}, {0, 1, 2}` along the unique
decreasing order of `exRoundXHat` has `IsEpsLocalMin (exRoundF α) ε`, though all four have
`F = 0`. -/
theorem not_isEpsLocalMin_exRoundF_chainPrefix {α ε : ℝ} (_hε : 0 ≤ ε) (hεα : ε < α)
    (k : Fin 4) :
    exRoundF α (chainPrefix (Equiv.refl (Fin 3)) k) = 0 ∧
      ¬ IsEpsLocalMin (exRoundF α) ε (chainPrefix (Equiv.refl (Fin 3)) k) := by
  obtain ⟨hp0, hp1, hp2, hp3⟩ := chainPrefix_refl_fin_three
  obtain ⟨e0, e1, _, e01, e02, e12, eu⟩ := exRoundF_evals α
  rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [hp0, isEpsLocalMin_iff]
    refine ⟨exRoundF_empty α, fun ⟨_, hins, _⟩ ↦ ?_⟩
    have h := hins 1 (by decide)
    have hi : insert (1 : Fin 3) (∅ : Finset (Fin 3)) = {1} := by decide
    rw [exRoundF_empty, hi, e1] at h; linarith
  · rw [hp1, isEpsLocalMin_iff]
    refine ⟨e0, fun ⟨_, hins, _⟩ ↦ ?_⟩
    have h := hins 2 (by decide)
    have hi : insert (2 : Fin 3) ({0} : Finset (Fin 3)) = {0, 2} := by decide
    rw [e0, hi, e02] at h; linarith
  · rw [hp2, isEpsLocalMin_iff]
    refine ⟨e01, fun ⟨_, _, her⟩ ↦ ?_⟩
    have h := her 0 (by decide)
    have he : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
    rw [e01, he, e1] at h; linarith
  · rw [hp3, isEpsLocalMin_iff]
    refine ⟨eu, fun ⟨_, _, her⟩ ↦ ?_⟩
    have h := her 0 (Finset.mem_univ 0)
    have he : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [eu, he, e12] at h; linarith

/-- Consequently, for `0 ≤ ε < α`, `roundSet (exRoundF α) exRoundXHat` is not an `ε`-local minimum
of `exRoundF α`. -/
theorem not_isEpsLocalMin_exRoundF_roundSet {α ε : ℝ} (hε : 0 ≤ ε) (hεα : ε < α) :
    ¬ IsEpsLocalMin (exRoundF α) ε (roundSet (exRoundF α) exRoundXHat) := by
  rw [roundSet_def,
    eq_refl_of_antitone_exRoundXHat (exists_equiv_antitone exRoundXHat.ofLp).choose_spec]
  obtain ⟨k, hk⟩ := roundSetWith_mem_range_chainPrefix (exRoundF α) (Equiv.refl (Fin 3))
  rw [← hk]
  exact (not_isEpsLocalMin_exRoundF_chainPrefix hε hεα k).2

/-- Exact singleton subdifferential `∂ (dsH (exRoundH α) ρ)(exRoundXHat) =
{ρ • exRoundXHat + α • indicatorLp Finset.univ}` for `0 ≤ α` and `0 ≤ ρ`. -/
theorem subdifferential_dsH_exRoundXHat {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3))) (dsH (exRoundH α) ρ)
      exRoundXHat = {ρ • exRoundXHat + α • indicatorLp Finset.univ} := by
  have hpoly := isPolymatroidFn_exRoundH hα
  obtain ⟨hp0, hp1, hp2, hp3⟩ := chainPrefix_refl_fin_three
  have hc0 : (({0} : Finset (Fin 3)).biUnion exRoundCover).card = 1 := by decide
  have hc01 : (({0, 1} : Finset (Fin 3)).biUnion exRoundCover).card = 2 := by decide
  have hc012 : ((Finset.univ : Finset (Fin 3)).biUnion exRoundCover).card = 3 := by decide
  ext y
  rw [mem_subdifferential_dsH_iff hpoly.map_empty hpoly.submodular hρ, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hbase, hsum⟩
    let s : Fin 3 → ℝ := (y - ρ • exRoundXHat).ofLp
    have hs_eq : (y - ρ • exRoundXHat).ofLp = s := rfl
    rw [hs_eq] at hbase hsum
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hbase
    obtain ⟨hle, htot⟩ := hbase
    have hs0 : s 0 ≤ α := by
      have h := hle {0}
      rw [Finset.sum_singleton, exRoundH_apply, weightedSetCover_exRoundCover_eq, hc0] at h
      simpa using h
    have hs01 : s 0 + s 1 ≤ 2 * α := by
      have h := hle {0, 1}
      have hsum2 : ∑ e ∈ ({0, 1} : Finset (Fin 3)), s e = s 0 + s 1 := by simp
      rw [hsum2, exRoundH_apply, weightedSetCover_exRoundCover_eq, hc01, Nat.cast_ofNat] at h
      linarith
    have hs012 : s 0 + s 1 + s 2 = 3 * α := by
      rw [Fin.sum_univ_three, exRoundH_apply, weightedSetCover_exRoundCover_eq, hc012,
        Nat.cast_ofNat] at htot
      linarith
    have hl : lovaszExtension (exRoundH α) exRoundXHat.ofLp = 3 / 2 * α := by
      rw [lovaszExtension_exRoundH]; simp [exRoundXHat_def]; norm_num; ring
    rw [Fin.sum_univ_three, hl] at hsum
    simp only [exRoundXHat_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsum
    have heq0 : s 0 = α := by linarith
    have heq1 : s 1 = α := by linarith
    have heq2 : s 2 = α := by linarith
    ext i
    have hsub_i : (y - ρ • exRoundXHat).ofLp i = α := by
      rw [hs_eq]; fin_cases i <;> assumption
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, indicatorLp_ofLp, Finset.mem_univ, ite_true, mul_one] at hsub_i ⊢
    linarith
  · rintro rfl
    have hdiff : ρ • exRoundXHat + α • indicatorLp Finset.univ - ρ • exRoundXHat =
        WithLp.toLp 2 (greedyVec (exRoundH α) (Equiv.refl (Fin 3))) := by
      ext i
      simp only [add_sub_cancel_left, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        indicatorLp_ofLp, Finset.mem_univ, ite_true, mul_one]
      have hg := greedyVec_sigma (exRoundH α) (Equiv.refl (Fin 3)) i
      simp only [Equiv.refl_apply] at hg
      change α = greedyVec (exRoundH α) (Equiv.refl (Fin 3)) i
      rw [hg]
      fin_cases i
      · change α = exRoundH α (chainPrefix (Equiv.refl (Fin 3)) 1) -
          exRoundH α (chainPrefix (Equiv.refl (Fin 3)) 0)
        rw [hp0, hp1, exRoundH_apply, exRoundH_apply, weightedSetCover_exRoundCover_eq,
          weightedSetCover_exRoundCover_eq, hc0]; simp
      · change α = exRoundH α (chainPrefix (Equiv.refl (Fin 3)) 2) -
          exRoundH α (chainPrefix (Equiv.refl (Fin 3)) 1)
        rw [hp1, hp2, exRoundH_apply, exRoundH_apply, weightedSetCover_exRoundCover_eq,
          weightedSetCover_exRoundCover_eq, hc0, hc01]; norm_num; ring
      · change α = exRoundH α (chainPrefix (Equiv.refl (Fin 3)) 3) -
          exRoundH α (chainPrefix (Equiv.refl (Fin 3)) 2)
        rw [hp2, hp3, exRoundH_apply, exRoundH_apply, weightedSetCover_exRoundCover_eq,
          weightedSetCover_exRoundCover_eq, hc01, hc012]; norm_num; ring
    have hant : Antitone (exRoundXHat.ofLp ∘ Equiv.refl (Fin 3)) := by
      intro i j hij
      (fin_cases i <;> fin_cases j <;> simp [exRoundXHat_def] at hij ⊢); norm_num
    rw [hdiff, WithLp.ofLp_toLp]
    exact ⟨greedyVec_mem_basePolyhedron hpoly.map_empty hpoly.submodular _,
      (lovaszExtension_eq_sum_greedyVec (exRoundH α) hant).symm⟩

/-- For every `0 ≤ α` and `0 < ρ`, `exRoundXHat` uniquely minimizes the regularized DCA subproblem
at `yHat = ρ • exRoundXHat + α • indicatorLp Finset.univ`, so both exact DCA and exact CDCA fix
`exRoundXHat`, and `exRoundXHat` is both `(0, 0)`-critical and `0`-strong critical. -/
theorem dca_cdca_fixedPoint_exRoundXHat {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ) :
    let yHat : EuclideanSpace ℝ (Fin 3) := ρ • exRoundXHat + α • indicatorLp Finset.univ
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 3))) (dsG (exRoundG α) ρ))
        yHat = {exRoundXHat} ∧
      IsCriticalPoint (dsG (exRoundG α) ρ) (dsH (exRoundH α) ρ) 0 0 exRoundXHat ∧
      IsStrongCriticalPoint (dsG (exRoundG α) ρ) (dsH (exRoundH α) ρ) 0 exRoundXHat ∧
      ∀ y xNext : EuclideanSpace ℝ (Fin 3),
        y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
          (dsH (exRoundH α) ρ) exRoundXHat →
        xNext ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 3))) (dsG (exRoundG α) ρ)) y →
        y = yHat ∧ xNext = exRoundXHat := by
  intro yHat
  have hpolyG := isPolymatroidFn_exRoundG hα
  have hquad : ∀ z : EuclideanSpace ℝ (Fin 3),
      lovaszExtension (exRoundG α) z.ofLp - ⟪z, yHat⟫ + ρ / 2 * ‖z‖ ^ 2 =
        ρ / 2 * ‖z - exRoundXHat‖ ^ 2 - ρ / 2 * ‖exRoundXHat‖ ^ 2 := fun z ↦ by
    have hinner : ⟪z, yHat⟫ = ρ * ⟪z, exRoundXHat⟫ + α * (z.ofLp 0 + z.ofLp 1 + z.ofLp 2) := by
      dsimp only [yHat]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_indicatorLp_right,
        Fin.sum_univ_three]
    rw [lovaszExtension_exRoundG, hinner, norm_sub_sq_real]; ring
  have hsubG : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 3))) (dsG (exRoundG α) ρ))
      yHat = {exRoundXHat} := by
    ext xNext
    rw [← TauCeti.epsSubdifferential_zero,
      mem_epsSubdifferential_fenchelConjugate_dsG_iff hpolyG.map_empty hpolyG.submodular hρ.le,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hmin⟩
      have h := hmin exRoundXHat exRoundXHat_mem_hypercubeSet
      rw [hquad xNext, hquad exRoundXHat, sub_self, norm_zero] at h
      have hsq : ‖xNext - exRoundXHat‖ ^ 2 ≤ 0 := by nlinarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))
    · rintro rfl
      refine ⟨exRoundXHat_mem_hypercubeSet, fun z _ ↦ ?_⟩
      rw [hquad exRoundXHat, hquad z, sub_self, norm_zero]
      have hnn : 0 ≤ ρ / 2 * ‖z - exRoundXHat‖ ^ 2 := by positivity
      linarith
  have hsingH := subdifferential_dsH_exRoundXHat hα hρ.le
  have hxHat_gstar : exRoundXHat ∈ TauCeti.epsSubdifferential
      (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 3))) (dsG (exRoundG α) ρ))
      0 yHat := by
    rw [TauCeti.epsSubdifferential_zero, hsubG, Set.mem_singleton_iff]
  have hyHat_g : yHat ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (dsG (exRoundG α) ρ) 0 exRoundXHat :=
    (mem_epsSubdifferential_iff_mem_epsSubdifferential_fenchelConjugate
      (inGamma0_dsG hpolyG.map_empty hpolyG.submodular hρ.le)).2 hxHat_gstar
  have hyHat_h : yHat ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (dsH (exRoundH α) ρ) 0 exRoundXHat := by
    rw [TauCeti.epsSubdifferential_zero, hsingH, Set.mem_singleton_iff]
  have hcrit : IsCriticalPoint (dsG (exRoundG α) ρ) (dsH (exRoundH α) ρ) 0 0 exRoundXHat :=
    isCriticalPoint_iff.2 ⟨yHat, hyHat_g, hyHat_h⟩
  have hscrit : IsStrongCriticalPoint (dsG (exRoundG α) ρ) (dsH (exRoundH α) ρ) 0 exRoundXHat :=
    (isCriticalPoint_iff_isStrongCriticalPoint_of_singleton hsingH).1 hcrit
  refine ⟨hsubG, hcrit, hscrit, fun y xNext hy hxNext ↦ ?_⟩
  have hy_eq : y = yHat := by rwa [hsingH, Set.mem_singleton_iff] at hy
  subst hy_eq
  exact ⟨rfl, by rwa [hsubG, Set.mem_singleton_iff] at hxNext⟩

/-- Restarting from the best single-element neighbor `{Y | (symmDiff Y ∅).card = 1}` of `∅`
immediately attains the global minimum `{2}` with value `-2 * α`. -/
theorem exRoundF_neighbor_restart_from_empty {α : ℝ} (hα : 0 ≤ α) :
    (symmDiff ({2} : Finset (Fin 3)) ∅).card = 1 ∧
      IsMinOn (exRoundF α) {Y : Finset (Fin 3) | (symmDiff Y ∅).card = 1} {2} ∧
      IsMinOn (exRoundF α) Set.univ ({2} : Finset (Fin 3)) := by
  obtain ⟨_, hmin⟩ := isMinOn_exRoundF_singleton_two hα
  exact ⟨by decide, fun Y _ ↦ hmin (Set.mem_univ Y), hmin⟩

end RoundingExample

/-! ### Arbitrary gap between DCA multi-permutation local minima and strong local minima -/

section StrongLocalMinExample

/-- Cover family `U^G` on `Fin d → Finset (Fin 3)`: `0 ↦ {0}`, `1, 2 ↦ {1}`, `i ≥ 3 ↦ {2}`. -/
def exStrongCoverG {d : ℕ} (i : Fin d) : Finset (Fin 3) :=
  if i.val = 0 then {0} else if i.val = 1 ∨ i.val = 2 then {1} else {2}

/-- Cover family `U^H` on `Fin d → Finset (Fin 3)`: `1 ↦ {1}`, `2 ↦ {2}`, `0, i ≥ 3 ↦ {0}`. -/
def exStrongCoverH {d : ℕ} (i : Fin d) : Finset (Fin 3) :=
  if i.val = 1 then {1} else if i.val = 2 then {2} else {0}

/-- Submodular set-cover term `G(X) = α |⋃_{i ∈ X} U^G_i|` on `Fin d`. -/
def exStrongG {d : ℕ} (α : ℝ) (X : Finset (Fin d)) : ℝ :=
  α * weightedSetCover exStrongCoverG (fun _ ↦ 1) X

/-- Submodular set-cover term `H(X) = α |⋃_{i ∈ X} U^H_i|` on `Fin d`. -/
def exStrongH {d : ℕ} (α : ℝ) (X : Finset (Fin d)) : ℝ :=
  α * weightedSetCover exStrongCoverH (fun _ ↦ 1) X

/-- Difference-of-submodular objective `F(X) = G(X) - H(X)` on `Fin d`. -/
def exStrongF {d : ℕ} (α : ℝ) (X : Finset (Fin d)) : ℝ :=
  exStrongG α X - exStrongH α X

/-- Definitional formula for `exStrongCoverG`. -/
theorem exStrongCoverG_def {d : ℕ} (i : Fin d) :
    exStrongCoverG i =
      if i.val = 0 then {0} else if i.val = 1 ∨ i.val = 2 then {1} else {2} := by
  rfl

/-- Definitional formula for `exStrongCoverH`. -/
theorem exStrongCoverH_def {d : ℕ} (i : Fin d) :
    exStrongCoverH i =
      if i.val = 1 then {1} else if i.val = 2 then {2} else {0} := by
  rfl

/-- Definitional formula for `exStrongG`. -/
theorem exStrongG_def {d : ℕ} (α : ℝ) (X : Finset (Fin d)) :
    exStrongG α X = α * weightedSetCover exStrongCoverG (fun _ ↦ 1) X := by
  rfl

/-- Definitional formula for `exStrongH`. -/
theorem exStrongH_def {d : ℕ} (α : ℝ) (X : Finset (Fin d)) :
    exStrongH α X = α * weightedSetCover exStrongCoverH (fun _ ↦ 1) X := by
  rfl

/-- Definitional formula for `exStrongF`. -/
theorem exStrongF_def {d : ℕ} (α : ℝ) (X : Finset (Fin d)) :
    exStrongF α X = exStrongG α X - exStrongH α X := by
  rfl

@[simp, grind =]
theorem exStrongG_apply {d : ℕ} (α : ℝ) (X : Finset (Fin d)) :
    exStrongG α X = α * weightedSetCover exStrongCoverG (fun _ ↦ 1) X := by
  rfl

@[simp, grind =]
theorem exStrongH_apply {d : ℕ} (α : ℝ) (X : Finset (Fin d)) :
    exStrongH α X = α * weightedSetCover exStrongCoverH (fun _ ↦ 1) X := by
  rfl

@[simp, grind =]
theorem exStrongF_apply {d : ℕ} (α : ℝ) (X : Finset (Fin d)) :
    exStrongF α X = exStrongG α X - exStrongH α X := by
  rfl

/-- For `0 ≤ α`, `exStrongG α` is a normalized monotone submodular function on `Fin d`. -/
theorem isPolymatroidFn_exStrongG {d : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    IsPolymatroidFn (exStrongG (d := d) α) :=
  (isPolymatroidFn_weightedSetCover exStrongCoverG fun _ ↦ zero_le_one).smul hα

/-- For `0 ≤ α`, `exStrongH α` is a normalized monotone submodular function on `Fin d`. -/
theorem isPolymatroidFn_exStrongH {d : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    IsPolymatroidFn (exStrongH (d := d) α) :=
  (isPolymatroidFn_weightedSetCover exStrongCoverH fun _ ↦ zero_le_one).smul hα

private lemma exStrongF_closed_form {d : ℕ} (hd : 4 ≤ d) (α : ℝ) (X : Finset (Fin d)) :
    exStrongF α X =
      α * ((if Fin.castLE hd 0 ∈ X ∧ ∃ i ∈ X, 3 ≤ i.val then (1 : ℝ) else 0) -
        (if Fin.castLE hd 1 ∈ X ∧ Fin.castLE hd 2 ∈ X then (1 : ℝ) else 0)) := by
  classical
  rw [exStrongF_def, exStrongG_def, exStrongH_def, weightedSetCover_def, weightedSetCover_def]
  have hsum_univ : ∀ S : Finset (Fin 3), ∑ _ ∈ S, (1 : ℝ) =
      (if (0 : Fin 3) ∈ S then 1 else 0) + (if (1 : Fin 3) ∈ S then 1 else 0) +
        (if (2 : Fin 3) ∈ S then 1 else 0) := fun S ↦ by
    have h := Finset.sum_boole (s := (Finset.univ : Finset (Fin 3))) (p := (· ∈ S)) (R := ℝ)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← h, Fin.sum_univ_three]
  rw [hsum_univ (X.biUnion exStrongCoverG), hsum_univ (X.biUnion exStrongCoverH)]
  have hg0 : ((0 : Fin 3) ∈ X.biUnion exStrongCoverG) ↔ Fin.castLE hd 0 ∈ X := by
    simp only [Finset.mem_biUnion, exStrongCoverG_def]
    refine ⟨fun ⟨i, hiX, hi⟩ ↦ ?_, fun h0 ↦ ⟨Fin.castLE hd 0, h0, by simp⟩⟩
    split_ifs at hi with h0 h12
    · exact (Fin.ext (by simp [h0]) : i = Fin.castLE hd 0) ▸ hiX
    · simp at hi
    · simp at hi
  have hg1 : ((1 : Fin 3) ∈ X.biUnion exStrongCoverG) ↔
      (Fin.castLE hd 1 ∈ X ∨ Fin.castLE hd 2 ∈ X) := by
    simp only [Finset.mem_biUnion, exStrongCoverG_def]
    constructor
    · rintro ⟨i, hiX, hi⟩
      split_ifs at hi with h0 h12
      · simp at hi
      · rcases h12 with h1 | h2
        · left; exact (Fin.ext (by simp [h1]) : i = Fin.castLE hd 1) ▸ hiX
        · right; exact (Fin.ext (by simp [h2]) : i = Fin.castLE hd 2) ▸ hiX
      · simp at hi
    · rintro (h1 | h2)
      · exact ⟨Fin.castLE hd 1, h1, by simp⟩
      · exact ⟨Fin.castLE hd 2, h2, by simp⟩
  have hg2 : ((2 : Fin 3) ∈ X.biUnion exStrongCoverG) ↔ ∃ i ∈ X, 3 ≤ i.val := by
    simp only [Finset.mem_biUnion, exStrongCoverG_def]
    refine ⟨fun ⟨i, hiX, hi⟩ ↦ ?_, fun ⟨i, hiX, hi3⟩ ↦ ⟨i, hiX, ?_⟩⟩
    · split_ifs at hi with h0 h12
      · simp at hi
      · simp at hi
      · exact ⟨i, hiX, by omega⟩
    · have h0 : i.val ≠ 0 := by omega
      have h12 : ¬(i.val = 1 ∨ i.val = 2) := by omega
      simp [h0, h12]
  have hh0 : ((0 : Fin 3) ∈ X.biUnion exStrongCoverH) ↔
      (Fin.castLE hd 0 ∈ X ∨ ∃ i ∈ X, 3 ≤ i.val) := by
    simp only [Finset.mem_biUnion, exStrongCoverH_def]
    constructor
    · rintro ⟨i, hiX, hi⟩
      split_ifs at hi with h1 h2
      · simp at hi
      · simp at hi
      · by_cases h0 : i.val = 0
        · left; exact (Fin.ext (by simp [h0]) : i = Fin.castLE hd 0) ▸ hiX
        · right; exact ⟨i, hiX, by omega⟩
    · rintro (h0 | ⟨i, hiX, hi3⟩)
      · exact ⟨Fin.castLE hd 0, h0, by simp⟩
      · refine ⟨i, hiX, ?_⟩
        have h1 : i.val ≠ 1 := by omega
        have h2 : i.val ≠ 2 := by omega
        simp [h1, h2]
  have hh1 : ((1 : Fin 3) ∈ X.biUnion exStrongCoverH) ↔ Fin.castLE hd 1 ∈ X := by
    simp only [Finset.mem_biUnion, exStrongCoverH_def]
    refine ⟨fun ⟨i, hiX, hi⟩ ↦ ?_, fun h1 ↦ ⟨Fin.castLE hd 1, h1, by simp⟩⟩
    split_ifs at hi with h1 h2
    · exact (Fin.ext (by simp [h1]) : i = Fin.castLE hd 1) ▸ hiX
    · simp at hi
    · simp at hi
  have hh2 : ((2 : Fin 3) ∈ X.biUnion exStrongCoverH) ↔ Fin.castLE hd 2 ∈ X := by
    simp only [Finset.mem_biUnion, exStrongCoverH_def]
    refine ⟨fun ⟨i, hiX, hi⟩ ↦ ?_, fun h2 ↦ ⟨Fin.castLE hd 2, h2, by simp⟩⟩
    split_ifs at hi with h1 h2
    · simp at hi
    · exact (Fin.ext (by simp [h2]) : i = Fin.castLE hd 2) ▸ hiX
    · simp at hi
  simp only [hg0, hg1, hg2, hh0, hh1, hh2]
  by_cases hp : Fin.castLE hd 0 ∈ X <;>
    by_cases hq : (∃ i ∈ X, 3 ≤ i.val) <;>
    by_cases hr : Fin.castLE hd 1 ∈ X <;>
    by_cases hs : Fin.castLE hd 2 ∈ X <;>
    simp [hp, hq, hr, hs] <;> ring

/-- For `4 ≤ d` and `0 ≤ α`, `{Fin.castLE hd 0}` has objective `0` and is a `0`-local minimum of
`exStrongF α`. -/
theorem isEpsLocalMin_exStrongF_zero {d : ℕ} (hd : 4 ≤ d) {α : ℝ} (hα : 0 ≤ α) :
    exStrongF α {Fin.castLE hd 0} = 0 ∧
      IsEpsLocalMin (exStrongF α) 0 {Fin.castLE hd 0} := by
  have hval : exStrongF α {Fin.castLE hd 0} = 0 := by
    rw [exStrongF_closed_form hd]
    have hn1 : Fin.castLE hd 1 ∉ ({Fin.castLE hd 0} : Finset (Fin d)) := by simp [Fin.ext_iff]
    simp [hn1]
  rw [isEpsLocalMin_iff]
  refine ⟨hval, le_rfl, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hval, add_zero, exStrongF_closed_form hd]
    have h0 : Fin.castLE hd 0 ∈ insert i ({Fin.castLE hd 0} : Finset (Fin d)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hnboth : ¬(Fin.castLE hd 1 ∈ insert i ({Fin.castLE hd 0} : Finset (Fin d)) ∧
        Fin.castLE hd 2 ∈ insert i ({Fin.castLE hd 0} : Finset (Fin d))) := by
      rintro ⟨h1, h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castLE] at h1 h2
      omega
    simp only [h0, true_and, hnboth, ite_false, sub_zero]
    split_ifs <;> linarith
  · rw [Finset.mem_singleton.1 hi, Finset.erase_singleton, hval, add_zero,
      exStrongF_closed_form hd]
    simp

private lemma antitone_indicatorLp_singleton_iff {d : ℕ} (hd : 4 ≤ d) {σ : Fin d ≃ Fin d} :
    Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ↔
      σ (Fin.castLE hd 0) = Fin.castLE hd 0 := by
  constructor
  · intro hant
    by_contra hne
    set k := σ.symm (Fin.castLE hd 0)
    have hle : Fin.castLE hd 0 ≤ k := Fin.le_iff_val_le_val.2 (Nat.zero_le _)
    have hcmp := hant hle
    simp only [Function.comp_apply, indicatorLp_ofLp, Finset.mem_singleton, hne, ite_false, k,
      Equiv.apply_symm_apply, ite_true] at hcmp
    linarith
  · intro h0 i j hij
    simp only [Function.comp_apply, indicatorLp_ofLp, Finset.mem_singleton]
    by_cases hj : σ j = Fin.castLE hd 0
    · have hjeq : j = Fin.castLE hd 0 := σ.injective (hj.trans h0.symm)
      have hieq : i = Fin.castLE hd 0 :=
        Fin.ext (Nat.eq_zero_of_le_zero (by simpa [hjeq] using Fin.le_iff_val_le_val.1 hij))
      simp [hieq, h0, hj]
    · split_ifs <;> norm_num

/-- Every prefix `chainPrefix σ ℓ` of any permutation `σ` sorting `1_{{0}}` nonincreasingly takes
values in `{0, α, -α}`, and for `0 < α` takes `-α` if and only if `ℓ = 3` and
`chainPrefix σ 3 = {0, 1, 2}`. -/
theorem exStrongF_chainPrefix_mem_values {d : ℕ} (hd : 4 ≤ d) {α : ℝ} (hα : 0 < α)
    {σ : Fin d ≃ Fin d}
    (hσ : Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ))
    (ℓ : Fin (d + 1)) :
    exStrongF α (chainPrefix σ ℓ) ∈ ({0, α, -α} : Set ℝ) ∧
      (exStrongF α (chainPrefix σ ℓ) = -α ↔
        ℓ.val = 3 ∧
          chainPrefix σ ℓ = {Fin.castLE hd 0, Fin.castLE hd 1, Fin.castLE hd 2}) := by
  have hσ0 : σ (Fin.castLE hd 0) = Fin.castLE hd 0 :=
    (antitone_indicatorLp_singleton_iff hd).1 hσ
  have hmem : exStrongF α (chainPrefix σ ℓ) ∈ ({0, α, -α} : Set ℝ) := by
    rw [exStrongF_closed_form hd]
    split_ifs <;> simp [Set.mem_insert_iff]
  refine ⟨hmem, ?_⟩
  constructor
  · intro hneg
    rw [exStrongF_closed_form hd] at hneg
    have hcond : ¬(Fin.castLE hd 0 ∈ chainPrefix σ ℓ ∧ ∃ i ∈ chainPrefix σ ℓ, 3 ≤ i.val) ∧
        (Fin.castLE hd 1 ∈ chainPrefix σ ℓ ∧ Fin.castLE hd 2 ∈ chainPrefix σ ℓ) := by
      split_ifs at hneg
      · linarith
      · linarith
      · exact ⟨by assumption, by assumption⟩
      · linarith
    obtain ⟨hno_tail, h1_mem, h2_mem⟩ := hcond
    have hℓ_pos : 0 < ℓ.val := by
      have h := mem_chainPrefix_iff.1 h1_mem
      omega
    have h0_mem : Fin.castLE hd 0 ∈ chainPrefix σ ℓ := by
      rw [mem_chainPrefix_iff, ← hσ0, σ.symm_apply_apply]
      simpa using hℓ_pos
    have hnot_tail : ¬ ∃ i ∈ chainPrefix σ ℓ, 3 ≤ i.val := fun ht ↦ hno_tail ⟨h0_mem, ht⟩
    have hsub : chainPrefix σ ℓ ⊆ {Fin.castLE hd 0, Fin.castLE hd 1, Fin.castLE hd 2} := by
      intro x hx
      have hlt3 : x.val < 3 := by
        by_contra hge
        exact hnot_tail ⟨x, hx, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castLE]
      omega
    have hsup : {Fin.castLE hd 0, Fin.castLE hd 1, Fin.castLE hd 2} ⊆ chainPrefix σ ℓ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have heq := Finset.Subset.antisymm hsub hsup
    have hcard3 : ({Fin.castLE hd 0, Fin.castLE hd 1, Fin.castLE hd 2} :
        Finset (Fin d)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
    have hℓ3 : ℓ.val = 3 := by
      have hc := card_chainPrefix σ ℓ
      rw [heq, hcard3] at hc
      exact hc.symm
    exact ⟨hℓ3, heq⟩
  · rintro ⟨_, heq⟩
    rw [heq, exStrongF_closed_form hd]
    have hnot_tail : ¬ ∃ i ∈ ({Fin.castLE hd 0, Fin.castLE hd 1, Fin.castLE hd 2} :
        Finset (Fin d)), 3 ≤ i.val := by
      rintro ⟨i, hi, hi3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castLE] at hi
      omega
    have hc1 : (if Fin.castLE hd 0 ∈ ({Fin.castLE hd 0, Fin.castLE hd 1, Fin.castLE hd 2} :
        Finset (Fin d)) ∧ ∃ i ∈ ({Fin.castLE hd 0, Fin.castLE hd 1, Fin.castLE hd 2} :
        Finset (Fin d)), 3 ≤ i.val then (1 : ℝ) else 0) = 0 :=
      ite_eq_right fun h ↦ hnot_tail h.2
    have hc2 : (if Fin.castLE hd 1 ∈ ({Fin.castLE hd 0, Fin.castLE hd 1, Fin.castLE hd 2} :
        Finset (Fin d)) ∧ Fin.castLE hd 2 ∈ ({Fin.castLE hd 0, Fin.castLE hd 1, Fin.castLE hd 2} :
        Finset (Fin d)) then (1 : ℝ) else 0) = 1 :=
      ite_eq_left ⟨by simp, by simp⟩
    rw [hc1, hc2]; ring

/-- Whenever a family `(σ i)_{i ≠ 0}` sorts `1_{{0}}` nonincreasingly with `σ i 1 = i` and avoids
`{1, 2}` at index `2` for `i = 1` and `i = 2`, `{0}` satisfies `F({0}) ≤ F(chainPrefix (σ i) ℓ)`
for all `i ≠ 0` and all `ℓ`. -/
theorem exStrongF_zero_le_chainPrefix {d : ℕ} (hd : 4 ≤ d) {α : ℝ} (hα : 0 < α)
    (σ : {i : Fin d // i ≠ Fin.castLE hd 0} → (Fin d ≃ Fin d))
    (hsort : ∀ i, Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ i))
    (hpos1 : ∀ i, σ i (Fin.castLE hd 1) = i.1)
    (h1 : σ ⟨Fin.castLE hd 1, by simp [Fin.ext_iff]⟩ (Fin.castLE hd 2) ∉
      ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d)))
    (h2 : σ ⟨Fin.castLE hd 2, by simp [Fin.ext_iff]⟩ (Fin.castLE hd 2) ∉
      ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d)))
    (i : {i : Fin d // i ≠ Fin.castLE hd 0}) (ℓ : Fin (d + 1)) :
    exStrongF α {Fin.castLE hd 0} ≤ exStrongF α (chainPrefix (σ i) ℓ) := by
  rw [(isEpsLocalMin_exStrongF_zero hd hα.le).1]
  obtain ⟨hvals, hiff⟩ := exStrongF_chainPrefix_mem_values hd hα (hsort i) ℓ
  have hne_neg : exStrongF α (chainPrefix (σ i) ℓ) ≠ -α := by
    intro hneg
    obtain ⟨hℓ3, hpref⟩ := hiff.1 hneg
    have hmem1 : σ i (Fin.castLE hd 1) ∈ chainPrefix (σ i) ℓ := by
      rw [mem_chainPrefix_iff, (σ i).symm_apply_apply]; simp [hℓ3]
    have hmem2 : σ i (Fin.castLE hd 2) ∈ chainPrefix (σ i) ℓ := by
      rw [mem_chainPrefix_iff, (σ i).symm_apply_apply]; simp [hℓ3]
    rw [hpref, hpos1 i] at hmem1
    rw [hpref] at hmem2
    have hne20 : σ i (Fin.castLE hd 2) ≠ Fin.castLE hd 0 := by
      intro heq
      have hσ0 := (antitone_indicatorLp_singleton_iff hd).1 (hsort i)
      have hidx := (σ i).injective (heq.trans hσ0.symm)
      simp [Fin.ext_iff] at hidx
    have hmem2' :
        σ i (Fin.castLE hd 2) ∈ ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2 ⊢
      rcases hmem2 with h | h | h
      · exact absurd h hne20
      · exact Or.inl h
      · exact Or.inr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
    rcases hmem1 with h | h | h
    · exact absurd h i.2
    · have hi_eq : i = ⟨Fin.castLE hd 1, by simp [Fin.ext_iff]⟩ := Subtype.ext h
      subst hi_eq; exact h1 hmem2'
    · have hi_eq : i = ⟨Fin.castLE hd 2, by simp [Fin.ext_iff]⟩ := Subtype.ext h
      subst hi_eq; exact h2 hmem2'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvals
  rcases hvals with h | h | h
  · linarith
  · linarith
  · exact absurd h hne_neg

/-- Existence of a valid tie-breaking permutation family `(σ i)_{i ≠ 0}` avoiding `{1, 2}` at
position `2` whenever `4 ≤ d`. -/
theorem exists_good_perm_family_exStrongF {d : ℕ} (hd : 4 ≤ d) :
    ∃ σ : {i : Fin d // i ≠ Fin.castLE hd 0} → (Fin d ≃ Fin d),
      (∀ i, Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ i)) ∧
      (∀ i, σ i (Fin.castLE hd 1) = i.1) ∧
      σ ⟨Fin.castLE hd 1, by simp [Fin.ext_iff]⟩ (Fin.castLE hd 2) ∉
        ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d)) ∧
      σ ⟨Fin.castLE hd 2, by simp [Fin.ext_iff]⟩ (Fin.castLE hd 2) ∉
        ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d)) := by
  let σ : {i : Fin d // i ≠ Fin.castLE hd 0} → (Fin d ≃ Fin d) := fun i ↦
    if i.1 = Fin.castLE hd 1 then
      Equiv.swap (Fin.castLE hd 2) (Fin.castLE hd 3)
    else if i.1 = Fin.castLE hd 2 then
      (Equiv.swap (Fin.castLE hd 2) (Fin.castLE hd 3)).trans
        (Equiv.swap (Fin.castLE hd 1) (Fin.castLE hd 2))
    else
      Equiv.swap (Fin.castLE hd 1) i.1
  refine ⟨σ, fun i ↦ (antitone_indicatorLp_singleton_iff hd).2 ?_, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only [σ]
    split_ifs with h1 h2
    · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    · simp only [Equiv.trans_apply]
      have hs1 : Equiv.swap (Fin.castLE hd 2) (Fin.castLE hd 3) (Fin.castLE hd 0) =
          Fin.castLE hd 0 :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      rw [hs1]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) i.2.symm
  · dsimp only [σ]
    split_ifs with h1 h2
    · rw [h1]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    · rw [h2]
      simp only [Equiv.trans_apply]
      have hs1 : Equiv.swap (Fin.castLE hd 2) (Fin.castLE hd 3) (Fin.castLE hd 1) =
          Fin.castLE hd 1 :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      rw [hs1, Equiv.swap_apply_left]
    · exact Equiv.swap_apply_left _ _
  · dsimp only [σ]
    simp only [ite_true, Equiv.swap_apply_left, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_castLE]
    omega
  · dsimp only [σ]
    have hne12 : (Fin.castLE hd 2 : Fin d) ≠ Fin.castLE hd 1 := by simp [Fin.ext_iff]
    simp only [hne12, ite_false, ite_true, Equiv.trans_apply, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    simp [Fin.ext_iff]

private lemma card_equiv_extending_injOn {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {f : α → α} (hf : Set.InjOn f S)
    (p : (α ≃ α) → Prop) [DecidablePred p] (hp : ∀ σ, p σ ↔ ∀ x ∈ S, σ x = f x) :
    (Finset.univ.filter p).card = (Fintype.card α - S.card).factorial := by
  set T : Finset α := S.image f
  have hT_card : T.card = S.card := Finset.card_image_of_injOn hf
  have hSc : (Finset.univ \ S).card = Fintype.card α - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ S), Finset.card_univ]
  have hTc : (Finset.univ \ T).card = Fintype.card α - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ T), Finset.card_univ,
      hT_card]
  let restrictEquiv : {σ : α ≃ α // ∀ x ∈ S, σ x = f x} ≃
      (↥(Finset.univ \ S) ≃ ↥(Finset.univ \ T)) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, by
            rw [Finset.mem_sdiff] at hx ⊢
            refine ⟨Finset.mem_univ _, fun hmemT ↦ hx.2 ?_⟩
            obtain ⟨y, hyS, hyf⟩ := Finset.mem_image.1 hmemT
            exact σ.injective ((hσ y hyS).trans hyf) ▸ hyS⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨σ.symm y, by
            rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨Finset.mem_univ _, fun hmemS ↦ hy.2 ?_⟩
            exact Finset.mem_image.2 ⟨σ.symm y, hmemS,
              (hσ _ hmemS).symm.trans (σ.apply_symm_apply y)⟩⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (σ.apply_symm_apply y) }
      invFun := fun τ ↦
        ⟨{ toFun := fun x ↦
            if hx : x ∈ S then f x
            else (τ ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩⟩).1
           invFun := fun y ↦
            if hy : y ∈ T then (Finset.mem_image.1 hy).choose
            else (τ.symm ⟨y, Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hy⟩⟩).1
           left_inv := fun x ↦ by
            by_cases hx : x ∈ S
            · have hfx : f x ∈ T := Finset.mem_image_of_mem f hx
              simp only [hx, dite_true, hfx]
              exact hf (Finset.mem_image.1 hfx).choose_spec.1 hx
                (Finset.mem_image.1 hfx).choose_spec.2
            · have hnT : (τ ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩⟩).1 ∉ T :=
                (Finset.mem_sdiff.1 (τ ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩⟩).2).2
              simp only [hx, dite_false, hnT]
              exact congrArg Subtype.val (τ.symm_apply_apply _)
           right_inv := fun y ↦ by
            by_cases hy : y ∈ T
            · have hcS : (Finset.mem_image.1 hy).choose ∈ S :=
                (Finset.mem_image.1 hy).choose_spec.1
              simp only [hy, dite_true, hcS]
              exact (Finset.mem_image.1 hy).choose_spec.2
            · have hnS : (τ.symm ⟨y, Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ S :=
                (Finset.mem_sdiff.1 (τ.symm ⟨y, Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hy⟩⟩).2).2
              simp only [hy, dite_false, hnS]
              exact congrArg Subtype.val (τ.apply_symm_apply _) },
          fun x hx ↦ by simp [hx]⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        ext x; by_cases hx : x ∈ S <;> simp [hx, hσ x]
      right_inv := fun τ ↦ by
        ext ⟨x, hx⟩
        simp [(Finset.mem_sdiff.1 hx).2] }
  have hcard_sub : Fintype.card {σ : α ≃ α // p σ} = (Finset.univ.filter p).card :=
    Fintype.card_subtype p
  rw [← hcard_sub, Fintype.card_congr (Equiv.subtypeEquivRight hp),
    Fintype.card_congr restrictEquiv]
  let eS : ↥(Finset.univ \ S) ≃ Fin (Fintype.card α - S.card) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hSc, Fintype.card_fin])
  let eT : ↥(Finset.univ \ T) ≃ Fin (Fintype.card α - S.card) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hTc, Fintype.card_fin])
  rw [Fintype.card_congr (Equiv.equivCongr eS eT), Fintype.card_perm, Fintype.card_fin]

/-- For every `4 ≤ d` and `i ≠ 0`, exactly `(d - 2)!` permutations `σ : Fin d ≃ Fin d` sort
`1_{{0}}` nonincreasingly with `σ 1 = i`. -/
theorem card_valid_perm_exStrongF {d : ℕ} (hd : 4 ≤ d) {i : Fin d}
    (hi : i ≠ Fin.castLE hd 0) :
    (Finset.univ.filter fun σ : Fin d ≃ Fin d ↦
      Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ∧
        σ (Fin.castLE hd 1) = i).card = (d - 2).factorial := by
  let S : Finset (Fin d) := {Fin.castLE hd 0, Fin.castLE hd 1}
  let f : Fin d → Fin d := fun x ↦ if x = Fin.castLE hd 0 then Fin.castLE hd 0 else i
  have hS_card : S.card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [Fin.ext_iff]
  have hf_inj : Set.InjOn f S := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · simp [f, show (Fin.castLE hd 1 : Fin d) ≠ Fin.castLE hd 0 by simp [Fin.ext_iff],
        hi.symm] at hxy
    · simp [f, show (Fin.castLE hd 1 : Fin d) ≠ Fin.castLE hd 0 by simp [Fin.ext_iff],
        hi] at hxy
    · rfl
  refine (card_equiv_extending_injOn S hf_inj _ fun σ ↦ ?_).trans
    (by rw [Fintype.card_fin, hS_card])
  simp only [antitone_indicatorLp_singleton_iff hd, S, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, f, ↓reduceIte,
    show (Fin.castLE hd 1 : Fin d) ≠ Fin.castLE hd 0 by simp [Fin.ext_iff]]

private lemma card_perm_three_fixed {d : ℕ} (hd : 4 ≤ d) {b c : Fin d}
    (hb0 : b ≠ Fin.castLE hd 0) (hc0 : c ≠ Fin.castLE hd 0) (hbc : b ≠ c) :
    (Finset.univ.filter fun σ : Fin d ≃ Fin d ↦
      Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ∧
        σ (Fin.castLE hd 1) = b ∧ σ (Fin.castLE hd 2) = c).card = (d - 3).factorial := by
  let S : Finset (Fin d) := {Fin.castLE hd 0, Fin.castLE hd 1, Fin.castLE hd 2}
  let f : Fin d → Fin d := fun x ↦
    if x = Fin.castLE hd 0 then Fin.castLE hd 0
    else if x = Fin.castLE hd 1 then b else c
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
  have hf_inj : Set.InjOn f S := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [f, Fin.ext_iff] at hxy hb0 hc0 hbc ⊢ <;> omega
  refine (card_equiv_extending_injOn S hf_inj _ fun σ ↦ ?_).trans
    (by rw [Fintype.card_fin, hS_card])
  simp only [antitone_indicatorLp_singleton_iff hd, S, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, f, ↓reduceIte,
    show (Fin.castLE hd 1 : Fin d) ≠ Fin.castLE hd 0 by simp [Fin.ext_iff],
    show (Fin.castLE hd 2 : Fin d) ≠ Fin.castLE hd 0 by simp [Fin.ext_iff],
    show (Fin.castLE hd 2 : Fin d) ≠ Fin.castLE hd 1 by simp [Fin.ext_iff]]

/-- Among the `(d - 2)!` valid permutations for `i = 1`, `(d - 3)!` hit `{0, 1, 2}` at prefix `3`
and `(d - 3) * (d - 3)!` avoid `{1, 2}` at position `2`. -/
theorem card_good_perm_exStrongF_one {d : ℕ} (hd : 4 ≤ d) :
    (Finset.univ.filter fun σ : Fin d ≃ Fin d ↦
      Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ∧
        σ (Fin.castLE hd 1) = Fin.castLE hd 1 ∧
        σ (Fin.castLE hd 2) ∉ ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d))).card =
      (d - 3) * (d - 3).factorial := by
  let V := Finset.univ.filter fun σ : Fin d ≃ Fin d ↦
    Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ∧
      σ (Fin.castLE hd 1) = Fin.castLE hd 1
  let B := Finset.univ.filter fun σ : Fin d ≃ Fin d ↦
    Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ∧
      σ (Fin.castLE hd 1) = Fin.castLE hd 1 ∧ σ (Fin.castLE hd 2) = Fin.castLE hd 2
  have hsub : B ⊆ V := fun σ hσ ↦ by
    simp only [B, V, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨hσ.1, hσ.2.1⟩
  have hsdiff : (Finset.univ.filter fun σ : Fin d ≃ Fin d ↦
      Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ∧
        σ (Fin.castLE hd 1) = Fin.castLE hd 1 ∧
        σ (Fin.castLE hd 2) ∉ ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d))) = V \ B := by
    ext σ
    simp only [V, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨_, _, h22⟩ ↦ h3 (Or.inr h22)⟩,
      fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨h1, h2, ?_⟩⟩
    rintro (hc1 | hc2)
    · have hidx := σ.injective (hc1.trans h2.symm); simp [Fin.ext_iff] at hidx
    · exact hnot ⟨h1, h2, hc2⟩
  have hV : V.card = (d - 2).factorial := card_valid_perm_exStrongF hd (by simp [Fin.ext_iff])
  have hB : B.card = (d - 3).factorial :=
    card_perm_three_fixed hd (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, hV, hB]
  have hfact : d - 2 = (d - 3) + 1 := by omega
  rw [hfact, Nat.factorial_succ, Nat.add_one_mul, Nat.add_sub_cancel]

/-- Among the `(d - 2)!` valid permutations for `i = 2`, `(d - 3)!` hit `{0, 1, 2}` at prefix `3`
and `(d - 3) * (d - 3)!` avoid `{1, 2}` at position `2`. -/
theorem card_good_perm_exStrongF_two {d : ℕ} (hd : 4 ≤ d) :
    (Finset.univ.filter fun σ : Fin d ≃ Fin d ↦
      Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ∧
        σ (Fin.castLE hd 1) = Fin.castLE hd 2 ∧
        σ (Fin.castLE hd 2) ∉ ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d))).card =
      (d - 3) * (d - 3).factorial := by
  let V := Finset.univ.filter fun σ : Fin d ≃ Fin d ↦
    Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ∧
      σ (Fin.castLE hd 1) = Fin.castLE hd 2
  let B := Finset.univ.filter fun σ : Fin d ≃ Fin d ↦
    Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ∧
      σ (Fin.castLE hd 1) = Fin.castLE hd 2 ∧ σ (Fin.castLE hd 2) = Fin.castLE hd 1
  have hsub : B ⊆ V := fun σ hσ ↦ by
    simp only [B, V, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨hσ.1, hσ.2.1⟩
  have hsdiff : (Finset.univ.filter fun σ : Fin d ≃ Fin d ↦
      Antitone ((indicatorLp ({Fin.castLE hd 0} : Finset (Fin d))).ofLp ∘ σ) ∧
        σ (Fin.castLE hd 1) = Fin.castLE hd 2 ∧
        σ (Fin.castLE hd 2) ∉ ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d))) = V \ B := by
    ext σ
    simp only [V, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨_, _, h21⟩ ↦ h3 (Or.inl h21)⟩,
      fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨h1, h2, ?_⟩⟩
    rintro (hc1 | hc2)
    · exact hnot ⟨h1, h2, hc1⟩
    · have hidx := σ.injective (hc2.trans h2.symm); simp [Fin.ext_iff] at hidx
  have hV : V.card = (d - 2).factorial := card_valid_perm_exStrongF hd (by simp [Fin.ext_iff])
  have hB : B.card = (d - 3).factorial :=
    card_perm_three_fixed hd (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, hV, hB]
  have hfact : d - 2 = (d - 3) + 1 := by omega
  rw [hfact, Nat.factorial_succ, Nat.add_one_mul, Nat.add_sub_cancel]

/-- Uniformly choosing `(σ_1, σ_2)` independently among the `(d - 2)!` valid permutations for each
yields exact success fraction `(1 - 1 / (d - 2))^2 ≥ 1 - 2 / (d - 2)`. -/
theorem good_perm_pair_ratio_exStrongF {d : ℕ} (hd : 4 ≤ d) :
    ((((d - 3) * (d - 3).factorial) ^ 2 : ℕ) : ℝ) / (((d - 2).factorial ^ 2 : ℕ) : ℝ) =
      (1 - 1 / ((d : ℝ) - 2)) ^ 2 ∧
      1 - 2 / ((d : ℝ) - 2) ≤ (1 - 1 / ((d : ℝ) - 2)) ^ 2 := by
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.2 hd
    linarith
  have hfact : (d - 2).factorial = (d - 2) * (d - 3).factorial := by
    have h : d - 2 = (d - 3) + 1 := by omega
    rw [h, Nat.factorial_succ, add_comm]
  have hf_pos : (0 : ℝ) < ((d - 3).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hcast2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hcast3 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  refine ⟨?_, ?_⟩
  · rw [hfact]; push_cast; rw [hcast2, hcast3]
    field_simp [hd2_pos.ne', hf_pos.ne']; ring
  · have hdiff : (1 - 1 / ((d : ℝ) - 2)) ^ 2 - (1 - 2 / ((d : ℝ) - 2)) =
        (1 / ((d : ℝ) - 2)) ^ 2 := by ring
    linarith [sq_nonneg (1 / ((d : ℝ) - 2))]

/-- For `4 ≤ d` and `0 < α`, `{1, 2}` attains the global minimum `-α` of `exStrongF α`, and every
`0`-strong local minimum `XHat` contains `{1, 2}` and satisfies `exStrongF α XHat = -α`. -/
theorem exStrongF_eq_neg_alpha_of_isEpsStrongLocalMin {d : ℕ} (hd : 4 ≤ d) {α : ℝ} (hα : 0 < α) :
    exStrongF α {Fin.castLE hd 1, Fin.castLE hd 2} = -α ∧
      sInf (Set.range (exStrongF (d := d) α)) = -α ∧
      ∀ XHat : Finset (Fin d), IsEpsStrongLocalMin (exStrongF α) 0 XHat →
        ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d)) ⊆ XHat ∧
          exStrongF α XHat = -α := by
  have hval12 : exStrongF α {Fin.castLE hd 1, Fin.castLE hd 2} = -α := by
    rw [exStrongF_closed_form hd]
    have hn0 : Fin.castLE hd 0 ∉ ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d)) := by
      simp [Fin.ext_iff]
    simp [hn0]
  have hge : ∀ X : Finset (Fin d), -α ≤ exStrongF α X := fun X ↦ by
    rw [exStrongF_closed_form hd]; split_ifs <;> linarith
  have hsInf : sInf (Set.range (exStrongF (d := d) α)) = -α := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨-α, by rintro _ ⟨X, rfl⟩; exact hge X⟩
        ⟨{Fin.castLE hd 1, Fin.castLE hd 2}, hval12⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨X, rfl⟩
      exact hge X
  refine ⟨hval12, hsInf, fun XHat hstrong ↦ ?_⟩
  rw [isEpsStrongLocalMin_iff] at hstrong
  have hsub12 : ({Fin.castLE hd 1, Fin.castLE hd 2} : Finset (Fin d)) ⊆ XHat := by
    by_contra hnsub
    have hn12 : ¬(Fin.castLE hd 1 ∈ XHat ∧ Fin.castLE hd 2 ∈ XHat) := by
      rintro ⟨h1, h2⟩
      apply hnsub
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    let X' : Finset (Fin d) := XHat ∪ {Fin.castLE hd 1, Fin.castLE hd 2}
    have hle := hstrong.2 X' Finset.subset_union_left
    have h0_iff : Fin.castLE hd 0 ∈ X' ↔ Fin.castLE hd 0 ∈ XHat := by simp [X', Fin.ext_iff]
    have htail_iff : (∃ i ∈ X', 3 ≤ i.val) ↔ (∃ i ∈ XHat, 3 ≤ i.val) := by
      refine ⟨fun ⟨i, hi, hi3⟩ ↦ ?_, fun ⟨i, hiX, hi3⟩ ↦ ⟨i, Finset.mem_union_left _ hiX, hi3⟩⟩
      simp only [X', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hiX | rfl | rfl
      · exact ⟨i, hiX, hi3⟩
      · simp at hi3
      · simp at hi3
    have h12_X' : Fin.castLE hd 1 ∈ X' ∧ Fin.castLE hd 2 ∈ X' := by simp [X']
    rw [exStrongF_closed_form hd α XHat, exStrongF_closed_form hd α X'] at hle
    simp only [h0_iff, htail_iff, hn12, ite_false, sub_zero, h12_X', and_self, ite_true,
      add_zero] at hle
    linarith
  have hle12 := hstrong.1 {Fin.castLE hd 1, Fin.castLE hd 2} hsub12
  rw [hval12, add_zero] at hle12
  exact ⟨hsub12, le_antisymm hle12 (hge XHat)⟩

end StrongLocalMinExample

/-! ### Necessity of non-positivity in supermodular local-to-global bounds (`Fin 4`) -/

section SupermodularNonpositivityExample

/-- Nested cover family `U_i = {j : Fin 4 | j ≤ i}` on `Fin 4`. -/
def exSupCover (i : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter (· ≤ i)

/-- Modular cardinality term `G(X) = 2 α |X|` on `Fin 4`. -/
def exSupG (α : ℝ) (X : Finset (Fin 4)) : ℝ :=
  2 * α * (X.card : ℝ)

/-- Submodular set-cover term `H(X) = α |⋃_{i ∈ X} U_i|` on `Fin 4`. -/
def exSupH (α : ℝ) (X : Finset (Fin 4)) : ℝ :=
  α * weightedSetCover exSupCover (fun _ ↦ 1) X

/-- Supermodular DS objective `F(X) = G(X) - H(X)` on `Fin 4`. -/
def exSupF (α : ℝ) (X : Finset (Fin 4)) : ℝ :=
  exSupG α X - exSupH α X

/-- Definitional formula for `exSupCover`. -/
theorem exSupCover_def (i : Fin 4) :
    exSupCover i = Finset.univ.filter (· ≤ i) := by
  rfl

/-- Definitional formula for `exSupG`. -/
theorem exSupG_def (α : ℝ) (X : Finset (Fin 4)) :
    exSupG α X = 2 * α * (X.card : ℝ) := by
  rfl

/-- Definitional formula for `exSupH`. -/
theorem exSupH_def (α : ℝ) (X : Finset (Fin 4)) :
    exSupH α X = α * weightedSetCover exSupCover (fun _ ↦ 1) X := by
  rfl

/-- Definitional formula for `exSupF`. -/
theorem exSupF_def (α : ℝ) (X : Finset (Fin 4)) :
    exSupF α X = exSupG α X - exSupH α X := by
  rfl

@[simp, grind =]
theorem exSupG_apply (α : ℝ) (X : Finset (Fin 4)) :
    exSupG α X = 2 * α * (X.card : ℝ) := by
  rfl

@[simp, grind =]
theorem exSupH_apply (α : ℝ) (X : Finset (Fin 4)) :
    exSupH α X = α * weightedSetCover exSupCover (fun _ ↦ 1) X := by
  rfl

@[simp, grind =]
theorem exSupF_apply (α : ℝ) (X : Finset (Fin 4)) :
    exSupF α X = exSupG α X - exSupH α X := by
  rfl

/-- For `0 ≤ α`, `exSupG α` is a normalized monotone submodular function on `Fin 4`. -/
theorem isPolymatroidFn_exSupG {α : ℝ} (hα : 0 ≤ α) :
    IsPolymatroidFn (exSupG α) := by
  have heq : exSupG α = fun X : Finset (Fin 4) ↦ (2 * α) • ∑ _ ∈ X, (1 : ℝ) := by
    ext X; simp [smul_eq_mul]
  rw [heq]
  exact (isPolymatroidFn_finsetSum fun _ ↦ zero_le_one).smul (by linarith)

/-- For `0 ≤ α`, `exSupH α` is a normalized monotone submodular function on `Fin 4`. -/
theorem isPolymatroidFn_exSupH {α : ℝ} (hα : 0 ≤ α) :
    IsPolymatroidFn (exSupH α) :=
  (isPolymatroidFn_weightedSetCover exSupCover fun _ ↦ zero_le_one).smul hα

/-- For `0 ≤ α`, `exSupF α` is normalized (`exSupF α ∅ = 0`) and supermodular. -/
theorem isSupermodular_exSupF {α : ℝ} (hα : 0 ≤ α) :
    exSupF α ∅ = 0 ∧ TauCeti.IsSubmodular (fun S ↦ -exSupF α S) := by
  refine ⟨by simp, ?_⟩
  rw [TauCeti.isSubmodular_def]
  intro A B
  have hsub := (isPolymatroidFn_exSupH hα).submodular.apply A B
  have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  change -exSupF α (A ∪ B) + -exSupF α (A ∩ B) ≤ -exSupF α A + -exSupF α B
  simp only [exSupF_def, exSupG_def]
  have hmod : 2 * α * ((A ∪ B).card : ℝ) + 2 * α * ((A ∩ B).card : ℝ) =
      2 * α * (A.card : ℝ) + 2 * α * (B.card : ℝ) := by linear_combination 2 * α * hcard
  linarith

private lemma weightedSetCover_exSupCover_eq (X : Finset (Fin 4)) :
    weightedSetCover exSupCover (fun _ ↦ 1) X = ((X.biUnion exSupCover).card : ℝ) := by
  rw [weightedSetCover_def, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For `0 ≤ α`, `{1}` is a `0`-strong local minimum of `exSupF α` with `exSupF α {1} = 0` and
`exSupF α (Finset.univ \ {1}) = 2 * α`. -/
theorem isEpsStrongLocalMin_exSupF {α : ℝ} (hα : 0 ≤ α) :
    exSupF α {1} = 0 ∧
      exSupF α (Finset.univ \ {1}) = 2 * α ∧
      IsEpsStrongLocalMin (exSupF α) 0 {1} := by
  have h0 := (isSupermodular_exSupF hα).1
  have h1 : exSupF α {1} = 0 := by
    rw [exSupF_def, exSupG_def, exSupH_def, weightedSetCover_exSupCover_eq]
    have hc : (({1} : Finset (Fin 4)).biUnion exSupCover).card = 2 := by decide
    rw [hc]; simp; ring
  have hc1 : exSupF α (Finset.univ \ {1}) = 2 * α := by
    rw [exSupF_def, exSupG_def, exSupH_def, weightedSetCover_exSupCover_eq]
    have hcard1 : ((Finset.univ : Finset (Fin 4)) \ {1}).card = 3 := by decide
    have hcard2 : (((Finset.univ : Finset (Fin 4)) \ {1}).biUnion exSupCover).card = 4 := by decide
    rw [hcard1, hcard2]; norm_num; ring
  refine ⟨h1, hc1, isEpsStrongLocalMin_iff.2 ⟨fun Y hY ↦ ?_, fun Y hY ↦ ?_⟩⟩
  · rcases Finset.subset_singleton_iff.1 hY with rfl | rfl
    · rw [h1, h0, add_zero]
    · rw [add_zero]
  · rw [h1, add_zero, exSupF_def, exSupG_def, exSupH_def, weightedSetCover_exSupCover_eq]
    have h1Y : (1 : Fin 4) ∈ Y := hY (Finset.mem_singleton_self 1)
    have hmY : Y.max' ⟨1, h1Y⟩ ∈ Y := Finset.max'_mem Y ⟨1, h1Y⟩
    have h1le : (1 : Fin 4) ≤ Y.max' ⟨1, h1Y⟩ := Finset.le_max' Y 1 h1Y
    have hbi : Y.biUnion exSupCover = exSupCover (Y.max' ⟨1, h1Y⟩) := by
      ext j
      simp only [Finset.mem_biUnion, exSupCover_def, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hiY, hji⟩ ↦ hji.trans (Finset.le_max' Y i hiY), fun hjm ↦ ⟨_, hmY, hjm⟩⟩
    rw [hbi]
    generalize Y.max' ⟨1, h1Y⟩ = m at hmY h1le
    have h2card : (exSupCover m).card ≤ 2 * Y.card := by
      rcases (by fin_cases m <;> decide : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with
        rfl | rfl | rfl | rfl
      · exact absurd h1le (by decide)
      · have hc : (exSupCover 1).card = 2 := by decide
        have hy : 1 ≤ Y.card := Finset.card_pos.2 ⟨1, h1Y⟩
        omega
      · have hc : (exSupCover 2).card = 3 := by decide
        have hsub : ({1, 2} : Finset (Fin 4)) ⊆ Y := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hy : 2 ≤ Y.card := (by decide : ({1, 2} : Finset (Fin 4)).card = 2) ▸
          Finset.card_le_card hsub
        omega
      · have hc : (exSupCover 3).card = 4 := by decide
        have hsub : ({1, 3} : Finset (Fin 4)) ⊆ Y := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hy : 2 ≤ Y.card := (by decide : ({1, 3} : Finset (Fin 4)).card = 2) ▸
          Finset.card_le_card hsub
        omega
    have h2cardR : ((exSupCover m).card : ℝ) ≤ 2 * (Y.card : ℝ) := by exact_mod_cast h2card
    nlinarith

/-- Global minimum of `exSupF α` (`0 ≤ α`) is `-2 * α`, attained at `{3}`. -/
theorem sInf_range_exSupF {α : ℝ} (hα : 0 ≤ α) :
    exSupF α {3} = -2 * α ∧
      IsMinOn (exSupF α) Set.univ ({3} : Finset (Fin 4)) ∧
      sInf (Set.range (exSupF α)) = -2 * α := by
  have h3 : exSupF α {3} = -2 * α := by
    rw [exSupF_def, exSupG_def, exSupH_def, weightedSetCover_exSupCover_eq]
    have hc : (({3} : Finset (Fin 4)).biUnion exSupCover).card = 4 := by decide
    rw [hc]; simp; ring
  have hmin : IsMinOn (exSupF α) Set.univ ({3} : Finset (Fin 4)) := by
    intro Y _
    change exSupF α {3} ≤ exSupF α Y
    rw [h3]
    rcases Y.eq_empty_or_nonempty with rfl | hne
    · simp; linarith
    · rw [exSupF_def, exSupG_def, exSupH_def, weightedSetCover_exSupCover_eq]
      have hcard_ge : (1 : ℝ) ≤ (Y.card : ℝ) := Nat.one_le_cast.2 (Finset.card_pos.2 hne)
      have hcard_le : ((Y.biUnion exSupCover).card : ℝ) ≤ 4 := by
        have hle : (Y.biUnion exSupCover).card ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
        exact_mod_cast hle
      nlinarith
  have hsInf : sInf (Set.range (exSupF α)) = -2 * α := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨-2 * α, by rintro _ ⟨X, rfl⟩; exact h3 ▸ hmin (Set.mem_univ X)⟩ ⟨{3}, h3⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨X, rfl⟩
      exact h3 ▸ hmin (Set.mem_univ X)
  exact ⟨h3, hmin, hsInf⟩

/-- Necessity of non-positivity: for every `0 < α`, `exSupF α` is supermodular with
`exSupF α Finset.univ = 4 * α > 0`, `{1}` is a `0`-strong local minimum, yet
`min (exSupF α {1}) (exSupF α (Finset.univ \ {1})) = 0 > (1 / 3) * sInf (Set.range (exSupF α))`. -/
theorem exSupF_necessity_of_nonpositivity {α : ℝ} (hα : 0 < α) :
    TauCeti.IsSubmodular (fun S ↦ -exSupF α S) ∧
      exSupF α Finset.univ = 4 * α ∧
      ¬ (∀ S : Finset (Fin 4), exSupF α S ≤ 0) ∧
      IsEpsStrongLocalMin (exSupF α) 0 {1} ∧
      min (exSupF α {1}) (exSupF α (Finset.univ \ {1})) = 0 ∧
      (1 / 3 : ℝ) * sInf (Set.range (exSupF α)) <
        min (exSupF α {1}) (exSupF α (Finset.univ \ {1})) := by
  have huniv : exSupF α Finset.univ = 4 * α := by
    rw [exSupF_def, exSupG_def, exSupH_def, weightedSetCover_exSupCover_eq]
    have hc1 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
    have hc2 : ((Finset.univ : Finset (Fin 4)).biUnion exSupCover).card = 4 := by decide
    rw [hc1, hc2]; norm_num; ring
  obtain ⟨h1, hc1, hstrong⟩ := isEpsStrongLocalMin_exSupF hα.le
  obtain ⟨_, _, hsInf⟩ := sInf_range_exSupF hα.le
  have hmin_eq : min (exSupF α {1}) (exSupF α (Finset.univ \ {1})) = 0 := by
    rw [h1, hc1, min_eq_left (by linarith)]
  refine ⟨(isSupermodular_exSupF hα.le).2, huniv,
    fun hnp ↦ by linarith [hnp Finset.univ], hstrong, hmin_eq, ?_⟩
  rw [hsInf, hmin_eq]
  linarith

end SupermodularNonpositivityExample

end Papers.arxiv_2305_11046

end
end
