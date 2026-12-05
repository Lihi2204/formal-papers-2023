module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurusch Ebrahimi-Fard, Frederic Patras,
   "Effective Action in Free Probability", arXiv:2305.08871, https://arxiv.org/abs/2305.08871,
   DOI: https://doi.org/10.61102/1024-2953-mprf.2024.30.1.006. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08871.EffectiveAction
public import TauCeti.Combinatorics.Tree.ReducedPlanar

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Planar Graphical Calculus and Feynman Rules for Connected Correlation Functionals

Formalization of Section 6.2 (part 1) of Ebrahimi-Fard and Patras, *Effective Action in Free
Probability* (`arXiv:2305.08871v1`), using `TauCeti.ReducedPlanarTree` for admissible trees.

## Main declarations

- `yDerivInPhi`, `partialDeriv_y_of_subst_conjField`, `yDerivInPhi_subst_yInPhi`,
  `yDerivInPhi_comp`, `yDerivInPhi_comp_X`, `yDerivInPhi_hessK`, `yDerivInPhi_wordDeriv_L`.
- `subTreeOffset`, `subTreeWord`, `offTree`, `feynmanRule`, `unsignedOffTree`,
  `unsignedFeynmanRule`, `feynmanRule_eq_neg_one_pow_mul`, `constantCoeff_feynmanRule`.
- `twoPoint_formula`, `threePoint_tree_expansion`, `t₄₁`, `t₄₁_def`, `t₄₂`, `t₄₂_def`, `t₄₃`,
  `t₄₃_def`, `fourPoint_tree_expansion`, `feynmanRule_t43`.
- `erratum_fourPoint_LPhi_off_path_disproof`, `erratum_fourPoint_missing_Ky_factor_disproof`.

## Source correspondence & errata

- `1PI_final-arXiv-1.tex`, `\label{ssec:planargraphcalc}`
  (`\eqref{y2phi}`, `\eqref{doublechain}`, `\eqref{2pointfunction}`, `\eqref{3-graph}`,
  `\eqref{4point2}`, `\eqref{4point3}`, `\eqref{FR: step0/1}`).
- Erratum 1 (L1109, L1330): omits `(0)` on `L(Φ)_{e₁ e₂ e₃}` in the third order-4 term.
- Erratum 2 (L1217, L1329): omits `K(y)_{e₄ 4}` in the second and third order-4 terms.
-/

public section
noncomputable section
namespace Papers.arxiv_2305_08871

open Finset TauCeti
open ReducedPlanarTree (numLeaves_node numLeaves_leaf numInternal_node numLeaves_pos corolla
  corolla_def arity_le_numLeaves_node numLeaves_eq_one_iff numLeaves_eq_two_iff)

/-! ### Differential operator identities (`\eqref{y2phi}`, `\eqref{doublechain}`) -/

section ChainOperators

variable {ι K : Type*} [CommRing K]

private lemma C_mul_comm (r : K) (x : WordSeries ι K) :
    WordSeries.C r * x = x * WordSeries.C r := by ext w; simp [mul_comm]

private lemma C_mul_left_comm (r : K) (x y : WordSeries ι K) :
    x * (WordSeries.C r * y) = WordSeries.C r * (x * y) := by
  rw [← mul_assoc, ← C_mul_comm, mul_assoc]

variable [Fintype ι]

private lemma subst_finset_sum {α : Type*} (s : Finset α)
    (f : α → WordSeries ι K) (g : ι → WordSeries ι K) :
    WordSeries.subst (∑ a ∈ s, f a) g = ∑ a ∈ s, WordSeries.subst (f a) g := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

private lemma sum3_rot {M : Type*} [AddCommMonoid M] (f : ι → ι → ι → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum3_rev {M : Type*} [AddCommMonoid M] (f : ι → ι → ι → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [sum3_rot, sum3_rot]; exact sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum3_congr {M : Type*} [AddCommMonoid M] {f g : ι → ι → ι → M}
    (h : ∀ a b c, f a b c = g a b c) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ b, ∑ c, g a b c :=
  sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => h a b c

variable [DecidableEq ι]

/-- Equation `\eqref{y2phi}` in `y`-coordinates:
`∂/∂y_i (F(∂K(y))) = ∑ j, K(y)_{y_j y_i} * (∂/∂φ_j F)(∂K(y))`. -/
theorem partialDeriv_y_of_subst_conjField {Kser : WordSeries ι K}
    (hreg : IsRegularConjField Kser) (i : ι) (F : WordSeries ι K) :
    partialDeriv i (WordSeries.subst F (conjField Kser)) =
      ∑ j : ι, hessK Kser j i * WordSeries.subst (partialDeriv j F) (conjField Kser) := by
  rw [partialDeriv_subst i F ((isRegularConjField_iff Kser).mp hreg).1]
  exact sum_congr rfl fun _ _ => by rw [conjField_apply, hessK_def]

/-- Derivation `∂/∂y_i` in `Φ`-coordinates (`\eqref{y2phi}`):
`∑ j, K(y(Φ))_{y_j y_i} * ∂_{φ_j} F`. -/
def yDerivInPhi (Kser : WordSeries ι K) (i : ι) (F : WordSeries ι K) : WordSeries ι K :=
  ∑ j : ι, WordSeries.subst (hessK Kser j i) (yInPhi Kser) * partialDeriv j F

theorem yDerivInPhi_def (Kser : WordSeries ι K) (i : ι) (F : WordSeries ι K) :
    yDerivInPhi Kser i F =
      ∑ j : ι, WordSeries.subst (hessK Kser j i) (yInPhi Kser) * partialDeriv j F := by rfl
@[simp] theorem yDerivInPhi_zero (Kser : WordSeries ι K) (i : ι) :
    yDerivInPhi Kser i 0 = 0 := by simp [yDerivInPhi_def]
@[simp] theorem yDerivInPhi_add (Kser : WordSeries ι K) (i : ι) (F G : WordSeries ι K) :
    yDerivInPhi Kser i (F + G) = yDerivInPhi Kser i F + yDerivInPhi Kser i G := by
  simp [yDerivInPhi_def, mul_add, sum_add_distrib]
@[simp] theorem yDerivInPhi_neg (Kser : WordSeries ι K) (i : ι) (F : WordSeries ι K) :
    yDerivInPhi Kser i (-F) = -yDerivInPhi Kser i F := by simp [yDerivInPhi_def]
@[simp] theorem yDerivInPhi_sub (Kser : WordSeries ι K) (i : ι) (F G : WordSeries ι K) :
    yDerivInPhi Kser i (F - G) = yDerivInPhi Kser i F - yDerivInPhi Kser i G := by
  rw [sub_eq_add_neg, yDerivInPhi_add, yDerivInPhi_neg, ← sub_eq_add_neg]
@[simp] theorem yDerivInPhi_smul (Kser : WordSeries ι K) (i : ι) (r : K)
    (F : WordSeries ι K) : yDerivInPhi Kser i (r • F) = r • yDerivInPhi Kser i F := by
  simp only [yDerivInPhi_def, partialDeriv_smul, smul_sum]
  exact sum_congr rfl fun _ _ => mul_smul_comm _ _ _
@[simp] theorem yDerivInPhi_C (Kser : WordSeries ι K) (i : ι) (c : K) :
    yDerivInPhi Kser i (WordSeries.C c) = 0 := by simp [yDerivInPhi_def]
@[simp] theorem yDerivInPhi_sum {α : Type*} (Kser : WordSeries ι K) (i : ι)
    (s : Finset α) (f : α → WordSeries ι K) :
    yDerivInPhi Kser i (∑ a ∈ s, f a) = ∑ a ∈ s, yDerivInPhi Kser i (f a) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

/-- Planar Leibniz rule: `D_{y_i} (A * B) = (D_{y_i} A) * B + C (A_0) * (D_{y_i} B)`. -/
theorem yDerivInPhi_mul (Kser : WordSeries ι K) (i : ι) (A B : WordSeries ι K) :
    yDerivInPhi Kser i (A * B) = yDerivInPhi Kser i A * B +
        WordSeries.C (WordSeries.constantCoeff A) * yDerivInPhi Kser i B := by
  simp only [yDerivInPhi_def, partialDeriv_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
    (sum_congr rfl fun _ _ => C_mul_left_comm _ _ _)

@[simp] theorem yDerivInPhi_C_mul (Kser : WordSeries ι K) (i : ι) (c : K) (F : WordSeries ι K) :
    yDerivInPhi Kser i (WordSeries.C c * F) = WordSeries.C c * yDerivInPhi Kser i F := by
  rw [yDerivInPhi_mul, yDerivInPhi_C, zero_mul, zero_add, WordSeries.constantCoeff_C]

/-- Equation `\eqref{y2phi}` in `Φ`-coordinates: `D_{y_i} (H(y(Φ))) = (∂_{y_i} H)(y(Φ))`. -/
theorem yDerivInPhi_subst_yInPhi {Kser : WordSeries ι K}
    (hreg : IsRegularConjField Kser) (i : ι) (H : WordSeries ι K) :
    yDerivInPhi Kser i (WordSeries.subst H (yInPhi Kser)) =
      WordSeries.subst (partialDeriv i H) (yInPhi Kser) := by
  have h0 := ((isRegularConjField_iff Kser).mp hreg).1
  have hH : H = WordSeries.subst (WordSeries.subst H (yInPhi Kser)) (conjField Kser) := by
    rw [WordSeries.subst_subst _ (constantCoeff_yInPhi Kser) h0,
      show (fun m => WordSeries.subst (yInPhi Kser m) (conjField Kser)) = WordSeries.X from
        funext (subst_yInPhi_conjField hreg), WordSeries.subst_X_self]
  conv_rhs => arg 1; arg 2; rw [hH]
  rw [partialDeriv_y_of_subst_conjField hreg i _, subst_finset_sum]; simp only [yDerivInPhi_def]
  refine sum_congr rfl fun _ _ => ?_
  rw [WordSeries.subst_mul (constantCoeff_yInPhi Kser),
    WordSeries.subst_subst _ h0 (constantCoeff_yInPhi Kser),
    show (fun m => WordSeries.subst (conjField Kser m) (yInPhi Kser)) = WordSeries.X from
      funext (subst_conjField_yInPhi hreg), WordSeries.subst_X_self]

/-- Action of `D_{y_b}` on an iterated 1PI derivative `L(Φ)_{φ_{u_1} ⋯ φ_{u_k}}`. -/
theorem yDerivInPhi_wordDeriv_L (Kser : WordSeries ι K) (b : ι) (u : List ι) :
    yDerivInPhi Kser b (wordDeriv u (effectiveAction Kser)) =
      ∑ e : ι, WordSeries.subst (hessK Kser e b) (yInPhi Kser) *
        wordDeriv (u ++ [e]) (effectiveAction Kser) := by
  rw [yDerivInPhi_def]
  exact sum_congr rfl fun _ _ => by rw [wordDeriv_append, wordDeriv_cons, wordDeriv_nil]

/-- Action of `D_{y_b}` on `K(y(Φ))_{y_a y_j}`, spawning a 3-point 1PI vertex. -/
theorem yDerivInPhi_hessK {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) (a j b : ι) :
    yDerivInPhi Kser b (WordSeries.subst (hessK Kser a j) (yInPhi Kser)) =
      - ∑ e₁ : ι, ∑ e₂ : ι, ∑ e₃ : ι, WordSeries.C (covMatrix Kser e₂ j) *
        (WordSeries.subst (hessK Kser e₃ b) (yInPhi Kser) *
          (wordDeriv [e₁, e₂, e₃] (effectiveAction Kser) *
            WordSeries.subst (hessK Kser a e₁) (yInPhi Kser))) := by
  rw [yDerivInPhi_def]
  simp_rw [partialDeriv_phi_hessK hreg a j, mul_neg, sum_neg_distrib, mul_sum]
  refine congrArg Neg.neg ?_; rw [sum3_rot]; refine sum3_congr fun _ _ _ => ?_
  rw [C_mul_left_comm, hessL_def, wordDeriv_cons, wordDeriv_cons, wordDeriv_cons, wordDeriv_nil]

/-- Equation `\eqref{doublechain}`: second-order differential operator `D_{y_i} (D_{y_j} F)`. -/
theorem yDerivInPhi_comp {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser)
    (i j : ι) (F : WordSeries ι K) :
    yDerivInPhi Kser i (yDerivInPhi Kser j F) =
      (- ∑ l : ι, ∑ k : ι, ∑ p : ι, ∑ m : ι, WordSeries.subst (hessK Kser l i) (yInPhi Kser) *
        (WordSeries.C (covMatrix Kser k j) * (partialDeriv l (hessL Kser p k) *
          (WordSeries.subst (hessK Kser m p) (yInPhi Kser) * partialDeriv m F)))) +
      ∑ l : ι, ∑ m : ι, WordSeries.subst (hessK Kser l i) (yInPhi Kser) *
        (WordSeries.C (covMatrix Kser m j) * partialDeriv l (partialDeriv m F)) := by
  have hp : ∀ s : Finset ι, ∀ f : ι → WordSeries ι K, ∀ l : ι,
      partialDeriv l (∑ a ∈ s, f a) = ∑ a ∈ s, partialDeriv l (f a) := fun s f l => by
    classical
    induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]
  rw [yDerivInPhi_def, yDerivInPhi_def]
  simp_rw [hp, partialDeriv_mul, constantCoeff_subst_hessK_yInPhi,
    constantCoeff_hessK, mul_sum, mul_add, sum_add_distrib]
  refine congrArg (· + _) ?_
  have hm : ∀ l m : ι, WordSeries.subst (hessK Kser l i) (yInPhi Kser) *
      (partialDeriv l (WordSeries.subst (hessK Kser m j) (yInPhi Kser)) * partialDeriv m F) =
      - ∑ k : ι, ∑ p : ι, WordSeries.subst (hessK Kser l i) (yInPhi Kser) *
        (WordSeries.C (covMatrix Kser k j) * (partialDeriv l (hessL Kser p k) *
          (WordSeries.subst (hessK Kser m p) (yInPhi Kser) * partialDeriv m F))) := fun l m => by
    rw [partialDeriv_phi_hessK hreg m j l, neg_mul, mul_neg, sum_mul, mul_sum]
    refine congrArg Neg.neg ?_; rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ => by simp only [mul_assoc]
  simp_rw [hm, sum_neg_distrib]; refine congrArg Neg.neg (sum_congr rfl fun _ _ => ?_)
  rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => Finset.sum_comm

/-- Applying `yDerivInPhi_comp` to `φ_r = WordSeries.X r` drops the quadratic term. -/
theorem yDerivInPhi_comp_X {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) (i j r : ι) :
    yDerivInPhi Kser i (yDerivInPhi Kser j (WordSeries.X r)) =
      - ∑ l : ι, ∑ k : ι, ∑ p : ι, WordSeries.subst (hessK Kser l i) (yInPhi Kser) *
        (WordSeries.C (covMatrix Kser k j) * (partialDeriv l (hessL Kser p k) *
          WordSeries.subst (hessK Kser r p) (yInPhi Kser))) := by
  rw [yDerivInPhi_comp hreg i j (WordSeries.X r)]
  have hq : (∑ l : ι, ∑ m : ι, WordSeries.subst (hessK Kser l i) (yInPhi Kser) *
      (WordSeries.C (covMatrix Kser m j) * partialDeriv l (partialDeriv m (WordSeries.X r)))) = 0 :=
    sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by rw [partialDeriv_X]; split_ifs <;> simp
  rw [hq, add_zero]; refine congrArg Neg.neg (sum3_congr fun _ _ _ => ?_)
  rw [sum_eq_single r] <;> simp +contextual

end ChainOperators

/-! ### Canonical Feynman rules on `TauCeti.ReducedPlanarTree` (`def:graphicalrules`) -/

section FeynmanRules

variable {ι K : Type*}

/-- Leaf offset in `w : List ι` for the `j`-th child of an internal vertex with children `c`. -/
def subTreeOffset {n : ℕ} (c : Fin n → ReducedPlanarTree) (j : Fin n) : ℕ :=
  ∑ i ∈ univ.filter (· < j), (c i).numLeaves
theorem subTreeOffset_def {n : ℕ} (c : Fin n → ReducedPlanarTree) (j : Fin n) :
    subTreeOffset c j = ∑ i ∈ univ.filter (· < j), (c i).numLeaves := by rfl
@[simp] theorem subTreeOffset_apply {n : ℕ} (c : Fin n → ReducedPlanarTree) (j : Fin n) :
    subTreeOffset c j = ∑ i ∈ univ.filter (· < j), (c i).numLeaves := by rfl

/-- Contiguous slice of `w : List ι` assigned to the `j`-th child of `node m c`. -/
def subTreeWord {n : ℕ} (c : Fin n → ReducedPlanarTree) (w : List ι) (j : Fin n) : List ι :=
  (w.drop (subTreeOffset c j)).take (c j).numLeaves
theorem subTreeWord_def {n : ℕ} (c : Fin n → ReducedPlanarTree) (w : List ι) (j : Fin n) :
    subTreeWord c w j = (w.drop (subTreeOffset c j)).take (c j).numLeaves := by rfl
@[simp] theorem subTreeWord_apply {n : ℕ} (c : Fin n → ReducedPlanarTree) (w : List ι)
    (j : Fin n) : subTreeWord c w j = (w.drop (subTreeOffset c j)).take (c j).numLeaves := by rfl

private lemma subTreeOffset_add_numLeaves_eq {n : ℕ} (c : Fin n → ReducedPlanarTree)
    (j : Fin n) :
    subTreeOffset c j + (c j).numLeaves = ∑ i ∈ univ.filter (· ≤ j), (c i).numLeaves := by
  have h : univ.filter (· ≤ j) = insert j (univ.filter (· < j)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]; exact le_iff_eq_or_lt
  rw [subTreeOffset_def, h, sum_insert (by simp), add_comm]

theorem subTreeOffset_add_numLeaves_le {n : ℕ} (c : Fin n → ReducedPlanarTree) (j : Fin n) :
    subTreeOffset c j + (c j).numLeaves ≤ ∑ i : Fin n, (c i).numLeaves := by
  rw [subTreeOffset_add_numLeaves_eq]; exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

theorem subTreeWord_length {m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree)
    {w : List ι} (hw : w.length = (ReducedPlanarTree.node m c).numLeaves) (j : Fin (m + 2)) :
    (subTreeWord c w j).length = (c j).numLeaves := by
  have h := subTreeOffset_add_numLeaves_le c j; rw [← numLeaves_node m c, ← hw] at h
  rw [subTreeWord_def, List.length_take, List.length_drop]; omega

theorem subTreeWord_take {m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree) (w : List ι)
    (j : Fin (m + 2)) :
    subTreeWord c (w.take (ReducedPlanarTree.node m c).numLeaves) j = subTreeWord c w j := by
  have h := subTreeOffset_add_numLeaves_le c j; rw [← numLeaves_node m c] at h
  rw [subTreeWord_def, subTreeWord_def, List.drop_take, List.take_take]; congr 1; omega

theorem subTreeWord_append_castSucc {m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree)
    {w : List ι} (hw : (ReducedPlanarTree.node m c).numLeaves ≤ w.length + 1)
    (b : ι) {j : Fin (m + 2)} (hj : j < Fin.last (m + 1)) :
    subTreeWord c (w ++ [b]) j = subTreeWord c w j := by
  have hsum : (∑ i ∈ univ.filter (· ≤ j), (c i).numLeaves) +
      (c (Fin.last (m + 1))).numLeaves ≤ (ReducedPlanarTree.node m c).numLeaves := by
    rw [numLeaves_node, ← add_sum_erase _ _ (mem_univ (Fin.last (m + 1))), Nat.add_comm _ _]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi
      exact Finset.mem_erase.mpr ⟨ne_of_lt (lt_of_le_of_lt hi hj), mem_univ _⟩) _
  have hpos := (c (Fin.last (m + 1))).numLeaves_pos; rw [← subTreeOffset_add_numLeaves_eq] at hsum
  rw [subTreeWord_def, subTreeWord_def, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem subTreeWord_append_last {m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree)
    {w : List ι} (hw : w.length + 1 = (ReducedPlanarTree.node m c).numLeaves) (b : ι) :
    subTreeWord c (w ++ [b]) (Fin.last (m + 1)) =
      subTreeWord c w (Fin.last (m + 1)) ++ [b] := by
  have hsum : subTreeOffset c (Fin.last (m + 1)) + (c (Fin.last (m + 1))).numLeaves =
      w.length + 1 := by
    rw [subTreeOffset_add_numLeaves_eq, hw, numLeaves_node]; congr 1; ext i; simp [Fin.le_last]
  have hpos := (c (Fin.last (m + 1))).numLeaves_pos
  rw [subTreeWord_def, subTreeWord_def, List.drop_append_of_le_length (by omega),
    List.take_of_length_le (by rw [List.length_append, List.length_drop, List.length_singleton]
                               omega),
    List.take_of_length_le (by rw [List.length_drop]; omega)]

theorem subTreeWord_snoc_castSucc {m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree)
    (t : ReducedPlanarTree) {w : List ι} (hw : w.length = (ReducedPlanarTree.node m c).numLeaves)
    (b : ι) (j : Fin (m + 2)) :
    subTreeWord (Fin.snoc c t) (w ++ [b]) j.castSucc = subTreeWord c w j := by
  have hoff : subTreeOffset (Fin.snoc c t) j.castSucc = subTreeOffset c j := by
    rw [subTreeOffset_def, subTreeOffset_def, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_castSucc]
    have hl : ¬ Fin.last (m + 2) < j.castSucc := by simp [Fin.lt_def]
    simp [hl, Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
  have h := subTreeOffset_add_numLeaves_le c j; rw [← numLeaves_node m c, ← hw] at h
  rw [subTreeWord_def, subTreeWord_def, hoff, Fin.snoc_castSucc,
    List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem subTreeWord_snoc_last {m : ℕ} (c : Fin (m + 2) → ReducedPlanarTree)
    {w : List ι} (hw : w.length = (ReducedPlanarTree.node m c).numLeaves) (b : ι) :
    subTreeWord (Fin.snoc c ReducedPlanarTree.leaf) (w ++ [b]) (Fin.last (m + 2)) = [b] := by
  have hoff :
      subTreeOffset (Fin.snoc c ReducedPlanarTree.leaf) (Fin.last (m + 2)) = w.length := by
    rw [subTreeOffset_def, Finset.sum_filter, Fin.sum_univ_castSucc, hw, numLeaves_node]
    simp [Fin.castSucc_lt_last, Fin.snoc_castSucc]
  rw [subTreeWord_def, hoff, Fin.snoc_last, numLeaves_leaf]; simp

theorem subTreeWord_pair_zero (t₀ t₁ : ReducedPlanarTree) (w : List ι) :
    subTreeWord ![t₀, t₁] w 0 = w.take t₀.numLeaves := by
  rw [subTreeWord_def, subTreeOffset_def]; simp
theorem subTreeWord_pair_one (t₀ t₁ : ReducedPlanarTree) (w : List ι) :
    subTreeWord ![t₀, t₁] w 1 = (w.drop t₀.numLeaves).take t₁.numLeaves := by
  rw [subTreeWord_def, subTreeOffset_def, Finset.sum_filter, Fin.sum_univ_two]; simp
theorem subTreeWord_corolla (m : ℕ) (w : List ι) (j : Fin (m + 2)) :
    subTreeWord (fun _ : Fin (m + 2) => ReducedPlanarTree.leaf) w j = (w.drop j.val).take 1 := by
  have hf : univ.filter (· < j) = Finset.Iio j := by ext x; simp
  rw [subTreeWord_def, subTreeOffset_def, hf, numLeaves_leaf]; simp [Fin.card_Iio]

section Evaluations

variable [CommRing K]

private lemma mul_neg_one_pow_factor (s₁ a : ℕ) (C U R : WordSeries ι K) :
    ((-1 : WordSeries ι K) ^ s₁ * C) * (((-1 : WordSeries ι K) ^ a * U) * R) =
      (-1 : WordSeries ι K) ^ (s₁ + a) * (C * (U * R)) := by
  have h1 : ∀ n : ℕ, (-1 : WordSeries ι K) ^ n = WordSeries.C ((-1 : K) ^ n) := fun n => by simp
  simp only [h1]; rw [mul_assoc _ U R, mul_assoc (WordSeries.C ((-1 : K) ^ s₁)),
    C_mul_left_comm ((-1 : K) ^ a) C (U * R), ← mul_assoc, ← map_mul, ← pow_add]

variable [Fintype ι] [DecidableEq ι]

/-- Scalar-valued (`Φ = 0`) Feynman rule `offTree Kser e_out t w ∈ K` for an off-path subtree. -/
def offTree (Kser : WordSeries ι K) (e_out : ι) : ReducedPlanarTree → List ι → K
  | .leaf, [] => 0
  | .leaf, a :: _ => covMatrix Kser e_out a
  | .node m c, w => - ∑ e_in : ι, covMatrix Kser e_out e_in *
      ∑ d : Fin (m + 2) → ι, onePICoeff Kser (e_in :: List.ofFn d) *
        ∏ j : Fin (m + 2), offTree Kser (d j) (c j) (subTreeWord c w j)
@[simp] theorem offTree_leaf_nil (Kser : WordSeries ι K) (e_out : ι) :
    offTree Kser e_out .leaf [] = 0 := by rfl
@[simp] theorem offTree_leaf_cons (Kser : WordSeries ι K) (e_out a : ι) (w : List ι) :
    offTree Kser e_out .leaf (a :: w) = covMatrix Kser e_out a := by rfl
@[simp] theorem offTree_node (Kser : WordSeries ι K) (e_out : ι) (m : ℕ)
    (c : Fin (m + 2) → ReducedPlanarTree) (w : List ι) :
    offTree Kser e_out (.node m c) w = - ∑ e_in : ι, covMatrix Kser e_out e_in *
      ∑ d : Fin (m + 2) → ι, onePICoeff Kser (e_in :: List.ofFn d) *
        ∏ j : Fin (m + 2), offTree Kser (d j) (c j) (subTreeWord c w j) := by rfl

/-- Canonical Feynman rule `F : 𝒟_w → WordSeries ι K` (`def:graphicalrules`, Steps 1–4). -/
def feynmanRule (Kser : WordSeries ι K) (e_out : ι) :
    ReducedPlanarTree → List ι → WordSeries ι K
  | .leaf, [] => 0
  | .leaf, a :: _ => WordSeries.subst (hessK Kser e_out a) (yInPhi Kser)
  | .node m c, w => - ∑ e_in : ι, ∑ d : Fin (m + 2) → ι,
      WordSeries.C (∏ j : Fin (m + 1), offTree Kser (d j.castSucc) (c j.castSucc)
        (subTreeWord c w j.castSucc)) * (feynmanRule Kser (d (Fin.last (m + 1)))
        (c (Fin.last (m + 1))) (subTreeWord c w (Fin.last (m + 1))) * (wordDeriv
        (e_in :: List.ofFn d) (effectiveAction Kser) *
        WordSeries.subst (hessK Kser e_out e_in) (yInPhi Kser)))
@[simp] theorem feynmanRule_leaf_nil (Kser : WordSeries ι K) (e_out : ι) :
    feynmanRule Kser e_out .leaf [] = 0 := by rfl
@[simp] theorem feynmanRule_leaf_cons (Kser : WordSeries ι K) (e_out a : ι) (w : List ι) :
    feynmanRule Kser e_out .leaf (a :: w) =
      WordSeries.subst (hessK Kser e_out a) (yInPhi Kser) := by rfl
@[simp] theorem feynmanRule_node (Kser : WordSeries ι K) (e_out : ι) (m : ℕ)
    (c : Fin (m + 2) → ReducedPlanarTree) (w : List ι) :
    feynmanRule Kser e_out (.node m c) w = - ∑ e_in : ι, ∑ d : Fin (m + 2) → ι,
      WordSeries.C (∏ j : Fin (m + 1), offTree Kser (d j.castSucc) (c j.castSucc)
        (subTreeWord c w j.castSucc)) * (feynmanRule Kser (d (Fin.last (m + 1)))
        (c (Fin.last (m + 1))) (subTreeWord c w (Fin.last (m + 1))) * (wordDeriv
        (e_in :: List.ofFn d) (effectiveAction Kser) *
        WordSeries.subst (hessK Kser e_out e_in) (yInPhi Kser))) := by rfl

/-- Unsigned version of `offTree` (omitting the `(-1)^p` vertex-sign factor of Step 4). -/
def unsignedOffTree (Kser : WordSeries ι K) (e_out : ι) : ReducedPlanarTree → List ι → K
  | .leaf, [] => 0
  | .leaf, a :: _ => covMatrix Kser e_out a
  | .node m c, w => ∑ e_in : ι, covMatrix Kser e_out e_in *
      ∑ d : Fin (m + 2) → ι, onePICoeff Kser (e_in :: List.ofFn d) *
        ∏ j : Fin (m + 2), unsignedOffTree Kser (d j) (c j) (subTreeWord c w j)
@[simp] theorem unsignedOffTree_leaf_nil (Kser : WordSeries ι K) (e_out : ι) :
    unsignedOffTree Kser e_out .leaf [] = 0 := by rfl
@[simp] theorem unsignedOffTree_leaf_cons (Kser : WordSeries ι K) (e_out a : ι) (w : List ι) :
    unsignedOffTree Kser e_out .leaf (a :: w) = covMatrix Kser e_out a := by rfl
@[simp] theorem unsignedOffTree_node (Kser : WordSeries ι K) (e_out : ι) (m : ℕ)
    (c : Fin (m + 2) → ReducedPlanarTree) (w : List ι) :
    unsignedOffTree Kser e_out (.node m c) w = ∑ e_in : ι, covMatrix Kser e_out e_in *
      ∑ d : Fin (m + 2) → ι, onePICoeff Kser (e_in :: List.ofFn d) *
        ∏ j : Fin (m + 2), unsignedOffTree Kser (d j) (c j) (subTreeWord c w j) := by rfl

/-- Unsigned version of `feynmanRule` (Step 3 product without the Step 4 sign `(-1)^p`). -/
def unsignedFeynmanRule (Kser : WordSeries ι K) (e_out : ι) :
    ReducedPlanarTree → List ι → WordSeries ι K
  | .leaf, [] => 0
  | .leaf, a :: _ => WordSeries.subst (hessK Kser e_out a) (yInPhi Kser)
  | .node m c, w => ∑ e_in : ι, ∑ d : Fin (m + 2) → ι,
      WordSeries.C (∏ j : Fin (m + 1), unsignedOffTree Kser (d j.castSucc) (c j.castSucc)
        (subTreeWord c w j.castSucc)) * (unsignedFeynmanRule Kser (d (Fin.last (m + 1)))
        (c (Fin.last (m + 1))) (subTreeWord c w (Fin.last (m + 1))) * (wordDeriv
        (e_in :: List.ofFn d) (effectiveAction Kser) *
        WordSeries.subst (hessK Kser e_out e_in) (yInPhi Kser)))
@[simp] theorem unsignedFeynmanRule_leaf_nil (Kser : WordSeries ι K) (e_out : ι) :
    unsignedFeynmanRule Kser e_out .leaf [] = 0 := by rfl
@[simp] theorem unsignedFeynmanRule_leaf_cons (Kser : WordSeries ι K) (e_out a : ι)
    (w : List ι) : unsignedFeynmanRule Kser e_out .leaf (a :: w) =
      WordSeries.subst (hessK Kser e_out a) (yInPhi Kser) := by rfl
@[simp] theorem unsignedFeynmanRule_node (Kser : WordSeries ι K) (e_out : ι) (m : ℕ)
    (c : Fin (m + 2) → ReducedPlanarTree) (w : List ι) :
    unsignedFeynmanRule Kser e_out (.node m c) w = ∑ e_in : ι, ∑ d : Fin (m + 2) → ι,
      WordSeries.C (∏ j : Fin (m + 1), unsignedOffTree Kser (d j.castSucc) (c j.castSucc)
        (subTreeWord c w j.castSucc)) * (unsignedFeynmanRule Kser (d (Fin.last (m + 1)))
        (c (Fin.last (m + 1))) (subTreeWord c w (Fin.last (m + 1))) * (wordDeriv
        (e_in :: List.ofFn d) (effectiveAction Kser) *
        WordSeries.subst (hessK Kser e_out e_in) (yInPhi Kser))) := by rfl

/-- Step 4 sign extraction for `offTree`: `offTree = (-1)^p * unsignedOffTree`. -/
theorem offTree_eq_neg_one_pow_mul (Kser : WordSeries ι K) (e_out : ι)
    (t : ReducedPlanarTree) (w : List ι) :
    offTree Kser e_out t w = (-1 : K) ^ t.numInternal * unsignedOffTree Kser e_out t w := by
  induction t generalizing e_out w with
  | leaf => cases w <;> simp
  | node m c ih =>
    simp only [offTree_node, unsignedOffTree_node, numInternal_node]
    have hp : ∀ d : Fin (m + 2) → ι,
        (∏ j : Fin (m + 2), offTree Kser (d j) (c j) (subTreeWord c w j)) =
          (-1 : K) ^ (∑ j : Fin (m + 2), (c j).numInternal) *
            ∏ j : Fin (m + 2), unsignedOffTree Kser (d j) (c j) (subTreeWord c w j) := fun d => by
      simp_rw [ih, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp_rw [hp, ← mul_assoc, mul_comm _ ((-1 : K) ^ _), mul_assoc, ← mul_sum,
      mul_left_comm (covMatrix Kser e_out _), ← mul_sum, pow_add, pow_one]; ring

/-- Step 4 sign extraction for `feynmanRule`: `feynmanRule = (-1)^p * unsignedFeynmanRule`. -/
theorem feynmanRule_eq_neg_one_pow_mul (Kser : WordSeries ι K) (e_out : ι)
    (t : ReducedPlanarTree) (w : List ι) :
    feynmanRule Kser e_out t w =
      (-1 : WordSeries ι K) ^ t.numInternal * unsignedFeynmanRule Kser e_out t w := by
  induction t generalizing e_out w with
  | leaf => cases w <;> simp
  | node m c ih =>
    simp only [feynmanRule_node, unsignedFeynmanRule_node, numInternal_node]
    have hC : ∀ n : ℕ, WordSeries.C ((-1 : K) ^ n) = (-1 : WordSeries ι K) ^ n := fun n => by simp
    simp_rw [offTree_eq_neg_one_pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      map_mul, ih, hC, mul_neg_one_pow_factor,
      ← Fin.sum_univ_castSucc (fun j : Fin (m + 2) => (c j).numInternal), ← mul_sum]
    rw [← neg_mul, pow_add, pow_one, neg_one_mul]

/-- Evaluating `feynmanRule` at the origin `Φ = 0` yields `offTree`. -/
@[simp] theorem constantCoeff_feynmanRule (Kser : WordSeries ι K) (e_out : ι)
    (t : ReducedPlanarTree) (w : List ι) :
    WordSeries.constantCoeff (feynmanRule Kser e_out t w) = offTree Kser e_out t w := by
  induction t generalizing e_out w with
  | leaf => cases w <;> simp
  | node m c ih =>
    simp only [feynmanRule_node, offTree_node, map_neg, map_sum, map_mul,
      WordSeries.constantCoeff_C, ih, constantCoeff_subst_hessK_yInPhi, constantCoeff_hessK,
      constantCoeff_wordDeriv, ← onePICoeff_eq_coeff]
    refine congrArg Neg.neg (sum_congr rfl fun _ _ => ?_); rw [mul_sum]
    refine sum_congr rfl fun _ _ => ?_; (conv_rhs => rw [Fin.prod_univ_castSucc]); ring

theorem offTree_take (Kser : WordSeries ι K) (e_out : ι) (t : ReducedPlanarTree) (w : List ι) :
    offTree Kser e_out t (w.take t.numLeaves) = offTree Kser e_out t w := by
  cases t with | leaf => cases w <;> simp | node _ _ => simp only [offTree_node, subTreeWord_take]
theorem feynmanRule_take (Kser : WordSeries ι K) (e_out : ι) (t : ReducedPlanarTree)
    (w : List ι) : feynmanRule Kser e_out t (w.take t.numLeaves) = feynmanRule Kser e_out t w := by
  cases t with
  | leaf => cases w <;> simp | node _ _ => simp only [feynmanRule_node, subTreeWord_take]
theorem offTree_congr_word (Kser : WordSeries ι K) (e_out : ι) (t : ReducedPlanarTree)
    {w₁ w₂ : List ι} (hw : w₁.take t.numLeaves = w₂.take t.numLeaves) :
    offTree Kser e_out t w₁ = offTree Kser e_out t w₂ := by rw [← offTree_take, hw, offTree_take]
theorem feynmanRule_congr_word (Kser : WordSeries ι K) (e_out : ι) (t : ReducedPlanarTree)
    {w₁ w₂ : List ι} (hw : w₁.take t.numLeaves = w₂.take t.numLeaves) :
    feynmanRule Kser e_out t w₁ = feynmanRule Kser e_out t w₂ := by
  rw [← feynmanRule_take, hw, feynmanRule_take]

end Evaluations
end FeynmanRules

/-! ### Low-point expansions (`2pointfunction`, `3-graph`, `4point2`, `4point3`, `FR: step0/1`) -/

section TreeEnumeration

/-- First 3-leaf Schröder tree `t₄₁` (`\eqref{4point2}`). -/
def t₄₁ : ReducedPlanarTree := .node 0 ![.leaf, .node 0 ![.leaf, .leaf]]
/-- Second 3-leaf Schröder tree `t₄₂` (the 4-vertex corolla). -/
def t₄₂ : ReducedPlanarTree := corolla 1
/-- Third 3-leaf Schröder tree `t₄₃` (`\eqref{4point3}`, `\eqref{FR: step0}`). -/
def t₄₃ : ReducedPlanarTree := .node 0 ![.node 0 ![.leaf, .leaf], .leaf]

theorem t₄₁_def : t₄₁ = .node 0 ![.leaf, .node 0 ![.leaf, .leaf]] := by rfl
theorem t₄₂_def : t₄₂ = corolla 1 := by rfl
theorem t₄₃_def : t₄₃ = .node 0 ![.node 0 ![.leaf, .leaf], .leaf] := by rfl
@[simp] theorem numLeaves_t₄₁ : t₄₁.numLeaves = 3 := by simp [t₄₁_def, Fin.sum_univ_two]
@[simp] theorem numLeaves_t₄₂ : t₄₂.numLeaves = 3 := by simp [t₄₂_def]
@[simp] theorem numLeaves_t₄₃ : t₄₃.numLeaves = 3 := by simp [t₄₃_def, Fin.sum_univ_two]

private lemma node_pair_eq (c : Fin (0 + 2) → ReducedPlanarTree) {a b : ReducedPlanarTree}
    (h0 : c 0 = a) (h1 : c 1 = b) :
    ReducedPlanarTree.node 0 c = ReducedPlanarTree.node 0 ![a, b] := by
  congr 1; ext i; fin_cases i <;> simp [h0, h1]
private lemma corolla_zero_eq : corolla 0 = ReducedPlanarTree.node 0 ![.leaf, .leaf] := by
  rw [corolla_def]; exact node_pair_eq _ rfl rfl

/-- Explicit enumeration `ReducedPlanarTree.Arity 3 ≃ Fin 3` via `{t₄₁, t₄₂, t₄₃}`. -/
def arityThreeEquiv : ReducedPlanarTree.Arity 3 ≃ Fin 3 where
  toFun T := match T.1 with | .node 0 c => if (c 0).numLeaves = 1 then 0 else 2 | _ => 1
  invFun | 0 => ⟨t₄₁, numLeaves_t₄₁⟩ | 1 => ⟨t₄₂, numLeaves_t₄₂⟩ | 2 => ⟨t₄₃, numLeaves_t₄₃⟩
  left_inv := by
    rintro ⟨t, ht⟩; cases t with
    | leaf => simp at ht
    | node m c =>
      have hm : m = 0 ∨ m = 1 := by have h := ht ▸ arity_le_numLeaves_node m c; omega
      rcases hm with rfl | rfl
      · have hs : (c 0).numLeaves + (c 1).numLeaves = 3 := by
          simpa [numLeaves_node, Fin.sum_univ_two] using ht
        have h0 := (c 0).numLeaves_pos; have h1 := (c 1).numLeaves_pos
        by_cases hc0 : (c 0).numLeaves = 1 <;> apply Subtype.ext <;>
          simp only [hc0, ↓reduceIte, t₄₁_def, t₄₃_def]
        · exact (node_pair_eq c ((numLeaves_eq_one_iff _).mp hc0)
            (((numLeaves_eq_two_iff _).mp (by omega)).trans corolla_zero_eq)).symm
        · exact (node_pair_eq c (((numLeaves_eq_two_iff _).mp (by omega)).trans corolla_zero_eq)
            ((numLeaves_eq_one_iff _).mp (by omega))).symm
      · have hs : (c 0).numLeaves + (c 1).numLeaves + (c 2).numLeaves = 3 := by
          simpa [numLeaves_node, Fin.sum_univ_three, add_assoc] using ht
        have h0 := (c 0).numLeaves_pos; have h1 := (c 1).numLeaves_pos
        have h2 := (c 2).numLeaves_pos
        apply Subtype.ext; simp only [t₄₂_def, corolla_def]; congr 1; ext i
        fin_cases i <;> dsimp <;> exact ((numLeaves_eq_one_iff _).mp (by omega)).symm
  right_inv i := by fin_cases i <;> simp [t₄₁_def, t₄₂_def, t₄₃_def, corolla_def]

@[simp] theorem arityThreeEquiv_symm_zero : (arityThreeEquiv.symm 0).1 = t₄₁ := by rfl
@[simp] theorem arityThreeEquiv_symm_one : (arityThreeEquiv.symm 1).1 = t₄₂ := by rfl
@[simp] theorem arityThreeEquiv_symm_two : (arityThreeEquiv.symm 2).1 = t₄₃ := by rfl

theorem sum_arity_three {M : Type*} [AddCommMonoid M] (f : ReducedPlanarTree → M) :
    (∑ T : ReducedPlanarTree.Arity 3, f T.1) = f t₄₁ + f t₄₂ + f t₄₃ := by
  rw [Fintype.sum_equiv arityThreeEquiv (fun T : ReducedPlanarTree.Arity 3 => f T.1)
    (fun i => f (arityThreeEquiv.symm i).1) (fun _ => by simp), Fin.sum_univ_three]; simp

end TreeEnumeration

section LowPointExpansions

variable {ι K : Type*} [CommRing K]

private lemma mul_C_mul_left (b a : K) (X Y : WordSeries ι K) :
    (WordSeries.C b * X) * (WordSeries.C a * Y) = WordSeries.C (a * b) * (X * Y) := by
  rw [mul_assoc (WordSeries.C b), C_mul_left_comm a X Y, ← mul_assoc (WordSeries.C b),
    ← map_mul, mul_comm b a]

variable [Fintype ι]

private lemma sum_finTwo_fun {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 2 → α) → M) :
    (∑ d : Fin 2 → α, f d) = ∑ x : α, ∑ y : α, f ![x, y] := by
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv
    ⟨fun d => (d 0, d 1), fun p => ![p.1, p.2], fun _ => by ext i; fin_cases i <;> rfl,
      fun _ => by ext <;> rfl⟩
    f (fun p => f ![p.1, p.2]) fun _ => by congr 1; ext i; fin_cases i <;> rfl

private lemma sum_finThree_fun {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 3 → α) → M) :
    (∑ d : Fin 3 → α, f d) = ∑ x : α, ∑ y : α, ∑ z : α, f ![x, y, z] := by
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv
    ⟨fun d => (d 0, d 1, d 2), fun p => ![p.1, p.2.1, p.2.2],
      fun _ => by ext i; fin_cases i <;> rfl, fun _ => by ext <;> rfl⟩
    f (fun p => f ![p.1, p.2.1, p.2.2]) fun _ => by congr 1; ext i; fin_cases i <;> rfl

private lemma sum6_t43_perm {M : Type*} [AddCommMonoid M] (f : ι → ι → ι → ι → ι → ι → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g) =
      ∑ d, ∑ e, ∑ c, ∑ b, ∑ a, ∑ g, f a b c d e g := by
  let σ : (ι × ι × ι × ι × ι × ι) ≃ (ι × ι × ι × ι × ι × ι) :=
    ⟨fun ⟨a, b, c, d, e, g⟩ => ⟨d, e, c, b, a, g⟩, fun ⟨d, e, c, b, a, g⟩ => ⟨a, b, c, d, e, g⟩,
     fun ⟨_, _, _, _, _, _⟩ => rfl, fun ⟨_, _, _, _, _, _⟩ => rfl⟩
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv σ
    (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (fun p => f p.2.2.2.2.1 p.2.2.2.1 p.2.2.1 p.1 p.2.1 p.2.2.2.2.2) fun _ => rfl

variable [DecidableEq ι]

private lemma offTree_pair (Kser : WordSeries ι K) (e_out : ι)
    (t₀ t₁ : ReducedPlanarTree) (w : List ι) :
    offTree Kser e_out (.node 0 ![t₀, t₁]) w = - ∑ e_in : ι, covMatrix Kser e_out e_in *
      ∑ e₂ : ι, ∑ e₃ : ι, onePICoeff Kser [e_in, e₂, e₃] * (offTree Kser e₂ t₀
        (w.take t₀.numLeaves) * offTree Kser e₃ t₁ ((w.drop t₀.numLeaves).take t₁.numLeaves)) := by
  rw [offTree_node]; refine congrArg Neg.neg (sum_congr rfl fun _ _ => congrArg _ ?_)
  rw [sum_finTwo_fun]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    subTreeWord_pair_zero, subTreeWord_pair_one]; rfl

private lemma feynmanRule_pair (Kser : WordSeries ι K) (e_out : ι)
    (t₀ t₁ : ReducedPlanarTree) (w : List ι) :
    feynmanRule Kser e_out (.node 0 ![t₀, t₁]) w = - ∑ e₁ : ι, ∑ e₂ : ι, ∑ e₃ : ι,
      WordSeries.C (offTree Kser e₂ t₀ (w.take t₀.numLeaves)) *
        (feynmanRule Kser e₃ t₁ ((w.drop t₀.numLeaves).take t₁.numLeaves) * (wordDeriv
          [e₁, e₂, e₃] (effectiveAction Kser) * WordSeries.subst (hessK Kser e_out e₁)
            (yInPhi Kser))) := by
  rw [feynmanRule_node]; refine congrArg Neg.neg (sum_congr rfl fun _ _ => ?_)
  rw [sum_finTwo_fun]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Fin.castSucc_zero, Fin.isValue, Matrix.cons_val_zero, subTreeWord_pair_zero, Fin.last]; rfl

/-- Equation `\eqref{2pointfunction}`: 2-point connected correlation functional. -/
theorem twoPoint_formula (Kser : WordSeries ι K) (i₁ i₂ : ι) :
    WordSeries.subst (wordDeriv [i₁, i₂] Kser) (yInPhi Kser) =
      feynmanRule Kser i₁ .leaf [i₂] := by
  rw [feynmanRule_leaf_cons, wordDeriv_cons, wordDeriv_cons, wordDeriv_nil, hessK_def]

theorem twoPoint_tree_expansion (Kser : WordSeries ι K) (i₁ i₂ : ι) :
    WordSeries.subst (wordDeriv [i₁, i₂] Kser) (yInPhi Kser) =
      ∑ T : ReducedPlanarTree.Arity 1, feynmanRule Kser i₁ T.1 [i₂] := by
  rw [Fintype.sum_unique]; exact twoPoint_formula Kser i₁ i₂

/-- Equation `\eqref{3-graph}`: explicit 3-point connected correlation functional expansion. -/
theorem threePoint_formula {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser)
    (i₁ i₂ i₃ : ι) :
    WordSeries.subst (wordDeriv [i₁, i₂, i₃] Kser) (yInPhi Kser) =
      - ∑ e₃ : ι, ∑ e₂ : ι, ∑ e₁ : ι, WordSeries.subst (hessK Kser e₃ i₃) (yInPhi Kser) *
        (WordSeries.C (covMatrix Kser e₂ i₂) * (wordDeriv [e₁, e₂, e₃] (effectiveAction Kser) *
          WordSeries.subst (hessK Kser i₁ e₁) (yInPhi Kser))) := by
  have h0 : wordDeriv [i₁, i₂, i₃] Kser =
      partialDeriv i₃ (partialDeriv i₂ (conjField Kser i₁)) := by
    rw [wordDeriv_cons, wordDeriv_cons, wordDeriv_cons, wordDeriv_nil, conjField_apply]
  rw [h0, ← yDerivInPhi_subst_yInPhi hreg i₃, ← yDerivInPhi_subst_yInPhi hreg i₂,
    subst_conjField_yInPhi hreg i₁, yDerivInPhi_comp_X hreg i₃ i₂ i₁]
  refine congrArg Neg.neg (sum3_congr fun _ _ _ => ?_)
  rw [hessL_def, wordDeriv_cons, wordDeriv_cons, wordDeriv_cons, wordDeriv_nil]

/-- Order-3 tree expansion: `K(y)_{y_{i₁} y_{i₂} y_{i₃}}` via `node 0 ![leaf, leaf]`. -/
theorem threePoint_tree_expansion {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser)
    (i₁ i₂ i₃ : ι) :
    WordSeries.subst (wordDeriv [i₁, i₂, i₃] Kser) (yInPhi Kser) =
      feynmanRule Kser i₁ (.node 0 ![.leaf, .leaf]) [i₂, i₃] := by
  rw [threePoint_formula hreg i₁ i₂ i₃, feynmanRule_pair]
  simp only [numLeaves_leaf, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, offTree_leaf_cons, feynmanRule_leaf_cons]
  refine congrArg Neg.neg ?_; rw [sum3_rev]; exact sum3_congr fun _ _ _ => C_mul_left_comm _ _ _

theorem threePoint_tree_expansion_arity {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser)
    (i₁ i₂ i₃ : ι) :
    WordSeries.subst (wordDeriv [i₁, i₂, i₃] Kser) (yInPhi Kser) =
      ∑ T : ReducedPlanarTree.Arity 2, feynmanRule Kser i₁ T.1 [i₂, i₃] := by
  rw [Fintype.sum_unique]; change _ = feynmanRule Kser i₁ (corolla 0) [i₂, i₃]
  rw [corolla_zero_eq]; exact threePoint_tree_expansion hreg i₁ i₂ i₃

theorem feynmanRule_t41 (Kser : WordSeries ι K) (i₁ i₂ i₃ i₄ : ι) :
    feynmanRule Kser i₁ t₄₁ [i₂, i₃, i₄] =
      ∑ e₁ : ι, ∑ e₂ : ι, ∑ e₃ : ι, ∑ e₄ : ι, ∑ e₅ : ι, ∑ e₆ : ι,
        WordSeries.C (covMatrix Kser e₂ i₂ * covMatrix Kser e₅ i₃) *
          (WordSeries.subst (hessK Kser e₄ i₄) (yInPhi Kser) *
            (wordDeriv [e₆, e₅, e₄] (effectiveAction Kser) *
              (WordSeries.subst (hessK Kser e₃ e₆) (yInPhi Kser) *
                (wordDeriv [e₁, e₂, e₃] (effectiveAction Kser) *
                  WordSeries.subst (hessK Kser i₁ e₁) (yInPhi Kser))))) := by
  rw [t₄₁_def, feynmanRule_pair]
  simp only [numLeaves_leaf, numLeaves_node, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.reduceAdd, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, offTree_leaf_cons, feynmanRule_pair, feynmanRule_leaf_cons, mul_neg, neg_mul,
    sum_neg_distrib, neg_neg, sum_mul, mul_sum]
  refine sum3_congr fun _ _ _ => ?_; rw [sum3_rev]; refine sum3_congr fun _ _ _ => ?_
  simp only [mul_assoc]; rw [← mul_assoc (WordSeries.C (covMatrix Kser _ i₂)), ← map_mul]

theorem feynmanRule_t42 (Kser : WordSeries ι K) (i₁ i₂ i₃ i₄ : ι) :
    feynmanRule Kser i₁ t₄₂ [i₂, i₃, i₄] =
      - ∑ e₁ : ι, ∑ e₂ : ι, ∑ e₃ : ι, ∑ e₄ : ι,
        WordSeries.C (covMatrix Kser e₂ i₂ * covMatrix Kser e₃ i₃) *
          (WordSeries.subst (hessK Kser e₄ i₄) (yInPhi Kser) *
            (wordDeriv [e₁, e₂, e₃, e₄] (effectiveAction Kser) *
              WordSeries.subst (hessK Kser i₁ e₁) (yInPhi Kser))) := by
  rw [t₄₂_def, corolla_def, feynmanRule_node]
  refine congrArg Neg.neg (sum_congr rfl fun _ _ => ?_); rw [sum_finThree_fun]
  refine sum3_congr fun _ _ _ => ?_; rw [Fin.prod_univ_two]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue, subTreeWord_corolla, Fin.val_zero,
    Fin.val_one, List.drop_zero, List.drop_succ_cons, List.take_succ_cons, List.take_zero,
    offTree_leaf_cons]; rfl

/-- Explicit Feynman-rule formula on `t₄₃` (`\eqref{FR: step0}`, `\eqref{FR: step1}`). -/
theorem feynmanRule_t43 (Kser : WordSeries ι K) (i₁ i₂ i₃ i₄ : ι) :
    feynmanRule Kser i₁ t₄₃ [i₂, i₃, i₄] =
      ∑ e₁ : ι, ∑ e₂ : ι, ∑ e₃ : ι, ∑ e₄ : ι, ∑ e₅ : ι, ∑ e₆ : ι,
        WordSeries.C (covMatrix Kser e₂ e₃ *
          (onePICoeff Kser [e₃, e₄, e₅] * (covMatrix Kser e₄ i₂ * covMatrix Kser e₅ i₃))) *
          (WordSeries.subst (hessK Kser e₆ i₄) (yInPhi Kser) *
            (wordDeriv [e₁, e₂, e₆] (effectiveAction Kser) *
              WordSeries.subst (hessK Kser i₁ e₁) (yInPhi Kser))) := by
  rw [t₄₃_def, feynmanRule_pair]
  simp only [numLeaves_node, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    numLeaves_leaf, Nat.reduceAdd, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, offTree_pair, offTree_leaf_cons, feynmanRule_leaf_cons, map_neg, neg_mul,
    sum_neg_distrib, neg_neg]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [map_sum, mul_sum, sum_mul]
  rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => Finset.sum_comm

/-- Order-4 tree expansion: `K(y)_{y_{i₁} y_{i₂} y_{i₃} y_{i₄}}` decomposes as the sum of
Feynman rules over `t₄₁`, `t₄₂`, `t₄₃`. -/
theorem fourPoint_tree_expansion {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser)
    (i₁ i₂ i₃ i₄ : ι) :
    WordSeries.subst (wordDeriv [i₁, i₂, i₃, i₄] Kser) (yInPhi Kser) =
      feynmanRule Kser i₁ t₄₁ [i₂, i₃, i₄] + feynmanRule Kser i₁ t₄₂ [i₂, i₃, i₄] +
        feynmanRule Kser i₁ t₄₃ [i₂, i₃, i₄] := by
  have hw4 : wordDeriv [i₁, i₂, i₃, i₄] Kser =
      partialDeriv i₄ (wordDeriv [i₁, i₂, i₃] Kser) := by
    rw [show ([i₁, i₂, i₃, i₄] : List ι) = [i₁, i₂, i₃] ++ [i₄] from rfl,
      wordDeriv_append, wordDeriv_cons, wordDeriv_nil]
  have hC4 : ∀ (a b c d : K) (T : WordSeries ι K),
      WordSeries.C a * (WordSeries.C b * (WordSeries.C c * (WordSeries.C d * T))) =
        WordSeries.C (d * (c * (b * a))) * T := fun a b c d T => by
    simp only [← mul_assoc (WordSeries.C _), ← map_mul]
    exact congrArg (WordSeries.C · * T) (by ring)
  rw [hw4, ← yDerivInPhi_subst_yInPhi hreg i₄, threePoint_formula hreg i₁ i₂ i₃]
  simp only [yDerivInPhi_neg, yDerivInPhi_sum, yDerivInPhi_mul, yDerivInPhi_C, zero_mul, zero_add,
    WordSeries.constantCoeff_C, constantCoeff_subst_hessK_yInPhi, constantCoeff_hessK,
    constantCoeff_wordDeriv, ← onePICoeff_eq_coeff, yDerivInPhi_hessK hreg,
    yDerivInPhi_wordDeriv_L, List.cons_append, List.nil_append, mul_add, sum_add_distrib, neg_add,
    add_assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · simp only [neg_mul, sum_neg_distrib, neg_neg]; rw [feynmanRule_t41, sum3_rev]
    refine sum3_congr fun _ _ _ => ?_; simp only [sum_mul]; rw [sum3_rev]
    refine sum3_congr fun _ _ _ => ?_; rw [mul_C_mul_left]; simp only [mul_assoc]
  · rw [feynmanRule_t42]; refine congrArg Neg.neg ?_; simp only [sum_mul, mul_sum]; rw [sum3_rev]
    refine sum3_congr fun _ _ _ => sum_congr rfl fun _ _ => ?_
    rw [← mul_assoc, ← map_mul, mul_comm (covMatrix Kser _ i₃)]; simp only [mul_assoc]
  · simp only [mul_neg, sum_neg_distrib, neg_neg]; rw [feynmanRule_t43]; simp only [mul_sum]
    rw [sum6_t43_perm]
    exact sum3_congr fun _ _ _ => sum3_congr fun _ _ _ => hC4 _ _ _ _ _

theorem fourPoint_tree_expansion_arity {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser)
    (i₁ i₂ i₃ i₄ : ι) :
    WordSeries.subst (wordDeriv [i₁, i₂, i₃, i₄] Kser) (yInPhi Kser) =
      ∑ T : ReducedPlanarTree.Arity 3, feynmanRule Kser i₁ T.1 [i₂, i₃, i₄] := by
  rw [sum_arity_three (fun t => feynmanRule Kser i₁ t [i₂, i₃, i₄])]
  exact fourPoint_tree_expansion hreg i₁ i₂ i₃ i₄

end LowPointExpansions

/-! ### Concrete counterexamples to the two order-4 source discrepancies -/

section ErrataDisproofs

private def quadCubicK : WordSeries (Fin 2) ℚ :=
  WordSeries.X 0 * WordSeries.X 0 + WordSeries.X 1 * WordSeries.X 1 +
    WordSeries.X 0 * WordSeries.X 0 * WordSeries.X 0

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | 0 => h0
  | 1 => h1

private lemma coeff_of_mul {ι K : Type*} [CommRing K] (i : ι) (A B : WordSeries ι K) :
    WordSeries.coeff (FreeMonoid.of i) (A * B) =
      WordSeries.constantCoeff A * WordSeries.coeff (FreeMonoid.of i) B +
        WordSeries.coeff (FreeMonoid.of i) A * WordSeries.constantCoeff B := by
  rw [WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  simp [Finset.sum_range_succ, WordSeries.constantCoeff_apply]

private lemma coeff_ofList_mul {ι K : Type*} [CommRing K] (u : List ι) (A B : WordSeries ι K) :
    WordSeries.coeff (FreeMonoid.ofList u) (A * B) =
      ∑ k ∈ Finset.range (u.length + 1),
        WordSeries.coeff (FreeMonoid.ofList (u.take k)) A *
          WordSeries.coeff (FreeMonoid.ofList (u.drop k)) B := by
  rw [WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]

private lemma conjField_quadCubicK_zero :
    conjField quadCubicK 0 = WordSeries.X 0 + WordSeries.X 0 * WordSeries.X 0 := by
  simp only [conjField_apply, quadCubicK, partialDeriv_add, mul_assoc, partialDeriv_X_mul]; simp
private lemma conjField_quadCubicK_one : conjField quadCubicK 1 = WordSeries.X 1 := by
  simp only [conjField_apply, quadCubicK, partialDeriv_add, mul_assoc, partialDeriv_X_mul]; simp

private lemma hessK_quadCubicK (a b : Fin 2) : hessK quadCubicK a b =
    if a = b then (if a = 0 then 1 + WordSeries.X 0 else 1) else 0 := by
  rw [hessK_def]; induction a using fin2_cases
  · rw [← conjField_apply quadCubicK 0, conjField_quadCubicK_zero]
    induction b using fin2_cases <;> simp [partialDeriv_add, partialDeriv_X_mul]
  · rw [← conjField_apply quadCubicK 1, conjField_quadCubicK_one]
    induction b using fin2_cases <;> simp

private lemma covMatrix_quadCubicK (a b : Fin 2) :
    covMatrix quadCubicK a b = if a = b then 1 else 0 := by
  rw [← constantCoeff_hessK, hessK_quadCubicK]; split_ifs <;> simp

private lemma isRegularConjField_quadCubicK : IsRegularConjField quadCubicK := by
  have hm : covMatrix quadCubicK = 1 := by ext i j; rw [covMatrix_quadCubicK, Matrix.one_apply]
  refine (isRegularConjField_iff quadCubicK).mpr ⟨fin2_cases ?_ ?_, hm ▸ isUnit_one⟩
  · rw [conjField_quadCubicK_zero]; simp
  · rw [conjField_quadCubicK_one]; simp

private lemma yInPhi_quadCubicK_zero_eq :
    yInPhi quadCubicK 0 = WordSeries.X 0 - yInPhi quadCubicK 0 * yInPhi quadCubicK 0 := by
  have hs := subst_conjField_yInPhi isRegularConjField_quadCubicK 0
  rw [conjField_quadCubicK_zero, WordSeries.subst_add,
    WordSeries.subst_mul (constantCoeff_yInPhi quadCubicK),
    WordSeries.subst_X (constantCoeff_yInPhi quadCubicK)] at hs
  exact eq_sub_of_add_eq hs

private lemma yInPhi_quadCubicK_one_eq : yInPhi quadCubicK 1 = WordSeries.X 1 := by
  have hs := subst_conjField_yInPhi isRegularConjField_quadCubicK 1
  rwa [conjField_quadCubicK_one, WordSeries.subst_X (constantCoeff_yInPhi quadCubicK)] at hs

private lemma subst_hessK_quadCubicK (a b : Fin 2) :
    WordSeries.subst (hessK quadCubicK a b) (yInPhi quadCubicK) =
      if a = b then (if a = 0 then 1 + yInPhi quadCubicK 0 else 1) else 0 := by
  rw [hessK_quadCubicK]; split_ifs <;>
    simp [WordSeries.subst_add, WordSeries.subst_X (constantCoeff_yInPhi quadCubicK)]

private lemma y0_coeff_eq_zero_of_one_mem :
    ∀ n : ℕ, ∀ w : FreeMonoid (Fin 2), w.toList.length = n → (1 : Fin 2) ∈ w.toList →
      WordSeries.coeff w (yInPhi quadCubicK 0) = 0 := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w _ hw1; have hne0 : w ≠ FreeMonoid.of 0 := fun h => by simp [h] at hw1
    rw [yInPhi_quadCubicK_zero_eq, sub_eq_add_neg, WordSeries.coeff_add, WordSeries.coeff_neg,
      WordSeries.coeff_X, ite_eq_right_iff.mpr (fun h => absurd h hne0), zero_add, neg_eq_zero,
      ← FreeMonoid.ofList_toList w, coeff_ofList_mul]
    refine Finset.sum_eq_zero fun k hk => ?_; rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0; · subst hk0; simp [← WordSeries.constantCoeff_apply]
    by_cases hkn : k = w.toList.length; · subst hkn; simp [← WordSeries.constantCoeff_apply]
    rcases List.mem_append.mp (List.take_append_drop k w.toList ▸ hw1) with ht | hd
    · rw [ih k (by omega) (FreeMonoid.ofList (w.toList.take k))
        (by simp [List.length_take]; omega) (by simpa using ht), zero_mul]
    · rw [ih (w.toList.length - k) (by omega) (FreeMonoid.ofList (w.toList.drop k))
        (by simp) (by simpa using hd), mul_zero]

private lemma wordDeriv_L_quadCubicK_eq_zero_of_one_mem {u : List (Fin 2)}
    (hlen : 3 ≤ u.length) (h1 : (1 : Fin 2) ∈ u) :
    wordDeriv u (effectiveAction quadCubicK) = 0 := by
  rcases u with _ | ⟨a, v⟩; · simp at hlen
  induction a using fin2_cases
  · ext w; rw [wordDeriv_cons, partialDeriv_effectiveAction, coeff_wordDeriv, WordSeries.coeff_zero]
    exact y0_coeff_eq_zero_of_one_mem _ _ rfl (by simp [show (1 : Fin 2) ∈ v by simpa using h1])
  · rcases v with _ | ⟨_, _ | ⟨_, _⟩⟩
    · simp at hlen
    · simp at hlen
    · rw [wordDeriv_cons, wordDeriv_cons, wordDeriv_cons, partialDeriv_effectiveAction,
        yInPhi_quadCubicK_one_eq, partialDeriv_X]; split_ifs <;> simp

private lemma quadCubicK_small_coeffs :
    WordSeries.coeff (FreeMonoid.of (0 : Fin 2)) (yInPhi quadCubicK 0) = 1 ∧
    WordSeries.constantCoeff (wordDeriv [(0 : Fin 2), 0, 0] (effectiveAction quadCubicK)) = -1 ∧
    WordSeries.coeff (FreeMonoid.of (0 : Fin 2))
      (wordDeriv [(0 : Fin 2), 0, 0] (effectiveAction quadCubicK)) = 2 ∧
    WordSeries.constantCoeff
      (wordDeriv [(0 : Fin 2), 0, 0, 0] (effectiveAction quadCubicK)) = 2 ∧
    WordSeries.coeff (FreeMonoid.of (0 : Fin 2))
      (wordDeriv [(0 : Fin 2), 0, 0, 0] (effectiveAction quadCubicK)) = -5 := by
  classical
  have h1 : WordSeries.coeff (FreeMonoid.of (0 : Fin 2)) (yInPhi quadCubicK 0) = 1 := by
    rw [yInPhi_quadCubicK_zero_eq, sub_eq_add_neg, WordSeries.coeff_add, WordSeries.coeff_neg,
      WordSeries.coeff_X, ite_eq_left_iff.mpr fun h => absurd rfl h, coeff_of_mul]; simp
  have hge : ∀ u : List (Fin 2), 2 ≤ u.length →
      WordSeries.coeff (FreeMonoid.ofList u) (yInPhi quadCubicK 0) =
        - ∑ k ∈ Finset.range (u.length + 1),
          WordSeries.coeff (FreeMonoid.ofList (u.take k)) (yInPhi quadCubicK 0) *
            WordSeries.coeff (FreeMonoid.ofList (u.drop k)) (yInPhi quadCubicK 0) := by
    intro u hu
    have hne : FreeMonoid.ofList u ≠ FreeMonoid.of 0 := fun h => by
      have hl := congrArg (List.length ∘ FreeMonoid.toList) h; simp at hl; omega
    conv_lhs => rw [yInPhi_quadCubicK_zero_eq, sub_eq_add_neg, WordSeries.coeff_add,
      WordSeries.coeff_neg, WordSeries.coeff_X, ite_eq_right_iff.mpr (fun h => absurd h hne),
      zero_add, coeff_ofList_mul]
  have h2 : WordSeries.coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 0)
      (yInPhi quadCubicK 0) = -1 := by
    rw [show FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 0 = FreeMonoid.ofList [0, 0] from rfl,
      hge [0, 0] (by simp)]
    simp [Finset.sum_range_succ, ← WordSeries.constantCoeff_apply, h1]
  have h3 : WordSeries.coeff (FreeMonoid.of (0 : Fin 2) * (FreeMonoid.of 0 * FreeMonoid.of 0))
      (yInPhi quadCubicK 0) = 2 := by
    rw [show FreeMonoid.of (0 : Fin 2) * (FreeMonoid.of 0 * FreeMonoid.of 0) =
      FreeMonoid.ofList [0, 0, 0] from rfl, hge [0, 0, 0] (by simp)]
    simp [Finset.sum_range_succ, ← WordSeries.constantCoeff_apply, h1, h2]; norm_num
  have h4 : WordSeries.coeff (FreeMonoid.of (0 : Fin 2) * (FreeMonoid.of 0 *
      (FreeMonoid.of 0 * FreeMonoid.of 0))) (yInPhi quadCubicK 0) = -5 := by
    rw [show FreeMonoid.of (0 : Fin 2) * (FreeMonoid.of 0 * (FreeMonoid.of 0 * FreeMonoid.of 0)) =
      FreeMonoid.ofList [0, 0, 0, 0] from rfl, hge [0, 0, 0, 0] (by simp)]
    simp [Finset.sum_range_succ, ← WordSeries.constantCoeff_apply, h1, h2, h3]; norm_num
  simp only [wordDeriv_cons, wordDeriv_nil, partialDeriv_effectiveAction]
  exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h3, by simpa using h4⟩

private lemma sum_fin2_eq_zero {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) (h1 : f 1 = 0) :
    (∑ x : Fin 2, f x) = f 0 := by rw [Fin.sum_univ_two, h1, add_zero]

private lemma quadCubicK_lhs_zero :
    WordSeries.subst (wordDeriv [(0 : Fin 2), 0, 0, 0] quadCubicK) (yInPhi quadCubicK) = 0 := by
  have hw : wordDeriv [(0 : Fin 2), 0, 0, 0] quadCubicK = 0 := by
    rw [quadCubicK, wordDeriv_add, wordDeriv_add]; simp [wordDeriv_cons, mul_assoc]
  rw [hw, WordSeries.subst_zero]

private lemma quadCubicK_t41_val :
    feynmanRule quadCubicK 0 t₄₁ [0, 0, 0] =
      (1 + yInPhi quadCubicK 0) * (wordDeriv [0, 0, 0] (effectiveAction quadCubicK) *
        ((1 + yInPhi quadCubicK 0) * (wordDeriv [0, 0, 0] (effectiveAction quadCubicK) *
          (1 + yInPhi quadCubicK 0)))) := by
  rw [feynmanRule_t41]; simp only [covMatrix_quadCubicK, subst_hessK_quadCubicK]
  rw [sum_fin2_eq_zero _ (by simp), sum_fin2_eq_zero _ (by simp),
    sum_fin2_eq_zero _ (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
      rw [wordDeriv_L_quadCubicK_eq_zero_of_one_mem (u := [0, 0, 1]) (by simp) (by simp)]; simp)]
  simp only [Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, map_zero,
    zero_mul, mul_zero, add_zero, map_one, one_mul]

private lemma quadCubicK_t42_val :
    feynmanRule quadCubicK 0 t₄₂ [0, 0, 0] = -((1 + yInPhi quadCubicK 0) *
      (wordDeriv [0, 0, 0, 0] (effectiveAction quadCubicK) * (1 + yInPhi quadCubicK 0))) := by
  rw [feynmanRule_t42]; simp only [covMatrix_quadCubicK, subst_hessK_quadCubicK, Fin.sum_univ_two,
    Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, map_zero, zero_mul, mul_zero, add_zero,
    map_one, one_mul]

/-- Refutation of Erratum 1 (`1PI_final-arXiv-1.tex` L1109, L1330): retaining `L(Φ)_{e₁ e₂ e₃}`
instead of `L(0)_{e₁ e₂ e₃}` in the third order-4 term fails for `K = x₀² + x₁² + x₀³`. -/
theorem erratum_fourPoint_LPhi_off_path_disproof :
    ∃ (Kser : WordSeries (Fin 2) ℚ) (i₁ i₂ i₃ i₄ : Fin 2), IsRegularConjField Kser ∧
      WordSeries.subst (wordDeriv [i₁, i₂, i₃, i₄] Kser) (yInPhi Kser) ≠
        feynmanRule Kser i₁ t₄₁ [i₂, i₃, i₄] + feynmanRule Kser i₁ t₄₂ [i₂, i₃, i₄] +
          ∑ e₁ : Fin 2, ∑ e₂ : Fin 2, ∑ e₃ : Fin 2, ∑ e₄ : Fin 2, ∑ e₅ : Fin 2, ∑ e₆ : Fin 2,
            WordSeries.subst (hessK Kser e₄ i₄) (yInPhi Kser) *
              (WordSeries.C (covMatrix Kser e₃ i₃) * (WordSeries.C (covMatrix Kser e₂ i₂) *
                (wordDeriv [e₁, e₂, e₃] (effectiveAction Kser) *
                  (WordSeries.C (covMatrix Kser e₅ e₁) * (wordDeriv [e₆, e₅, e₄]
                    (effectiveAction Kser) * WordSeries.subst (hessK Kser i₁ e₆)
                      (yInPhi Kser)))))) := by
  refine ⟨quadCubicK, 0, 0, 0, 0, isRegularConjField_quadCubicK, fun heq => ?_⟩
  rw [quadCubicK_lhs_zero, quadCubicK_t41_val, quadCubicK_t42_val] at heq
  conv at heq =>
    rhs; rhs; simp only [covMatrix_quadCubicK, subst_hessK_quadCubicK]
    rw [sum_fin2_eq_zero _ (sum_eq_zero fun e₂ _ => sum_eq_zero fun e₃ _ =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        rw [wordDeriv_L_quadCubicK_eq_zero_of_one_mem (u := [1, e₂, e₃]) (by simp) (by simp)]
        simp)]
    simp only [Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, map_zero,
      zero_mul, mul_zero, add_zero, zero_add, map_one, one_mul]
  have hc := congrArg (WordSeries.coeff (FreeMonoid.of (0 : Fin 2))) heq
  have sc := quadCubicK_small_coeffs
  simp only [WordSeries.coeff_zero, WordSeries.coeff_add, WordSeries.coeff_neg, coeff_of_mul,
    map_mul, map_add, map_one, constantCoeff_yInPhi, sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1,
    sc.2.2.2.2] at hc
  norm_num at hc

/-- Refutation of Erratum 2 (`1PI_final-arXiv-1.tex` L1217, L1329): omitting `K(y)_{e₄ i₄}` from
the second and third order-4 terms fails even when `L(0)_{e₁ e₂ e₃}` is corrected. -/
theorem erratum_fourPoint_missing_Ky_factor_disproof :
    ∃ (Kser : WordSeries (Fin 2) ℚ) (i₁ i₂ i₃ i₄ : Fin 2), IsRegularConjField Kser ∧
      WordSeries.subst (wordDeriv [i₁, i₂, i₃, i₄] Kser) (yInPhi Kser) ≠
        feynmanRule Kser i₁ t₄₁ [i₂, i₃, i₄] -
          (∑ e₁ : Fin 2, ∑ e₂ : Fin 2, ∑ e₃ : Fin 2, WordSeries.C (covMatrix Kser e₃ i₃) *
            (WordSeries.C (covMatrix Kser e₂ i₂) * (wordDeriv [e₁, e₂, e₃, i₄]
              (effectiveAction Kser) * WordSeries.subst (hessK Kser i₁ e₁) (yInPhi Kser)))) +
          ∑ e₁ : Fin 2, ∑ e₂ : Fin 2, ∑ e₃ : Fin 2, ∑ e₅ : Fin 2, ∑ e₆ : Fin 2,
            WordSeries.C (covMatrix Kser e₃ i₃) * (WordSeries.C (covMatrix Kser e₂ i₂) *
              (WordSeries.C (onePICoeff Kser [e₁, e₂, e₃]) *
                (WordSeries.C (covMatrix Kser e₅ e₁) * (wordDeriv [e₆, e₅, i₄]
                  (effectiveAction Kser) * WordSeries.subst (hessK Kser i₁ e₆)
                    (yInPhi Kser))))) := by
  refine ⟨quadCubicK, 0, 0, 0, 0, isRegularConjField_quadCubicK, fun heq => ?_⟩
  have sc := quadCubicK_small_coeffs
  rw [quadCubicK_lhs_zero, quadCubicK_t41_val] at heq
  conv at heq =>
    rhs; lhs; rhs; simp only [covMatrix_quadCubicK, subst_hessK_quadCubicK, Fin.sum_univ_two,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, map_zero, zero_mul, mul_zero, add_zero,
      zero_add, map_one, one_mul]
  conv at heq =>
    rhs; rhs; simp only [covMatrix_quadCubicK, subst_hessK_quadCubicK]
    rw [sum_fin2_eq_zero _ (sum_eq_zero fun e₂ _ => sum_eq_zero fun e₃ _ =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        rw [onePICoeff_def, wordDeriv_L_quadCubicK_eq_zero_of_one_mem (u := [1, e₂, e₃])
          (by simp) (by simp)]; simp)]
    simp only [Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, map_zero,
      zero_mul, mul_zero, add_zero, zero_add, map_one, one_mul, onePICoeff_def, sc.2.1,
      map_neg, neg_mul]
  rw [sub_eq_add_neg] at heq
  have hc := congrArg (WordSeries.coeff (FreeMonoid.of (0 : Fin 2))) heq
  simp only [WordSeries.coeff_zero, WordSeries.coeff_add, WordSeries.coeff_neg, coeff_of_mul,
    map_mul, map_add, map_one, constantCoeff_yInPhi, sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1,
    sc.2.2.2.2] at hc
  norm_num at hc

end ErrataDisproofs
end Papers.arxiv_2305_08871
