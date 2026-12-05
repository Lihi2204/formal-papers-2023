module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dillon Snyder, "Products of $p$-Adic
   Valuation Trees", arXiv:2308.11718, https://arxiv.org/abs/2308.11718v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11718.ProductTrees

import Mathlib.Data.ZMod.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Section 5 Examples: Cubic Linear Product Valuation Trees

This module formalizes the worked cubic linear-product examples (Examples 5.4 and 5.5, including
the Example 5.5 linear-coefficient erratum counterexample) from Section 5 of Dillon Snyder,
"Products of $p$-Adic Valuation Trees" (`arXiv:2308.11718v1`, `CC BY 4.0`), in Lean under standard
Lean axioms.

## Main declarations

- `ex54Poly`, `ex54_poly_eq`, `ex54_ncard_infiniteBranches`, `ex54_tree_levels_0_to_4`: $2$-adic
  valuation tree and infinite branches of $(n - 2)(n + 6)(n - 12) = n^3 - 8n^2 - 60n + 144$.
- `ex55Poly`, `ex55_poly_eq`, `erratum_example_5_5_linear_coeff`, `ex55_ncard_infiniteBranches`,
  `ex55_tree_levels_0_to_4`: $3$-adic valuation tree, infinite branches, and linear-coefficient
  discrepancy counterexample for $\frac{3}{5}(n + 6)(2n - 5)(3n - 4)$.

## Source correspondence

- Example 5.4 (`\label{n^3-8n^2-60n+144}`, lines 639–654): `ex54A`, `ex54B`, `ex54Poly`,
  `ex54_poly_eq`, `ex54_ncard_infiniteBranches`, `ex54_tree_levels_0_to_4`.
- Example 5.5 (`\label{3/5(n+6)(2n-5)(3n-4)}`, lines 698–714): `ex55A`, `ex55B`, `ex55RedA`,
  `ex55RedB`, `ex55Poly`, `ex55_poly_eq`, `erratum_example_5_5_linear_coeff`,
  `ex55_ncard_infiniteBranches`, `ex55_tree_levels_0_to_4`.

## Formalization Notes

- Example 5.5: expanding $\frac{3}{5}(n + 6)(2n - 5)(3n - 4)$
  yields linear coefficient $-\frac{354}{5}$ rather than $-\frac{352}{5}$
  (`erratum_example_5_5_linear_coeff`).
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2308_11718

section LinearProdExampleHelpers

private lemma padic_norm_intCast_eq_one {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) :
    ‖(z : ℚ_[p])‖ = 1 := by
  rw [← PadicInt.coe_intCast, PadicInt.norm_coe]
  exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr hz)

private lemma padic_norm_ratCast_div_le_one {p : ℕ} [Fact p.Prime] {b a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : ‖(((b : ℚ) / (a : ℚ)) : ℚ_[p])‖ ≤ 1 := by
  push_cast; rw [norm_div, padic_norm_intCast_eq_one ha, div_one, ← PadicInt.coe_intCast,
    PadicInt.norm_coe]; exact PadicInt.norm_le_one _

private lemma appr_eq_of_dvd_sub {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {k A : ℕ}
    (hA : A < p ^ k) (hdvd : (p : ℤ_[p]) ^ k ∣ x - (A : ℤ_[p])) : x.appr k = A := by
  have hval := congrArg ZMod.val ((PadicInt.toZModPow_eq_iff_dvd_sub k).mpr hdvd).symm
  rwa [PadicInt.val_toZModPow_eq_appr, map_natCast, ZMod.val_natCast_of_lt hA] at hval

private lemma appr_eq_of_rat_mul_sub_dvd {p : ℕ} [Fact p.Prime] {a b : ℤ} (ha : a ≠ 0)
    (hpa : ¬ (p : ℤ) ∣ a) (hmem : ‖((b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) {k A : ℕ}
    (hA : A < p ^ k) (hdvd : (p : ℤ) ^ k ∣ b - a * (A : ℤ)) :
    (Padic.lift ((b : ℚ) / (a : ℚ) : ℚ_[p]) hmem).appr k = A := by
  have hx_eq : (a : ℤ_[p]) * (Padic.lift ((b : ℚ) / (a : ℚ) : ℚ_[p]) hmem - (A : ℤ_[p])) =
      ((b - a * (A : ℤ) : ℤ) : ℤ_[p]) := by
    apply Subtype.coe_injective; push_cast; rw [PadicInt.coe_lift]
    rw [mul_sub, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr ha)]
  exact appr_eq_of_dvd_sub hA ((PadicInt.isUnit_intCast_iff.mpr hpa).dvd_mul_left.mp
    (hx_eq ▸ (PadicInt.pow_p_dvd_int_iff (p := p) k (b - a * (A : ℤ))).mpr hdvd))

private lemma appr_le_of_appr_eq {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {k A m : ℕ}
    (hx : x.appr k = A) (hm : m ≤ k) : x.appr m = A % p ^ m := by
  rw [← hx, appr_eq_digitPrefix, appr_eq_digitPrefix, digitPrefix_mod_pow hm fun i _ ↦ x.digit_lt i]

private def baseDigit (p u j : ℕ) : ℕ := (u % p ^ (j + 1)) / p ^ j

private lemma baseDigit_lt {p : ℕ} (hp : 0 < p) (u j : ℕ) : baseDigit p u j < p := by
  rw [baseDigit, Nat.div_lt_iff_lt_mul (pow_pos hp j), ← pow_succ']
  exact Nat.mod_lt u (pow_pos hp (j + 1))

private lemma digitPrefix_baseDigit {p : ℕ} (hp : 0 < p) (k : ℕ) :
    ∀ {u : ℕ}, u < p ^ k → digitPrefix p k (baseDigit p u) = u := by
  induction k with
  | zero => intro u hu; rw [pow_zero] at hu; simp [show u = 0 by omega]
  | succ k ih =>
    intro u hu; rw [digitPrefix_succ]
    have hcongr : ∀ j < k, baseDigit p u j = baseDigit p (u % p ^ k) j := fun j hj ↦ by
      rw [baseDigit, baseDigit, Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow p hj)]
    rw [digitPrefix_congr hcongr, ih (Nat.mod_lt u (pow_pos hp k)), baseDigit,
      Nat.mod_eq_of_lt hu, mul_comm (u / p ^ k), Nat.mod_add_div]

private lemma digit_eq_baseDigit {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {k A j : ℕ}
    (hx : x.appr k = A) (hj : j + 1 ≤ k) : x.digit j = baseDigit p A j := by
  rw [PadicInt.digit_eq_appr_div, appr_le_of_appr_eq hx hj, baseDigit]

private lemma const_mul_linearProd_term_by_appr {p : ℕ} [hp : Fact p.Prime] {r : ℕ}
    {a b : Fin r → ℤ} (ha : ∀ i, a i ≠ 0) (hgcd : ∀ i, Int.gcd (a i) (b i) = 1)
    (hmem : ∀ i, ‖(-(b i : ℚ) / (a i : ℚ) : ℚ_[p])‖ ≤ 1) {c : ℚ} (hc : c ≠ 0)
    {K : ℕ} {A : Fin r → ℕ}
    (hA : ∀ i, (Padic.lift (-(b i : ℚ) / (a i : ℚ) : ℚ_[p]) (hmem i)).appr K = A i)
    {k u : ℕ} (hk : k ≤ K) (hu : u < p ^ k) {v : Fin r → ℕ}
    (hv : ∀ i, v i < k ∧ baseDigit p u (v i) ≠ baseDigit p (A i) (v i) ∧
      ∀ j < v i, baseDigit p u j = baseDigit p (A i) j) :
    IsTerminatingWithVal (fun n ↦ c * linearProdSeq a b n) p k u
      (padicValRat p c + ∑ i : Fin r, (v i : ℤ)) := by
  have hdiff : ∀ i : Fin r, ∃ j < k,
      baseDigit p u j ≠ (Padic.lift (-(b i : ℚ) / (a i : ℚ) : ℚ_[p]) (hmem i)).digit j :=
    fun i ↦ ⟨v i, (hv i).1,
      by rw [digit_eq_baseDigit (hA i) ((hv i).1.trans_le hk)]; exact (hv i).2.1⟩
  have hstat := ((const_mul_linearProd_node_status ha hgcd hmem hc k
    (fun m _ ↦ baseDigit_lt hp.out.pos u m)).2.2.2.2 hdiff).1
  rw [digitPrefix_baseDigit hp.out.pos k hu] at hstat
  rwa [show (∑ i : Fin r, (Nat.find (hdiff i) : ℤ)) = ∑ i : Fin r, (v i : ℤ) from
    Finset.sum_congr rfl fun i _ ↦ congrArg Nat.cast <| le_antisymm
      (Nat.find_min' _ ⟨(hv i).1,
        by rw [digit_eq_baseDigit (hA i) ((hv i).1.trans_le hk)]; exact (hv i).2.1⟩)
      (le_of_not_gt fun hj ↦ (Nat.find_spec (hdiff i)).2 <| by
        rw [digit_eq_baseDigit (hA i) ((hj.trans (hv i).1).trans_le hk)]; exact (hv i).2.2 _ hj)]
    at hstat

private lemma terminatingTreeNodes_eq_of_eq {S : ℕ → ℚ} {p k : ℕ} {A B : Set ℕ}
    (htr : treeNodes S p k = A) (hnt : nonTerminatingTreeNodes S p k = B) :
    terminatingTreeNodes S p k = A \ B := by
  ext u; rw [Set.mem_sdiff, mem_terminatingTreeNodes_iff, ← htr, ← not_isNonTerminatingNode_iff]
  exact ⟨fun ⟨hu, hnot⟩ ↦ ⟨hu, fun h ↦ hnot (hnt ▸ h).2⟩,
    fun ⟨hu, hnot⟩ ↦ ⟨hu, fun h ↦ hnot (hnt ▸ ⟨hu, h⟩)⟩⟩

private lemma linearProd_level_sets {p : ℕ} [Fact p.Prime] {r : ℕ} {a b : Fin r → ℤ}
    (ha : ∀ i, a i ≠ 0) (hgcd : ∀ i, Int.gcd (a i) (b i) = 1)
    (hmem : ∀ i, ‖(-(b i : ℚ) / (a i : ℚ) : ℚ_[p])‖ ≤ 1) {K : ℕ} {A : Fin r → ℕ}
    (hA : ∀ i, (Padic.lift (-(b i : ℚ) / (a i : ℚ) : ℚ_[p]) (hmem i)).appr K = A i)
    {k : ℕ} (hk : k ≤ K) :
    nonTerminatingTreeNodes (linearProdSeq a b) p k = Set.range (fun i : Fin r ↦ A i % p ^ k) ∧
      (∀ u : ℕ, u ∈ treeNodes (linearProdSeq a b) p k ↔
        u < p ^ k ∧ (k = 0 ∨ ∃ i : Fin r, u % p ^ (k - 1) = A i % p ^ (k - 1))) := by
  have hl := linearProd_treeNodes_eq ha hgcd hmem k
  dsimp only at hl
  exact ⟨by rw [hl.1]; ext u; simp_rw [fun i ↦ appr_le_of_appr_eq (hA i) hk],
    fun u ↦ by simp_rw [hl.2.1 u, fun i ↦ appr_le_of_appr_eq (hA i) ((Nat.sub_le k 1).trans hk)]⟩

private lemma padicValInt_of_eq {p : ℕ} {z : ℤ} (hz : z ≠ 0) {v : ℕ}
    (h : ratExtVal p (z : ℚ) = (v : WithTop ℤ)) : padicValInt p z = v := by
  rw [ratExtVal_intCast_of_ne_zero p hz] at h; exact_mod_cast WithTop.coe_inj.mp h

private lemma card_subtype_eq_two {α : Type*} {P : α → Prop} {x₀ x₁ : α} (h01 : x₀ ≠ x₁)
    (h : ∀ x, P x ↔ x = x₀ ∨ x = x₁) : Nat.card {x // P x} = 2 := by
  classical
  let e : {x // P x} ≃ Fin 2 :=
    { toFun := fun x ↦ if x.1 = x₀ then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨x₀, (h x₀).mpr (.inl rfl)⟩ else ⟨x₁, (h x₁).mpr (.inr rfl)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        rcases (h x.1).mp x.2 with hx | hx <;> simp [hx, h01.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [h01.symm] }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma card_subtype_eq_three {α : Type*} {P : α → Prop} {x₀ x₁ x₂ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (h : ∀ x, P x ↔ x = x₀ ∨ x = x₁ ∨ x = x₂) : Nat.card {x // P x} = 3 := by
  classical
  let e : {x // P x} ≃ Fin 3 :=
    { toFun := fun x ↦ if x.1 = x₀ then 0 else if x.1 = x₁ then 1 else 2
      invFun := fun i ↦ if i = 0 then ⟨x₀, (h x₀).mpr (.inl rfl)⟩
        else if i = 1 then ⟨x₁, (h x₁).mpr (.inr (.inl rfl))⟩
        else ⟨x₂, (h x₂).mpr (.inr (.inr rfl))⟩
      left_inv := fun x ↦ Subtype.ext <| by
        rcases (h x.1).mp x.2 with hx | hx | hx <;> simp [hx, h01.symm, h02.symm, h12.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [h01.symm, h02.symm, h12.symm] }
  rw [Nat.card_congr e, Nat.card_fin]

end LinearProdExampleHelpers

section LinearProdExamples

/-! ### Worked cubic linear-product examples -/

/-- Coefficient tuple $a = (1, 1, 1)$ for the cubic linear product $(n - 2)(n + 6)(n - 12)$. -/
def ex54A : Fin 3 → ℤ := ![1, 1, 1]
/-- Constant-term tuple $b = (-2, 6, -12)$ for $(n - 2)(n + 6)(n - 12)$. -/
def ex54B : Fin 3 → ℤ := ![-2, 6, -12]
/-- Polynomial $(X - 2)(X + 6)(X - 12) \in \mathbb{Q}[X]$. -/
noncomputable def ex54Poly : ℚ[X] := linearProdPoly ex54A ex54B
/-- Expanded form $(X - 2)(X + 6)(X - 12) = X^3 - 8X^2 - 60X + 144$. -/
theorem ex54_poly_eq :
    ex54Poly = Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 - 60 * Polynomial.X + 144 := by
  apply Polynomial.funext; intro x; rw [ex54Poly, linearProdPoly_def, Fin.prod_univ_three]
  simp [ex54A, ex54B]; ring

private lemma ex54_ha : ∀ i : Fin 3, ex54A i ≠ 0 := by intro i; fin_cases i <;> decide
private lemma ex54_hgcd : ∀ i : Fin 3, Int.gcd (ex54A i) (ex54B i) = 1 := by
  intro i; fin_cases i <;> decide

private lemma ex54_hmem : ∀ i : Fin 3, ‖(-(ex54B i : ℚ) / (ex54A i : ℚ) : ℚ_[2])‖ ≤ 1 := fun i ↦ by
  fin_cases i
  · exact padic_norm_ratCast_div_le_one (p := 2) (b := 2) (a := 1) (by decide)
  · exact padic_norm_ratCast_div_le_one (p := 2) (b := -6) (a := 1) (by decide)
  · exact padic_norm_ratCast_div_le_one (p := 2) (b := 12) (a := 1) (by decide)

private lemma ex54_roots_appr4 : ∀ i : Fin 3,
    (Padic.lift (-(ex54B i : ℚ) / (ex54A i : ℚ) : ℚ_[2]) (ex54_hmem i)).appr 4 =
      ![2, 10, 12] i := fun i ↦ by
  fin_cases i <;>
    exact appr_eq_of_rat_mul_sub_dvd (p := 2) (by decide) (by decide) _ (by decide) (by decide)

/-- For $(n - 2)(n + 6)(n - 12)$ at $p = 2$, the roots $2, -6, 12 \in \mathbb{Z}_2$ are distinct
with first $4$ binary digits matching $[0, 1, 0, 0]$, $[0, 1, 0, 1]$, and $[0, 0, 1, 1]$, and the
tree has exactly $3$ infinite branches. -/
theorem ex54_ncard_infiniteBranches :
    (2 : ℤ_[2]).appr 4 = 2 ∧ (-6 : ℤ_[2]).appr 4 = 10 ∧ (12 : ℤ_[2]).appr 4 = 12 ∧
      (∀ j < 4, (2 : ℤ_[2]).digit j = ([0, 1, 0, 0] : List ℕ)[j]!) ∧
      (∀ j < 4, (-6 : ℤ_[2]).digit j = ([0, 1, 0, 1] : List ℕ)[j]!) ∧
      (∀ j < 4, (12 : ℤ_[2]).digit j = ([0, 0, 1, 1] : List ℕ)[j]!) ∧
      Nat.card {w : ℕ → ℕ // IsInfiniteBranch (polySeq ex54Poly) 2 w} = 3 := by
  have hc : ∀ z : ℤ, ((z : ℤ_[2]) : ℚ_[2]) = (z : ℚ_[2]) := fun z ↦ PadicInt.coe_intCast z
  let mkA (x : ℤ_[2]) (i : Fin 3) (A : ℕ) (hx : (x : ℚ_[2]) = -(ex54B i : ℚ) / (ex54A i : ℚ))
      (hA : ![2, 10, 12] i = A) : x.appr 4 = A :=
    (Subtype.ext (by rw [PadicInt.coe_lift]; exact hx) :
      x = Padic.lift _ (ex54_hmem i)) ▸ hA ▸ ex54_roots_appr4 i
  have ha0 := mkA 2 0 2 (by rw [← Int.cast_ofNat (R := ℤ_[2]), hc]; simp [ex54A, ex54B]) rfl
  have ha1 := mkA (-6) 1 10 (by
    rw [← Int.cast_ofNat (R := ℤ_[2]) 6, ← Int.cast_neg, hc]; simp [ex54A, ex54B]) rfl
  have ha2 := mkA 12 2 12 (by rw [← Int.cast_ofNat (R := ℤ_[2]), hc]; simp [ex54A, ex54B]) rfl
  refine ⟨ha0, ha1, ha2,
    fun j hj ↦ by rw [digit_eq_baseDigit ha0 hj]; interval_cases j <;> decide,
    fun j hj ↦ by rw [digit_eq_baseDigit ha1 hj]; interval_cases j <;> decide,
    fun j hj ↦ by rw [digit_eq_baseDigit ha2 hj]; interval_cases j <;> decide, ?_⟩
  rw [ex54Poly, polySeq_ncard_infiniteBranches (linearProdPoly_ne_zero ex54_ha)]
  refine card_subtype_eq_three (x₀ := (2 : ℤ_[2])) (x₁ := (-6 : ℤ_[2])) (x₂ := (12 : ℤ_[2]))
    (fun h ↦ by have := congrArg (·.appr 4) h; omega)
    (fun h ↦ by have := congrArg (·.appr 4) h; omega)
    (fun h ↦ by have := congrArg (·.appr 4) h; omega) fun α ↦ ?_
  rw [aeval_linearProdPoly_eq_zero_iff_div ex54_ha]; constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact .inl (Subtype.ext (hi.trans (by simpa [ex54A, ex54B] using (hc 2).symm)))
    · exact .inr (.inl (Subtype.ext (hi.trans (by simpa [ex54A, ex54B] using (hc (-6)).symm))))
    · exact .inr (.inr (Subtype.ext (hi.trans (by simpa [ex54A, ex54B] using (hc 12).symm))))
  · rintro (rfl | rfl | rfl); exacts [⟨0, by simpa [ex54A, ex54B] using hc 2⟩,
      ⟨1, by simpa [ex54A, ex54B] using hc (-6)⟩, ⟨2, by simpa [ex54A, ex54B] using hc 12⟩]

private lemma ex54_term (k u : ℕ) (v : Fin 3 → ℕ)
    (hk : k ≤ 4 := by decide) (hu : u < 2 ^ k := by decide)
    (hv : ∀ i, v i < k ∧ baseDigit 2 u (v i) ≠ baseDigit 2 (![2, 10, 12] i) (v i) ∧
      ∀ j < v i, baseDigit 2 u j = baseDigit 2 (![2, 10, 12] i) j := by
        intro i; fin_cases i <;> decide) :
    IsTerminatingWithVal (linearProdSeq ex54A ex54B) 2 k u (∑ i : Fin 3, (v i : ℤ)) := by
  have h := const_mul_linearProd_term_by_appr ex54_ha ex54_hgcd ex54_hmem (c := 1)
    one_ne_zero ex54_roots_appr4 hk hu hv
  rw [padicValRat.one, zero_add] at h; simpa only [one_mul] using h

/-- Levels $0$ through $4$ of the $2$-adic valuation tree of $(n - 2)(n + 6)(n - 12)$. -/
theorem ex54_tree_levels_0_to_4 :
    let S := polySeq ex54Poly
    (treeNodes S 2 0 = {0} ∧ nonTerminatingTreeNodes S 2 0 = {0} ∧
      terminatingTreeNodes S 2 0 = ∅) ∧
    (treeNodes S 2 1 = {0, 1} ∧ nonTerminatingTreeNodes S 2 1 = {0} ∧
      terminatingTreeNodes S 2 1 = {1} ∧ IsTerminatingWithVal S 2 1 1 0) ∧
    (treeNodes S 2 2 = {0, 2} ∧ nonTerminatingTreeNodes S 2 2 = {0, 2} ∧
      terminatingTreeNodes S 2 2 = ∅) ∧
    (treeNodes S 2 3 = {0, 2, 4, 6} ∧ nonTerminatingTreeNodes S 2 3 = {2, 4} ∧
      terminatingTreeNodes S 2 3 = {0, 6} ∧
      IsTerminatingWithVal S 2 3 0 4 ∧ IsTerminatingWithVal S 2 3 6 5) ∧
    (treeNodes S 2 4 = {2, 4, 10, 12} ∧ nonTerminatingTreeNodes S 2 4 = {2, 10, 12} ∧
      terminatingTreeNodes S 2 4 = {4} ∧ IsTerminatingWithVal S 2 4 4 5) := by
  intro S; rw [show S = linearProdSeq ex54A ex54B from polySeq_linearProdPoly ex54A ex54B]
  let S' := linearProdSeq ex54A ex54B
  have hl : ∀ k ≤ 4, nonTerminatingTreeNodes S' 2 k = {2 % 2 ^ k, 10 % 2 ^ k, 12 % 2 ^ k} ∧
      ∀ u : ℕ, u ∈ treeNodes S' 2 k ↔ u < 2 ^ k ∧ (k = 0 ∨ u % 2 ^ (k - 1) = 2 % 2 ^ (k - 1) ∨
        u % 2 ^ (k - 1) = 10 % 2 ^ (k - 1) ∨ u % 2 ^ (k - 1) = 12 % 2 ^ (k - 1)) := fun k hk ↦ by
    have h := linearProd_level_sets ex54_ha ex54_hgcd ex54_hmem ex54_roots_appr4 hk
    exact ⟨by rw [h.1]; ext u; simp [Set.mem_range, Fin.exists_fin_succ]; tauto,
      by simpa [Fin.exists_fin_succ, or_assoc] using h.2⟩
  let mkL (k : ℕ) (hk : k ≤ 4) (A B C : Set ℕ)
      (hA : ∀ u, u < 2 ^ k ∧ (k = 0 ∨ u % 2 ^ (k - 1) = 2 % 2 ^ (k - 1) ∨
        u % 2 ^ (k - 1) = 10 % 2 ^ (k - 1) ∨ u % 2 ^ (k - 1) = 12 % 2 ^ (k - 1)) ↔ u ∈ A)
      (hB : ({2 % 2 ^ k, 10 % 2 ^ k, 12 % 2 ^ k} : Set ℕ) = B) (hC : ∀ u, u ∈ A \ B ↔ u ∈ C) :
      treeNodes S' 2 k = A ∧ nonTerminatingTreeNodes S' 2 k = B ∧
        terminatingTreeNodes S' 2 k = C := by
    have ht : treeNodes S' 2 k = A := by ext u; exact (hl _ hk).2 u |>.trans (hA u)
    have hn : nonTerminatingTreeNodes S' 2 k = B := (hl _ hk).1.trans hB
    exact ⟨ht, hn, by rw [terminatingTreeNodes_eq_of_eq ht hn]; ext u; exact hC u⟩
  have h1 := mkL 1 (by decide) {0, 1} {0} {1} (fun u ↦ by simp; omega) (by ext u; simp)
    (fun u ↦ by simp)
  have h3 := mkL 3 (by decide) {0, 2, 4, 6} {2, 4} {0, 6} (fun u ↦ by simp; omega)
    (by ext u; simp) (fun u ↦ by simp; omega)
  have h4 := mkL 4 (by decide) {2, 4, 10, 12} {2, 10, 12} {4} (fun u ↦ by simp; omega)
    (by ext u; simp) (fun u ↦ by simp; omega)
  exact ⟨mkL 0 (by decide) {0} {0} ∅ (fun u ↦ by simp) (by ext u; simp) (fun u ↦ by simp),
    ⟨h1.1, h1.2.1, h1.2.2, ex54_term 1 1 ![0, 0, 0]⟩,
    mkL 2 (by decide) {0, 2} {0, 2} ∅ (fun u ↦ by simp; omega) (by ext u; simp; omega)
      (fun u ↦ by simp),
    ⟨h3.1, h3.2.1, h3.2.2, ex54_term 3 0 ![1, 1, 2], ex54_term 3 6 ![2, 2, 1]⟩,
    ⟨h4.1, h4.2.1, h4.2.2, ex54_term 4 4 ![1, 1, 3]⟩⟩

/-- Coefficient tuple $a = (1, 2, 3)$ for $\frac{3}{5}(n + 6)(2n - 5)(3n - 4)$. -/
def ex55A : Fin 3 → ℤ := ![1, 2, 3]
/-- Constant-term tuple $b = (6, -5, -4)$ for $\frac{3}{5}(n + 6)(2n - 5)(3n - 4)$. -/
def ex55B : Fin 3 → ℤ := ![6, -5, -4]
/-- Pruned coefficient tuple $a' = (1, 2)$ retaining factors with roots in $\mathbb{Z}_3$. -/
def ex55RedA : Fin 2 → ℤ := ![1, 2]
/-- Pruned constant-term tuple $b' = (6, -5)$ retaining factors with roots in $\mathbb{Z}_3$. -/
def ex55RedB : Fin 2 → ℤ := ![6, -5]
/-- Polynomial $\frac{3}{5}(X + 6)(2X - 5)(3X - 4) \in \mathbb{Q}[X]$. -/
noncomputable def ex55Poly : ℚ[X] := Polynomial.C (3 / 5 : ℚ) * linearProdPoly ex55A ex55B

/-- Correct expanded form $\frac{18}{5}X^3 + \frac{39}{5}X^2 - \frac{354}{5}X + 72$. -/
theorem ex55_poly_eq :
    ex55Poly = Polynomial.C (18 / 5 : ℚ) * Polynomial.X ^ 3 +
      Polynomial.C (39 / 5 : ℚ) * Polynomial.X ^ 2 -
      Polynomial.C (354 / 5 : ℚ) * Polynomial.X + 72 := by
  apply Polynomial.funext; intro x; rw [ex55Poly, linearProdPoly_def, Fin.prod_univ_three]
  simp [ex55A, ex55B]; ring

/-- Erratum counterexample: the expanded linear coefficient of $\frac{3}{5}(n+6)(2n-5)(3n-4)$ is
$-\frac{354}{5}$, not $-\frac{352}{5}$; at $n = 1$, the misprinted polynomial evaluates to $13$
with $3$-adic valuation $0$, whereas the true polynomial evaluates to $\frac{63}{5}$ with
$3$-adic valuation $2$. -/
theorem erratum_example_5_5_linear_coeff :
    let misprinted : ℚ[X] :=
      Polynomial.C (18 / 5 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (39 / 5 : ℚ) * Polynomial.X ^ 2 -
        Polynomial.C (352 / 5 : ℚ) * Polynomial.X + 72
    ex55Poly ≠ misprinted ∧
      polySeq misprinted 1 = 13 ∧ polySeq ex55Poly 1 = 63 / 5 ∧
      ratExtVal 3 (polySeq misprinted 1) = 0 ∧ ratExtVal 3 (polySeq ex55Poly 1) = 2 ∧
      ratExtVal 3 (polySeq misprinted 1) ≠ ratExtVal 3 (polySeq ex55Poly 1) := by
  intro misprinted
  have hm1 : polySeq misprinted 1 = 13 := by rw [polySeq_apply]; simp [misprinted]; norm_num
  have he1 : polySeq ex55Poly 1 = 63 / 5 := by rw [polySeq_apply, ex55_poly_eq]; simp; norm_num
  have hvm : ratExtVal 3 (polySeq misprinted 1) = 0 := by
    rw [hm1, show (13 : ℚ) = ((13 : ℤ) : ℚ) from rfl,
      show (0 : WithTop ℤ) = ((0 : ℕ) : WithTop ℤ) from rfl, ratExtVal_intCast_eq_iff_dvd]; decide
  have hve : ratExtVal 3 (polySeq ex55Poly 1) = 2 := by
    rw [he1, show (63 / 5 : ℚ) = ((63 : ℤ) : ℚ) / ((5 : ℤ) : ℚ) from by norm_num,
      ratExtVal_div (by decide) (by decide),
      padicValInt_of_eq (by decide) ((ratExtVal_intCast_eq_iff_dvd (p := 3) 63 2).mpr (by decide)),
      padicValInt_of_eq (by decide) ((ratExtVal_intCast_eq_iff_dvd (p := 3) 5 0).mpr (by decide))]
    rfl
  exact ⟨fun h ↦ by
      have hc := congrArg (·.coeff 1) h; rw [ex55_poly_eq] at hc; norm_num [misprinted] at hc,
    hm1, he1, hvm, hve, by rw [hvm, hve]; decide⟩

private lemma ex55_ha : ∀ i : Fin 3, ex55A i ≠ 0 := fun i ↦ by fin_cases i <;> decide
private lemma ex55_hgcd : ∀ i : Fin 3, Int.gcd (ex55A i) (ex55B i) = 1 :=
  fun i ↦ by fin_cases i <;> decide
private lemma ex55_red_ha : ∀ i : Fin 2, ex55RedA i ≠ 0 := fun i ↦ by fin_cases i <;> decide
private lemma ex55_red_hgcd : ∀ i : Fin 2, Int.gcd (ex55RedA i) (ex55RedB i) = 1 :=
  fun i ↦ by fin_cases i <;> decide

private lemma ex55_notMem : ¬ ‖((4 / 3 : ℚ) : ℚ_[3])‖ ≤ 1 := by
  have h4 := padic_norm_intCast_eq_one (p := 3) (z := 4) (by decide)
  have h3 : ‖((3 : ℤ) : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 3)
  rw [show ((4 / 3 : ℚ) : ℚ_[3]) = ((4 : ℤ) : ℚ_[3]) / ((3 : ℤ) : ℚ_[3]) by push_cast; rfl,
    norm_div, h4, h3, one_div, inv_inv]; norm_num

private lemma ex55_red_hmem :
    ∀ i : Fin 2, ‖(-(ex55RedB i : ℚ) / (ex55RedA i : ℚ) : ℚ_[3])‖ ≤ 1 := fun i ↦ by
  fin_cases i
  · exact padic_norm_ratCast_div_le_one (p := 3) (b := -6) (a := 1) (by decide)
  · exact padic_norm_ratCast_div_le_one (p := 3) (b := 5) (a := 2) (by decide)

private lemma ex55_roots_appr5 : ∀ i : Fin 2,
    (Padic.lift (-(ex55RedB i : ℚ) / (ex55RedA i : ℚ) : ℚ_[3]) (ex55_red_hmem i)).appr 5 =
      ![237, 124] i := fun i ↦ by
  fin_cases i <;>
    exact appr_eq_of_rat_mul_sub_dvd (p := 3) (by decide) (by decide) _ (by decide) (by decide)

/-- For $\frac{3}{5}(n + 6)(2n - 5)(3n - 4)$ at $p = 3$, $-6$ and $\frac{5}{2}$ lie in
$\mathbb{Z}_3$ with first $5$ ternary digits matching $[0, 1, 2, 2, 2]$ and $[1, 2, 1, 1, 1]$,
$\frac{4}{3} \notin \mathbb{Z}_3$, $v_3(\frac{3}{5}) = 1$, and the tree has $2$ infinite
branches. -/
theorem ex55_ncard_infiniteBranches :
    ‖((-6 : ℚ) : ℚ_[3])‖ ≤ 1 ∧ ‖((5 / 2 : ℚ) : ℚ_[3])‖ ≤ 1 ∧ ¬ ‖((4 / 3 : ℚ) : ℚ_[3])‖ ≤ 1 ∧
      padicValRat 3 (3 / 5 : ℚ) = 1 ∧
      (∀ j < 5, (Padic.lift ((-6 : ℚ) : ℚ_[3])
        (by simpa [ex55RedA, ex55RedB] using ex55_red_hmem 0)).digit j =
        ([0, 1, 2, 2, 2] : List ℕ)[j]!) ∧
      (∀ j < 5, (Padic.lift ((5 / 2 : ℚ) : ℚ_[3])
        (by simpa [ex55RedA, ex55RedB] using ex55_red_hmem 1)).digit j =
        ([1, 2, 1, 1, 1] : List ℕ)[j]!) ∧
      Nat.card {w : ℕ → ℕ // IsInfiniteBranch (polySeq ex55Poly) 3 w} = 2 := by
  have hm0 : ‖((-6 : ℚ) : ℚ_[3])‖ ≤ 1 := by simpa [ex55RedA, ex55RedB] using ex55_red_hmem 0
  have hm1 : ‖((5 / 2 : ℚ) : ℚ_[3])‖ ≤ 1 := by simpa [ex55RedA, ex55RedB] using ex55_red_hmem 1
  have hval_c : padicValRat 3 (3 / 5 : ℚ) = 1 := by
    rw [show (3 / 5 : ℚ) = ((3 : ℤ) : ℚ) / ((5 : ℤ) : ℚ) from by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.of_int, padicValRat.of_int,
      padicValInt_of_eq (by decide) ((ratExtVal_intCast_eq_iff_dvd (p := 3) 3 1).mpr (by decide)),
      padicValInt_of_eq (by decide) ((ratExtVal_intCast_eq_iff_dvd (p := 3) 5 0).mpr (by decide))]
    ring
  let x0 : ℤ_[3] := Padic.lift ((-6 : ℚ) : ℚ_[3]) hm0
  let x1 : ℤ_[3] := Padic.lift ((5 / 2 : ℚ) : ℚ_[3]) hm1
  have ha0 : x0.appr 5 = 237 := (Subtype.ext (by simp [x0, PadicInt.coe_lift, ex55RedA, ex55RedB]) :
    x0 = Padic.lift _ (ex55_red_hmem 0)) ▸ ex55_roots_appr5 0
  have ha1 : x1.appr 5 = 124 := (Subtype.ext (by simp [x1, PadicInt.coe_lift, ex55RedA, ex55RedB]) :
    x1 = Padic.lift _ (ex55_red_hmem 1)) ▸ ex55_roots_appr5 1
  refine ⟨hm0, hm1, ex55_notMem, hval_c,
    fun j hj ↦ by rw [digit_eq_baseDigit ha0 hj]; interval_cases j <;> decide,
    fun j hj ↦ by rw [digit_eq_baseDigit ha1 hj]; interval_cases j <;> decide, ?_⟩
  rw [ex55Poly, const_mul_linearProd_ncard_infiniteBranches ex55_ha (by norm_num)]
  refine card_subtype_eq_two (x₀ := x0) (x₁ := x1)
    (fun h ↦ by have h5 := congrArg (·.appr 5) h; rw [ha0, ha1] at h5; omega) fun α ↦ ?_
  rw [map_mul, mul_eq_zero, or_iff_right (by norm_num),
    aeval_linearProdPoly_eq_zero_iff_div ex55_ha]; constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact .inl (Subtype.ext (by
        dsimp only [x0]; rw [PadicInt.coe_lift]; simpa [ex55A, ex55B] using hi))
    · exact .inr (Subtype.ext (by
        dsimp only [x1]; rw [PadicInt.coe_lift]; simpa [ex55A, ex55B] using hi))
    · exfalso; apply ex55_notMem
      rw [← show (α : ℚ_[3]) = ((4 / 3 : ℚ) : ℚ_[3]) by simpa [ex55A, ex55B] using hi]
      exact PadicInt.norm_le_one α
  · rintro (rfl | rfl); exacts [⟨0, by simp [x0, ex55A, ex55B]⟩, ⟨1, by simp [x1, ex55A, ex55B]⟩]

private lemma ex55_term {S : ℕ → ℚ}
    (hval : ∀ n, ratExtVal 3 (S n) = ratExtVal 3 ((3 / 5 : ℚ) * linearProdSeq ex55RedA ex55RedB n))
    (hvc : padicValRat 3 (3 / 5 : ℚ) = 1) (k u : ℕ) (v : Fin 2 → ℕ)
    (hk : k ≤ 5 := by decide) (hu : u < 3 ^ k := by decide)
    (hv : ∀ i, v i < k ∧ baseDigit 3 u (v i) ≠ baseDigit 3 (![237, 124] i) (v i) ∧
      ∀ j < v i, baseDigit 3 u j = baseDigit 3 (![237, 124] i) j := by
        intro i; fin_cases i <;> decide) :
    IsTerminatingWithVal S 3 k u (1 + ∑ i : Fin 2, (v i : ℤ)) :=
  have h := const_mul_linearProd_term_by_appr ex55_red_ha ex55_red_hgcd ex55_red_hmem
    (c := (3 / 5 : ℚ)) (by norm_num) ex55_roots_appr5 hk hu hv
  isTerminatingWithVal_iff_ratExtVal.mpr fun n ↦ by
    rw [hval]; exact isTerminatingWithVal_iff_ratExtVal.mp (hvc ▸ h) n

/-- Levels $0$ through $4$ of the $3$-adic valuation tree of
$\frac{3}{5}(n + 6)(2n - 5)(3n - 4)$. -/
theorem ex55_tree_levels_0_to_4 :
    let S := polySeq ex55Poly
    (treeNodes S 3 0 = {0} ∧ nonTerminatingTreeNodes S 3 0 = {0} ∧
      terminatingTreeNodes S 3 0 = ∅) ∧
    (treeNodes S 3 1 = {0, 1, 2} ∧ nonTerminatingTreeNodes S 3 1 = {0, 1} ∧
      terminatingTreeNodes S 3 1 = {2} ∧ IsTerminatingWithVal S 3 1 2 1) ∧
    (treeNodes S 3 2 = {0, 1, 3, 4, 6, 7} ∧ nonTerminatingTreeNodes S 3 2 = {3, 7} ∧
      terminatingTreeNodes S 3 2 = {0, 1, 4, 6} ∧
      (∀ u ∈ ({0, 1, 4, 6} : Set ℕ), IsTerminatingWithVal S 3 2 u 2)) ∧
    (treeNodes S 3 3 = {3, 7, 12, 16, 21, 25} ∧ nonTerminatingTreeNodes S 3 3 = {16, 21} ∧
      terminatingTreeNodes S 3 3 = {3, 7, 12, 25} ∧
      (∀ u ∈ ({3, 7, 12, 25} : Set ℕ), IsTerminatingWithVal S 3 3 u 3)) ∧
    (treeNodes S 3 4 = {16, 21, 43, 48, 70, 75} ∧ nonTerminatingTreeNodes S 3 4 = {43, 75} ∧
      terminatingTreeNodes S 3 4 = {16, 21, 48, 70} ∧
      (∀ u ∈ ({16, 21, 48, 70} : Set ℕ), IsTerminatingWithVal S 3 4 u 4)) := by
  intro S
  have hval_S : ∀ n : ℕ, ratExtVal 3 (S n) =
      ratExtVal 3 ((3 / 5 : ℚ) * linearProdSeq ex55RedA ex55RedB n) := fun n ↦ by
    have hprune := (linearProd_eq_erase_of_notMem_padicInt (p := 3) (a := ex55A) (b := ex55B)
      ex55_ha ex55_hgcd (j := 2) (by simpa [ex55A, ex55B] using ex55_notMem)).2.2.1 n
    dsimp only at hprune
    rw [show S n = (3 / 5 : ℚ) * linearProdSeq ex55A ex55B n by
        dsimp only [S]; rw [ex55Poly, polySeq_apply, Polynomial.eval_mul, Polynomial.eval_C,
          ← polySeq_apply, polySeq_linearProdPoly],
      ratExtVal_mul, hprune, show (∏ i ∈ Finset.univ.erase (2 : Fin 3),
        ((ex55A i : ℚ) * (n : ℚ) + (ex55B i : ℚ))) = linearProdSeq ex55RedA ex55RedB n by
          rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide),
            linearProdSeq_apply, Fin.prod_univ_two]; simp [ex55A, ex55B, ex55RedA, ex55RedB],
      ← ratExtVal_mul]
  obtain ⟨_, -, htree, _, hnterm⟩ := treeNodes_eq_of_ratExtVal_eq (fun n ↦ (hval_S n).symm)
  have hvc : padicValRat 3 (3 / 5 : ℚ) = 1 := ex55_ncard_infiniteBranches.2.2.2.1
  have hcm := treeNodes_eq_of_const_mul (S := linearProdSeq ex55RedA ex55RedB) (p := 3)
    (c := (3 / 5 : ℚ)) (by norm_num)
  have hl : ∀ k ≤ 5, nonTerminatingTreeNodes S 3 k = {237 % 3 ^ k, 124 % 3 ^ k} ∧
      ∀ u : ℕ, u ∈ treeNodes S 3 k ↔ u < 3 ^ k ∧ (k = 0 ∨
        u % 3 ^ (k - 1) = 237 % 3 ^ (k - 1) ∨ u % 3 ^ (k - 1) = 124 % 3 ^ (k - 1)) := fun k hk ↦ by
    rw [hnterm k, ← hcm.2.2.2.2 k, htree k, ← hcm.2.2.1 k]
    have h := linearProd_level_sets ex55_red_ha ex55_red_hgcd ex55_red_hmem ex55_roots_appr5 hk
    exact ⟨by rw [h.1]; ext u; simp [Set.mem_range, Fin.exists_fin_two]; tauto,
      by simpa [Fin.exists_fin_two] using h.2⟩
  let mkL (k : ℕ) (hk : k ≤ 5) (A B C : Set ℕ)
      (hA : ∀ u, u < 3 ^ k ∧ (k = 0 ∨ u % 3 ^ (k - 1) = 237 % 3 ^ (k - 1) ∨
        u % 3 ^ (k - 1) = 124 % 3 ^ (k - 1)) ↔ u ∈ A)
      (hB : ({237 % 3 ^ k, 124 % 3 ^ k} : Set ℕ) = B) (hC : ∀ u, u ∈ A \ B ↔ u ∈ C) :
      treeNodes S 3 k = A ∧ nonTerminatingTreeNodes S 3 k = B ∧
        terminatingTreeNodes S 3 k = C := by
    have ht : treeNodes S 3 k = A := by ext u; exact (hl _ hk).2 u |>.trans (hA u)
    have hn : nonTerminatingTreeNodes S 3 k = B := (hl _ hk).1.trans hB
    exact ⟨ht, hn, by rw [terminatingTreeNodes_eq_of_eq ht hn]; ext u; exact hC u⟩
  have h1 := mkL 1 (by decide) {0, 1, 2} {0, 1} {2} (fun u ↦ by simp; omega) (by ext u; simp)
    (fun u ↦ by simp; omega)
  have h2 := mkL 2 (by decide) {0, 1, 3, 4, 6, 7} {3, 7} {0, 1, 4, 6} (fun u ↦ by simp; omega)
    (by ext u; simp) (fun u ↦ by simp; omega)
  have h3 := mkL 3 (by decide) {3, 7, 12, 16, 21, 25} {16, 21} {3, 7, 12, 25}
    (fun u ↦ by simp; omega) (by ext u; simp; omega) (fun u ↦ by simp; omega)
  have h4 := mkL 4 (by decide) {16, 21, 43, 48, 70, 75} {43, 75} {16, 21, 48, 70}
    (fun u ↦ by simp; omega) (by ext u; simp; omega) (fun u ↦ by simp; omega)
  refine ⟨mkL 0 (by decide) {0} {0} ∅ (fun u ↦ by simp) (by ext u; simp) (fun u ↦ by simp),
    ⟨h1.1, h1.2.1, h1.2.2, ex55_term hval_S hvc 1 2 ![0, 0]⟩,
    ⟨h2.1, h2.2.1, h2.2.2, fun u hu ↦ by
      rcases hu with rfl | rfl | rfl | rfl; exacts [ex55_term hval_S hvc 2 0 ![1, 0],
        ex55_term hval_S hvc 2 1 ![0, 1], ex55_term hval_S hvc 2 4 ![0, 1],
        ex55_term hval_S hvc 2 6 ![1, 0]]⟩,
    ⟨h3.1, h3.2.1, h3.2.2, fun u hu ↦ by
      rcases hu with rfl | rfl | rfl | rfl; exacts [ex55_term hval_S hvc 3 3 ![2, 0],
        ex55_term hval_S hvc 3 7 ![0, 2], ex55_term hval_S hvc 3 12 ![2, 0],
        ex55_term hval_S hvc 3 25 ![0, 2]]⟩,
    ⟨h4.1, h4.2.1, h4.2.2, fun u hu ↦ by
      rcases hu with rfl | rfl | rfl | rfl; exacts [ex55_term hval_S hvc 4 16 ![0, 3],
        ex55_term hval_S hvc 4 21 ![3, 0], ex55_term hval_S hvc 4 48 ![3, 0],
        ex55_term hval_S hvc 4 70 ![0, 3]]⟩⟩

end LinearProdExamples

end Papers.arxiv_2308_11718
