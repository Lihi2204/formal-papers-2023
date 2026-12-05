module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2301_12771.FiniteReductions

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Quadratic Reductions, Predecessor Compatibility, and the Roots-of-Unity Sublattice

This module formalizes the algebraic results of Section 2.5 (lines 1505–1630) of Riccardo Camerlo
and Carla Massaza, *Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Theorem `\label{twontwo}`(1)**: `isEvenExceptionalSet_of_quadratic_reduction`,
  `mem_evenExceptionalClasses_of_quadratic_reduction`.
- **Theorem `\label{twontwo}`(2)**: `exists_sigmaFin_two_mul_sub_one_le`,
  `existsUnique_sigmaFin_three_le_two`, `existsUnique_sigmaFin_two_mul_sub_one_le_iff`,
  `existsUnique_sigmaFin_two_mul_sub_one_le_iff_card_charPermGroup`,
  `erratum_twontwo_not_unique_pred`, `existsUnique_sigmaFin_ge_of_mem_evenExceptionalClasses_odd`.
- **Theorem `\label{twontwo}`(3b) and Remark (lines 1517–1518)**:
  `exists_quadratic_reduction_of_mem_evenExceptionalClasses_even`,
  `predClassesDeg_two_eq_predClasses_of_three_le`, `exists_cubic_reduction_four_to_two`.
- **Proposition `\label{nincompatible}`**: `eq_of_sigmaFin_two_mul_le`.
- **Common lower bounds and roots-of-unity sublattice $\mathcal{R}$**:
  `polyReducible_common_lower_bound_of_commute`,
  `exists_incomparable_finSubsetSet_with_common_lower_bound`, `rootsOfUnitySet`,
  `rootsOfUnitySet_mem_finSubsetSet`, `isExceptionalSet_rootsOfUnitySet`,
  `polyReducible_rootsOfUnitySet_iff_subset`, `polyReducible_rootsOfUnitySet_iff_dvd`.

## Source correspondence

- `\label{twontwo}`(1) (lines 1508, 1520–1530, 1538–1575):
  `isEvenExceptionalSet_of_quadratic_reduction`,
  `mem_evenExceptionalClasses_of_quadratic_reduction`.
- `\label{twontwo}`(2) (lines 1509–1510, 1524–1536, 1579–1586):
  `exists_sigmaFin_two_mul_sub_one_le`, `existsUnique_sigmaFin_three_le_two`,
  `existsUnique_sigmaFin_two_mul_sub_one_le_iff`,
  `existsUnique_sigmaFin_two_mul_sub_one_le_iff_card_charPermGroup`,
  `erratum_twontwo_not_unique_pred`, `existsUnique_sigmaFin_ge_of_mem_evenExceptionalClasses_odd`.
- `\label{twontwo}`(3b) & Remark (lines 1513, 1517–1518, 1588–1592):
  `exists_quadratic_reduction_of_mem_evenExceptionalClasses_even`,
  `predClassesDeg_two_eq_predClasses_of_three_le`, `exists_cubic_reduction_four_to_two`.
- `\label{nincompatible}` (lines 1598–1611): `eq_of_sigmaFin_two_mul_le`.
- Common lower bounds & $\mathcal{R}$ (lines 1620–1628):
  `polyReducible_common_lower_bound_of_commute`,
  `exists_incomparable_finSubsetSet_with_common_lower_bound`, `rootsOfUnitySet`,
  `isExceptionalSet_rootsOfUnitySet`, `polyReducible_rootsOfUnitySet_iff_subset`,
  `polyReducible_rootsOfUnitySet_iff_dvd`.

## Formalization Notes

- `main.tex` lines 1509 and 1525–1527 (`\label{twontwo}`(2),
  `arXiv:2301.12771v1`): for $B \in \mathcal{P}_n$ ($n \ge 2$), existence of
  $\Theta \in \mathcal{E}_{2n-1}^* \subseteq \Sigma_{2n-1}$ with $\Theta \le_p [B]$ holds for all
  $n \ge 2$ (`exists_sigmaFin_two_mul_sub_one_le`), and uniqueness holds for $n = 2$
  (`existsUnique_sigmaFin_three_le_two`), whereas for $n \ge 3$ choosing which element $b_0 \in B$
  is the unique critical value with a single preimage under $P$ yields the class
  $[(X^2)^{-1}(B - b_0)]$. Two choices $b_0, b_1 \in B$ determine the same class in
  $\Sigma_{2n-1}$ if and only if a linear automorphism in the stabilizer of $B$ sends $b_0$ to
  $b_1$ (since any linear bijection between negation-symmetric sets of odd size $\ge 3$ fixes $0$).
  Consequently, $\Theta \in \Sigma_{2n-1}$ with $\Theta \le_p [B]$ is unique if and only if
  $\mathrm{Stab}_{\mathcal{L}}(B)$ acts transitively on $B$, equivalently $|G_B| = n$
  (`existsUnique_sigmaFin_two_mul_sub_one_le_iff`,
  `existsUnique_sigmaFin_two_mul_sub_one_le_iff_card_charPermGroup`). For $n = 3$ and
  $B = \{0, 1, 4\}$, the classes of $(X^2)^{-1}(\{0, 1, 4\}) = \{0, \pm 1, \pm 2\}$ and
  $(X^2 + 1)^{-1}(\{0, 1, 4\}) = \{0, \pm i, \pm \sqrt{3}\,i\}$ are distinct predecessors of $[B]$
  in $\Sigma_5$ (`erratum_twontwo_not_unique_pred`).
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open Polynomial Set

/-! ### 1. Quadratic symmetry, barycenters, and Theorem `\label{twontwo}`(1) -/

section QuadraticSymmetry

/-- Every polynomial `P` of `natDegree = 2` over a field expands as
`C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0)` with `P.coeff 2 ≠ 0`. -/
private lemma eq_quad_of_natDegree_eq_two {k : Type*} [Field k] {P : Polynomial k}
    (hdeg : P.natDegree = 2) :
    P = Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) ∧
      P.coeff 2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · ext (_ | _ | _ | d)
    · simp
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · rw [← hdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))

/-- Reflection involution `L(X) = -X - (P.coeff 1) / (P.coeff 2)` preserving any quadratic
polynomial `P`. -/
private noncomputable def quadSymmLinearPoly {k : Type*} [Field k] (P : Polynomial k) :
    LinearPoly k :=
  ⟨-1, -P.coeff 1 / P.coeff 2, neg_ne_zero.mpr one_ne_zero⟩

private lemma eval_quadSymmLinearPoly {k : Type*} [Field k] (P : Polynomial k) (x : k) :
    (quadSymmLinearPoly P).eval x = -x - P.coeff 1 / P.coeff 2 := by
  simp only [quadSymmLinearPoly, LinearPoly.eval_def]
  ring

private lemma quadSymmLinearPoly_sq {k : Type*} [Field k] (P : Polynomial k) :
    quadSymmLinearPoly P ^ 2 = 1 := by
  ext
  · simp [quadSymmLinearPoly, sq]
  · simp [quadSymmLinearPoly, sq]

private lemma eval_comp_quadSymmLinearPoly {k : Type*} [Field k] {P : Polynomial k}
    (hdeg : P.natDegree = 2) (x : k) :
    P.eval ((quadSymmLinearPoly P).eval x) = P.eval x := by
  obtain ⟨hform, hc2⟩ := eq_quad_of_natDegree_eq_two hdeg
  have hev : ∀ y : k, P.eval y = P.coeff 2 * y ^ 2 + P.coeff 1 * y + P.coeff 0 := fun y ↦ by
    conv_lhs => rw [hform]
    simp
  rw [hev, hev, eval_quadSymmLinearPoly]
  field_simp [hc2]
  ring

/-- If `L : LinearPoly k` maps `A₁ ∈ FinSubsetSet k n` (`1 ≤ n`) onto `A₂`, then `L.eval` maps
`setBarycenter A₁` to `setBarycenter A₂`. -/
private lemma eval_setBarycenter_of_smul_eq {k : Type*} [Field k] [CharZero k]
    {n : ℕ} (hn : 1 ≤ n) {A₁ A₂ : Set k} (hA₁ : A₁ ∈ FinSubsetSet k n) {L : LinearPoly k}
    (hL : L • A₁ = A₂) : L.eval (setBarycenter A₁) = setBarycenter A₂ := by
  obtain ⟨a, ha_inj, ha_rng⟩ := exists_enum_of_mem_finSubsetSet hA₁
  have hb_inj : Function.Injective (L.eval ∘ a) := L.eval_injective.comp ha_inj
  have hb_rng : Set.range (L.eval ∘ a) = A₂ := by
    rw [Set.range_comp, ha_rng, ← LinearPoly.smul_set_def, hL]
  rw [← ha_rng, ← tupleBarycenter_eq_setBarycenter ha_inj,
    ← hb_rng, ← tupleBarycenter_eq_setBarycenter hb_inj]
  have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change L.eval ((∑ j : Fin n, a j) / (n : k)) = (∑ j : Fin n, L.eval (a j)) / (n : k)
  simp only [LinearPoly.eval_def, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- If `L : LinearPoly k` stabilizes a finite set `A`, then `L.eval (setBarycenter A) =
setBarycenter A`. -/
private lemma eval_setBarycenter_of_mem_stabilizer {k : Type*} [Field k] [CharZero k]
    {n : ℕ} (hn : 1 ≤ n) {A : Set k} (hA : A ∈ FinSubsetSet k n) {L : LinearPoly k}
    (hL : L • A = A) : L.eval (setBarycenter A) = setBarycenter A :=
  eval_setBarycenter_of_smul_eq hn hA hL

/-- If `P` has `natDegree = 2` and `A = P.eval ⁻¹' B` for `A ∈ FinSubsetSet k m` (`1 ≤ m`),
then `-P.coeff 1 / P.coeff 2 = 2 * setBarycenter A`. -/
private lemma neg_coeff_one_div_coeff_two_eq_two_mul_setBarycenter {k : Type*} [Field k]
    [CharZero k] {m : ℕ} (hm : 1 ≤ m) {A B : Set k} (hA : A ∈ FinSubsetSet k m)
    {P : Polynomial k} (hdeg : P.natDegree = 2) (hP : A = P.eval ⁻¹' B) :
    -P.coeff 1 / P.coeff 2 = 2 * setBarycenter A := by
  have hstab : quadSymmLinearPoly P • A = A := by
    rw [← LinearPoly.preimage_eq_iff_image_eq]
    ext x
    simp only [Set.mem_preimage]
    rw [hP, Set.mem_preimage, Set.mem_preimage, eval_comp_quadSymmLinearPoly hdeg]
  have hbar := eval_setBarycenter_of_mem_stabilizer hm hA hstab
  rw [eval_quadSymmLinearPoly] at hbar
  linear_combination hbar

/-- Any two quadratic polynomials `P` and `Q` reducing the same finite nonempty set `A`
(`1 ≤ m`) to `B` and `B'` differ by left composition with a `LinearPoly k`, so `B` and `B'` are
polynomially bireducible. -/
private lemma polyBireducible_of_natDegree_eq_two_preimage {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {m : ℕ} (hm : 1 ≤ m) {A B B' : Set k} (hA : A ∈ FinSubsetSet k m)
    {P Q : Polynomial k} (hdegP : P.natDegree = 2) (hP : A = P.eval ⁻¹' B)
    (hdegQ : Q.natDegree = 2) (hQ : A = Q.eval ⁻¹' B') :
    PolyBireducible B B' := by
  obtain ⟨hformP, hcP⟩ := eq_quad_of_natDegree_eq_two hdegP
  obtain ⟨hformQ, hcQ⟩ := eq_quad_of_natDegree_eq_two hdegQ
  have hbarP := neg_coeff_one_div_coeff_two_eq_two_mul_setBarycenter hm hA hdegP hP
  have hbarQ := neg_coeff_one_div_coeff_two_eq_two_mul_setBarycenter hm hA hdegQ hQ
  have hratio : Q.coeff 1 = (Q.coeff 2 / P.coeff 2) * P.coeff 1 := by
    have heq : -Q.coeff 1 / Q.coeff 2 = -P.coeff 1 / P.coeff 2 := hbarQ.trans hbarP.symm
    field_simp [hcP, hcQ] at heq ⊢
    linear_combination -heq
  let S : LinearPoly k :=
    ⟨Q.coeff 2 / P.coeff 2, Q.coeff 0 - (Q.coeff 2 / P.coeff 2) * P.coeff 0,
      div_ne_zero hcQ hcP⟩
  have hQP : ∀ x : k, Q.eval x = S.eval (P.eval x) := fun x ↦ by
    conv_lhs => rw [hformQ]
    conv_rhs => rw [hformP]
    simp only [S, LinearPoly.eval_def, hratio, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    field_simp [hcP]
    ring
  have himgP : P.eval '' A = B := image_eval_eq_of_preimage_eq (by omega) hP
  have himgQ : Q.eval '' A = B' := image_eval_eq_of_preimage_eq (by omega) hQ
  have hSB : S • B = B' := by
    rw [LinearPoly.smul_set_def, ← himgP, ← himgQ, ← Set.image_comp]
    exact Set.image_congr fun x _ ↦ (hQP x).symm
  exact LinearPoly.polyBireducible_of_smul S hSB

/-- Any `A ∈ FinSubsetSet k m` (`3 ≤ m`) that is the preimage of some `B` under a quadratic
polynomial `P` is an even-order exceptional set (`IsEvenExceptionalSet m A`), witnessed by the
characteristic involution `a ↦ -a - P.coeff 1 / P.coeff 2` via Corollary `\label{witntwo}`. -/
private lemma isEvenExceptionalSet_of_natDegree_eq_two_preimage {k : Type*} [Field k]
    [CharZero k] {m : ℕ} (hm : 3 ≤ m) {A B : Set k} (hA : A ∈ FinSubsetSet k m)
    {P : Polynomial k} (hdeg : P.natDegree = 2) (hP : A = P.eval ⁻¹' B) :
    IsEvenExceptionalSet (k := k) m A := by
  let L := quadSymmLinearPoly P
  have hL_mem : ∀ x ∈ A, L.eval x ∈ A := fun x hx ↦ by
    rw [hP, Set.mem_preimage] at hx ⊢
    rwa [eval_comp_quadSymmLinearPoly hdeg]
  let τ : Equiv.Perm A :=
    { toFun := fun a ↦ ⟨L.eval a.1, hL_mem a.1 a.2⟩
      invFun := fun a ↦ ⟨L.eval a.1, hL_mem a.1 a.2⟩
      left_inv := fun a ↦ Subtype.ext (by
        have h := congrArg (fun M : LinearPoly k ↦ M.eval a.1) (quadSymmLinearPoly_sq P)
        simpa [sq, LinearPoly.eval_mul, LinearPoly.eval_one, L] using h)
      right_inv := fun a ↦ Subtype.ext (by
        have h := congrArg (fun M : LinearPoly k ↦ M.eval a.1) (quadSymmLinearPoly_sq P)
        simpa [sq, LinearPoly.eval_mul, LinearPoly.eval_one, L] using h) }
  have hτ_sq : τ ^ 2 = 1 := by
    ext a
    exact congrArg Subtype.val (τ.left_inv a)
  have hτ_ne1 : τ ≠ 1 := by
    intro h1
    have hfix : ∀ a ∈ A, L.eval a = a := fun a ha ↦ by
      have h := congrArg (fun σ : Equiv.Perm A ↦ (σ ⟨a, ha⟩ : k)) h1
      simpa [τ] using h
    have h1lt : 1 < A.encard := by
      rw [← hA.1.cast_ncard_eq, hA.2]; exact_mod_cast (by omega : 1 < m)
    obtain ⟨a₁, a₂, ha₁, ha₂, hne⟩ := Set.one_lt_encard_iff.mp h1lt
    have hf1 := hfix a₁ ha₁
    have hf2 := hfix a₂ ha₂
    rw [eval_quadSymmLinearPoly] at hf1 hf2
    have h2eq : (2 : k) * (a₁ - a₂) = 0 := by linear_combination hf2 - hf1
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left two_ne_zero))
  have hord : orderOf τ = 2 :=
    orderOf_eq_prime hτ_sq hτ_ne1
  have hτ_char : τ ∈ charPermGroup A := by
    rw [mem_charPermGroup_of_orderOf_eq_two_iff hA.1 hord]
    intro b₁ b₂
    change (b₁ : k) + L.eval (b₁ : k) = (b₂ : k) + L.eval (b₂ : k)
    rw [eval_quadSymmLinearPoly, eval_quadSymmLinearPoly]
    ring
  have hex_perm : ∃ σ : Equiv.Perm A, σ ≠ 1 ∧ IsCharPerm A σ :=
    ⟨τ, hτ_ne1, mem_charPermGroup_iff.mp hτ_char⟩
  have hexA : IsExceptionalSet (k := k) m A :=
    ((isExceptionalSet_tfae hm hA).out 4 1).mp hex_perm
  have _ : Finite A := hA.1.to_subtype
  have h2dvd : 2 ∣ Nat.card (charPermGroup A) := by
    have hsub_ord : orderOf (⟨τ, hτ_char⟩ : charPermGroup A) = 2 := by
      rw [← Subgroup.orderOf_coe, hord]
    exact hsub_ord ▸ orderOf_dvd_natCard (⟨τ, hτ_char⟩ : charPermGroup A)
  exact ⟨hexA, even_iff_two_dvd.mpr h2dvd⟩

/-- Any quadratic polynomial `P` reducing `A ∈ FinSubsetSet k (2 * n - 1)` to
`B ∈ FinSubsetSet k n` (`2 ≤ n`) has a critical value `b₀ ∈ B` whose fiber in `k` is a singleton
`{a₀}` (`a₀ ∈ A`). -/
private lemma exists_unique_preimage_of_two_mul_sub_one {k : Type*} [Field k] [IsAlgClosed k]
    {n : ℕ} (hn : 2 ≤ n) {A B : Set k} (hA : A ∈ FinSubsetSet k (2 * n - 1))
    (hB : B ∈ FinSubsetSet k n) {P : Polynomial k} (hdeg : P.natDegree = 2)
    (hP : A = P.eval ⁻¹' B) :
    ∃ a₀ ∈ A, ∃ b₀ ∈ B, P.eval a₀ = b₀ ∧ ∀ x : k, P.eval x = b₀ → x = a₀ := by
  classical
  have hP0 : P.natDegree ≠ 0 := by omega
  let AF : Finset k := hA.1.toFinset
  let BF : Finset k := hB.1.toFinset
  have hAF_card : AF.card = 2 * n - 1 := by rw [← Set.ncard_eq_toFinset_card _ hA.1, hA.2]
  have hBF_card : BF.card = n := by rw [← Set.ncard_eq_toFinset_card _ hB.1, hB.2]
  have hmaps : ∀ a ∈ AF, P.eval a ∈ BF := fun a ha ↦
    hB.1.mem_toFinset.mpr (by have haA := hA.1.mem_toFinset.mp ha; rwa [hP] at haA)
  have hsum : (∑ b ∈ BF, (AF.filter (fun a ↦ P.eval a = b)).card) = 2 * n - 1 := by
    rw [← Finset.card_eq_sum_card_fiberwise hmaps, hAF_card]
  have hex_lt2 : ∃ b₀ ∈ BF, (AF.filter (fun a ↦ P.eval a = b₀)).card < 2 := by
    by_contra hall; push Not at hall
    have hge : 2 * n ≤ ∑ b ∈ BF, (AF.filter (fun a ↦ P.eval a = b)).card := by
      calc
        2 * n = ∑ _b ∈ BF, 2 := by rw [Finset.sum_const, hBF_card, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ BF, (AF.filter (fun a ↦ P.eval a = b)).card := Finset.sum_le_sum hall
    omega
  obtain ⟨b₀, hb₀BF, hlt2⟩ := hex_lt2
  have hb₀B : b₀ ∈ B := hB.1.mem_toFinset.mp hb₀BF
  obtain ⟨a₀, ha₀_ev⟩ := surjective_eval_of_natDegree_ne_zero hP0 b₀
  change P.eval a₀ = b₀ at ha₀_ev
  have ha₀A : a₀ ∈ A := by rw [hP]; simpa [ha₀_ev] using hb₀B
  have ha₀_mem : a₀ ∈ AF.filter (fun a ↦ P.eval a = b₀) :=
    Finset.mem_filter.mpr ⟨hA.1.mem_toFinset.mpr ha₀A, ha₀_ev⟩
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (show (AF.filter (fun a ↦ P.eval a = b₀)).card = 1 by
    have := Finset.card_pos.mpr ⟨a₀, ha₀_mem⟩; omega)
  obtain rfl : a₀ = z₀ := Finset.mem_singleton.mp (hz₀ ▸ ha₀_mem)
  refine ⟨a₀, ha₀A, b₀, hb₀B, ha₀_ev, fun x hx ↦ ?_⟩
  have hxA : x ∈ A := by rw [hP]; simpa [hx] using hb₀B
  exact Finset.mem_singleton.mp (hz₀ ▸ Finset.mem_filter.mpr ⟨hA.1.mem_toFinset.mpr hxA, hx⟩)

/-- Privileged normal form in the `(2 * n - 1)`-element case of Theorem `\label{twontwo}` (lines
1524–1527), proved via `exists_privileged_reduction`: if `2 ≤ n`,
`A ∈ FinSubsetSet k (2 * n - 1)`, `B ∈ FinSubsetSet k n`, `P.natDegree = 2`, and
`A = P.eval ⁻¹' B`, then there exist `A'` bireducible to `A` (`{0, 1} ⊆ A'`) and `B'` bireducible
to `B` (`{0, 1} ⊆ B'`) such that `A' = (X ^ 2).eval ⁻¹' B'`. -/
theorem exists_sq_privileged_reduction_of_two_mul_sub_one {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) {A B : Set k} (hA : A ∈ FinSubsetSet k (2 * n - 1))
    (hB : B ∈ FinSubsetSet k n) {P : Polynomial k} (hdeg : P.natDegree = 2)
    (hP : A = P.eval ⁻¹' B) :
    ∃ A' B' : Set k,
      (0 : k) ∈ A' ∧ (1 : k) ∈ A' ∧ PolyBireducible A' A ∧
      (0 : k) ∈ B' ∧ (1 : k) ∈ B' ∧ PolyBireducible B' B ∧
      A' = (Polynomial.X ^ 2 : Polynomial k).eval ⁻¹' B' := by
  classical
  have hP0 : P.natDegree ≠ 0 := by omega
  obtain ⟨a₀, ha₀A, b₀, hb₀B, ha₀_ev, hpre_b₀⟩ :=
    exists_unique_preimage_of_two_mul_sub_one hn hA hB hdeg hP
  have hmult_a₀ : (P - Polynomial.C b₀).rootMultiplicity a₀ = 2 := by
    have hroots_eq : (P - Polynomial.C b₀).roots = Multiset.replicate 2 a₀ := by
      rw [Multiset.eq_replicate]
      refine ⟨by rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_sub_C, hdeg], ?_⟩
      intro x hx
      exact hpre_b₀ x (sub_eq_zero.mp
        (by simpa [Polynomial.IsRoot.def] using Polynomial.isRoot_of_mem_roots hx))
    rw [← Polynomial.count_roots, hroots_eq, Multiset.count_replicate_self]
  have h1ltB : 1 < B.encard := by
    rw [← hB.1.cast_ncard_eq, hB.2]; exact_mod_cast (by omega : 1 < n)
  obtain ⟨u₁, u₂, hu₁, hu₂, hune⟩ := Set.one_lt_encard_iff.mp h1ltB
  obtain ⟨b₁, hb₁B, hb₁_ne⟩ : ∃ b₁ ∈ B, b₀ ≠ b₁ := by
    by_cases h : b₀ = u₁
    · exact ⟨u₂, hu₂, h ▸ hune⟩
    · exact ⟨u₁, hu₁, h⟩
  obtain ⟨a₁, ha₁_ev⟩ := surjective_eval_of_natDegree_ne_zero hP0 b₁
  have ha₁A : a₁ ∈ A := by rw [hP]; simpa [ha₁_ev] using hb₁B
  have ha₀₁ : a₀ ≠ a₁ := fun h ↦ hb₁_ne (ha₀_ev.symm.trans ((congrArg P.eval h).trans ha₁_ev))
  obtain ⟨A', B', Q, h0A', h1A', hbiA, h0B', h1B', hbiB, hQdeg, hQpre, _, hQ1, hQmult0, _⟩ :=
    exists_privileged_reduction (x := 0) (x' := 1) (y := 0) (y' := 1)
      hP ha₀A ha₁A ha₀₁ ha₀_ev ha₁_ev hb₁_ne zero_ne_one zero_ne_one
  rw [hdeg] at hQdeg
  rw [hmult_a₀, Polynomial.C_0, sub_zero] at hQmult0
  obtain ⟨R, hR⟩ : Polynomial.X ^ 2 ∣ Q := by
    simpa [hQmult0] using Polynomial.pow_rootMultiplicity_dvd Q 0
  have hQne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hRdeg : R.natDegree = 0 := by
    have hd := Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero)
      (right_ne_zero_of_mul (hR ▸ hQne))
    rw [← hR, hQdeg, Polynomial.natDegree_X_pow] at hd; omega
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hRdeg
  have hc1 : c = 1 := by simpa [hQ1] using (congrArg (fun p : Polynomial k ↦ p.eval 1) hR).symm
  subst hc1; rw [Polynomial.C_1, mul_one] at hR
  exact ⟨A', B', h0A', h1A', hbiA, h0B', h1B', hbiB, hR ▸ hQpre⟩

/-- Theorem `\label{twontwo}`(1) (set-level form): over an algebraically closed field of
characteristic zero, if `2 ≤ n`, `B ∈ FinSubsetSet k n`, `P.natDegree = 2`, and
`A = P.eval ⁻¹' B`, then either `A ∈ FinSubsetSet k (2 * n - 1)` and
`IsEvenExceptionalSet (2 * n - 1) A`, or `A ∈ FinSubsetSet k (2 * n)` and
`IsEvenExceptionalSet (2 * n) A`. -/
theorem isEvenExceptionalSet_of_quadratic_reduction {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) {A B : Set k} (hB : B ∈ FinSubsetSet k n)
    {P : Polynomial k} (hdeg : P.natDegree = 2) (hP : A = P.eval ⁻¹' B) :
    (A ∈ FinSubsetSet k (2 * n - 1) ∧ IsEvenExceptionalSet (k := k) (2 * n - 1) A) ∨
      (A ∈ FinSubsetSet k (2 * n) ∧ IsEvenExceptionalSet (k := k) (2 * n) A) := by
  rcases mem_finSubsetSet_two_mul_sub_one_or_two_mul_of_natDegree_eq_two hn hB hdeg hP with
    hA | hA
  · exact Or.inl ⟨hA, isEvenExceptionalSet_of_natDegree_eq_two_preimage (by omega) hA hdeg hP⟩
  · exact Or.inr ⟨hA, isEvenExceptionalSet_of_natDegree_eq_two_preimage (by omega) hA hdeg hP⟩

/-- Theorem `\label{twontwo}`(1) (class-level form): if `2 ≤ n`, `B ∈ FinSubsetSet k n`,
`P.natDegree = 2`, and `A = P.eval ⁻¹' B`, then `[A] ∈ EvenExceptionalClasses k (2 * n - 1)` or
`[A] ∈ EvenExceptionalClasses k (2 * n)`. -/
theorem mem_evenExceptionalClasses_of_quadratic_reduction {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) {A B : Set k} (hB : B ∈ FinSubsetSet k n)
    {P : Polynomial k} (hdeg : P.natDegree = 2) (hP : A = P.eval ⁻¹' B) :
    (∃ hA : A ∈ FinSubsetSet k (2 * n - 1),
        SigmaFin.mk A hA ∈ EvenExceptionalClasses k (2 * n - 1)) ∨
      (∃ hA : A ∈ FinSubsetSet k (2 * n),
        SigmaFin.mk A hA ∈ EvenExceptionalClasses k (2 * n)) := by
  rcases isEvenExceptionalSet_of_quadratic_reduction hn hB hdeg hP with ⟨hA, hex⟩ | ⟨hA, hex⟩
  · exact Or.inl ⟨hA, (mem_evenExceptionalClasses_iff.trans (isEvenExceptionalClass_mk hA)).mpr hex⟩
  · exact Or.inr ⟨hA, (mem_evenExceptionalClasses_iff.trans (isEvenExceptionalClass_mk hA)).mpr hex⟩

end QuadraticSymmetry

/-! ### 2. Theorem `\label{twontwo}`(2): existence, uniqueness criterion, erratum, and converse -/

section OddQuadraticPredecessors

/-- Quadratic preimage `{x : k | x ^ 2 + b₀ ∈ B}` with critical value `b₀`. -/
private def sqPreimageSet {k : Type*} [Field k] (B : Set k) (b₀ : k) : Set k :=
  {x : k | x ^ 2 + b₀ ∈ B}

private lemma sqPreimageSet_eq_preimage {k : Type*} [Field k] (B : Set k) (b₀ : k) :
    sqPreimageSet B b₀ = (Polynomial.X ^ 2 + Polynomial.C b₀ : Polynomial k).eval ⁻¹' B := by
  ext x
  simp [sqPreimageSet]

private lemma natDegree_X_sq_add_C {k : Type*} [Field k] (b₀ : k) :
    (Polynomial.X ^ 2 + Polynomial.C b₀ : Polynomial k).natDegree = 2 := by
  have hlt : (Polynomial.C b₀ : Polynomial k).degree < (Polynomial.X ^ 2 : Polynomial k).degree :=
    Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_X_pow]; exact_mod_cast (by decide))
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private lemma exists_sq_eq {k : Type*} [Field k] [IsAlgClosed k] (d : k) :
    ∃ c : k, c ^ 2 = d := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C d : Polynomial k).degree ≠ 0 := by
    have hlt : (Polynomial.C d : Polynomial k).degree < (Polynomial.X ^ 2 : Polynomial k).degree :=
      Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_X_pow]; exact_mod_cast (by decide))
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    decide
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C d) hdeg
  exact ⟨c, sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def] using hc)⟩

private lemma sqPreimageSet_mem_finSubsetSet {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 2 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) {b₀ : k} (hb₀ : b₀ ∈ B) :
    sqPreimageSet B b₀ ∈ FinSubsetSet k (2 * n - 1) := by
  classical
  let P₀ : Polynomial k := Polynomial.X ^ 2 + Polynomial.C b₀
  have hdeg : P₀.natDegree = 2 := natDegree_X_sq_add_C b₀
  have hpre : sqPreimageSet B b₀ = P₀.eval ⁻¹' B := sqPreimageSet_eq_preimage B b₀
  rcases mem_finSubsetSet_two_mul_sub_one_or_two_mul_of_natDegree_eq_two hn hB hdeg hpre with
    hodd | heven
  · exact hodd
  · exfalso
    let AF : Finset k := heven.1.toFinset
    let BF : Finset k := hB.1.toFinset
    have hAF_card : AF.card = 2 * n := by rw [← Set.ncard_eq_toFinset_card _ heven.1, heven.2]
    have hBF_card : BF.card = n := by rw [← Set.ncard_eq_toFinset_card _ hB.1, hB.2]
    have hmaps : ∀ a ∈ AF, P₀.eval a ∈ BF := fun a ha ↦ by
      have haA : a ∈ sqPreimageSet B b₀ := heven.1.mem_toFinset.mp ha
      rw [hpre] at haA
      exact hB.1.mem_toFinset.mpr haA
    have hsum : (∑ b ∈ BF, (AF.filter (fun a ↦ P₀.eval a = b)).card) = 2 * n := by
      rw [← Finset.card_eq_sum_card_fiberwise hmaps, hAF_card]
    have hb₀BF : b₀ ∈ BF := hB.1.mem_toFinset.mpr hb₀
    have hfib0 : AF.filter (fun a ↦ P₀.eval a = b₀) = {0} := by
      ext x
      simp only [Finset.mem_filter, P₀, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, add_eq_right, sq_eq_zero_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨heven.1.mem_toFinset.mpr (by
        change x ^ 2 + b₀ ∈ B; rw [h]; simpa using hb₀), h⟩⟩
    have hfib_le : ∀ b ∈ BF.erase b₀, (AF.filter (fun a ↦ P₀.eval a = b)).card ≤ 2 := by
      intro b _
      have hP₀_ne : P₀.natDegree ≠ 0 := by omega
      have hsub : (AF.filter (fun a ↦ P₀.eval a = b) : Set k) ⊆ P₀.eval ⁻¹' {b} := fun x hx ↦
        (Finset.mem_filter.mp hx).2
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub (finite_preimage_singleton_eval hP₀_ne b)).trans
        (by simpa [hdeg] using ncard_preimage_singleton_eval_le hP₀_ne b)
    have hsplit := (Finset.add_sum_erase BF (fun b ↦ (AF.filter (fun a ↦ P₀.eval a = b)).card)
      hb₀BF).symm
    rw [hsum, hfib0, Finset.card_singleton] at hsplit
    have hrest_le : (∑ b ∈ BF.erase b₀, (AF.filter (fun a ↦ P₀.eval a = b)).card) ≤
        (n - 1) * 2 := by
      calc
        ∑ b ∈ BF.erase b₀, (AF.filter (fun a ↦ P₀.eval a = b)).card
            ≤ ∑ _b ∈ BF.erase b₀, 2 := Finset.sum_le_sum hfib_le
        _ = (BF.erase b₀).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = (n - 1) * 2 := by rw [Finset.card_erase_of_mem hb₀BF, hBF_card]
    omega

private lemma setBarycenter_sqPreimageSet {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 2 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) {b₀ : k} (hb₀ : b₀ ∈ B) :
    setBarycenter (sqPreimageSet B b₀) = 0 := by
  have hA := sqPreimageSet_mem_finSubsetSet hn hB hb₀
  have hdeg := natDegree_X_sq_add_C b₀
  have hbar := neg_coeff_one_div_coeff_two_eq_two_mul_setBarycenter (by omega) hA hdeg
    (sqPreimageSet_eq_preimage B b₀)
  have hc1 : (Polynomial.X ^ 2 + Polynomial.C b₀ : Polynomial k).coeff 1 = 0 := by
    simp [Polynomial.coeff_X_pow]
  rw [hc1, neg_zero, zero_div] at hbar
  exact (mul_eq_zero.mp hbar.symm).resolve_left two_ne_zero

/-- Every `Θ : SigmaFin k (2 * n - 1)` reducing to `[B]` (`B ∈ FinSubsetSet k n`, `2 ≤ n`) has a
representative `sqPreimageSet B b₀` for some critical value `b₀ ∈ B`. -/
private lemma exists_sqPreimageSet_of_sigmaFin_le {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n)
    {Θ : SigmaFin k (2 * n - 1)} (hΘ : Θ.1 ≤ PolyClass.mk B) :
    ∃ (b₀ : k) (hb₀ : b₀ ∈ B),
      Θ = SigmaFin.mk (sqPreimageSet B b₀) (sqPreimageSet_mem_finSubsetSet hn hB hb₀) := by
  obtain ⟨A, hA, hAΘ⟩ := Θ.exists_rep
  have hAB : PolyReducible A B := by
    rwa [← PolyClass.le_iff, show PolyClass.mk A = Θ.1 from congrArg Subtype.val hAΘ]
  obtain ⟨P, hP⟩ := hAB
  have hdeg : P.natDegree = 2 := deg_eq_two_of_validDegreeTriple_two_mul_sub_one
    (validDegreeTriple_of_preimage_finSubsetSet hn (by omega) hA hB hP).1
  obtain ⟨a₀, _, b₀, hb₀B, ha₀_ev, hpre_b₀⟩ :=
    exists_unique_preimage_of_two_mul_sub_one hn hA hB hdeg hP
  have hsymm_a₀ : (quadSymmLinearPoly P).eval a₀ = a₀ :=
    hpre_b₀ _ ((eval_comp_quadSymmLinearPoly hdeg a₀).trans ha₀_ev)
  obtain ⟨hform, hc2⟩ := eq_quad_of_natDegree_eq_two hdeg
  have hc1 : P.coeff 1 = -2 * P.coeff 2 * a₀ := by
    rw [eval_quadSymmLinearPoly] at hsymm_a₀
    field_simp [hc2] at hsymm_a₀
    linear_combination -hsymm_a₀
  have hev_P : ∀ x : k, P.eval x = P.coeff 2 * (x - a₀) ^ 2 + b₀ := fun x ↦ by
    have hev : ∀ y : k, P.eval y = P.coeff 2 * y ^ 2 + P.coeff 1 * y + P.coeff 0 := fun y ↦ by
      conv_lhs => rw [hform]
      simp
    have h0 := (hev a₀).symm.trans ha₀_ev
    rw [hev x]
    rw [hc1] at h0 ⊢
    linear_combination h0
  obtain ⟨r, hr_sq⟩ := exists_sq_eq (P.coeff 2)
  have hr_ne : r ≠ 0 := fun h0 ↦ hc2 (by rw [← hr_sq, h0, zero_pow (by decide)])
  let L : LinearPoly k := ⟨r, -r * a₀, hr_ne⟩
  have hLA : A = L.eval ⁻¹' sqPreimageSet B b₀ := by
    ext x
    simp only [Set.mem_preimage, sqPreimageSet, Set.mem_ofPred_eq, L, LinearPoly.eval_def]
    have hsq : (r * x + -r * a₀) ^ 2 + b₀ = P.eval x := by
      rw [hev_P, ← hr_sq]
      ring
    rw [hsq, hP, Set.mem_preimage]
  have hbi : PolyBireducible A (sqPreimageSet B b₀) :=
    LinearPoly.polyBireducible_of_smul L ((L.preimage_eq_iff_image_eq _ _).mp hLA)
  refine ⟨b₀, hb₀B, ?_⟩
  rw [← hAΘ, SigmaFin.mk_eq_mk]
  exact hbi

/-- Two critical values `b₀, b₁ ∈ B` (`B ∈ FinSubsetSet k n`, `2 ≤ n`) give bireducible sets
`sqPreimageSet B b₀` and `sqPreimageSet B b₁` iff some `M ∈ MulAction.stabilizer (LinearPoly k) B`
maps `b₀` to `b₁`. -/
private lemma polyBireducible_sqPreimageSet_iff {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 2 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) {b₀ b₁ : k}
    (hb₀ : b₀ ∈ B) (hb₁ : b₁ ∈ B) :
    PolyBireducible (sqPreimageSet B b₀) (sqPreimageSet B b₁) ↔
      ∃ M ∈ MulAction.stabilizer (LinearPoly k) B, M.eval b₀ = b₁ := by
  have hA₀ := sqPreimageSet_mem_finSubsetSet hn hB hb₀
  have hA₁ := sqPreimageSet_mem_finSubsetSet hn hB hb₁
  constructor
  · intro hbi
    obtain ⟨L, hL⟩ := (polyBireducible_finSubsetSet_iff_exists_linearPoly hA₀ hA₁).mp hbi
    have hbar := eval_setBarycenter_of_smul_eq (by omega) hA₀ hL
    rw [setBarycenter_sqPreimageSet hn hB hb₀, setBarycenter_sqPreimageSet hn hB hb₁,
      LinearPoly.eval_def, mul_zero, zero_add] at hbar
    let c := L.coeff
    have hc : c ≠ 0 := L.coeff_ne_zero
    let M : LinearPoly k := ⟨c ^ 2, b₁ - c ^ 2 * b₀, pow_ne_zero 2 hc⟩
    have hM_sub : M.eval '' B ⊆ B := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨x, hx_sq⟩ := exists_sq_eq (b - b₀)
      have hx_mem : x ∈ sqPreimageSet B b₀ := by
        change x ^ 2 + b₀ ∈ B
        rw [hx_sq, sub_add_cancel]
        exact hb
      have hLx_mem : L.eval x ∈ sqPreimageSet B b₁ := hL ▸ ⟨x, hx_mem, rfl⟩
      change (L.eval x) ^ 2 + b₁ ∈ B at hLx_mem
      have hLx_eq : (L.eval x) ^ 2 + b₁ = M.eval b := by
        simp only [LinearPoly.eval_def, hbar, add_zero, M, c]
        rw [mul_pow, hx_sq]
        ring
      rwa [hLx_eq] at hLx_mem
    have hMB : M • B = B := by
      rw [LinearPoly.smul_set_def]
      exact Set.eq_of_subset_of_ncard_le hM_sub
        (by rw [Set.ncard_image_of_injective _ M.eval_injective]) hB.1
    exact ⟨M, hMB, by simp [M, LinearPoly.eval_def]⟩
  · rintro ⟨M, hMB, hMb₀⟩
    rw [MulAction.mem_stabilizer_iff] at hMB
    obtain ⟨c, hc_sq⟩ := exists_sq_eq M.coeff
    have hc : c ≠ 0 := fun h0 ↦ M.coeff_ne_zero (by rw [← hc_sq, h0, zero_pow (by decide)])
    let L : LinearPoly k := ⟨c, 0, hc⟩
    have hM_const : M.const = b₁ - M.coeff * b₀ := by
      rw [LinearPoly.eval_def] at hMb₀
      linear_combination hMb₀
    have hpre : sqPreimageSet B b₀ = L.eval ⁻¹' sqPreimageSet B b₁ := by
      ext x
      have hid : (L.eval x) ^ 2 + b₁ = M.eval (x ^ 2 + b₀) := by
        simp only [LinearPoly.eval_def, L, add_zero, hM_const]
        rw [mul_pow, hc_sq]
        ring
      have hM_iff : ∀ y : k, M.eval y ∈ B ↔ y ∈ B := fun y ↦
        ⟨fun hy ↦ by
          have hy' : y ∈ M⁻¹ • B := by
            rw [LinearPoly.smul_set_def]; exact ⟨M.eval y, hy, by simp⟩
          have hinv : M⁻¹ • B = B := by
            conv_lhs => rw [← hMB]
            exact inv_smul_smul M B
          rwa [hinv] at hy',
         fun hy ↦ hMB ▸ ⟨y, hy, rfl⟩⟩
      change x ^ 2 + b₀ ∈ B ↔ (L.eval x) ^ 2 + b₁ ∈ B
      rw [hid, hM_iff]
    exact LinearPoly.polyBireducible_of_smul L ((L.preimage_eq_iff_image_eq _ _).mp hpre)

/-- Theorem `\label{twontwo}`(2a) (existence): for every `2 ≤ n` and `Ξ : SigmaFin k n` over an
algebraically closed field of characteristic zero, there exists
`Θ ∈ EvenExceptionalClasses k (2 * n - 1)` such that `Θ.1 ≤ Ξ.1`. -/
theorem exists_sigmaFin_two_mul_sub_one_le {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 2 ≤ n) (Ξ : SigmaFin k n) :
    ∃ Θ ∈ EvenExceptionalClasses k (2 * n - 1), Θ.1 ≤ Ξ.1 := by
  obtain ⟨B, hB, hBΞ⟩ := Ξ.exists_rep
  obtain ⟨b₀, hb₀⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hB.2]; omega)
  have hA := sqPreimageSet_mem_finSubsetSet hn hB hb₀
  have hex : IsEvenExceptionalSet (k := k) (2 * n - 1) (sqPreimageSet B b₀) :=
    isEvenExceptionalSet_of_natDegree_eq_two_preimage (by omega) hA (natDegree_X_sq_add_C b₀)
      (sqPreimageSet_eq_preimage B b₀)
  refine ⟨SigmaFin.mk (sqPreimageSet B b₀) hA,
    (mem_evenExceptionalClasses_iff.trans (isEvenExceptionalClass_mk hA)).mpr hex, ?_⟩
  rw [← hBΞ, SigmaFin.val_mk, SigmaFin.val_mk, PolyClass.le_iff]
  exact ⟨Polynomial.X ^ 2 + Polynomial.C b₀, sqPreimageSet_eq_preimage B b₀⟩

/-- Transitivity of `charPermGroup B` on `B` (`B ∈ FinSubsetSet k n`, `2 ≤ n`) is equivalent to
transitivity of `MulAction.stabilizer (LinearPoly k) B` on `B`. -/
private lemma isPretransitive_charPermGroup_iff_stabilizer {k : Type*} [Field k]
    {n : ℕ} (hn : 2 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    MulAction.IsPretransitive (charPermGroup B) B ↔
      ∀ b₀ ∈ B, ∀ b₁ ∈ B, ∃ M ∈ MulAction.stabilizer (LinearPoly k) B, M.eval b₀ = b₁ := by
  have h1lt : 1 < B.ncard := by rw [hB.2]; omega
  constructor
  · intro htr b₀ hb₀ b₁ hb₁
    obtain ⟨τ, hτ⟩ := htr.exists_smul_eq (⟨b₀, hb₀⟩ : B) ⟨b₁, hb₁⟩
    let M := charLinearPoly h1lt hB.1 (mem_charPermGroup_iff.mp τ.2)
    have hM_stab : M ∈ MulAction.stabilizer (LinearPoly k) B := by
      rw [← charPolyGroup_eq_stabilizer h1lt hB.1]
      exact ⟨τ, rfl⟩
    refine ⟨M, hM_stab, ?_⟩
    rw [charLinearPoly_eval h1lt hB.1 (mem_charPermGroup_iff.mp τ.2) ⟨b₀, hb₀⟩]
    exact congrArg Subtype.val hτ
  · intro hstab
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨M, hM, hxy⟩ := hstab x.1 x.2 y.1 y.2
    rw [← charPolyGroup_eq_stabilizer h1lt hB.1] at hM
    obtain ⟨τ, rfl⟩ := hM
    refine ⟨τ, Subtype.ext ?_⟩
    exact (charLinearPoly_eval h1lt hB.1 (mem_charPermGroup_iff.mp τ.2) x).symm.trans hxy

/-- Over characteristic zero, for `2 ≤ n` and `B ∈ FinSubsetSet k n`, `charPermGroup B` acts
pretransitively on `B` iff `Nat.card (charPermGroup B) = n`. -/
theorem isPretransitive_charPermGroup_iff_card_eq {k : Type*} [Field k] [CharZero k]
    {n : ℕ} (hn : 2 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    MulAction.IsPretransitive (charPermGroup B) B ↔ Nat.card (charPermGroup B) = n := by
  classical
  have _ : Finite B := hB.1.to_subtype
  let _ : Fintype B := hB.1.fintype
  have hcardB : Nat.card B = n := by rw [Nat.card_coe_set_eq, hB.2]
  have _ : IsCyclic (charPermGroup B) := isCyclic_charPermGroup hB.1
  constructor
  · intro htr
    obtain ⟨b₀, hb₀⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hB.2]; omega)
    let x₀ : B := ⟨b₀, hb₀⟩
    have hsurj : Function.Surjective (fun τ : charPermGroup B ↦ τ • x₀) :=
      fun y ↦ htr.exists_smul_eq x₀ y
    have hge : n ≤ Nat.card (charPermGroup B) := by
      rw [← hcardB]
      exact Nat.card_le_card_of_surjective _ hsurj
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := charPermGroup B)
    have hord : orderOf g.1 = Nat.card (charPermGroup B) := by
      rw [Subgroup.orderOf_coe]
      exact orderOf_eq_card_of_zpowers_eq_top (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hg x⟩)
    have hg1 : g ≠ 1 := fun h1 ↦ by
      rw [h1, Subgroup.coe_one, orderOf_one] at hord
      omega
    obtain ⟨S, _, _, h2le, _, hsr⟩ := exists_cycle_length_charPerm hB hg1
    rw [hord] at hsr h2le
    have hle : Nat.card (charPermGroup B) ≤ n := by
      rcases eq_or_ne S.card 0 with hs0 | hs0
      · rw [hs0, zero_mul] at hsr
        omega
      · have hpos : 1 ≤ S.card := Nat.pos_of_ne_zero hs0
        have hm : Nat.card (charPermGroup B) ≤ S.card * Nat.card (charPermGroup B) :=
          Nat.le_mul_of_pos_left _ hpos
        omega
    exact le_antisymm hle hge
  · intro hcard
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := charPermGroup B)
    have hord : orderOf g.1 = n := by
      rw [Subgroup.orderOf_coe, ← hcard]
      exact orderOf_eq_card_of_zpowers_eq_top (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hg x⟩)
    have hg1 : g ≠ 1 := fun h1 ↦ by
      rw [h1, Subgroup.coe_one, orderOf_one] at hord
      omega
    obtain ⟨S, hdisj, hprod, _, hlen, hsr⟩ := exists_cycle_length_charPerm hB hg1
    rw [hord] at hsr
    have hScard : S.card = 1 := by
      rcases hsr with h1 | h1
      · exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (h1.trans (one_mul n).symm)
      · exfalso
        rcases eq_or_ne S.card 0 with hs0 | hs0
        · rw [hs0, zero_mul] at h1; omega
        · have : n ≤ S.card * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hs0)
          omega
    obtain ⟨c, hS_eq⟩ := Finset.card_eq_one.mp hScard
    have hc_mem : c ∈ S := hS_eq ▸ Finset.mem_singleton_self c
    have hc_eq : c = g.1 := by
      simpa [hS_eq] using hprod
    obtain ⟨hc_cyc, hc_ord⟩ := hlen c hc_mem
    rw [hc_eq] at hc_cyc
    have hsupp_card : g.1.support.card = Fintype.card B := by
      rw [← hc_cyc.orderOf, hord, ← Nat.card_eq_fintype_card, hcardB]
    have hsupp_univ : g.1.support = Finset.univ :=
      Finset.eq_univ_of_card g.1.support hsupp_card
    refine ⟨fun x y ↦ ?_⟩
    have hx : g.1 x ≠ x := Equiv.Perm.mem_support.mp (hsupp_univ ▸ Finset.mem_univ x)
    have hy : g.1 y ≠ y := Equiv.Perm.mem_support.mp (hsupp_univ ▸ Finset.mem_univ y)
    obtain ⟨m, hm⟩ := hc_cyc.sameCycle hx hy
    refine ⟨g ^ m, ?_⟩
    have hpow : ((g ^ m : charPermGroup B).1) = g.1 ^ m := Subgroup.coe_zpow (charPermGroup B) g m
    change (g ^ m : charPermGroup B).1 x = y
    rwa [hpow]

/-- Sharp uniqueness characterization for Theorem `\label{twontwo}`(2): for `2 ≤ n` and
`B ∈ FinSubsetSet k n` over an algebraically closed field of characteristic zero, there is a
unique `Θ : SigmaFin k (2 * n - 1)` with `Θ.1 ≤ PolyClass.mk B` iff `charPermGroup B` acts
pretransitively on `B`. -/
theorem existsUnique_sigmaFin_two_mul_sub_one_le_iff {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    (∃! Θ : SigmaFin k (2 * n - 1), Θ.1 ≤ PolyClass.mk B) ↔
      MulAction.IsPretransitive (charPermGroup B) B := by
  rw [isPretransitive_charPermGroup_iff_stabilizer hn hB]
  constructor
  · rintro ⟨Θ₀, _, huniq⟩ b₀ hb₀ b₁ hb₁
    have h₀ : (SigmaFin.mk (sqPreimageSet B b₀)
        (sqPreimageSet_mem_finSubsetSet hn hB hb₀)).1 ≤ PolyClass.mk B :=
      ⟨Polynomial.X ^ 2 + Polynomial.C b₀, sqPreimageSet_eq_preimage B b₀⟩
    have h₁ : (SigmaFin.mk (sqPreimageSet B b₁)
        (sqPreimageSet_mem_finSubsetSet hn hB hb₁)).1 ≤ PolyClass.mk B :=
      ⟨Polynomial.X ^ 2 + Polynomial.C b₁, sqPreimageSet_eq_preimage B b₁⟩
    have heq : SigmaFin.mk (sqPreimageSet B b₀) (sqPreimageSet_mem_finSubsetSet hn hB hb₀) =
        SigmaFin.mk (sqPreimageSet B b₁) (sqPreimageSet_mem_finSubsetSet hn hB hb₁) :=
      (huniq _ h₀).trans (huniq _ h₁).symm
    have hbi : PolyBireducible (sqPreimageSet B b₀) (sqPreimageSet B b₁) :=
      PolyClass.eq_iff.mp (congrArg Subtype.val heq)
    exact (polyBireducible_sqPreimageSet_iff hn hB hb₀ hb₁).mp hbi
  · intro hstab
    obtain ⟨b₀, hb₀⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hB.2]; omega)
    refine ⟨SigmaFin.mk (sqPreimageSet B b₀) (sqPreimageSet_mem_finSubsetSet hn hB hb₀),
      ⟨Polynomial.X ^ 2 + Polynomial.C b₀, sqPreimageSet_eq_preimage B b₀⟩, fun Θ hΘ ↦ ?_⟩
    obtain ⟨b₁, hb₁, rfl⟩ := exists_sqPreimageSet_of_sigmaFin_le hn hB hΘ
    rw [SigmaFin.mk_eq_mk]
    exact (polyBireducible_sqPreimageSet_iff hn hB hb₁ hb₀).mpr (hstab b₁ hb₁ b₀ hb₀)

/-- Cardinality form of `existsUnique_sigmaFin_two_mul_sub_one_le_iff`: for `2 ≤ n` and
`B ∈ FinSubsetSet k n`, there is a unique `Θ : SigmaFin k (2 * n - 1)` with
`Θ.1 ≤ PolyClass.mk B` iff `Nat.card (charPermGroup B) = n`. -/
theorem existsUnique_sigmaFin_two_mul_sub_one_le_iff_card_charPermGroup {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n) {B : Set k}
    (hB : B ∈ FinSubsetSet k n) :
    (∃! Θ : SigmaFin k (2 * n - 1), Θ.1 ≤ PolyClass.mk B) ↔
      Nat.card (charPermGroup B) = n :=
  (existsUnique_sigmaFin_two_mul_sub_one_le_iff hn hB).trans
    (isPretransitive_charPermGroup_iff_card_eq hn hB)

/-- For `n = 2`, every `Ξ : SigmaFin k 2` has a unique predecessor `Θ : SigmaFin k 3`
(`Θ.1 ≤ Ξ.1`). -/
theorem existsUnique_sigmaFin_three_le_two {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (Ξ : SigmaFin k 2) :
    ∃! Θ : SigmaFin k 3, Θ.1 ≤ Ξ.1 := by
  obtain ⟨B, hB, rfl⟩ := Ξ.exists_rep
  change ∃! Θ : SigmaFin k (2 * 2 - 1), Θ.1 ≤ PolyClass.mk B
  rw [existsUnique_sigmaFin_two_mul_sub_one_le_iff (by decide) hB,
    isPretransitive_charPermGroup_iff_stabilizer (by decide) hB]
  intro b₀ hb₀ b₁ hb₁
  by_cases hne : b₀ = b₁
  · subst hne
    exact ⟨1, Subgroup.one_mem _, LinearPoly.eval_one b₀⟩
  · have hBe : B.encard = 2 := by rw [← hB.1.cast_ncard_eq, hB.2]; rfl
    obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.mp hBe
    let L : LinearPoly k := ⟨-1, b₀ + b₁, neg_ne_zero.mpr one_ne_zero⟩
    have hB_eq : ({u, v} : Set k) = {b₀, b₁} := by
      rcases hb₀ with rfl | rfl <;> rcases hb₁ with rfl | rfl
      · exact (hne rfl).elim
      · rfl
      · exact Set.pair_comm b₁ b₀
      · exact (hne rfl).elim
    rw [hB_eq]
    have hstab : L ∈ MulAction.stabilizer (LinearPoly k) ({b₀, b₁} : Set k) := by
      rw [MulAction.mem_stabilizer_iff, LinearPoly.smul_set_def]
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, LinearPoly.eval_def, L]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, rfl | rfl, rfl⟩ <;> [right; left] <;> ring
      · rintro (rfl | rfl)
        · exact ⟨b₁, Or.inr rfl, by ring⟩
        · exact ⟨b₀, Or.inl rfl, by ring⟩
    exact ⟨L, hstab, by simp [LinearPoly.eval_def, L]⟩

/-- Source-erratum counterexample to unqualified uniqueness in Theorem `\label{twontwo}`(2)
(`main.tex` line 1509, `arXiv:2301.12771v1`): over any
algebraically closed field `k` of characteristic zero, `B = {0, 1, 4} ∈ FinSubsetSet k 3` has two
explicit distinct predecessors `Θ₁ = [(X ^ 2)⁻¹(B)]` and `Θ₂ = [(X ^ 2 + 1)⁻¹(B)]` in
`SigmaFin k 5`, so `¬ ∃! Θ : SigmaFin k 5, Θ.1 ≤ PolyClass.mk {0, 1, 4}`. -/
theorem erratum_twontwo_not_unique_pred (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    let B : Set k := {0, 1, 4}
    B ∈ FinSubsetSet k 3 ∧
      (∃ Θ₁ Θ₂ : SigmaFin k 5,
        Θ₁ ≠ Θ₂ ∧ Θ₁.1 ≤ PolyClass.mk B ∧ Θ₂.1 ≤ PolyClass.mk B ∧
        Θ₁.1 = PolyClass.mk ((Polynomial.X ^ 2 : Polynomial k).eval ⁻¹' B) ∧
        Θ₂.1 = PolyClass.mk ((Polynomial.X ^ 2 + 1 : Polynomial k).eval ⁻¹' B)) ∧
      ¬ ∃! Θ : SigmaFin k 5, Θ.1 ≤ PolyClass.mk B := by
  intro B
  have h01 : (0 : k) ≠ 1 := zero_ne_one
  have h04 : (0 : k) ≠ 4 := by norm_num
  have h14 : (1 : k) ≠ 4 := by norm_num
  have hB3 : B ∈ FinSubsetSet k 3 := by
    refine ⟨((Set.finite_singleton (4 : k)).insert 1).insert 0, ?_⟩
    dsimp only [B]
    rw [Set.ncard_insert_of_notMem (by simp [h01, h04]),
      Set.ncard_pair h14]
  have h0B : (0 : k) ∈ B := by simp [B]
  have h1B : (1 : k) ∈ B := by simp [B]
  have hA₁ : sqPreimageSet B 0 ∈ FinSubsetSet k 5 :=
    sqPreimageSet_mem_finSubsetSet (n := 3) (by decide) hB3 h0B
  have hA₂ : sqPreimageSet B 1 ∈ FinSubsetSet k 5 :=
    sqPreimageSet_mem_finSubsetSet (n := 3) (by decide) hB3 h1B
  let Θ₁ : SigmaFin k 5 := SigmaFin.mk (sqPreimageSet B 0) hA₁
  let Θ₂ : SigmaFin k 5 := SigmaFin.mk (sqPreimageSet B 1) hA₂
  have hne : Θ₁ ≠ Θ₂ := fun heq ↦ by
    have hbi : PolyBireducible (sqPreimageSet B 0) (sqPreimageSet B 1) :=
      PolyClass.eq_iff.mp (congrArg Subtype.val heq)
    obtain ⟨M, hMB, hM0⟩ :=
      (polyBireducible_sqPreimageSet_iff (n := 3) (by decide) hB3 h0B h1B).mp hbi
    rw [MulAction.mem_stabilizer_iff] at hMB
    have hconst : M.const = 1 := by simpa [LinearPoly.eval_def] using hM0
    have hM1_mem : M.eval 1 ∈ B := hMB ▸ ⟨1, h1B, rfl⟩
    have hM4_mem : M.eval 4 ∈ B := hMB ▸ ⟨4, by simp [B], rfl⟩
    have hM1_ne1 : M.eval 1 ≠ 1 := fun h ↦ h01 (M.eval_injective (hM0.trans h.symm))
    rcases hM1_mem with hM1_0 | hM1_1 | hM1_4
    · have hc : M.coeff = -1 := by
        rw [LinearPoly.eval_def, hconst] at hM1_0
        linear_combination hM1_0
      have hM4_val : M.eval 4 = -3 := by
        rw [LinearPoly.eval_def, hc, hconst]; norm_num
      rw [hM4_val] at hM4_mem
      rcases hM4_mem with h | h | h
      · norm_num at h
      · norm_num at h
      · rw [Set.mem_singleton_iff] at h; norm_num at h
    · exact hM1_ne1 hM1_1
    · rw [Set.mem_singleton_iff] at hM1_4
      have hc : M.coeff = 3 := by
        rw [LinearPoly.eval_def, hconst] at hM1_4
        linear_combination hM1_4
      have hM4_val : M.eval 4 = 13 := by
        rw [LinearPoly.eval_def, hc, hconst]; norm_num
      rw [hM4_val] at hM4_mem
      rcases hM4_mem with h | h | h
      · norm_num at h
      · norm_num at h
      · rw [Set.mem_singleton_iff] at h; norm_num at h
  have hle₁ : Θ₁.1 ≤ PolyClass.mk B :=
    ⟨Polynomial.X ^ 2 + Polynomial.C 0, sqPreimageSet_eq_preimage B 0⟩
  have hle₂ : Θ₂.1 ≤ PolyClass.mk B :=
    ⟨Polynomial.X ^ 2 + Polynomial.C 1, sqPreimageSet_eq_preimage B 1⟩
  have hsq0 : sqPreimageSet B 0 = (Polynomial.X ^ 2 : Polynomial k).eval ⁻¹' B := by
    rw [sqPreimageSet_eq_preimage, Polynomial.C_0, add_zero]
  have hsq1 : sqPreimageSet B 1 = (Polynomial.X ^ 2 + 1 : Polynomial k).eval ⁻¹' B := by
    rw [sqPreimageSet_eq_preimage, Polynomial.C_1]
  refine ⟨hB3, ⟨Θ₁, Θ₂, hne, hle₁, hle₂, hsq0 ▸ rfl, hsq1 ▸ rfl⟩, ?_⟩
  rintro ⟨Θ₀, _, huniq⟩
  exact hne ((huniq Θ₁ hle₁).trans (huniq Θ₂ hle₂).symm)

/-- Theorem `\label{twontwo}`(2b) (converse): for every `2 ≤ n` and
`Θ ∈ EvenExceptionalClasses k (2 * n - 1)` over an algebraically closed field of characteristic
zero, there exists a unique `Ξ : SigmaFin k n` such that `Θ.1 ≤ Ξ.1`. -/
theorem existsUnique_sigmaFin_ge_of_mem_evenExceptionalClasses_odd {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n) {Θ : SigmaFin k (2 * n - 1)}
    (hΘ : Θ ∈ EvenExceptionalClasses k (2 * n - 1)) :
    ∃! Ξ : SigmaFin k n, Θ.1 ≤ Ξ.1 := by
  classical
  obtain ⟨A, hA, hAΘ⟩ := Θ.exists_rep
  have hex : IsEvenExceptionalSet (k := k) (2 * n - 1) A :=
    (isEvenExceptionalClass_mk hA).mp (hAΘ ▸ mem_evenExceptionalClasses_iff.mp hΘ)
  have _ : Finite A := hA.1.to_subtype
  let _ : Fintype A := hA.1.fintype
  have hdvd2 : 2 ∣ Nat.card (charPermGroup A) := even_iff_two_dvd.mp hex.2
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ρ, hρ_ord⟩ := exists_prime_orderOf_dvd_card' 2 hdvd2
  have hρ_ord' : orderOf ρ.1 = 2 := by rw [Subgroup.orderOf_coe, hρ_ord]
  have hsum_const := (mem_charPermGroup_of_orderOf_eq_two_iff hA.1 hρ_ord').mp ρ.2
  have hfix_exists : ∃ x₀ : A, ρ.1 x₀ = x₀ := by
    by_contra hno; push Not at hno
    have hsupp_univ : ρ.1.support = Finset.univ := by ext x; simp [hno x]
    have hcardA : Fintype.card A = 2 * n - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hA.2]
    have hcf : ∀ c ∈ ρ.1.cycleFactorsFinset, c.support.card = 2 := fun c hc ↦ by
      have hcyc_c := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      have hdvd_c : c.support.card ∣ orderOf ρ.1 := Equiv.Perm.dvd_of_mem_cycleType
        (by rw [Equiv.Perm.cycleType_def, Multiset.mem_map]
            exact ⟨c, Finset.mem_def.mpr hc, rfl⟩)
      exact le_antisymm (Nat.le_of_dvd (by decide) (hρ_ord' ▸ hdvd_c)) hcyc_c.two_le_card_support
    have hsum_supp : ρ.1.support.card = ρ.1.cycleFactorsFinset.card * 2 := by
      rw [← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_def]
      change ∑ c ∈ ρ.1.cycleFactorsFinset, c.support.card = _
      rw [Finset.sum_congr rfl hcf, Finset.sum_const, smul_eq_mul]
    rw [hsupp_univ, Finset.card_univ, hcardA] at hsum_supp; omega
  obtain ⟨x₀, hx₀_fix⟩ := hfix_exists
  let T : LinearPoly k := ⟨1, -(x₀ : k), one_ne_zero⟩
  let A' : Set k := T • A
  have hA' : A' ∈ FinSubsetSet k (2 * n - 1) := LinearPoly.smul_mem_finSubsetSet T hA
  have h0A' : (0 : k) ∈ A' := ⟨(x₀ : k), x₀.2, by simp [T, LinearPoly.eval_def]⟩
  have hneg_A' : ∀ y ∈ A', -y ∈ A' := by
    rintro _ ⟨a, ha, rfl⟩
    have hsum := hsum_const ⟨a, ha⟩ x₀; rw [hx₀_fix] at hsum
    change a + (ρ.1 ⟨a, ha⟩ : k) = (x₀ : k) + (x₀ : k) at hsum
    exact ⟨(ρ.1 ⟨a, ha⟩ : k), (ρ.1 ⟨a, ha⟩).2,
      by simp only [T, LinearPoly.eval_def, one_mul]; linear_combination hsum⟩
  let B' : Set k := (fun x : k ↦ x ^ 2) '' A'
  have hpre_X2 : A' = (Polynomial.X ^ 2 : Polynomial k).eval ⁻¹' B' := by
    ext x; simp only [Set.mem_preimage, Polynomial.eval_pow, Polynomial.eval_X, B', Set.mem_image]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyx.symm with rfl | rfl
    · exact hy
    · exact hneg_A' y hy
  have hB'_fin : B'.Finite := hA'.1.image _
  set m' := B'.ncard
  have hB'_mem : B' ∈ FinSubsetSet k m' := ⟨hB'_fin, rfl⟩
  have h0B' : (0 : k) ∈ B' := ⟨0, h0A', by norm_num⟩
  have hm'_ne1 : m' ≠ 1 := fun h1 ↦ by
    have hBe : B'.encard = 1 := by
      rw [← hB'_fin.cast_ncard_eq]; change (m' : ENat) = 1; rw [h1, Nat.cast_one]
    obtain ⟨u, hu⟩ := Set.encard_eq_one.mp hBe
    have hu0 : u = 0 := (Set.mem_singleton_iff.mp (hu ▸ h0B')).symm; subst hu0
    have hsub0 : A' ⊆ {0} := fun x hx ↦
      Set.mem_singleton_iff.mpr (sq_eq_zero_iff.mp (Set.mem_singleton_iff.mp (hu ▸ ⟨x, hx, rfl⟩)))
    have hle1 : A'.ncard ≤ 1 := (Set.ncard_le_ncard hsub0).trans_eq (Set.ncard_singleton 0)
    rw [hA'.2] at hle1; omega
  have hm'_ge2 : 2 ≤ m' := by
    have hpos : 0 < m' := (Set.ncard_pos hB'_fin).mpr ⟨0, h0B'⟩; omega
  have hm'_le : m' ≤ 2 * n - 1 := hA'.2 ▸ Set.ncard_image_le hA'.1
  have hm'_lt : m' < 2 * n - 1 := lt_of_le_of_ne hm'_le fun heq ↦ by
    have h1 := natDegree_eq_one_of_finSubsetSet_preimage (by omega) hA' (heq ▸ hB'_mem) hpre_X2
    rw [Polynomial.natDegree_X_pow] at h1; omega
  have hvt := (validDegreeTriple_of_preimage_finSubsetSet hm'_ge2 hm'_lt hA' hB'_mem hpre_X2).1
  rw [validDegreeTriple_iff, Polynomial.natDegree_X_pow] at hvt
  have hm'_eq_n : m' = n := by omega
  have hB'_n : B' ∈ FinSubsetSet k n := hm'_eq_n ▸ hB'_mem
  have hΘ_le : Θ.1 ≤ (SigmaFin.mk B' hB'_n).1 := by
    have hbiA : PolyBireducible A A' := LinearPoly.polyBireducible_of_smul T rfl
    have hmkA : Θ.1 = PolyClass.mk A' :=
      (congrArg Subtype.val hAΘ).symm.trans (PolyClass.eq_iff.mpr hbiA)
    rw [hmkA, SigmaFin.val_mk, PolyClass.le_iff]; exact ⟨Polynomial.X ^ 2, hpre_X2⟩
  refine ⟨SigmaFin.mk B' hB'_n, hΘ_le, fun Ξ hΞ ↦ ?_⟩
  obtain ⟨B₁, hB₁, rfl⟩ := Ξ.exists_rep; rw [SigmaFin.mk_eq_mk]
  have hAB₁ : PolyReducible A B₁ := by
    rwa [← PolyClass.le_iff, show PolyClass.mk A = Θ.1 from congrArg Subtype.val hAΘ]
  have hAB' : PolyReducible A B' := by
    rwa [← PolyClass.le_iff, show PolyClass.mk A = Θ.1 from congrArg Subtype.val hAΘ]
  obtain ⟨P₁, hP₁⟩ := hAB₁; obtain ⟨P₂, hP₂⟩ := hAB'
  have hdeg₁ : P₁.natDegree = 2 := deg_eq_two_of_validDegreeTriple_two_mul_sub_one
    (validDegreeTriple_of_preimage_finSubsetSet hn (by omega) hA hB₁ hP₁).1
  have hdeg₂ : P₂.natDegree = 2 := deg_eq_two_of_validDegreeTriple_two_mul_sub_one
    (validDegreeTriple_of_preimage_finSubsetSet hn (by omega) hA hB'_n hP₂).1
  exact polyBireducible_of_natDegree_eq_two_preimage (by omega) hA hdeg₁ hP₁ hdeg₂ hP₂

end OddQuadraticPredecessors

/-! ### 3. Theorem `\label{twontwo}`(3b) and Remark (lines 1517–1518) -/

section EvenQuadraticPredecessors

private lemma deg_eq_two_of_validDegreeTriple_two_mul {n γ : ℕ} (hn : 3 ≤ n)
    (h : ValidDegreeTriple n (2 * n) γ) : γ = 2 := by
  have hγ : 2 ≤ γ := h.two_le_deg
  rcases h with ⟨_, _, hlo, _⟩
  by_contra hne
  have h3 : 3 ≤ γ := by omega
  have hmul : 3 * (n - 1) + 1 ≤ γ * (n - 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) h3) 1
  omega

/-- Theorem `\label{twontwo}`(3b) (converse): for every `2 ≤ n` and
`Θ ∈ EvenExceptionalClasses k (2 * n)` over an algebraically closed field of characteristic zero,
there exists `Ξ : SigmaFin k n` such that `Θ ∈ PredClassesDeg k n (2 * n) 2 Ξ`. -/
theorem exists_quadratic_reduction_of_mem_evenExceptionalClasses_even {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n) {Θ : SigmaFin k (2 * n)}
    (hΘ : Θ ∈ EvenExceptionalClasses k (2 * n)) :
    ∃ Ξ : SigmaFin k n, Θ ∈ PredClassesDeg k n (2 * n) 2 Ξ := by
  classical
  obtain ⟨A, hA, hAΘ⟩ := Θ.exists_rep
  have hex : IsEvenExceptionalSet (k := k) (2 * n) A :=
    (isEvenExceptionalClass_mk hA).mp (hAΘ ▸ mem_evenExceptionalClasses_iff.mp hΘ)
  have _ : Finite A := hA.1.to_subtype
  have hdvd2 : 2 ∣ Nat.card (charPermGroup A) := even_iff_two_dvd.mp hex.2
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ρ, hρ_ord⟩ := exists_prime_orderOf_dvd_card' 2 hdvd2
  have hρ_ord' : orderOf ρ.1 = 2 := by rw [Subgroup.orderOf_coe, hρ_ord]
  have hsum_const := (mem_charPermGroup_of_orderOf_eq_two_iff hA.1 hρ_ord').mp ρ.2
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hA.2]; omega)
  let x₀ : A := ⟨a₀, ha₀⟩
  let s : k := (x₀ : k) + (ρ.1 x₀ : k)
  let T : LinearPoly k := ⟨1, -(s / 2), one_ne_zero⟩
  let A' : Set k := T • A
  have hA' : A' ∈ FinSubsetSet k (2 * n) := LinearPoly.smul_mem_finSubsetSet T hA
  have hneg_A' : ∀ y ∈ A', -y ∈ A' := by
    rintro _ ⟨a, ha, rfl⟩
    have hsum : a + (ρ.1 ⟨a, ha⟩ : k) = s := hsum_const ⟨a, ha⟩ x₀
    exact ⟨(ρ.1 ⟨a, ha⟩ : k), (ρ.1 ⟨a, ha⟩).2,
      by simp only [T, LinearPoly.eval_def, one_mul]; linear_combination hsum⟩
  let B' : Set k := (fun x : k ↦ x ^ 2) '' A'
  have hpre_X2 : A' = (Polynomial.X ^ 2 : Polynomial k).eval ⁻¹' B' := by
    ext x; simp only [Set.mem_preimage, Polynomial.eval_pow, Polynomial.eval_X, B', Set.mem_image]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyx.symm with rfl | rfl
    · exact hy
    · exact hneg_A' y hy
  have hB'_fin : B'.Finite := hA'.1.image _
  set m' := B'.ncard
  have hB'_mem : B' ∈ FinSubsetSet k m' := ⟨hB'_fin, rfl⟩
  have hA'_ne : A'.Nonempty := ⟨T.eval a₀, a₀, ha₀, rfl⟩
  have hm'_pos : 0 < m' := (Set.ncard_pos hB'_fin).mpr (hA'_ne.image _)
  have hm'_ne1 : m' ≠ 1 := fun h1 ↦ by
    have hBe : B'.encard = 1 := by
      rw [← hB'_fin.cast_ncard_eq]; change (m' : ENat) = 1; rw [h1, Nat.cast_one]
    obtain ⟨u, hu⟩ := Set.encard_eq_one.mp hBe
    have hX2_deg : (Polynomial.X ^ 2 : Polynomial k).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have hle2 : A'.ncard ≤ 2 := by
      rw [hpre_X2, hu]
      exact (ncard_preimage_singleton_eval_le (P := Polynomial.X ^ 2)
        (by rw [hX2_deg]; decide) u).trans_eq hX2_deg
    rw [hA'.2] at hle2; omega
  have hm'_ge2 : 2 ≤ m' := by omega
  have hm'_le : m' ≤ 2 * n := hA'.2 ▸ Set.ncard_image_le hA'.1
  have hm'_lt : m' < 2 * n := lt_of_le_of_ne hm'_le fun heq ↦ by
    have h1 := natDegree_eq_one_of_finSubsetSet_preimage (by omega) hA' (heq ▸ hB'_mem) hpre_X2
    rw [Polynomial.natDegree_X_pow] at h1; omega
  have hvt := (validDegreeTriple_of_preimage_finSubsetSet hm'_ge2 hm'_lt hA' hB'_mem hpre_X2).1
  rw [validDegreeTriple_iff, Polynomial.natDegree_X_pow] at hvt
  have hm'_eq_n : m' = n := by omega
  have hB'_n : B' ∈ FinSubsetSet k n := hm'_eq_n ▸ hB'_mem
  have hbiA : PolyBireducible A A' := LinearPoly.polyBireducible_of_smul T rfl
  have hmkA' : PolyClass.mk A' = Θ.1 :=
    (PolyClass.eq_iff.mpr hbiA.symm).trans (congrArg Subtype.val hAΘ)
  exact ⟨SigmaFin.mk B' hB'_n, B', rfl, A', hmkA', Polynomial.X ^ 2,
    Polynomial.natDegree_X_pow 2, hpre_X2⟩

/-- Remark after Theorem `\label{twontwo}` (line 1517): for `3 ≤ n` and `Θ : SigmaFin k n`, any
polynomial reducing a `(2 * n)`-element set to an `n`-element set is automatically quadratic, so
`PredClassesDeg k n (2 * n) 2 Θ = PredClasses k n (2 * n) Θ`. -/
theorem predClassesDeg_two_eq_predClasses_of_three_le {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) (Θ : SigmaFin k n) :
    PredClassesDeg k n (2 * n) 2 Θ = PredClasses k n (2 * n) Θ := by
  ext Ξ
  simp only [mem_predClassesDeg_iff, mem_predClasses_iff]
  constructor
  · rintro ⟨B, hB, A, hA, P, _, hP⟩
    rw [← hA, ← hB, PolyClass.le_iff]
    exact ⟨P, hP⟩
  · intro hle
    obtain ⟨B, hB, hBΘ⟩ := Θ.exists_rep
    obtain ⟨A, hA, hAΞ⟩ := Ξ.exists_rep
    have hB_mk : PolyClass.mk B = Θ.1 := congrArg Subtype.val hBΘ
    have hA_mk : PolyClass.mk A = Ξ.1 := congrArg Subtype.val hAΞ
    have hAB : PolyReducible A B := by rw [← PolyClass.le_iff, hA_mk, hB_mk]; exact hle
    obtain ⟨P, hP⟩ := hAB
    have hvt := (validDegreeTriple_of_preimage_finSubsetSet (by omega) (by omega) hA hB hP).1
    exact ⟨B, hB_mk, A, hA_mk, P, deg_eq_two_of_validDegreeTriple_two_mul hn hvt, hP⟩

/-- Remark after Theorem `\label{twontwo}` (line 1518): for `n = 2`, a polynomial reducing a
`4`-element set to a `2`-element set may have degree `3` (witnessed by `P(X) = X ^ 3 - 3 X ^ 2`,
`B = {0, -4}`, and `A = {0, 3, -1, 2}`). -/
theorem exists_cubic_reduction_four_to_two (k : Type*) [Field k] [CharZero k] :
    ∃ (A B : Set k) (P : Polynomial k),
      A ∈ FinSubsetSet k 4 ∧ B ∈ FinSubsetSet k 2 ∧
      P.natDegree = 3 ∧ A = P.eval ⁻¹' B := by
  let A : Set k := {0, 3, -1, 2}
  let B : Set k := {0, -4}
  let P : Polynomial k := Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X ^ 2
  have hA4 : A ∈ FinSubsetSet k 4 := by
    refine ⟨(((Set.finite_singleton (2 : k)).insert (-1)).insert 3).insert 0, ?_⟩
    dsimp only [A]
    rw [Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_pair (by norm_num)]
  have hB2 : B ∈ FinSubsetSet k 2 :=
    ⟨(Set.finite_singleton (-4 : k)).insert 0, Set.ncard_pair (by norm_num)⟩
  have hP_deg : P.natDegree = 3 := by
    dsimp only [P]
    rw [sub_eq_add_neg]
    have hlt : (-(Polynomial.C (3 : k) * Polynomial.X ^ 2)).degree <
        (Polynomial.X ^ 3 : Polynomial k).degree := by
      rw [Polynomial.degree_neg]
      calc
        (Polynomial.C (3 : k) * Polynomial.X ^ 2).degree
            ≤ (Polynomial.C (3 : k)).degree + (Polynomial.X ^ 2 : Polynomial k).degree :=
              Polynomial.degree_mul_le _ _
        _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; rfl)
        _ < 3 := by decide
        _ = (Polynomial.X ^ 3 : Polynomial k).degree := by rw [Polynomial.degree_X_pow]; rfl
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  refine ⟨A, B, P, hA4, hB2, hP_deg, ?_⟩
  ext x
  simp only [A, B, P, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  · rintro (h0 | h4)
    · have hfac : x ^ 2 * (x - 3) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with hx2 | hx3
      · left; exact sq_eq_zero_iff.mp hx2
      · right; left; exact sub_eq_zero.mp hx3
    · have hfac : (x + 1) * (x - 2) ^ 2 = 0 := by linear_combination h4
      rcases mul_eq_zero.mp hfac with hx1 | hx2
      · right; right; left; linear_combination hx1
      · right; right; right; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx2)

end EvenQuadraticPredecessors

/-! ### 4. Proposition `\label{nincompatible}`: target uniqueness from $\Sigma_{2n}$ -/

section IncompatiblePredecessors

/-- Proposition `\label{nincompatible}`: for any `n : ℕ`, if `Ξ, Ξ' : SigmaFin k n` and
`Θ : SigmaFin k (2 * n)` satisfy `Θ.1 ≤ Ξ.1` and `Θ.1 ≤ Ξ'.1`, then `Ξ = Ξ'`. -/
theorem eq_of_sigmaFin_two_mul_le {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {Ξ Ξ' : SigmaFin k n} {Θ : SigmaFin k (2 * n)}
    (hΞ : Θ.1 ≤ Ξ.1) (hΞ' : Θ.1 ≤ Ξ'.1) : Ξ = Ξ' := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · exact (SigmaFin.eq_of_le hΞ).symm.trans (SigmaFin.eq_of_le hΞ')
    · exact (sigmaFin_one_subsingleton k).allEq Ξ Ξ'
    · exact (sigmaFin_two_subsingleton k).allEq Ξ Ξ'
  · obtain ⟨A, hA, hAΘ⟩ := Θ.exists_rep
    obtain ⟨B, hB, rfl⟩ := Ξ.exists_rep
    obtain ⟨B', hB', rfl⟩ := Ξ'.exists_rep
    rw [SigmaFin.mk_eq_mk]
    have hAB : PolyReducible A B := by
      rwa [← PolyClass.le_iff, show PolyClass.mk A = Θ.1 from congrArg Subtype.val hAΘ]
    have hAB' : PolyReducible A B' := by
      rwa [← PolyClass.le_iff, show PolyClass.mk A = Θ.1 from congrArg Subtype.val hAΘ]
    obtain ⟨P, hP⟩ := hAB
    obtain ⟨Q, hQ⟩ := hAB'
    have hdegP : P.natDegree = 2 := deg_eq_two_of_validDegreeTriple_two_mul hn3
      (validDegreeTriple_of_preimage_finSubsetSet (by omega) (by omega) hA hB hP).1
    have hdegQ : Q.natDegree = 2 := deg_eq_two_of_validDegreeTriple_two_mul hn3
      (validDegreeTriple_of_preimage_finSubsetSet (by omega) (by omega) hA hB' hQ).1
    exact polyBireducible_of_natDegree_eq_two_preimage (by omega) hA hdegP hP hdegQ hQ

end IncompatiblePredecessors

/-! ### 5. Commuting polynomials and the roots-of-unity sublattice $\mathcal{R}$ -/

section RootsOfUnitySublattice

/-- Commuting-polynomial common lower bound construction (Section 2.5, lines 1621–1623): if
`P.comp Q = Q.comp P`, `B = P.eval ⁻¹' C`, and `B' = Q.eval ⁻¹' C`, then `Q.eval ⁻¹' B` equals
`P.eval ⁻¹' B'` and reduces to both `B` and `B'`. -/
theorem polyReducible_common_lower_bound_of_commute {k : Type*} [CommSemiring k]
    {P Q : Polynomial k} (hcomm : P.comp Q = Q.comp P) {C B B' : Set k}
    (hB : B = P.eval ⁻¹' C) (hB' : B' = Q.eval ⁻¹' C) :
    Q.eval ⁻¹' B = P.eval ⁻¹' B' ∧
      PolyReducible (Q.eval ⁻¹' B) B ∧ PolyReducible (Q.eval ⁻¹' B) B' := by
  have heq : Q.eval ⁻¹' B = P.eval ⁻¹' B' := by
    ext x
    have hx := congrArg (Polynomial.eval x) hcomm
    simp only [Polynomial.eval_comp] at hx
    simp only [hB, hB', Set.mem_preimage, hx]
  exact ⟨heq, ⟨Q, rfl⟩, heq ▸ ⟨P, rfl⟩⟩

/-- The set of `j`-th roots of unity `{x : k | x ^ j = 1}` in `k` (Section 2.5, line 1626). -/
def rootsOfUnitySet (k : Type*) [Field k] (j : ℕ) : Set k := {x : k | x ^ j = 1}

lemma rootsOfUnitySet_def (k : Type*) [Field k] (j : ℕ) :
    rootsOfUnitySet k j = {x : k | x ^ j = 1} := rfl

@[simp, grind =]
lemma mem_rootsOfUnitySet_iff {k : Type*} [Field k] {j : ℕ} {x : k} :
    x ∈ rootsOfUnitySet k j ↔ x ^ j = 1 := Iff.rfl

/-- For `1 ≤ j` over an algebraically closed field `k` of characteristic `0`,
`rootsOfUnitySet k j` has finite cardinality `j`. -/
theorem rootsOfUnitySet_mem_finSubsetSet {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {j : ℕ} (hj : 1 ≤ j) : rootsOfUnitySet k j ∈ FinSubsetSet k j := by
  have : NeZero j := ⟨by omega⟩
  have : NeZero (j : k) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  obtain ⟨ζ, hζ⟩ := (IsSepClosed.hasEnoughRootsOfUnity k j).prim
  have hrng : rootsOfUnitySet k j = Set.range (fun i : Fin j ↦ ζ ^ (i : ℕ)) := by
    ext x; simp only [mem_rootsOfUnitySet_iff, Set.mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ by rw [← hi, pow_right_comm, hζ.pow_eq_one, one_pow]⟩
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    exact ⟨⟨i, hi⟩, rfl⟩
  have hinj : Function.Injective (fun i : Fin j ↦ ζ ^ (i : ℕ)) := fun i₁ i₂ h ↦
    Fin.ext (hζ.pow_inj i₁.isLt i₂.isLt h)
  rw [hrng]
  exact ⟨Set.finite_range _, by rw [Set.ncard_range_of_injective hinj, Nat.card_fin]⟩

/-- For `3 ≤ j` over an algebraically closed field `k` of characteristic `0`,
`rootsOfUnitySet k j` is an exceptional set (Section 2.5, line 1626). -/
theorem isExceptionalSet_rootsOfUnitySet {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {j : ℕ} (hj : 3 ≤ j) : IsExceptionalSet (k := k) j (rootsOfUnitySet k j) := by
  have hB : rootsOfUnitySet k j ∈ FinSubsetSet k j := rootsOfUnitySet_mem_finSubsetSet (by omega)
  have : NeZero j := ⟨by omega⟩
  have : NeZero (j : k) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  obtain ⟨ζ, hζ⟩ := (IsSepClosed.hasEnoughRootsOfUnity k j).prim
  let L : LinearPoly k := ⟨ζ, 0, hζ.ne_zero (by omega)⟩
  have hL_stab : L ∈ MulAction.stabilizer (LinearPoly k) (rootsOfUnitySet k j) := by
    rw [MulAction.mem_stabilizer_iff, LinearPoly.smul_set_def]
    ext x; simp only [Set.mem_image, mem_rootsOfUnitySet_iff, L, LinearPoly.eval_def, add_zero]
    refine ⟨fun ⟨y, hy, h⟩ ↦ by rw [← h, mul_pow, hζ.pow_eq_one, one_mul, hy],
      fun hx ↦ ⟨ζ⁻¹ * x, ?_, mul_inv_cancel_left₀ (hζ.ne_zero (by omega)) x⟩⟩
    rw [mul_pow, inv_pow, hζ.pow_eq_one, inv_one, one_mul, hx]
  have hL_ne : (⟨L, hL_stab⟩ : MulAction.stabilizer (LinearPoly k) (rootsOfUnitySet k j)) ≠ 1 :=
    fun h1 ↦ hζ.ne_one (by omega) (congrArg (fun g ↦ g.1.coeff) h1)
  have hnt : Nontrivial (MulAction.stabilizer (LinearPoly k) (rootsOfUnitySet k j)) :=
    ⟨⟨⟨L, hL_stab⟩, 1, hL_ne⟩⟩
  exact ((isExceptionalSet_tfae hj hB).out 5 1).mp hnt

/-- Logarithmic-derivative formula for a multiset product of linear factors evaluated away from
its roots. -/
private lemma eval_derivative_prod_X_sub_C {k : Type*} [Field k] (s : Multiset k) (z : k)
    (hz : ∀ w ∈ s, z ≠ w) :
    (s.map (fun w ↦ Polynomial.X - Polynomial.C w)).prod.derivative.eval z =
      (s.map (fun w ↦ z - w)).prod * (s.map (fun w ↦ (z - w)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (hz a (Multiset.mem_cons_self a t))
    have iht := ih (fun w hw ↦ hz w (Multiset.mem_cons_of_mem hw))
    have hev : (t.map (fun w ↦ Polynomial.X - Polynomial.C w)).prod.eval z =
        (t.map (fun w ↦ z - w)).prod := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]; simp
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hev, iht]
    calc
      (t.map (fun w ↦ z - w)).prod +
          (z - a) * ((t.map (fun w ↦ z - w)).prod * (t.map (fun w ↦ (z - w)⁻¹)).sum)
          = (z - a) * (z - a)⁻¹ * (t.map (fun w ↦ z - w)).prod +
              (z - a) * ((t.map (fun w ↦ z - w)).prod * (t.map (fun w ↦ (z - w)⁻¹)).sum) := by
            rw [mul_inv_cancel₀ hza, one_mul]
      _ = (z - a) * (t.map (fun w ↦ z - w)).prod *
            ((z - a)⁻¹ + (t.map (fun w ↦ (z - w)⁻¹)).sum) := by ring

/-- Cyclotomic conjugation identity: if `z` and every element of a non-empty multiset `s` are
`m`-th roots of unity (`1 ≤ m`) with `z ∉ s` in characteristic `0`, then
`∑_{w ∈ s} (z - w)⁻¹ ≠ 0`. -/
private lemma sum_inv_sub_ne_zero_of_rootsOfUnity {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {m : ℕ} (hm : 1 ≤ m) {s : Multiset k} (hs_ne : s ≠ 0) {z : k}
    (hz : z ^ m = 1) (hs_root : ∀ w ∈ s, w ^ m = 1) (hs_ne_z : ∀ w ∈ s, z ≠ w) :
    (s.map (fun w ↦ (z - w)⁻¹)).sum ≠ 0 := by
  intro hsum0
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  have : NeZero (m : k) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  obtain ⟨ζ, hζ⟩ := (IsSepClosed.hasEnoughRootsOfUnity k m).prim
  have hint : IsIntegral ℚ ζ := ⟨Polynomial.X ^ m - 1,
    Polynomial.monic_X_pow_sub_C 1 hm_pos.ne', by simp [hζ.pow_eq_one]⟩
  let pb := IntermediateField.adjoin.powerBasis hint
  let g := IntermediateField.AdjoinSimple.gen ℚ ζ
  have hgen : pb.gen = g := IntermediateField.adjoin.powerBasis_gen hint
  have hval : (pb.gen : k) = ζ := by rw [hgen]; rfl
  have hmin1 : minpoly ℚ pb.gen = minpoly ℚ ζ := by
    simpa [hval] using
      (minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective pb.gen).symm
  have hmin2 : minpoly ℚ ζ = minpoly ℚ ζ⁻¹ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hm_pos,
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ.inv hm_pos]
  have haev : Polynomial.aeval ζ⁻¹ (minpoly ℚ pb.gen) = 0 := by
    rw [hmin1, hmin2]; exact minpoly.aeval ℚ ζ⁻¹
  let φ : IntermediateField.adjoin ℚ ({ζ} : Set k) →ₐ[ℚ] k := pb.lift ζ⁻¹ haev
  have hφ_g : φ g = ζ⁻¹ := hgen ▸ pb.lift_gen ζ⁻¹ haev
  have hlift : ∀ u : k, u ^ m = 1 →
      ∃ uE : IntermediateField.adjoin ℚ ({ζ} : Set k), (uE : k) = u ∧ φ uE = u⁻¹ := fun u hu ↦ by
    obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hu
    exact ⟨g ^ i, rfl, by rw [map_pow, hφ_g, inv_pow]⟩
  obtain ⟨zE, hzE_coe, hzE_φ⟩ := hlift z hz
  have hsum_z : (s.map (fun w ↦ z / (z - w))).sum = 0 := by
    have hmul : (s.map (fun w ↦ z / (z - w))).sum = z * (s.map (fun w ↦ (z - w)⁻¹)).sum := by
      simp only [div_eq_mul_inv, Multiset.sum_map_mul_left]
    rw [hmul, hsum0, mul_zero]
  have hex_E : ∀ t : Multiset k, (∀ w ∈ t, w ^ m = 1) →
      ∃ xE : IntermediateField.adjoin ℚ ({ζ} : Set k),
        (xE : k) = (t.map (fun w ↦ z / (z - w))).sum ∧
        φ xE = (t.map (fun w ↦ z⁻¹ / (z⁻¹ - w⁻¹))).sum := fun t ht ↦ by
    induction t using Multiset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | cons w u ih =>
      obtain ⟨uE, hu_coe, hu_φ⟩ := ih (fun v hv ↦ ht v (Multiset.mem_cons_of_mem hv))
      obtain ⟨wE, hw_coe, hw_φ⟩ := hlift w (ht w (Multiset.mem_cons_self w u))
      exact ⟨zE / (zE - wE) + uE, by simp [hzE_coe, hw_coe, hu_coe],
        by simp [hzE_φ, hw_φ, hu_φ]⟩
  obtain ⟨xE, hx_coe, hx_φ⟩ := hex_E s hs_root
  have hx0 : xE = 0 := Subtype.ext (hx_coe.trans hsum_z)
  have hsum_zinv : (s.map (fun w ↦ z⁻¹ / (z⁻¹ - w⁻¹))).sum = 0 := by
    rw [← hx_φ, hx0, map_zero]
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_pow hm_pos.ne'] at hz; exact zero_ne_one hz
  have hpair : ∀ w ∈ s, z / (z - w) + z⁻¹ / (z⁻¹ - w⁻¹) = 1 := fun w hw ↦ by
    have hw0 : w ≠ 0 := fun h ↦ by
      have hwm := hs_root w hw; rw [h, zero_pow hm_pos.ne'] at hwm; exact zero_ne_one hwm
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr (hs_ne_z w hw)
    have hzwi : z⁻¹ - w⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hs_ne_z w hw (inv_injective h)
    have heq_inv : z⁻¹ / (z⁻¹ - w⁻¹) = -w / (z - w) := by
      rw [div_eq_div_iff hzwi hzw]
      calc
        z⁻¹ * (z - w) = 1 - z⁻¹ * w := by rw [mul_sub, inv_mul_cancel₀ hz0]
        _ = -w * (z⁻¹ - w⁻¹) := by rw [neg_mul, mul_sub, mul_inv_cancel₀ hw0]; ring
    rw [heq_inv, ← add_div, ← sub_eq_add_neg, div_self hzw]
  have hcard0 : (s.card : k) = 0 := by
    calc
      (s.card : k) = (s.map (fun _ ↦ (1 : k))).sum := by simp
      _ = (s.map (fun w ↦ z / (z - w) + z⁻¹ / (z⁻¹ - w⁻¹))).sum :=
            congrArg Multiset.sum (Multiset.map_congr rfl fun w hw ↦ (hpair w hw).symm)
      _ = (s.map (fun w ↦ z / (z - w))).sum +
            (s.map (fun w ↦ z⁻¹ / (z⁻¹ - w⁻¹))).sum := Multiset.sum_map_add
      _ = 0 := by rw [hsum_z, hsum_zinv, add_zero]
  exact hs_ne (Multiset.card_eq_zero.mp (Nat.cast_eq_zero.mp hcard0))

/-- Divisibility characterization of polynomial reducibility on the sublattice $\mathcal{R}$ of
sets of roots of unity (Section 2.5, lines 1626–1627): for `1 ≤ j` and `1 ≤ j'`,
`PolyReducible (rootsOfUnitySet k j') (rootsOfUnitySet k j) ↔ j ∣ j'`. -/
theorem polyReducible_rootsOfUnitySet_iff_dvd {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {j j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j') :
    PolyReducible (rootsOfUnitySet k j') (rootsOfUnitySet k j) ↔ j ∣ j' := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · rcases eq_or_lt_of_le hj with rfl | hj2
    · exact one_dvd j'
    · classical
      have hAj' := rootsOfUnitySet_mem_finSubsetSet (k := k) hj'
      have hBj := rootsOfUnitySet_mem_finSubsetSet (k := k) hj
      have h1A : (1 : k) ∈ rootsOfUnitySet k j' := by simp
      have hP0 : P.natDegree ≠ 0 := fun h0 ↦ by
        have h1pre : (1 : k) ∈ P.eval ⁻¹' rootsOfUnitySet k j := hP ▸ h1A
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hP h1pre
        have hc : P.coeff 0 ∈ rootsOfUnitySet k j := by simpa using h1pre
        have huniv : rootsOfUnitySet k j' = Set.univ := by rw [hP]; ext x; simp [hc]
        exact Set.infinite_univ (huniv ▸ hAj'.1)
      have hsurj : Function.Surjective P.eval := surjective_eval_of_natDegree_ne_zero hP0
      have himg : P.eval '' rootsOfUnitySet k j' = rootsOfUnitySet k j := by
        rw [hP, hsurj.image_preimage]
      have hj_le : j ≤ j' := by
        calc
          j = (rootsOfUnitySet k j).ncard := hBj.2.symm
          _ = (P.eval '' rootsOfUnitySet k j').ncard := by rw [himg]
          _ ≤ (rootsOfUnitySet k j').ncard := Set.ncard_image_le hAj'.1
          _ = j' := hAj'.2
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · exact dvd_rfl
      · set γ := P.natDegree
        have hγ_ne1 : γ ≠ 1 := fun h1 ↦ by
          have hinj : Function.Injective P.eval := by
            rw [Polynomial.eq_X_add_C_of_natDegree_le_one h1.le]
            have hc1 : P.coeff 1 ≠ 0 := by
              rw [← h1, Polynomial.coeff_natDegree]
              exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt
                (by omega : 0 < P.natDegree))
            intro x y hxy
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X] at hxy
            exact mul_left_cancel₀ hc1 (add_right_cancel hxy)
          have heq_card : j = j' := by
            rw [← hBj.2, ← himg, Set.ncard_image_of_injective _ hinj, hAj'.2]
          omega
        have hγ_ge2 : 2 ≤ γ := by omega
        have hderiv_ne0 : ∀ z ∈ rootsOfUnitySet k j', P.derivative.eval z ≠ 0 := by
          intro z hz hdz
          have h1ltB : 1 < (rootsOfUnitySet k j).encard := by
            rw [← hBj.1.cast_ncard_eq, hBj.2]; exact_mod_cast hj2
          obtain ⟨u₁, u₂, hu₁, hu₂, hune⟩ := Set.one_lt_encard_iff.mp h1ltB
          obtain ⟨b', hb'B, hb'_ne⟩ : ∃ b' ∈ rootsOfUnitySet k j, P.eval z ≠ b' := by
            by_cases h : P.eval z = u₁
            · exact ⟨u₂, hu₂, h ▸ hune⟩
            · exact ⟨u₁, hu₁, h⟩
          let R : Polynomial k := P - Polynomial.C b'
          have hR_deg : R.natDegree = γ := Polynomial.natDegree_sub_C
          have hR_ne0 : R ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < R.natDegree)
          have hR_card : R.roots.card = γ :=
            (IsAlgClosed.card_roots_eq_natDegree (p := R)).trans hR_deg
          have hR_roots_ne : R.roots ≠ 0 := fun h0 ↦ by
            rw [h0, Multiset.card_zero] at hR_card; omega
          have hR_root_mem : ∀ w ∈ R.roots, w ^ j' = 1 := fun w hw ↦ by
            have hev : P.eval w = b' := sub_eq_zero.mp
              (by simpa [R, Polynomial.IsRoot.def] using Polynomial.isRoot_of_mem_roots hw)
            change w ∈ rootsOfUnitySet k j'; rw [hP]; simpa [hev] using hb'B
          have hR_ne_z : ∀ w ∈ R.roots, z ≠ w := fun w hw hzw ↦ by
            have hev : P.eval w = b' := sub_eq_zero.mp
              (by simpa [R, Polynomial.IsRoot.def] using Polynomial.isRoot_of_mem_roots hw)
            exact hb'_ne ((congrArg P.eval hzw).trans hev)
          have hR_split := (IsAlgClosed.splits R).eq_prod_roots
          have hR_der0 : R.derivative.eval z = 0 := by simpa [R] using hdz
          rw [hR_split, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
            eval_derivative_prod_X_sub_C _ z hR_ne_z] at hR_der0
          have hprod_ne0 : (R.roots.map (fun w ↦ z - w)).prod ≠ 0 :=
            Multiset.prod_ne_zero fun h0 ↦ by
              obtain ⟨w, hw, hw0⟩ := Multiset.mem_map.mp h0
              exact hR_ne_z w hw (sub_eq_zero.mp hw0)
          have hsum0 : (R.roots.map (fun w ↦ (z - w)⁻¹)).sum = 0 := by
            rcases mul_eq_zero.mp hR_der0 with hlc | hrest
            · exact absurd (Polynomial.leadingCoeff_eq_zero.mp hlc) hR_ne0
            · exact (mul_eq_zero.mp hrest).resolve_left hprod_ne0
          exact sum_inv_sub_ne_zero_of_rootsOfUnity hj' hR_roots_ne hz hR_root_mem hR_ne_z hsum0
        let AF : Finset k := hAj'.1.toFinset
        let BF : Finset k := hBj.1.toFinset
        have hAF_card : AF.card = j' := by rw [← Set.ncard_eq_toFinset_card _ hAj'.1, hAj'.2]
        have hBF_card : BF.card = j := by rw [← Set.ncard_eq_toFinset_card _ hBj.1, hBj.2]
        have hmaps : ∀ a ∈ AF, P.eval a ∈ BF := fun a ha ↦
          hBj.1.mem_toFinset.mpr (by have haA := hAj'.1.mem_toFinset.mp ha; rwa [hP] at haA)
        have hfib_eq : ∀ b ∈ BF, (AF.filter (fun a ↦ P.eval a = b)).card = γ := fun b hbBF ↦ by
          have hbB : b ∈ rootsOfUnitySet k j := hBj.1.mem_toFinset.mp hbBF
          let Q : Polynomial k := P - Polynomial.C b
          have hQ_deg : Q.natDegree = γ := Polynomial.natDegree_sub_C
          have hQ_ne0 : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < Q.natDegree)
          have hQ_nodup : Q.roots.Nodup := by
            rw [Multiset.nodup_iff_count_le_one]; intro z; by_contra hgt1
            have h2 : 2 ≤ Q.rootMultiplicity z := by rw [← Polynomial.count_roots]; omega
            obtain ⟨S, hS⟩ := dvd_trans (pow_dvd_pow _ h2) (Polynomial.pow_rootMultiplicity_dvd Q z)
            have hz_mem : z ∈ Q.roots := Multiset.count_pos.mp (by omega)
            have hz_ev : P.eval z = b := sub_eq_zero.mp
              (by simpa [Q, Polynomial.IsRoot.def] using Polynomial.isRoot_of_mem_roots hz_mem)
            have hzA : z ∈ rootsOfUnitySet k j' := by rw [hP]; simpa [hz_ev] using hbB
            have hQ_der0 : Q.derivative.eval z = 0 := by
              rw [hS]; simp [sq, Polynomial.derivative_mul]
            exact hderiv_ne0 z hzA (by simpa [Q] using hQ_der0)
          have hfin_eq : AF.filter (fun a ↦ P.eval a = b) = Q.roots.toFinset := by
            ext x
            simp only [Finset.mem_filter, AF, Set.Finite.mem_toFinset, Multiset.mem_toFinset,
              Polynomial.mem_roots hQ_ne0, Polynomial.IsRoot.def, Q, Polynomial.eval_sub,
              Polynomial.eval_C, sub_eq_zero]
            exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨by rw [hP]; simpa [hx] using hbB, hx⟩⟩
          rw [hfin_eq, Multiset.toFinset_card_of_nodup hQ_nodup,
            IsAlgClosed.card_roots_eq_natDegree, hQ_deg]
        refine ⟨γ, ?_⟩
        calc
          j' = AF.card := hAF_card.symm
          _ = ∑ b ∈ BF, (AF.filter (fun a ↦ P.eval a = b)).card :=
                Finset.card_eq_sum_card_fiberwise hmaps
          _ = ∑ _b ∈ BF, γ := Finset.sum_congr rfl hfib_eq
          _ = j * γ := by rw [Finset.sum_const, hBF_card, smul_eq_mul]
  · refine ⟨Polynomial.X ^ d, ?_⟩
    ext x
    simp only [mem_rootsOfUnitySet_iff, Set.mem_preimage, Polynomial.eval_pow, Polynomial.eval_X,
      ← pow_mul, mul_comm d j, ← hd]

/-- On the sublattice $\mathcal{R}$ of sets of roots of unity, polynomial reducibility `≤_p`
coincides with reverse inclusion `⊇` (Section 2.5, line 1627). -/
theorem polyReducible_rootsOfUnitySet_iff_subset {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {j j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j') :
    PolyReducible (rootsOfUnitySet k j') (rootsOfUnitySet k j) ↔
      rootsOfUnitySet k j ⊆ rootsOfUnitySet k j' := by
  rw [polyReducible_rootsOfUnitySet_iff_dvd hj hj']
  refine ⟨fun ⟨d, hd⟩ x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [mem_rootsOfUnitySet_iff] at hx ⊢
    rw [hd, pow_mul, hx, one_pow]
  · have : NeZero j := ⟨by omega⟩
    have : NeZero (j : k) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
    obtain ⟨ζ, hζ⟩ := (IsSepClosed.hasEnoughRootsOfUnity k j).prim
    exact hζ.dvd_of_pow_eq_one j' (hsub hζ.pow_eq_one)

/-- Existence of `≤_p`-incomparable non-empty finite sets having a non-empty finite common lower
bound (Section 2.5, lines 1620–1625, answering the existential instance after Question
`\label{05092022}`). -/
theorem exists_incomparable_finSubsetSet_with_common_lower_bound (k : Type*) [Field k]
    [IsAlgClosed k] [CharZero k] :
    ∃ A B B' : Set k,
      A.Nonempty ∧ A.Finite ∧ B.Nonempty ∧ B.Finite ∧ B'.Nonempty ∧ B'.Finite ∧
      ¬ PolyReducible B B' ∧ ¬ PolyReducible B' B ∧
      PolyReducible A B ∧ PolyReducible A B' := by
  refine ⟨rootsOfUnitySet k 6, rootsOfUnitySet k 2, rootsOfUnitySet k 3,
    ⟨1, by simp⟩, (rootsOfUnitySet_mem_finSubsetSet (by decide)).1,
    ⟨1, by simp⟩, (rootsOfUnitySet_mem_finSubsetSet (by decide)).1,
    ⟨1, by simp⟩, (rootsOfUnitySet_mem_finSubsetSet (by decide)).1,
    by rw [polyReducible_rootsOfUnitySet_iff_dvd (by decide) (by decide)]; decide,
    by rw [polyReducible_rootsOfUnitySet_iff_dvd (by decide) (by decide)]; decide,
    by rw [polyReducible_rootsOfUnitySet_iff_dvd (by decide) (by decide)]; decide,
    by rw [polyReducible_rootsOfUnitySet_iff_dvd (by decide) (by decide)]; decide⟩

end RootsOfUnitySublattice

end Papers.arxiv_2301_12771
