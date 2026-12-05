module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. G. Styrt, "Groups $\Gamma_n^4$:
   algebraic properties", arXiv:2309.17317, https://arxiv.org/abs/2309.17317v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2309_17317.QuotientCommutativity
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.ExponentPrime

/-!
# Main Results for $\Gamma_n^4$ ($n \ge 7$): Theorem 1 and Corollary 1

This module establishes the main results of O. G. Styrt, *Groups $\Gamma_n^4$: algebraic
properties* (`arXiv:2309.17317`):

* elementary abelian 2-group structure of $(\Gamma_n^4)'$ and $\Gamma_n^4 / (\Gamma_n^4)'$
  for $n \ge 7$, yielding Theorem `\ref{main}`;
* nilpotency, finiteness, $2$-group property, $[\Gamma_n^4, (\Gamma_n^4)'] = \{e\}$, and
  $a^4 = e$ for all $a \in \Gamma_n^4$ ($n \ge 7$), yielding Corollary `\ref{submain}`;
* non-triviality (non-vacuity) of $\Gamma_n^4$ and $\Gamma_n^4 / (\Gamma_n^4)'$ for $n \ge 4$
  (and in particular $n = 7$) via an explicit homomorphism $\Gamma_n^4 \to \mathbb{Z}_2$.

## Main declarations

* `Papers.arxiv_2309_17317.exists_mulEquiv_commutator`:
  $(\Gamma_n^4)' \cong (\mathbb{Z}_2)^p$ with $p \le \binom{n}{3}$ ($n \ge 7$).
* `Papers.arxiv_2309_17317.exists_mulEquiv_quotient_commutator`:
  $\Gamma_n^4 / (\Gamma_n^4)' \cong (\mathbb{Z}_2)^q$ with $q \le 3\binom{n}{4}$ ($n \ge 7$).
* `Papers.arxiv_2309_17317.commutator_le_center_and_elemAbelian`: Theorem `\ref{main}`.
* `Papers.arxiv_2309_17317.gamma4_isNilpotent`, `Papers.arxiv_2309_17317.gamma4_finite`,
  `Papers.arxiv_2309_17317.gamma4_isPGroup`,
  `Papers.arxiv_2309_17317.commutator_top_commutator_eq_bot`,
  `Papers.arxiv_2309_17317.gamma4_pow_four_eq_one`, and
  `Papers.arxiv_2309_17317.gamma4_nilpotent_finite_twoGroup`: Corollary `\ref{submain}`.
* `Papers.arxiv_2309_17317.nontrivial_gamma4_of_four_le`: non-triviality of $\Gamma_n^4$ for
  $n \ge 4$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.17317`), Section 1
lines 305--318 and Section 2 lines 392--393, 423--428.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_17317

open scoped IsMulCommutative commutatorElement

/-! ### 1. Elementary Abelian 2-Group Helper -/

private lemma finite_closure_of_finset_involution {G : Type*} [Group G] [IsMulCommutative G]
    (T : Finset G) (hsq : ∀ x ∈ T, x * x = 1) :
    Finite ↥(Subgroup.closure (T : Set G)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Subgroup.closure_empty]
    infer_instance
  | @insert a T ha ih =>
    have ha_sq : a * a = 1 := hsq a (Finset.mem_insert_self a T)
    have hT_sq : ∀ x ∈ T, x * x = 1 := fun x hx ↦ hsq x (Finset.mem_insert_of_mem hx)
    have hfinT : Finite ↥(Subgroup.closure (T : Set G)) := ih hT_sq
    have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha_sq
    let ψ : Bool × ↥(Subgroup.closure (T : Set G)) →
        ↥(Subgroup.closure ((insert a T : Finset G) : Set G)) :=
      fun ⟨b, y⟩ ↦
        ⟨(if b then a else 1) * y.1, mul_mem
          (by cases b <;> [exact one_mem _; exact Subgroup.subset_closure (by simp)])
          (Subgroup.closure_mono (by simp) y.2)⟩
    have hcomm (x y : G) : x * y = y * x := (Commute.all x y).eq
    have hsub : ∀ z ∈ Subgroup.closure (insert a (T : Set G)),
        ∃ (b : Bool) (y : ↥(Subgroup.closure (T : Set G))),
          (if b then a else 1) * y.1 = z := by
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hxT
        · exact ⟨true, 1, by simp⟩
        · exact ⟨false, ⟨x, Subgroup.subset_closure hxT⟩, by simp⟩
      | one => exact ⟨false, 1, by simp⟩
      | mul z₁ z₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨b₁, y₁, hy₁⟩
        rcases ih₂ with ⟨b₂, y₂, hy₂⟩
        refine ⟨Bool.xor b₁ b₂, y₁ * y₂, ?_⟩
        calc
          (if Bool.xor b₁ b₂ then a else 1) * (y₁ * y₂).1
              = ((if b₁ then a else 1) * (if b₂ then a else 1)) * (y₁.1 * y₂.1) := by
                cases b₁ <;> cases b₂ <;> simp [ha_sq]
          _ = ((if b₁ then a else 1) * y₁.1) * ((if b₂ then a else 1) * y₂.1) := by
                rw [mul_assoc, ← mul_assoc (if b₂ then a else 1) y₁.1 y₂.1,
                  ← hcomm y₁.1 (if b₂ then a else 1), mul_assoc, ← mul_assoc]
          _ = z₁ * z₂ := by rw [hy₁, hy₂]
      | inv z _ ih =>
        rcases ih with ⟨b, y, hy⟩
        refine ⟨b, y⁻¹, ?_⟩
        have hinv : (if b then a else 1)⁻¹ = (if b then a else 1) := by
          cases b <;> simp [ha_inv]
        calc
          (if b then a else 1) * (y⁻¹).1
              = y.1⁻¹ * (if b then a else 1)⁻¹ := by rw [hinv, hcomm, Subgroup.coe_inv]
          _ = ((if b then a else 1) * y.1)⁻¹ := (mul_inv_rev _ _).symm
          _ = z⁻¹ := congrArg Inv.inv hy
    refine Finite.of_surjective ψ ?_
    rintro ⟨z, hz⟩
    rw [Finset.coe_insert] at hz
    obtain ⟨b, y, hy⟩ := hsub z hz
    exact ⟨⟨b, y⟩, Subtype.ext hy⟩

private lemma finite_and_nonempty_mulEquiv_zmod2_of_finset_involution_gen
    {G : Type*} [Group G] [IsMulCommutative G] {m : ℕ}
    (S₀ : Finset G) (hm : S₀.card ≤ m)
    (hgen : Subgroup.closure (S₀ : Set G) = ⊤)
    (hsq : ∀ x ∈ S₀, x * x = 1) :
    ∃ r ≤ m, Nonempty (G ≃* (Fin r → Multiplicative (ZMod 2))) := by
  have hfin_cl : Finite ↥(Subgroup.closure (S₀ : Set G)) :=
    finite_closure_of_finset_involution S₀ hsq
  have hfin_top : Finite ↥(⊤ : Subgroup G) := hgen ▸ hfin_cl
  have hfin_G : Finite G := Finite.of_equiv ↥(⊤ : Subgroup G) Subgroup.topEquiv.toEquiv
  have hexp : Monoid.exponent G ∣ 2 := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro g
    have hg : g ∈ Subgroup.closure (S₀ : Set G) := hgen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx => rw [sq, hsq x hx]
    | one => simp
    | mul x y _ _ ihx ihy =>
      rw [(Commute.all x y).mul_pow, ihx, ihy, one_mul]
    | inv x _ ihx => rw [inv_pow, ihx, inv_one]
  obtain ⟨B, hBsub, hBcl, hcard_cl⟩ :=
    TauCeti.exists_finset_subset_closure_eq_natCard_eq_pow Nat.prime_two hexp (S₀ : Set G)
  have hB_le : B.card ≤ m := (Finset.card_le_card (Finset.coe_subset.mp hBsub)).trans hm
  have hcard_G : Nat.card G = 2 ^ B.card := by
    rw [← hcard_cl, hgen]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv.symm
  obtain ⟨e⟩ :=
    TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow Nat.prime_two hexp hcard_G
  exact ⟨B.card, hB_le, ⟨e.trans (MulEquiv.funMultiplicative (Fin B.card) (ZMod 2))⟩⟩

/-! ### 2. Structure of $(\Gamma_n^4)'$, $\Gamma_n^4 / (\Gamma_n^4)'$, and Theorem 1 -/

/-- For `n ≥ 7`, the central subgroup `centralCommSubgroup n _` is commutative. -/
theorem isMulCommutative_centralCommSubgroup {n : ℕ} (hn : 7 ≤ n) :
    IsMulCommutative ↥(centralCommSubgroup n (by omega : 6 ≤ n)) := by
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩⟩
  have hzx : x ∈ Subgroup.center (Gamma4 n) := centralCommSubgroup_le_center hn hx
  exact (Subgroup.mem_center_iff.mp hzx y).symm

/-- For `n ≥ 7`, `centralCommSubgroup n _` is isomorphic to `(Fin p → Multiplicative (ZMod 2))`
for some `p ≤ n.choose 3`. -/
theorem exists_mulEquiv_centralCommSubgroup {n : ℕ} (hn : 7 ≤ n) :
    ∃ p ≤ n.choose 3,
      Nonempty (↥(centralCommSubgroup n (by omega : 6 ≤ n)) ≃*
        (Fin p → Multiplicative (ZMod 2))) := by
  have hcomm : IsMulCommutative ↥(centralCommSubgroup n (by omega : 6 ≤ n)) :=
    isMulCommutative_centralCommSubgroup hn
  obtain ⟨S_H, hcard, hgen, hsq⟩ := exists_finset_centralCommSubgroup_card_le hn
  exact finite_and_nonempty_mulEquiv_zmod2_of_finset_involution_gen S_H hcard hgen hsq

/-- For `n ≥ 7`, the derived subgroup `(Γ_n^4)'` is commutative. -/
theorem isMulCommutative_commutator {n : ℕ} (hn : 7 ≤ n) :
    IsMulCommutative ↥(_root_.commutator (Gamma4 n)) := by
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩⟩
  have hzx : x ∈ Subgroup.center (Gamma4 n) := commutator_le_center hn hx
  exact (Subgroup.mem_center_iff.mp hzx y).symm

/-- For `n ≥ 7`, `(Γ_n^4)' ≃* (Fin p → Multiplicative (ZMod 2))` for some `p ≤ n.choose 3`. -/
theorem exists_mulEquiv_commutator {n : ℕ} (hn : 7 ≤ n) :
    ∃ p ≤ n.choose 3,
      Nonempty (↥(_root_.commutator (Gamma4 n)) ≃* (Fin p → Multiplicative (ZMod 2))) := by
  obtain ⟨p, hp, ⟨e⟩⟩ := exists_mulEquiv_centralCommSubgroup hn
  let e_sub : ↥(_root_.commutator (Gamma4 n)) ≃*
      ↥(centralCommSubgroup n (by omega : 6 ≤ n)) :=
    MulEquiv.subgroupCongr (commutator_eq_centralCommSubgroup hn)
  exact ⟨p, hp, ⟨e_sub.trans e⟩⟩

/-- For `n ≥ 7`, `Γ_n^4 ⧸ (Γ_n^4)' ≃* (Fin q → Multiplicative (ZMod 2))` for some
`q ≤ 3 * n.choose 4`. -/
theorem exists_mulEquiv_quotient_commutator {n : ℕ} (hn : 7 ≤ n) :
    ∃ q ≤ 3 * n.choose 4,
      Nonempty ((Gamma4 n ⧸ _root_.commutator (Gamma4 n)) ≃*
        (Fin q → Multiplicative (ZMod 2))) := by
  have _ : Fact (7 ≤ n) := ⟨hn⟩
  have hcomm : IsMulCommutative (Gamma4 n ⧸ _root_.commutator (Gamma4 n)) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  obtain ⟨B, hcard, hgen, hsq⟩ := exists_finset_quotCommutator_card_le n
  exact finite_and_nonempty_mulEquiv_zmod2_of_finset_involution_gen B hcard hgen hsq

/-- For `n ≥ 7`, the derived subgroup `(Γ_n^4)'` is central, `(Γ_n^4)' ≅ (ℤ_2)^p` with
`p ≤ n.choose 3`, and `Γ_n^4 / (Γ_n^4)' ≅ (ℤ_2)^q` with `q ≤ 3 * n.choose 4`. -/
theorem commutator_le_center_and_elemAbelian {n : ℕ} (hn : 7 ≤ n) :
    _root_.commutator (Gamma4 n) ≤ Subgroup.center (Gamma4 n) ∧
      (∃ p ≤ n.choose 3,
        Nonempty (↥(_root_.commutator (Gamma4 n)) ≃* (Fin p → Multiplicative (ZMod 2)))) ∧
      (∃ q ≤ 3 * n.choose 4,
        Nonempty ((Gamma4 n ⧸ _root_.commutator (Gamma4 n)) ≃*
          (Fin q → Multiplicative (ZMod 2)))) :=
  ⟨commutator_le_center hn, exists_mulEquiv_commutator hn, exists_mulEquiv_quotient_commutator hn⟩

/-! ### 3. Corollary 1: Nilpotency, Finite $2$-Group Property, and $4$-Torsion -/

/-- For `n ≥ 7`, `Γ_n^4` is finite. -/
theorem gamma4_finite {n : ℕ} (hn : 7 ≤ n) : Finite (Gamma4 n) := by
  obtain ⟨p, _, ⟨e₁⟩⟩ := exists_mulEquiv_commutator hn
  obtain ⟨q, _, ⟨e₂⟩⟩ := exists_mulEquiv_quotient_commutator hn
  have _ : Finite ↥(_root_.commutator (Gamma4 n)) := Finite.of_equiv _ e₁.toEquiv.symm
  have _ : Finite (Gamma4 n ⧸ _root_.commutator (Gamma4 n)) := Finite.of_equiv _ e₂.toEquiv.symm
  exact Finite.of_subgroup_quotient (_root_.commutator (Gamma4 n))

/-- For `n ≥ 7`, `Γ_n^4` is a finite `2`-group (`IsPGroup 2 (Gamma4 n)`). -/
theorem gamma4_isPGroup {n : ℕ} (hn : 7 ≤ n) : IsPGroup 2 (Gamma4 n) := by
  obtain ⟨p, _, ⟨e₁⟩⟩ := exists_mulEquiv_commutator hn
  obtain ⟨q, _, ⟨e₂⟩⟩ := exists_mulEquiv_quotient_commutator hn
  have hcard1 : Nat.card ↥(_root_.commutator (Gamma4 n)) = 2 ^ p := by
    rw [Nat.card_congr e₁.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, Nat.card_eq_fintype_card.symm, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hcard2 : Nat.card (Gamma4 n ⧸ _root_.commutator (Gamma4 n)) = 2 ^ q := by
    rw [Nat.card_congr e₂.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, Nat.card_eq_fintype_card.symm, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hmul := Subgroup.card_mul_index (_root_.commutator (Gamma4 n))
  rw [Subgroup.index_eq_card, hcard1, hcard2, ← pow_add] at hmul
  exact IsPGroup.of_card hmul.symm

/-- For `n ≥ 7`, `Γ_n^4` is nilpotent. -/
theorem gamma4_isNilpotent {n : ℕ} (hn : 7 ≤ n) : Group.IsNilpotent (Gamma4 n) := by
  have hfin : Finite (Gamma4 n) := gamma4_finite hn
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (gamma4_isPGroup hn).isNilpotent

/-- For `n ≥ 7`, the commutator subgroup `⁅(⊤ : Subgroup (Gamma4 n)), (Γ_n^4)'⁆` is trivial. -/
theorem commutator_top_commutator_eq_bot {n : ℕ} (hn : 7 ≤ n) :
    ⁅(⊤ : Subgroup (Gamma4 n)), _root_.commutator (Gamma4 n)⁆ = ⊥ := by
  rw [← le_bot_iff, Subgroup.commutator_le]
  intro x _ y hy
  have hy_center : y ∈ Subgroup.center (Gamma4 n) := commutator_le_center hn hy
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
  exact Subgroup.mem_center_iff.mp hy_center x

/-- For `n ≥ 7`, every element `a : Gamma4 n` satisfies `a ^ 4 = 1`. -/
theorem gamma4_pow_four_eq_one {n : ℕ} (hn : 7 ≤ n) (a : Gamma4 n) : a ^ 4 = 1 := by
  obtain ⟨p, _, ⟨e₁⟩⟩ := exists_mulEquiv_commutator hn
  obtain ⟨q, _, ⟨e₂⟩⟩ := exists_mulEquiv_quotient_commutator hn
  let π : Gamma4 n →* Gamma4 n ⧸ _root_.commutator (Gamma4 n) :=
    QuotientGroup.mk' (_root_.commutator (Gamma4 n))
  have hsq_quot : π (a ^ 2) = 1 := by
    rw [map_pow]
    apply e₂.injective
    ext i
    simp only [map_pow, map_one, Pi.pow_apply, Pi.one_apply]
    have h2 : (e₂ (π a) i) ^ 2 = 1 := by
      have hx : Multiplicative.toAdd (e₂ (π a) i) + Multiplicative.toAdd (e₂ (π a) i) = 0 :=
        CharTwo.add_self_eq_zero _
      simpa [sq, ← toAdd_mul] using congrArg Multiplicative.ofAdd hx
    exact h2
  have ha2_mem : a ^ 2 ∈ _root_.commutator (Gamma4 n) := by
    rwa [← QuotientGroup.ker_mk' (_root_.commutator (Gamma4 n)), MonoidHom.mem_ker]
  have hsq_comm : (⟨a ^ 2, ha2_mem⟩ : ↥(_root_.commutator (Gamma4 n))) ^ 2 = 1 := by
    apply e₁.injective
    ext i
    simp only [map_pow, map_one, Pi.pow_apply, Pi.one_apply]
    have h2 : (e₁ ⟨a ^ 2, ha2_mem⟩ i) ^ 2 = 1 := by
      have hx : Multiplicative.toAdd (e₁ ⟨a ^ 2, ha2_mem⟩ i) +
          Multiplicative.toAdd (e₁ ⟨a ^ 2, ha2_mem⟩ i) = 0 :=
        CharTwo.add_self_eq_zero _
      simpa [sq, ← toAdd_mul] using congrArg Multiplicative.ofAdd hx
    exact h2
  have ha4 : (a ^ 2) ^ 2 = 1 := congrArg Subtype.val hsq_comm
  simpa only [← pow_mul] using ha4

/-- Bundled structural properties for `n ≥ 7`: `Γ_n^4` is a nilpotent finite `2`-group with
`⁅⊤, (Γ_n^4)'⁆ = ⊥` and `a ^ 4 = 1` for all `a : Gamma4 n`. -/
theorem gamma4_nilpotent_finite_twoGroup {n : ℕ} (hn : 7 ≤ n) :
    Group.IsNilpotent (Gamma4 n) ∧
      Finite (Gamma4 n) ∧
      IsPGroup 2 (Gamma4 n) ∧
      ⁅(⊤ : Subgroup (Gamma4 n)), _root_.commutator (Gamma4 n)⁆ = ⊥ ∧
      ∀ a : Gamma4 n, a ^ 4 = 1 :=
  ⟨gamma4_isNilpotent hn, gamma4_finite hn, gamma4_isPGroup hn,
    commutator_top_commutator_eq_bot hn, gamma4_pow_four_eq_one hn⟩

/-! ### 4. Non-Triviality (Non-Vacuity) for $n \ge 4$ -/

private def pairParity {n : ℕ} (hn : 4 ≤ n) (a b : Fin n) : ZMod 2 :=
  if ({a, b} : Finset (Fin n)) = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) then 1 else 0

private lemma pairParity_comm {n : ℕ} (hn : 4 ≤ n) (a b : Fin n) :
    pairParity hn a b = pairParity hn b a := by
  simp only [pairParity, Finset.pair_comm a b]

private def genParity {n : ℕ} (hn : 4 ≤ n) (g : Gamma4Gen n) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (pairParity hn g.i g.k + pairParity hn g.j g.l)

private def parityHom {n : ℕ} (hn : 4 ≤ n) : Gamma4 n →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := genParity hn) fun r hr ↦ by
    rw [gamma4RelSet_def] at hr
    cases hr with
    | inv g =>
      simp only [map_mul, FreeGroup.lift_apply_of, genParity, ← ofAdd_add,
        CharTwo.add_self_eq_zero, ofAdd_zero]
    | comm g₁ g₂ _ =>
      rw [map_commutatorElement, (Commute.all _ _).commutator_eq]
    | symm_left g =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, genParity,
        Gamma4Gen.swapLeft_i, Gamma4Gen.swapLeft_j, Gamma4Gen.swapLeft_k, Gamma4Gen.swapLeft_l,
        pairParity_comm hn g.k g.i, mul_inv_cancel]
    | symm_right g =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, genParity,
        Gamma4Gen.swapRight_i, Gamma4Gen.swapRight_j, Gamma4Gen.swapRight_k, Gamma4Gen.swapRight_l,
        pairParity_comm hn g.l g.j, mul_inv_cancel]
    | symm_swap g =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, genParity,
        Gamma4Gen.swapPairs_i, Gamma4Gen.swapPairs_j, Gamma4Gen.swapPairs_k, Gamma4Gen.swapPairs_l,
        add_comm (pairParity hn g.j g.l) (pairParity hn g.i g.k), mul_inv_cancel]
    | pent i j k l m _ _ _ _ _ _ _ _ _ _ =>
      simp only [map_mul, FreeGroup.lift_apply_of, genParity, ← ofAdd_add]
      have hsum :
          (pairParity hn i k + pairParity hn j l) +
            (pairParity hn i l + pairParity hn j m) +
            (pairParity hn j l + pairParity hn k m) +
            (pairParity hn i k + pairParity hn j m) +
            (pairParity hn i l + pairParity hn k m) =
          (2 : ZMod 2) * (pairParity hn i k + pairParity hn j l + pairParity hn i l +
            pairParity hn j m + pairParity hn k m) := by ring
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [hsum, h2, zero_mul, ofAdd_zero]

/-- For `n ≥ 4`, the group `Γ_n^4` is non-trivial (`Nontrivial (Gamma4 n)`), and so is its
abelianization `Γ_n^4 ⧸ (Γ_n^4)'`. -/
theorem nontrivial_gamma4_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    Nontrivial (Gamma4 n) ∧ Nontrivial (Gamma4 n ⧸ _root_.commutator (Gamma4 n)) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨2, by omega⟩
  let k₀ : Fin n := ⟨1, by omega⟩
  let l₀ : Fin n := ⟨3, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  have hik : i₀ ≠ k₀ := by simp [i₀, k₀, Fin.ext_iff]
  have hil : i₀ ≠ l₀ := by simp [i₀, l₀, Fin.ext_iff]
  have hjk : j₀ ≠ k₀ := by simp [j₀, k₀, Fin.ext_iff]
  have hjl : j₀ ≠ l₀ := by simp [j₀, l₀, Fin.ext_iff]
  have hkl : k₀ ≠ l₀ := by simp [k₀, l₀, Fin.ext_iff]
  let g₀ : Gamma4Gen n := ⟨i₀, j₀, k₀, l₀, hij, hik, hil, hjk, hjl, hkl⟩
  have hparity : parityHom hn (PresentedGroup.of g₀) = Multiplicative.ofAdd (1 : ZMod 2) := by
    dsimp only [parityHom]
    rw [PresentedGroup.toGroup.of]
    dsimp only [genParity, g₀]
    have h1 : ({i₀, k₀} : Finset (Fin n)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := rfl
    have h2 : ({j₀, l₀} : Finset (Fin n)) ≠ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      intro heq
      have hmem : j₀ ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, j₀, Fin.ext_iff] at hmem
      omega
    simp only [pairParity, h1, h2, ↓reduceIte, add_zero]
  have hne : (PresentedGroup.of g₀ : Gamma4 n) ≠ 1 := by
    intro h1
    have h' : Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd (0 : ZMod 2) := by
      rw [← hparity, h1, MonoidHom.map_one, ← ofAdd_zero]
    exact absurd (Multiplicative.ofAdd.injective h') (by decide)
  have hquot_ne : QuotientGroup.mk' (_root_.commutator (Gamma4 n)) (PresentedGroup.of g₀) ≠ 1 := by
    intro hq
    have hmem : PresentedGroup.of g₀ ∈ _root_.commutator (Gamma4 n) := by
      rwa [← QuotientGroup.ker_mk' (_root_.commutator (Gamma4 n)), MonoidHom.mem_ker]
    have hkill : parityHom hn (PresentedGroup.of g₀) = 1 := by
      have hle : _root_.commutator (Gamma4 n) ≤ (parityHom hn).ker := by
        rw [_root_.commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        change parityHom hn ⁅a, b⁆ = 1
        rw [map_commutatorElement, (Commute.all _ _).commutator_eq]
      exact MonoidHom.mem_ker.mp (hle hmem)
    have h' : Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd (0 : ZMod 2) := by
      rw [← hparity, hkill, ← ofAdd_zero]
    exact absurd (Multiplicative.ofAdd.injective h') (by decide)
  exact ⟨⟨⟨PresentedGroup.of g₀, 1, hne⟩⟩, ⟨⟨_, 1, hquot_ne⟩⟩⟩

/-- Non-vacuity witness at `n = 7`: `Γ_7^4` satisfies the `7 ≤ n` hypothesis of the main
results and is non-trivial. -/
theorem nontrivial_gamma4_seven :
    7 ≤ 7 ∧ Nontrivial (Gamma4 7) ∧ Nontrivial (Gamma4 7 ⧸ _root_.commutator (Gamma4 7)) :=
  ⟨le_rfl, nontrivial_gamma4_of_four_le (by omega)⟩

end Papers.arxiv_2309_17317
