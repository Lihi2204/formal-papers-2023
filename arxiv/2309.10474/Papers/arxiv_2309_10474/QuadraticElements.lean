module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjing Duan, Lijian An, "On quadratic
   conjecture", arXiv:2309.10474, https://arxiv.org/abs/2309.10474v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.QuadraticOffender
public import Mathlib.GroupTheory.Nilpotent

import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Quadratic Offenders and Quadratic Elements in Finite $p$-Groups

This module formalizes Sections 2 and 3 of Jingjing Duan and Lijian An, *On quadratic conjecture*
(`arXiv:2309.10474v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with the metabelian case of the Quadratic Conjecture derived directly from Theorem 3.5.

## Main results

- `Papers.arxiv_2309_10474.prime_sq_le_card_of_isOffender` and
  `Papers.arxiv_2309_10474.prime_cube_le_card_of_weaklyClosed_isOffender`: Lemma 2.5.
- `Papers.arxiv_2309_10474.isQuadraticSubgroup_closure_commutator` and
  `Papers.arxiv_2309_10474.isQuadraticElem_commutator_of_mem_centralizer`: Lemma 3.1.
- `Papers.arxiv_2309_10474.no_isQuadraticElem_upperCentralSeries_two`,
  `Papers.arxiv_2309_10474.inf_upperCentralSeries_two_eq_bot_and_commutator_eq_bot`,
  `Papers.arxiv_2309_10474.commutator_upperCentralSeries_three_eq_bot`,
  `Papers.arxiv_2309_10474.upperCentralSeries_four_le_normalizer`, and
  `Papers.arxiv_2309_10474.commutator_upperCentralSeries_four_le`: Lemma 3.2.
- `Papers.arxiv_2309_10474.not_isFModule_of_nilpotencyClass_le_four` and
  `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_of_nilpotencyClass_le_four`:
  Corollary 3.3.
- `Papers.arxiv_2309_10474.not_isOffender_of_le_normal_abelian` and
  `Papers.arxiv_2309_10474.commutator_derived_ne_bot_of_isOffender`: Theorem 3.4.
- `Papers.arxiv_2309_10474.exists_isQuadraticElem_center_of_normalClosure_eq_sup_abelian`:
  Theorem 3.5.
- `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_of_isMulCommutative_commutator`:
  metabelian case of the Quadratic Conjecture.
-/

public section

namespace Papers.arxiv_2309_10474

open scoped commutatorElement Pointwise

/-! ### Private Group-Theoretic and Representation-Theoretic Helpers -/

section PrivateHelpers

private lemma odd_of_no_center_quadratic {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G]
    [Finite G] [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (hG : IsPGroup p G) {ρ : Representation (ZMod p) G V} (hF : ρ.IsFModule p)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g) : Odd p := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · exfalso
    obtain ⟨g, hg, hq⟩ :=
      (Group.satisfiesQuadraticConjecture_iff 2 G).mp (Group.satisfiesQuadraticConjecture_two hG)
        V ρ hF
    exact hno g hg hq
  · exact hodd

private lemma no_isQuadraticElem_center {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    (hfaith : Function.Injective ρ)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {z : G} (hz : z ∈ Subgroup.center G) : ¬ ρ.IsQuadraticElem z := fun hq ↦
  hno z (Subgroup.mem_ohm_of_pow_eq_one hz (by rw [pow_one]; exact hq.pow_prime_eq_one hfaith)) hq

private lemma not_normal_of_isQuadraticOffender {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G]
    [Finite G] [AddCommGroup V] [Module (ZMod p) V]
    (hG : IsPGroup p G) {ρ : Representation (ZMod p) G V} (hfaith : Function.Injective ρ)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {E : Subgroup G} (hEq : ρ.IsQuadraticOffender p E) : ¬ E.Normal := by
  intro hEnorm
  obtain ⟨hEoff, hEquad⟩ := Representation.isQuadraticOffender_iff.mp hEq
  obtain ⟨_, hEne, _⟩ := Representation.isOffender_iff.mp hEoff
  obtain ⟨z, ⟨hzE, hzZ⟩, hord⟩ := hG.exists_mem_inf_center_orderOf_eq_prime hEne
  have hz1 : z ≠ 1 := fun h ↦ by
    rw [h, orderOf_one] at hord
    exact (Fact.out : p.Prime).ne_one hord.symm
  exact no_isQuadraticElem_center hfaith hno hzZ (hEquad.isQuadraticElem hfaith hzE hz1)

private lemma natCard_subgroup_eq_prime_pow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) (H : Subgroup G) : ∃ k : ℕ, Nat.card ↥H = p ^ k := by
  have := Fintype.ofFinite ↥H
  simpa [Nat.card_eq_fintype_card] using (hG.to_subgroup H).exists_card_eq

private lemma sub_one_mem_subspaceFixed_of_card_eq_prime {p : ℕ} [Fact p.Prime] {G V : Type*}
    [Group G] [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (hG : IsPGroup p G) {ρ : Representation (ZMod p) G V} (hfaith : Function.Injective ρ)
    {E : Subgroup G} (hE : ρ.IsOffender p E) (hcardE : Nat.card ↥E = p) :
    ∀ z ∈ Subgroup.center G, ∀ v : V, (ρ z - 1) v ∈ ρ.subspaceFixed E := by
  obtain ⟨_, hEne, hEcard⟩ := Representation.isOffender_iff.mp hE
  let C : Submodule (ZMod p) V := ρ.subspaceFixed E
  have hC_ne_top : C ≠ ⊤ := by
    intro htop
    have ⟨x, hxE, hx1⟩ : ∃ x ∈ E, x ≠ 1 := by
      by_contra hall; push Not at hall
      exact hEne (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
    have hrx : ρ x = 1 := LinearMap.ext fun v ↦
      (Representation.mem_subspaceFixed_iff ρ E).mp
        (show v ∈ C from htop.symm ▸ Submodule.mem_top) x hxE
    exact hx1 (hfaith (hrx.trans (map_one ρ).symm))
  have : Nontrivial (V ⧸ C) := Submodule.Quotient.nontrivial_iff.mpr hC_ne_top
  have : Finite (V ⧸ C) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective C)
  have hcardV : Nat.card ↥C * Nat.card (V ⧸ C) = Nat.card V := by
    have h := AddSubgroup.card_mul_index C.toAddSubgroup
    rwa [AddSubgroup.index_eq_card] at h
  have hcardQ_pow : Nat.card (V ⧸ C) = p ^ Module.finrank (ZMod p) (V ⧸ C) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hd_pos : 0 < Module.finrank (ZMod p) (V ⧸ C) :=
    Module.finrank_pos (R := ZMod p) (M := V ⧸ C)
  have hcardQ_le : Nat.card (V ⧸ C) ≤ p := by
    have hle : Nat.card ↥C * Nat.card (V ⧸ C) ≤ Nat.card ↥C * p := by
      rw [hcardV, mul_comm]
      exact hcardE ▸ hEcard
    exact Nat.le_of_mul_le_mul_left hle Nat.card_pos
  have hcardQ : Nat.card (V ⧸ C) = p := le_antisymm hcardQ_le <| by
    rw [hcardQ_pow]
    exact le_trans (by rw [pow_one])
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd_pos)
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : V ⧸ C)
  have hsurj : Function.Surjective (fun c : ZMod p ↦ c • q₀) := by
    have hinj : Function.Injective (fun c : ZMod p ↦ c • q₀) := fun c₁ c₂ h ↦ by
      have h0 : (c₁ - c₂) • q₀ = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr h
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hq₀)
    have := Fintype.ofFinite (V ⧸ C)
    have hft : Fintype.card (ZMod p) = Fintype.card (V ⧸ C) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod, hcardQ]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hft⟩ |>.2
  intro z hz
  have hC_inv : ∀ w ∈ C, ρ z w ∈ C := fun w hw ↦ by
    rw [Representation.mem_subspaceFixed_iff]
    intro x hx
    rw [← mul_apply_eq_comp, ← map_mul, Subgroup.mem_center_iff.mp hz x, map_mul,
      mul_apply_eq_comp, (Representation.mem_subspaceFixed_iff ρ E).mp hw x hx]
  let T : Module.End (ZMod p) (V ⧸ C) := Submodule.mapQ C C (ρ z) hC_inv
  obtain ⟨c, hc⟩ := hsurj (T q₀)
  have hc' : T q₀ = c • q₀ := hc.symm
  have hTpow : ∀ n : ℕ, (T ^ n) q₀ = c ^ n • q₀ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, show T q₀ = c • q₀ from hc', smul_smul,
          pow_succ]
  obtain ⟨m, hm⟩ := hG z
  have hTpm : T ^ (p ^ m) = 1 := by
    ext v
    have hpow_mk : ∀ n : ℕ, (T ^ n) (Submodule.Quotient.mk (p := C) v) =
        Submodule.Quotient.mk ((ρ z ^ n) v) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
          rfl
    change (T ^ (p ^ m)) (Submodule.Quotient.mk (p := C) v) =
      (1 : Module.End (ZMod p) (V ⧸ C)) (Submodule.Quotient.mk (p := C) v)
    rw [hpow_mk, ← map_pow, hm, map_one, one_apply_eq_self, one_apply_eq_self]
  have hc1 : c = 1 := by
    have h1 : c ^ (p ^ m) • q₀ = (1 : ZMod p) • q₀ := by
      rw [← hTpow, hTpm, one_apply_eq_self, one_smul]
    rw [ZMod.pow_card_pow c] at h1
    have h0 : (c - 1) • q₀ = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hq₀)
  intro v
  obtain ⟨a, ha⟩ := hsurj (Submodule.Quotient.mk (p := C) v)
  have ha' : Submodule.Quotient.mk (p := C) v = a • q₀ := ha.symm
  have hfix : T (Submodule.Quotient.mk (p := C) v) = Submodule.Quotient.mk v := by
    rw [ha', map_smul, show T q₀ = c • q₀ from hc', hc1, one_smul]
  change Submodule.Quotient.mk (p := C) (ρ z v) = Submodule.Quotient.mk (p := C) v at hfix
  rwa [Submodule.Quotient.eq] at hfix

private lemma mem_subspaceFixed_normalClosure {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (E : Subgroup G) {v : V}
    (hv : ∀ g : G, v ∈ ρ.subspaceFixed (E.map (MulAut.conj g).toMonoidHom)) :
    v ∈ ρ.subspaceFixed (Subgroup.normalClosure (E : Set G)) := by
  let H : Subgroup G :=
    { carrier := {x : G | ∀ g : G, ρ (g * x * g⁻¹) v = v}
      one_mem' := fun g ↦ by simp
      mul_mem' := fun {a b} ha hb g ↦ by
        rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group,
          map_mul, mul_apply_eq_comp, hb g, ha g]
      inv_mem' := fun {a} ha g ↦ by
        have h := congrArg (ρ (g * a⁻¹ * g⁻¹)) (ha g)
        rw [← mul_apply_eq_comp, ← map_mul,
          show g * a⁻¹ * g⁻¹ * (g * a * g⁻¹) = 1 by group, map_one, one_apply_eq_self] at h
        exact h.symm }
  have hH_norm : H.Normal := ⟨fun x hx h g ↦ by
    have := hx (g * h); simpa [mul_assoc] using this⟩
  have hEH : (E : Set G) ⊆ (H : Set G) := fun x hx g ↦
    (Representation.mem_subspaceFixed_iff ρ _).mp (hv g) (g * x * g⁻¹) ⟨x, hx, rfl⟩
  have hle : Subgroup.normalClosure (E : Set G) ≤ H := Subgroup.normalClosure_le_normal hEH
  rw [Representation.mem_subspaceFixed_iff]
  intro x hx
  simpa using hle hx 1

private lemma lt_normalizer_of_ne_top {G : Type*} [Group G] [Group.IsNilpotent G]
    {H : Subgroup G} (hH : H ≠ ⊤) : H < Subgroup.normalizer (H : Set G) := by
  have hne : ∃ n : ℕ, ¬ Subgroup.upperCentralSeries G n ≤ H := by
    obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent G
    exact ⟨n, fun hle ↦ hH (top_le_iff.mp (hn ▸ hle))⟩
  classical
  let k := Nat.find hne
  have hk : ¬ Subgroup.upperCentralSeries G k ≤ H := Nat.find_spec hne
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦
    hk (by rw [h0, Subgroup.upperCentralSeries_zero]; exact bot_le)
  have hk_prev : Subgroup.upperCentralSeries G (k - 1) ≤ H :=
    by_contra fun h ↦ Nat.find_min hne (Nat.sub_lt hk_pos Nat.one_pos) h
  obtain ⟨g, hgZ, hgH⟩ : ∃ g ∈ Subgroup.upperCentralSeries G k, g ∉ H := by
    by_contra hall; push Not at hall; exact hk hall
  refine lt_of_le_of_ne Subgroup.le_normalizer fun heq ↦ hgH ?_
  rw [heq, Subgroup.mem_normalizer_iff]
  intro x
  have hcomm_mem : ∀ y : G, ⁅g, y⁆ ∈ H := fun y ↦ hk_prev <| by
    have hg' : g ∈ Subgroup.upperCentralSeries G ((k - 1) + 1) := by
      rwa [Nat.sub_add_cancel hk_pos]
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp hg' y
  refine ⟨fun hxH ↦ ?_, fun hconj ↦ ?_⟩
  · have hEq : g * x * g⁻¹ = ⁅g, x⁆ * x := by simp [commutatorElement_def, mul_assoc]
    rw [hEq]; exact H.mul_mem (hcomm_mem x) hxH
  · have hEq : x = ⁅g, x⁆⁻¹ * (g * x * g⁻¹) := by simp [commutatorElement_def, mul_assoc]
    rw [hEq]; exact H.mul_mem (H.inv_mem (hcomm_mem x)) hconj

private lemma commutator_le_inf_of_le_normalizer {G : Type*} [Group G] {A B : Subgroup G}
    (hAB : A ≤ Subgroup.normalizer (B : Set G)) (hBA : B ≤ Subgroup.normalizer (A : Set G)) :
    ⁅A, B⁆ ≤ A ⊓ B := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  refine ⟨?_, ?_⟩
  · have h1 : b * a⁻¹ * b⁻¹ ∈ A := (Subgroup.mem_normalizer_iff.mp (hBA hb) a⁻¹).mp (A.inv_mem ha)
    have hEq : ⁅a, b⁆ = a * (b * a⁻¹ * b⁻¹) := by simp [commutatorElement_def, mul_assoc]
    rw [hEq]; exact A.mul_mem ha h1
  · have h1 : a * b * a⁻¹ ∈ B := (Subgroup.mem_normalizer_iff.mp (hAB ha) b).mp hb
    have hEq : ⁅a, b⁆ = (a * b * a⁻¹) * b⁻¹ := by simp [commutatorElement_def, mul_assoc]
    rw [hEq]; exact B.mul_mem h1 (B.inv_mem hb)

private lemma eq_of_le_of_natCard_eq {S α : Type*} [SetLike S α] [Finite α]
    {A B : S} (hle : ∀ ⦃x : α⦄, x ∈ A → x ∈ B) (hcard : Nat.card ↥A = Nat.card ↥B) : A = B :=
  SetLike.coe_injective <| Set.eq_of_subset_of_ncard_le (show (A : Set α) ⊆ B from hle) (by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hcard.ge)

private lemma natCard_conj {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    Nat.card ↥(H.map (MulAut.conj g).toMonoidHom) = Nat.card ↥H :=
  (Nat.card_congr (H.equivMapOfInjective (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).toEquiv).symm

private lemma repr_zpow_of_sq_zero {p : ℕ} {G V : Type*} [Group G] [AddCommGroup V]
    [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) {x : G}
    (hsq : (ρ x - 1) ^ 2 = 0) : ∀ n : ℤ, ρ (x ^ n) = 1 + (n : ZMod p) • (ρ x - 1) := by
  let X : Module.End (ZMod p) V := ρ x - 1
  have hX2 : X * X = 0 := by rwa [← sq]
  have hnat : ∀ k : ℕ, ρ (x ^ k) = 1 + (k : ZMod p) • X := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, map_mul, ih, show ρ x = 1 + X by simp only [X]; abel,
          add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hX2, smul_zero, add_zero,
          Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
  intro n
  cases n with
  | ofNat k => simpa [X] using hnat k
  | negSucc k =>
      let m : ℕ := k + 1
      have hmul : (1 + (m : ZMod p) • X) * (1 + (-(m : ZMod p)) • X) = 1 := by
        rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
          hX2, smul_zero, add_zero, neg_smul]
        abel
      have hinv : ρ (x ^ (-(m : ℤ))) * ρ (x ^ m) = 1 := by
        rw [← map_mul, ← zpow_natCast x m, ← zpow_add, neg_add_cancel, zpow_zero, map_one]
      have hkey := congrArg (· * (1 + (-(m : ZMod p)) • X)) hinv
      rw [one_mul, mul_assoc, hnat m, hmul, mul_one] at hkey
      simpa [Int.negSucc_eq, m, X] using hkey

private lemma subgroup_mul_eq_sup_of_normal {G : Type*} [Group G] (A B : Subgroup G) [B.Normal] :
    ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) :=
  Subgroup.coe_mul_of_left_le_normalizer_right A B
    (fun x _ ↦ Subgroup.mem_normalizer_iff.mpr fun t ↦
      ⟨fun ht ↦ ‹B.Normal›.conj_mem t ht x, fun ht ↦ by
        have h := ‹B.Normal›.conj_mem _ ht x⁻¹; simpa [mul_assoc] using h⟩)

end PrivateHelpers

/-! ### Section 2: Lemma 2.5 -/

section Lemma25

variable {p : ℕ} {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]

/-- **Lemma 2.5 (1)**: if $G$ is a finite $p$-group, $V$ is an $F$-module, and
$\Omega_1(Z(G))$ contains no quadratic element, then every offender $E$ on $V$ satisfies
$|E| \ge p^2$. -/
theorem prime_sq_le_card_of_isOffender [Fact p.Prime] [Finite G] [Finite V]
    (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V) (hF : ρ.IsFModule p)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {E : Subgroup G} (hE : ρ.IsOffender p E) : p ^ 2 ≤ Nat.card ↥E := by
  have hfaith : Function.Injective ρ := (Representation.isFModule_iff.mp hF).1
  obtain ⟨_, hEne, _⟩ := Representation.isOffender_iff.mp hE
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := natCard_subgroup_eq_prime_pow hG E
  have hk_ne0 : k ≠ 0 := fun h0 ↦ hEne <| eq_bot_iff.mpr fun x hx ↦ by
    have h1 : Nat.card ↥E = 1 := by rw [hk, h0, pow_zero]
    have : Subsingleton ↥E := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ↥E) 1))
  have hk1 : k = 1 := by
    by_contra hne1
    have h2le : 2 ≤ k := by omega
    exact hlt.not_ge (hk ▸ Nat.pow_le_pow_right (Fact.out : p.Prime).pos h2le)
  have hcardE : Nat.card ↥E = p := by rw [hk, hk1, pow_one]
  let N : Subgroup G := Subgroup.normalClosure (E : Set G)
  have hN_ne : N ≠ ⊥ := fun hbot ↦ hEne <|
    le_bot_iff.mp (Subgroup.subset_normalClosure.trans hbot.le)
  obtain ⟨z, ⟨hzN, hzZ⟩, hord⟩ := hG.exists_mem_inf_center_orderOf_eq_prime hN_ne
  have hz1 : z ≠ 1 := fun h ↦ by
    rw [h, orderOf_one] at hord
    exact (Fact.out : p.Prime).ne_one hord.symm
  have hz_quad : ρ.IsQuadraticElem z := by
    rw [Representation.isQuadraticElem_iff]
    refine ⟨fun h1 ↦ hz1 (hfaith (h1.trans (map_one ρ).symm)), fun v ↦ ?_⟩
    have hmemN : (ρ z - 1) v ∈ ρ.subspaceFixed N :=
      mem_subspaceFixed_normalClosure ρ E fun g ↦
        sub_one_mem_subspaceFixed_of_card_eq_prime hG hfaith (hE.conj g)
          (by rw [natCard_conj, hcardE]) z hzZ v
    have hfix := (Representation.mem_subspaceFixed_iff ρ N).mp hmemN z hzN
    rw [LinearMap.sub_apply, one_apply_eq_self, hfix, sub_self]
  exact no_isQuadraticElem_center hfaith hno hzZ hz_quad

/-- **Lemma 2.5 (2)**: under the hypotheses of Lemma 2.5, every weakly closed
offender $E$ on $V$ satisfies $|E| \ge p^3$. -/
theorem prime_cube_le_card_of_weaklyClosed_isOffender [Fact p.Prime] [Finite G] [Finite V]
    (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V) (hF : ρ.IsFModule p)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {E : Subgroup G} (hE : ρ.IsOffender p E) (hwc : E.IsWeaklyClosedAbelian) :
    p ^ 3 ≤ Nat.card ↥E := by
  have hfaith : Function.Injective ρ := (Representation.isFModule_iff.mp hF).1
  obtain ⟨hEelem, _, hEcard⟩ := Representation.isOffender_iff.mp hE
  by_contra hlt; push Not at hlt
  have hge2 := prime_sq_le_card_of_isOffender hG ρ hF hno hE
  obtain ⟨k, hk⟩ := natCard_subgroup_eq_prime_pow hG E
  have hk2 : k = 2 := by
    have h2le : 2 ≤ k := by
      by_contra hlt2; push Not at hlt2
      have h1 : p ^ k < p ^ 2 := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hlt2
      exact h1.not_ge (hk ▸ hge2)
    have hlt3 : k < 3 := by
      by_contra hge3; push Not at hge3
      exact hlt.not_ge (hk ▸ Nat.pow_le_pow_right (Fact.out : p.Prime).pos hge3)
    omega
  have hcardE : Nat.card ↥E = p ^ 2 := by rw [hk, hk2]
  have hEq : ρ.IsQuadraticOffender p E :=
    ρ.isQuadraticOffender_of_minimal_offender hE fun K hKE hKoff ↦ by
      have hKlt : Nat.card ↥K < p ^ 2 := hcardE ▸
        lt_of_le_of_ne (Nat.card_le_card_of_injective (Subgroup.inclusion hKE.le)
          (Subgroup.inclusion_injective hKE.le)) fun heq ↦
            hKE.ne (eq_of_le_of_natCard_eq hKE.le heq)
      exact hKlt.not_ge (prime_sq_le_card_of_isOffender hG ρ hF hno hKoff)
  have hEquad : ρ.IsQuadraticSubgroup E := (Representation.isQuadraticOffender_iff.mp hEq).2
  have hE_not_norm : ¬ E.Normal := not_normal_of_isQuadraticOffender hG hfaith hno hEq
  let NE : Subgroup G := Subgroup.normalizer (E : Set G)
  have hNE_ne_top : NE ≠ ⊤ := fun htop ↦ hE_not_norm <| ⟨fun x hx g ↦ by
    have hgNE : g ∈ Subgroup.normalizer (E : Set G) := by change g ∈ NE; rw [htop]; trivial
    exact (Subgroup.mem_normalizer_iff.mp hgNE x).mp hx⟩
  have : Group.IsNilpotent G := hG.isNilpotent
  have hlt_norm := lt_normalizer_of_ne_top hNE_ne_top
  obtain ⟨g, hgNN, hgN⟩ : ∃ g ∈ Subgroup.normalizer (NE : Set G), g ∉ NE := by
    by_contra hall; push Not at hall
    exact hlt_norm.ne (le_antisymm hlt_norm.le hall)
  let Eg : Subgroup G := E.map (MulAut.conj g).toMonoidHom
  have hEg_ne : Eg ≠ E := fun heq ↦ hgN <| by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx ↦ heq ▸ Subgroup.mem_map_of_mem _ hx, fun hgx ↦ ?_⟩
    rcases (heq.symm ▸ hgx : g * x * g⁻¹ ∈ Eg) with ⟨y, hy, hyx⟩
    rwa [← (MulAut.conj g).injective hyx]
  have hEg_norm : Subgroup.normalizer (Eg : Set G) = NE := by
    ext x
    simp only [Subgroup.mem_normalizer_iff, Eg, Subgroup.mem_map]
    have hconj_NE : ∀ y : G, y ∈ NE ↔ g * y * g⁻¹ ∈ NE := fun y ↦
      Subgroup.mem_normalizer_iff.mp hgNN y
    constructor
    · intro hx
      have hgx : g⁻¹ * x * g ∈ NE := by
        rw [Subgroup.mem_normalizer_iff]
        intro a
        have h1 := hx (g * a * g⁻¹)
        simp only [show x * (g * a * g⁻¹) * x⁻¹ =
          g * ((g⁻¹ * x * g) * a * (g⁻¹ * x * g)⁻¹) * g⁻¹ by group] at h1
        constructor
        · intro ha
          obtain ⟨b, hb, hba⟩ := h1.mp ⟨a, ha, rfl⟩
          rwa [← (MulAut.conj g).injective hba]
        · intro hba
          obtain ⟨b, hb, hba'⟩ := h1.mpr ⟨(g⁻¹ * x * g) * a * (g⁻¹ * x * g)⁻¹, hba, rfl⟩
          rwa [← (MulAut.conj g).injective hba']
      have h2 := (hconj_NE (g⁻¹ * x * g)).mp hgx
      rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at h2
    · intro hx y
      have hgx : g⁻¹ * x * g ∈ NE := (hconj_NE (g⁻¹ * x * g)).mpr <| by
        rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]
      have hgx_inv : g⁻¹ * x⁻¹ * g ∈ NE := by
        have h := NE.inv_mem hgx
        rwa [show (g⁻¹ * x * g)⁻¹ = g⁻¹ * x⁻¹ * g by group] at h
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨(g⁻¹ * x * g) * a * (g⁻¹ * x * g)⁻¹,
          (Subgroup.mem_normalizer_iff.mp hgx a).mp ha, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
      · rintro ⟨b, hb, hbx⟩
        refine ⟨(g⁻¹ * x⁻¹ * g) * b * (g⁻¹ * x⁻¹ * g)⁻¹,
          (Subgroup.mem_normalizer_iff.mp hgx_inv b).mp hb, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hbx ⊢
        have hbx' := congrArg (fun t ↦ x⁻¹ * t * x) hbx
        rw [show x⁻¹ * (x * y * x⁻¹) * x = y by group] at hbx'
        rw [← hbx']; group
  have hE_le_NEg : E ≤ Subgroup.normalizer (Eg : Set G) := by
    rw [hEg_norm]; exact Subgroup.le_normalizer
  have hEg_le_NE : Eg ≤ Subgroup.normalizer (E : Set G) := by
    change Eg ≤ NE; rw [← hEg_norm]; exact Subgroup.le_normalizer
  have hcomm_le : ⁅E, Eg⁆ ≤ E ⊓ Eg := commutator_le_inf_of_le_normalizer hE_le_NEg hEg_le_NE
  have hcomm_ne : ⁅E, Eg⁆ ≠ ⊥ := fun hbot ↦ hEg_ne (hwc.conj_eq_of_commutator_eq_bot hbot)
  let F : Subgroup G := E ⊓ Eg
  have hF_ne : F ≠ ⊥ := fun hbot ↦ hcomm_ne (le_bot_iff.mp (hcomm_le.trans hbot.le))
  have hF_lt_E : F < E := lt_of_le_of_ne inf_le_left fun heq ↦
    hEg_ne (eq_of_le_of_natCard_eq (inf_eq_left.mp heq) (natCard_conj E g).symm).symm
  obtain ⟨m, hm⟩ := natCard_subgroup_eq_prime_pow hG F
  have hm1 : m = 1 := by
    have hm_ne0 : m ≠ 0 := fun h0 ↦ hF_ne <| eq_bot_iff.mpr fun x hx ↦ by
      have h1 : Nat.card ↥F = 1 := by rw [hm, h0, pow_zero]
      have : Subsingleton ↥F := Finite.card_le_one_iff_subsingleton.mp h1.le
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ↥F) 1))
    have hlt2 : Nat.card ↥F < p ^ 2 := hcardE ▸
      lt_of_le_of_ne (Nat.card_le_card_of_injective (Subgroup.inclusion hF_lt_E.le)
        (Subgroup.inclusion_injective hF_lt_E.le)) fun heq ↦
          hF_lt_E.ne (eq_of_le_of_natCard_eq hF_lt_E.le heq)
    have hm_lt2 : m < 2 := by
      by_contra hge; push Not at hge
      exact hlt2.not_ge (hm ▸ Nat.pow_le_pow_right (Fact.out : p.Prime).pos hge)
    omega
  have hcardF : Nat.card ↥F = p := by rw [hm, hm1, pow_one]
  have hF_not_off : ¬ ρ.IsOffender p F := fun hFoff ↦ by
    have hge := prime_sq_le_card_of_isOffender hG ρ hF hno hFoff
    rw [hcardF] at hge
    have hp2 : p < p ^ 2 := by nlinarith [(Fact.out : p.Prime).one_lt]
    exact hp2.not_ge hge
  have hF_ltV : p * Nat.card ↥(ρ.subspaceFixed F) < Nat.card V := by
    by_contra hge; push Not at hge
    exact hF_not_off (Representation.isOffender_iff.mpr
      ⟨hEelem.mono inf_le_left, hF_ne, hcardF.symm ▸ hge⟩)
  have hcardF_fix_le : p ^ 2 * Nat.card ↥(ρ.subspaceFixed F) ≤ Nat.card V := by
    have hVpow : Nat.card V = p ^ Module.finrank (ZMod p) V := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    have hCFpow : Nat.card ↥(ρ.subspaceFixed F) =
        p ^ Module.finrank (ZMod p) (ρ.subspaceFixed F) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [hVpow, hCFpow, ← pow_succ'] at hF_ltV
    have hlt_exp : Module.finrank (ZMod p) (ρ.subspaceFixed F) + 1 <
        Module.finrank (ZMod p) V := by
      by_contra hge; push Not at hge
      exact hF_ltV.not_ge (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hge)
    rw [hVpow, hCFpow, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  have hCE_eq_CF : ρ.subspaceFixed E = ρ.subspaceFixed F := by
    have hle : ρ.subspaceFixed E ≤ ρ.subspaceFixed F := ρ.subspaceFixed_antitone inf_le_left
    have hcard_le : Nat.card ↥(ρ.subspaceFixed E) ≤ Nat.card ↥(ρ.subspaceFixed F) :=
      Nat.card_le_card_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have hcard_ge : Nat.card ↥(ρ.subspaceFixed F) ≤ Nat.card ↥(ρ.subspaceFixed E) :=
      Nat.le_of_mul_le_mul_left
        (hcardF_fix_le.trans (hcardE ▸ hEcard)) (pow_pos (Fact.out : p.Prime).pos 2)
    exact eq_of_le_of_natCard_eq hle (le_antisymm hcard_le hcard_ge)
  have hCEg_eq_CF : ρ.subspaceFixed Eg = ρ.subspaceFixed F := by
    have hle : ρ.subspaceFixed Eg ≤ ρ.subspaceFixed F := ρ.subspaceFixed_antitone inf_le_right
    have hcard_le : Nat.card ↥(ρ.subspaceFixed Eg) ≤ Nat.card ↥(ρ.subspaceFixed F) :=
      Nat.card_le_card_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have hcardEg : Nat.card ↥Eg = p ^ 2 := by rw [natCard_conj, hcardE]
    have hEg_card := (Representation.isOffender_iff.mp (hE.conj g)).2.2
    have hcard_ge : Nat.card ↥(ρ.subspaceFixed F) ≤ Nat.card ↥(ρ.subspaceFixed Eg) :=
      Nat.le_of_mul_le_mul_left
        (hcardF_fix_le.trans (hcardEg ▸ hEg_card)) (pow_pos (Fact.out : p.Prime).pos 2)
    exact eq_of_le_of_natCard_eq hle (le_antisymm hcard_le hcard_ge)
  have hCE_eq_CEg : ρ.subspaceFixed E = ρ.subspaceFixed Eg := hCE_eq_CF.trans hCEg_eq_CF.symm
  have hcomm_bot : ⁅E, Eg⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro x hx y hy
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    apply hfaith
    rw [map_mul, map_mul]
    ext v
    have hxy : (ρ y - 1) ((ρ x - 1) v) = 0 := by
      have h1 := (Representation.isQuadraticSubgroup_iff_subspaceFixed ρ E).mp hEquad x hx v
      rw [hCE_eq_CEg] at h1
      rw [LinearMap.sub_apply, one_apply_eq_self,
        (Representation.mem_subspaceFixed_iff ρ Eg).mp h1 y hy, sub_self]
    have hyx : (ρ x - 1) ((ρ y - 1) v) = 0 := by
      have h1 :=
        (Representation.isQuadraticSubgroup_iff_subspaceFixed ρ Eg).mp (hEquad.conj g) y hy v
      rw [← hCE_eq_CEg] at h1
      rw [LinearMap.sub_apply, one_apply_eq_self,
        (Representation.mem_subspaceFixed_iff ρ E).mp h1 x hx, sub_self]
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub] at hxy hyx
    rw [sub_eq_zero, sub_eq_iff_eq_add] at hxy hyx
    change ρ x (ρ y v) = ρ y (ρ x v)
    have h1 : ρ y (ρ x v) = ρ y v + ρ x v - v := by
      rw [hxy]; abel
    have h2 : ρ x (ρ y v) = ρ x v + ρ y v - v := by
      rw [hyx]; abel
    rw [h1, h2]; abel
  exact hcomm_ne hcomm_bot

end Lemma25

/-! ### Section 3: Lemma 3.1 (Quadratic Elements and Commutators) -/

section Lemma31

variable {p : ℕ} {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]

/-- **Lemma 3.1**: for an odd prime $p$, if $a \in G$ acts
quadratically on $V$ and $c = [a, b]$ commutes with both $a$ and $b$, then $\langle a, c \rangle$
acts quadratically on $V$. -/
theorem isQuadraticSubgroup_closure_commutator [Fact p.Prime] (hp_odd : Odd p)
    (ρ : Representation (ZMod p) G V) {a b : G}
    (hca : ⁅a, b⁆ * a = a * ⁅a, b⁆) (hcb : ⁅a, b⁆ * b = b * ⁅a, b⁆)
    (ha : ρ.IsQuadraticElem a) :
    ρ.IsQuadraticSubgroup (Subgroup.closure ({a, ⁅a, b⁆} : Set G)) := by
  let c : G := ⁅a, b⁆
  let d : G := b⁻¹ * a * b
  let e : G := b⁻¹ * d * b
  have hc_def : c * b * a = a * b := by
    change (a * b * a⁻¹ * b⁻¹) * b * a = a * b; group
  have hd_eq : d = a * c := by
    have h1 : b * (a * c) = a * b := by
      calc b * (a * c) = b * (c * a) := by rw [hca]
        _ = (b * c) * a := by group
        _ = (c * b) * a := by rw [hcb]
        _ = a * b := hc_def
    calc d = b⁻¹ * (a * b) := by simp only [d]; group
      _ = b⁻¹ * (b * (a * c)) := by rw [← h1]
      _ = a * c := by group
  have had : a * d = d * a := by
    rw [hd_eq]; calc a * (a * c) = a * (c * a) := by rw [hca]
      _ = (a * c) * a := by group
  have he_eq : e = a⁻¹ * d ^ 2 := by
    have hbc : b⁻¹ * c * b = c := by
      calc b⁻¹ * c * b = b⁻¹ * (c * b) := by group
        _ = b⁻¹ * (b * c) := by rw [hcb]
        _ = c := by group
    calc e = b⁻¹ * d * b := rfl
      _ = b⁻¹ * (a * c) * b := by rw [hd_eq]
      _ = (b⁻¹ * a * b) * (b⁻¹ * c * b) := by group
      _ = (a * c) * c := by rw [show b⁻¹ * a * b = d from rfl, hd_eq, hbc]
      _ = (c * a) * c := by rw [hca]
      _ = a⁻¹ * ((a * c) * (a * c)) := by group
      _ = a⁻¹ * d ^ 2 := by rw [← hd_eq, sq]
  have hd : ρ.IsQuadraticElem d := by simpa [d] using ha.conj b⁻¹
  have he : ρ.IsQuadraticElem e := by simpa [e] using hd.conj b⁻¹
  let A : Module.End (ZMod p) V := ρ a - 1
  let D : Module.End (ZMod p) V := ρ d - 1
  have hA2 : A ^ 2 = 0 := by
    ext v; simpa only [sq, mul_apply_eq_comp, LinearMap.zero_apply] using
      ((Representation.isQuadraticElem_iff ρ a).mp ha).2 v
  have hD2 : D ^ 2 = 0 := by
    ext v; simpa only [sq, mul_apply_eq_comp, LinearMap.zero_apply] using
      ((Representation.isQuadraticElem_iff ρ d).mp hd).2 v
  have hAD_comm : A * D = D * A := by
    have hrad : ρ a * ρ d = ρ d * ρ a := by rw [← map_mul, had, map_mul]
    calc A * D = ρ a * ρ d - ρ a - ρ d + 1 := by simp only [A, D]; noncomm_ring
      _ = ρ d * ρ a - ρ a - ρ d + 1 := by rw [hrad]
      _ = D * A := by simp only [A, D]; noncomm_ring
  have hprod : ∀ i j k l : ℤ,
      (ρ (a ^ k * d ^ l) - 1) * (ρ (a ^ i * d ^ j) - 1) =
        (((i * l + j * k : ℤ) : ZMod p)) • (A * D) := by
    intro i j k l
    have h1 : ρ (a ^ i * d ^ j) - 1 =
        (i : ZMod p) • A + (j : ZMod p) • D + ((i * j : ℤ) : ZMod p) • (A * D) := by
      rw [map_mul, repr_zpow_of_sq_zero ρ hA2 i, repr_zpow_of_sq_zero ρ hD2 j]
      change (1 + (i : ZMod p) • A) * (1 + (j : ZMod p) • D) - 1 = _
      rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        Int.cast_mul]
      abel
    have h2 : ρ (a ^ k * d ^ l) - 1 =
        (k : ZMod p) • A + (l : ZMod p) • D + ((k * l : ℤ) : ZMod p) • (A * D) := by
      rw [map_mul, repr_zpow_of_sq_zero ρ hA2 k, repr_zpow_of_sq_zero ρ hD2 l]
      change (1 + (k : ZMod p) • A) * (1 + (l : ZMod p) • D) - 1 = _
      rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        Int.cast_mul]
      abel
    have hA_AD : A * (A * D) = 0 := by rw [← mul_assoc, ← sq, hA2, zero_mul]
    have hD_AD : D * (A * D) = 0 := by rw [← mul_assoc, ← hAD_comm, mul_assoc, ← sq, hD2, mul_zero]
    have hAD_A : (A * D) * A = 0 := by rw [hAD_comm, mul_assoc, ← sq, hA2, mul_zero]
    have hAD_D : (A * D) * D = 0 := by rw [mul_assoc, ← sq, hD2, mul_zero]
    have hAD_sq : (A * D) ^ 2 = 0 := by rw [sq, mul_assoc, hD_AD, mul_zero]
    rw [h1, h2]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← sq, hA2, hD2, hA_AD, hD_AD, hAD_A, hAD_D, hAD_sq, smul_zero, add_zero, zero_add]
    rw [← hAD_comm, ← add_smul, Int.cast_add, Int.cast_mul, Int.cast_mul, add_comm]
  have hAD0 : A * D = 0 := by
    have he_sq : (ρ e - 1) * (ρ e - 1) = 0 := by
      ext v; exact ((Representation.isQuadraticElem_iff ρ e).mp he).2 v
    have he_pow : e = a ^ (-1 : ℤ) * d ^ (2 : ℤ) := by rw [he_eq]; simp
    have h4 : ((-4 : ℤ) : ZMod p) • (A * D) = 0 := by
      have h := hprod (-1) 2 (-1) 2
      rw [← he_pow, he_sq] at h
      simpa using h.symm
    have h4_ne : ((-4 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h2
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd
        rcases hp_odd with ⟨m, hm⟩; omega
      have hneg : (4 : ZMod p) = 0 := neg_eq_zero.mp (by simpa using h0)
      have hmul : (2 : ZMod p) * 2 = 0 := by
        simpa [show (4 : ZMod p) = 2 * 2 by ring] using hneg
      exact h2_ne (mul_self_eq_zero.mp hmul)
    have hinv := congrArg (((-4 : ℤ) : ZMod p)⁻¹ • ·) h4
    rwa [smul_smul, inv_mul_cancel₀ h4_ne, one_smul, smul_zero] at hinv
  have hgen : ∀ x ∈ Subgroup.closure ({a, c} : Set G), ∃ i j : ℤ, x = a ^ i * d ^ j := by
    let H : Subgroup G :=
      { carrier := {x : G | ∃ i j : ℤ, x = a ^ i * d ^ j}
        one_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨i₁, j₁, rfl⟩ ⟨i₂, j₂, rfl⟩
          refine ⟨i₁ + i₂, j₁ + j₂, ?_⟩
          have hcomm_pow : d ^ j₁ * a ^ i₂ = a ^ i₂ * d ^ j₁ :=
            ((Commute.symm had).zpow_left j₁).zpow_right i₂
          rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (d ^ j₁), hcomm_pow, mul_assoc,
            ← mul_assoc (a ^ i₁)]
        inv_mem' := by
          rintro _ ⟨i, j, rfl⟩
          refine ⟨-i, -j, ?_⟩
          have hcomm_pow : d ^ (-j) * a ^ (-i) = a ^ (-i) * d ^ (-j) :=
            ((Commute.symm had).zpow_left (-j)).zpow_right (-i)
          rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, hcomm_pow] }
    have hle : Subgroup.closure ({a, c} : Set G) ≤ H := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨1, 0, by simp⟩
      · exact ⟨-1, 1, by rw [hd_eq]; simp⟩
    exact fun x hx ↦ hle hx
  rw [Representation.isQuadraticSubgroup_iff]
  intro x hx y hy v
  obtain ⟨i, j, rfl⟩ := hgen x hx
  obtain ⟨k, l, rfl⟩ := hgen y hy
  have h0 := hprod i j k l
  rw [hAD0, smul_zero] at h0
  simpa only [mul_apply_eq_comp, LinearMap.zero_apply] using LinearMap.congr_fun h0 v

/-- Corollary of **Lemma 3.1**: if $p$ is odd, $\rho$ is faithful, $a$ is quadratic, and
$1 \neq c = [a, b]$ commutes with both $a$ and $b$, then $c$ is quadratic on $V$. -/
theorem isQuadraticElem_commutator_of_mem_centralizer [Fact p.Prime] (hp_odd : Odd p)
    (ρ : Representation (ZMod p) G V) (hfaith : Function.Injective ρ) {a b : G}
    (hc_ne : ⁅a, b⁆ ≠ 1) (hca : ⁅a, b⁆ * a = a * ⁅a, b⁆) (hcb : ⁅a, b⁆ * b = b * ⁅a, b⁆)
    (ha : ρ.IsQuadraticElem a) : ρ.IsQuadraticElem ⁅a, b⁆ :=
  (isQuadraticSubgroup_closure_commutator hp_odd ρ hca hcb ha).isQuadraticElem hfaith
    (Subgroup.subset_closure (by simp)) hc_ne

end Lemma31

/-! ### Section 3: Lemma 3.2 and Corollary 3.3 -/

section Lemma32AndCor33

variable {p : ℕ} {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]

/-- **Lemma 3.2 (1)**: if $G$ is a finite $p$-group, $V$ is an $F$-module,
and $\Omega_1(Z(G))$ has no quadratic elements, then $Z_2(G)$ has no quadratic elements. -/
theorem no_isQuadraticElem_upperCentralSeries_two [Fact p.Prime] [Finite G] [Finite V]
    (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V) (hF : ρ.IsFModule p)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {a : G} (ha2 : a ∈ Subgroup.upperCentralSeries G 2) : ¬ ρ.IsQuadraticElem a := by
  intro ha
  have hfaith : Function.Injective ρ := (Representation.isFModule_iff.mp hF).1
  have hp_odd := odd_of_no_center_quadratic hG hF hno
  have ha_notZ : a ∉ Subgroup.center G := fun hz ↦
    no_isQuadraticElem_center hfaith hno hz ha
  obtain ⟨b, hab⟩ : ∃ b : G, ⁅a, b⁆ ≠ 1 := by
    by_contra hall; push Not at hall
    exact ha_notZ (Subgroup.mem_center_iff.mpr fun b ↦
      (commutatorElement_eq_one_iff_mul_comm.mp (hall b)).symm)
  have hcZ : ⁅a, b⁆ ∈ Subgroup.center G := by
    rw [← Subgroup.upperCentralSeries_one]
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp ha2 b
  have hca : ⁅a, b⁆ * a = a * ⁅a, b⁆ := (Subgroup.mem_center_iff.mp hcZ a).symm
  have hcb : ⁅a, b⁆ * b = b * ⁅a, b⁆ := (Subgroup.mem_center_iff.mp hcZ b).symm
  exact no_isQuadraticElem_center hfaith hno hcZ
    (isQuadraticElem_commutator_of_mem_centralizer hp_odd ρ hfaith hab hca hcb ha)

/-- **Lemma 3.2 (2)**: under the hypotheses of Lemma 3.2 with a weakly closed
quadratic offender $E$, $Z_2(G) \cap E = 1$ and $[Z_2(G), E] = 1$. -/
theorem inf_upperCentralSeries_two_eq_bot_and_commutator_eq_bot [Fact p.Prime] [Finite G]
    [Finite V] (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V) (hF : ρ.IsFModule p)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {E : Subgroup G} (hEq : ρ.IsQuadraticOffender p E) (hwc : E.IsWeaklyClosedAbelian) :
    Subgroup.upperCentralSeries G 2 ⊓ E = ⊥ ∧ ⁅Subgroup.upperCentralSeries G 2, E⁆ = ⊥ := by
  have hfaith : Function.Injective ρ := (Representation.isFModule_iff.mp hF).1
  have hEquad : ρ.IsQuadraticSubgroup E := (Representation.isQuadraticOffender_iff.mp hEq).2
  have hinf : Subgroup.upperCentralSeries G 2 ⊓ E = ⊥ := eq_bot_iff.mpr fun x ⟨hx2, hxE⟩ ↦ by
    rw [Subgroup.mem_bot]
    by_contra hx1
    exact no_isQuadraticElem_upperCentralSeries_two hG ρ hF hno hx2
      (hEquad.isQuadraticElem hfaith hxE hx1)
  have hcomm_Z : ⁅Subgroup.upperCentralSeries G 2, E⁆ ≤ Subgroup.center G := by
    rw [← Subgroup.upperCentralSeries_one]
    exact (Subgroup.commutator_mono le_rfl le_top).trans
      (Subgroup.commutator_upperCentralSeries_top_le G 1)
  have hcomm2 : ⁅⁅Subgroup.upperCentralSeries G 2, E⁆, E⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro x hx y _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (hcomm_Z hx) y).symm
  have hnorm : Subgroup.upperCentralSeries G 2 ≤ Subgroup.normalizer (E : Set G) :=
    hwc.mem_normalizer_of_commutator_commutator_eq_bot hcomm2
  have hcomm_E : ⁅Subgroup.upperCentralSeries G 2, E⁆ ≤ E := by
    rw [Subgroup.commutator_le]
    intro g hg x hx
    rw [show ⁅g, x⁆ = (g * x * g⁻¹) * x⁻¹ by simp [commutatorElement_def, mul_assoc]]
    exact E.mul_mem ((Subgroup.mem_normalizer_iff.mp (hnorm hg) x).mp hx) (E.inv_mem hx)
  have hcomm_bot : ⁅Subgroup.upperCentralSeries G 2, E⁆ = ⊥ :=
    le_bot_iff.mp <| hinf ▸ le_inf
      (hcomm_Z.trans (Subgroup.upperCentralSeries_one (G := G) ▸
        Subgroup.upperCentralSeries_mono G (by decide : 1 ≤ 2)))
      hcomm_E
  exact ⟨hinf, hcomm_bot⟩

/-- **Lemma 3.2 (3)**: under the hypotheses of Lemma 3.2 with a weakly closed
quadratic offender $E$, $[Z_3(G), E] = 1$. -/
theorem commutator_upperCentralSeries_three_eq_bot [Fact p.Prime] [Finite G] [Finite V]
    (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V) (hF : ρ.IsFModule p)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {E : Subgroup G} (hEq : ρ.IsQuadraticOffender p E) (hwc : E.IsWeaklyClosedAbelian) :
    ⁅Subgroup.upperCentralSeries G 3, E⁆ = ⊥ := by
  obtain ⟨hinf2, hcomm2⟩ :=
    inf_upperCentralSeries_two_eq_bot_and_commutator_eq_bot hG ρ hF hno hEq hwc
  have hle2 : ⁅Subgroup.upperCentralSeries G 3, E⁆ ≤ Subgroup.upperCentralSeries G 2 :=
    (Subgroup.commutator_mono le_rfl le_top).trans
      (Subgroup.commutator_upperCentralSeries_top_le G 2)
  have hcomm32 : ⁅⁅Subgroup.upperCentralSeries G 3, E⁆, E⁆ = ⊥ :=
    le_bot_iff.mp ((Subgroup.commutator_mono hle2 le_rfl).trans hcomm2.le)
  have hnorm : Subgroup.upperCentralSeries G 3 ≤ Subgroup.normalizer (E : Set G) :=
    hwc.mem_normalizer_of_commutator_commutator_eq_bot hcomm32
  have hleE : ⁅Subgroup.upperCentralSeries G 3, E⁆ ≤ E := by
    rw [Subgroup.commutator_le]
    intro g hg x hx
    rw [show ⁅g, x⁆ = (g * x * g⁻¹) * x⁻¹ by simp [commutatorElement_def, mul_assoc]]
    exact E.mul_mem ((Subgroup.mem_normalizer_iff.mp (hnorm hg) x).mp hx) (E.inv_mem hx)
  exact le_bot_iff.mp (hinf2 ▸ le_inf hle2 hleE)

/-- **Lemma 3.2 (4)** (normalizer form): under the hypotheses of Lemma 3.2 with a weakly closed
quadratic offender $E$, $Z_4(G) \le N_G(E)$. -/
theorem upperCentralSeries_four_le_normalizer [Fact p.Prime] [Finite G] [Finite V]
    (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V) (hF : ρ.IsFModule p)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {E : Subgroup G} (hEq : ρ.IsQuadraticOffender p E) (hwc : E.IsWeaklyClosedAbelian) :
    Subgroup.upperCentralSeries G 4 ≤ Subgroup.normalizer (E : Set G) := by
  have hcomm3 := commutator_upperCentralSeries_three_eq_bot hG ρ hF hno hEq hwc
  have hle3 : ⁅Subgroup.upperCentralSeries G 4, E⁆ ≤ Subgroup.upperCentralSeries G 3 :=
    (Subgroup.commutator_mono le_rfl le_top).trans
      (Subgroup.commutator_upperCentralSeries_top_le G 3)
  exact hwc.mem_normalizer_of_commutator_commutator_eq_bot
    (le_bot_iff.mp ((Subgroup.commutator_mono hle3 le_rfl).trans hcomm3.le))

/-- **Lemma 3.2 (4)**: under the hypotheses of Lemma 3.2 with a weakly closed
quadratic offender $E$, $[Z_4(G), E] \le Z_3(G) \cap E$. -/
theorem commutator_upperCentralSeries_four_le [Fact p.Prime] [Finite G] [Finite V]
    (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V) (hF : ρ.IsFModule p)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {E : Subgroup G} (hEq : ρ.IsQuadraticOffender p E) (hwc : E.IsWeaklyClosedAbelian) :
    ⁅Subgroup.upperCentralSeries G 4, E⁆ ≤ Subgroup.upperCentralSeries G 3 ⊓ E := by
  have hnorm := upperCentralSeries_four_le_normalizer hG ρ hF hno hEq hwc
  refine le_inf ((Subgroup.commutator_mono le_rfl le_top).trans
    (Subgroup.commutator_upperCentralSeries_top_le G 3)) ?_
  rw [Subgroup.commutator_le]
  intro g hg x hx
  rw [show ⁅g, x⁆ = (g * x * g⁻¹) * x⁻¹ by simp [commutatorElement_def, mul_assoc]]
  exact E.mul_mem ((Subgroup.mem_normalizer_iff.mp (hnorm hg) x).mp hx) (E.inv_mem hx)

/-- **Corollary 3.3**: if $G$ is a finite $p$-group of nilpotency class at
most $4$ and $\Omega_1(Z(G))$ has no quadratic elements on $V$, then $V$ cannot be an $F$-module. -/
theorem not_isFModule_of_nilpotencyClass_le_four [Fact p.Prime] [Finite G] [Finite V]
    (hG : IsPGroup p G) (hclass : Group.nilpotencyClass G ≤ 4)
    (ρ : Representation (ZMod p) G V)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g) : ¬ ρ.IsFModule p := by
  intro hF
  have hfaith : Function.Injective ρ := (Representation.isFModule_iff.mp hF).1
  obtain ⟨E, hEq, hwc, _⟩ := ρ.exists_weaklyClosed_isQuadraticOffender hF
  have : Group.IsNilpotent G := hG.isNilpotent
  have hZ4 : Subgroup.upperCentralSeries G 4 = ⊤ :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hclass
  have hnorm : (⊤ : Subgroup G) ≤ Subgroup.normalizer (E : Set G) :=
    hZ4 ▸ upperCentralSeries_four_le_normalizer hG ρ hF hno hEq hwc
  exact not_normal_of_isQuadraticOffender hG hfaith hno hEq
    ⟨fun x hx g ↦ (Subgroup.mem_normalizer_iff.mp (hnorm (Subgroup.mem_top g)) x).mp hx⟩

end Lemma32AndCor33

/-- Conjecture form of **Corollary 3.3**: every finite $p$-group of nilpotency class at most $4$
satisfies the Quadratic Conjecture. -/
theorem satisfiesQuadraticConjecture_of_nilpotencyClass_le_four.{u, v} {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hclass : Group.nilpotencyClass G ≤ 4) : Group.SatisfiesQuadraticConjecture.{u, v} p G := by
  rw [Group.satisfiesQuadraticConjecture_iff]
  intro V _ _ _ ρ hF
  by_contra hno; push Not at hno
  exact not_isFModule_of_nilpotencyClass_le_four hG hclass ρ hno hF

/-! ### Section 3: Theorem 3.4, Theorem 3.5, and the Metabelian Corollary -/

section Theorems34And35

variable {p : ℕ} {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]

/-- **Theorem 3.4 (1)**: if $G$ is a finite $p$-group, $V$ is a faithful
$\mathbb{F}_p[G]$-module with no quadratic element in $\Omega_1(Z(G))$, and $A \trianglelefteq G$
is abelian normal, then $A$ contains no offender. -/
theorem not_isOffender_of_le_normal_abelian [Fact p.Prime] [Finite G] [Finite V]
    (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V) (hfaith : Function.Injective ρ)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {A E : Subgroup G} [A.Normal] (hA : IsMulCommutative ↥A) (hEA : E ≤ A) :
    ¬ ρ.IsOffender p E := by
  intro hE
  classical
  have := Fintype.ofFinite (Subgroup G)
  let O : Finset (Subgroup G) := Finset.univ.filter fun H ↦ H ≤ A ∧ ρ.IsOffender p H
  obtain ⟨D, hDO, hDmax⟩ := Finset.exists_max_image O (fun H ↦ ρ.offenderIndex H)
    ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ E, hEA, hE⟩⟩
  rcases Finset.mem_filter.mp hDO with ⟨_, hDA, hD⟩
  obtain ⟨M, hMA, hMq, hMwc, _⟩ :=
    ρ.exists_weaklyClosed_isQuadraticOffender_in_normal hDA hD fun H hHA hH ↦
      hDmax H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hHA, hH⟩)
  have hMnorm : M.Normal := ⟨fun x hx g ↦ by
    have hcomm : ⁅M, M.map (MulAut.conj g).toMonoidHom⁆ = ⊥ := by
      rw [eq_bot_iff, Subgroup.commutator_le]
      rintro a ha _ ⟨b, hb, rfl⟩
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      have hbA : g * b * g⁻¹ ∈ A := ‹A.Normal›.conj_mem b (hMA hb) g
      exact congrArg Subtype.val (@mul_comm' ↥A _ hA ⟨a, hMA ha⟩ ⟨g * b * g⁻¹, hbA⟩)
    have heq := hMwc.conj_eq_of_commutator_eq_bot hcomm
    have hmem : g * x * g⁻¹ ∈ M.map (MulAut.conj g).toMonoidHom :=
      Subgroup.mem_map_of_mem _ hx
    rwa [heq] at hmem⟩
  exact not_normal_of_isQuadraticOffender hG hfaith hno hMq hMnorm

/-- **Theorem 3.4 (2)**: under the hypotheses of Theorem 3.4, every offender $E$
satisfies $[G', E] \neq 1$. -/
theorem commutator_derived_ne_bot_of_isOffender [Fact p.Prime] [Finite G] [Finite V]
    (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V) (hfaith : Function.Injective ρ)
    (hno : ∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g)
    {E : Subgroup G} (hE : ρ.IsOffender p E) : ⁅_root_.commutator G, E⁆ ≠ ⊥ := by
  intro hcomm
  have hEelem : E.IsElemAbelian p := (Representation.isOffender_iff.mp hE).1
  let N : Subgroup G := Subgroup.normalClosure (E : Set G)
  have hconj_comm : ∀ x ∈ E, ∀ y ∈ E, ∀ g : G, x * (g * y * g⁻¹) = (g * y * g⁻¹) * x := by
    intro x hx y hy g
    have hcy : ⁅g, y⁆ ∈ _root_.commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top y)
    have hc1 : ⁅g, y⁆ * x = x * ⁅g, y⁆ := commutatorElement_eq_one_iff_mul_comm.mp <|
      Subgroup.mem_bot.mp (hcomm ▸ Subgroup.commutator_mem_commutator hcy hx)
    have hc2 : x * y = y * x := congrArg Subtype.val (@mul_comm' ↥E _ hEelem.1 ⟨x, hx⟩ ⟨y, hy⟩)
    rw [show g * y * g⁻¹ = ⁅g, y⁆ * y by simp [commutatorElement_def, mul_assoc]]
    calc x * (⁅g, y⁆ * y) = (x * ⁅g, y⁆) * y := by group
      _ = (⁅g, y⁆ * x) * y := by rw [← hc1]
      _ = ⁅g, y⁆ * (x * y) := by group
      _ = ⁅g, y⁆ * (y * x) := by rw [hc2]
      _ = (⁅g, y⁆ * y) * x := by group
  -- First show N ≤ C_G(E) using the normal core of C_G(E), then N ≤ C_G(N).
  let K : Subgroup G :=
    { carrier := {y : G | ∀ g : G, g * y * g⁻¹ ∈ Subgroup.centralizer (E : Set G)}
      one_mem' := fun g ↦ by simp
      mul_mem' := fun {a b} ha hb g ↦ by
        rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
        exact (Subgroup.centralizer (E : Set G)).mul_mem (ha g) (hb g)
      inv_mem' := fun {a} ha g ↦ by
        rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
        exact (Subgroup.centralizer (E : Set G)).inv_mem (ha g) }
  have hK_norm : K.Normal := ⟨fun x hx h g ↦ by
    have := hx (g * h); simpa [mul_assoc] using this⟩
  have hEK : (E : Set G) ⊆ (K : Set G) := fun y hy g ↦
    Subgroup.mem_centralizer_iff.mpr fun x hx ↦ hconj_comm x hx y hy g
  have hN_le_CE : N ≤ Subgroup.centralizer (E : Set G) := fun y hy ↦ by
    simpa using (Subgroup.normalClosure_le_normal hEK hy) 1
  have hN_norm : N.Normal := inferInstance
  have hCN_norm : (Subgroup.centralizer (N : Set G)).Normal := ⟨fun x hx g ↦
    Subgroup.mem_centralizer_iff.mpr fun n hn ↦ by
      have hgn : g⁻¹ * n * g ∈ N := by simpa using hN_norm.conj_mem n hn g⁻¹
      have hcomm_gn := Subgroup.mem_centralizer_iff.mp hx (g⁻¹ * n * g) hgn
      have h := congrArg (fun t ↦ g * t * g⁻¹) hcomm_gn
      simpa [mul_assoc] using h⟩
  have hE_le_CN : (E : Set G) ⊆ (Subgroup.centralizer (N : Set G) : Set G) := fun x hx ↦
    Subgroup.mem_centralizer_iff.mpr fun n hn ↦
      (Subgroup.mem_centralizer_iff.mp (hN_le_CE hn) x hx).symm
  have hN_le_CN : N ≤ Subgroup.centralizer (N : Set G) := Subgroup.normalClosure_le_normal hE_le_CN
  have hN_comm : IsMulCommutative ↥N := ⟨⟨fun a b ↦ Subtype.ext <|
    (Subgroup.mem_centralizer_iff.mp (hN_le_CN a.2) b.1 b.2).symm⟩⟩
  exact not_isOffender_of_le_normal_abelian hG ρ hfaith hno hN_comm
    Subgroup.subset_normalClosure hE

/-- **Theorem 3.5**: let $G$ be a finite $p$-group and $V$ a faithful
$\mathbb{F}_p[G]$-module. If $E$ is a quadratic offender with $E^G = E \sqcup K$ for some abelian
normal subgroup $K \trianglelefteq G$, then $\Omega_1(Z(G))$ contains a quadratic element. -/
theorem exists_isQuadraticElem_center_of_normalClosure_eq_sup_abelian [Fact p.Prime] [Finite G]
    [Finite V] (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V)
    (hfaith : Function.Injective ρ) {E K : Subgroup G} (hE : ρ.IsQuadraticOffender p E)
    [K.Normal] (hK : IsMulCommutative ↥K) (hEG : Subgroup.normalClosure (E : Set G) = E ⊔ K) :
    ∃ g ∈ (Subgroup.center G).ohm p 1, ρ.IsQuadraticElem g := by
  by_contra hno; push Not at hno
  obtain ⟨hEoff, hEquad⟩ := Representation.isQuadraticOffender_iff.mp hE
  have hF : ρ.IsFModule p := Representation.isFModule_iff.mpr ⟨hfaith, E, hEoff⟩
  have hp_odd := odd_of_no_center_quadratic hG hF hno
  classical
  have := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter fun L ↦
    L.Normal ∧ IsMulCommutative ↥L ∧ Subgroup.normalClosure (E : Set G) = E ⊔ L
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ K, ‹K.Normal›, hK, hEG⟩
  obtain ⟨M, hMS, hMmax⟩ := Finset.exists_max_image S (fun L ↦ Nat.card ↥L) ⟨K, hKS⟩
  rcases Finset.mem_filter.mp hMS with ⟨_, hMnorm, hMcomm, hMEQ⟩
  by_cases hMeq : M = Subgroup.normalClosure (E : Set G)
  · exact not_isOffender_of_le_normal_abelian hG ρ hfaith hno hMcomm
      (hMeq ▸ Subgroup.subset_normalClosure) hEoff
  · let π : G →* G ⧸ M := QuotientGroup.mk' M
    let Q : Subgroup (G ⧸ M) := (Subgroup.normalClosure (E : Set G)).map π
    have hM_le_EG : M ≤ Subgroup.normalClosure (E : Set G) := hMEQ ▸ le_sup_right
    have hQ_ne : Q ≠ ⊥ := fun hbot ↦ hMeq <| le_antisymm hM_le_EG fun x hx ↦ by
      have h1 : π x = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem π hx)
      exact (QuotientGroup.eq_one_iff x).mp h1
    have hEG_norm : (Subgroup.normalClosure (E : Set G)).Normal := inferInstance
    have hQ_norm : Q.Normal := hEG_norm.map π (QuotientGroup.mk'_surjective M)
    have hGM : IsPGroup p (G ⧸ M) := hG.to_quotient M
    obtain ⟨q, ⟨hqQ, hqZ⟩, hqord⟩ := hGM.exists_mem_inf_center_orderOf_eq_prime hQ_ne
    have hq_ne1 : q ≠ 1 := fun h ↦ by
      rw [h, orderOf_one] at hqord
      exact (Fact.out : p.Prime).ne_one hqord.symm
    rcases hqQ with ⟨w, hwEG, hwq⟩
    have hw_mul : w ∈ (E : Set G) * (M : Set G) := by
      rw [← subgroup_mul_eq_sup_of_normal E M, ← hMEQ]; exact hwEG
    rcases Set.mem_mul.mp hw_mul with ⟨a, haE, m, hmM, rfl⟩
    have hπa : π a = q := by
      have hπm : π m = 1 := (QuotientGroup.eq_one_iff m).mpr hmM
      rw [← hwq, map_mul, hπm, mul_one]
    have ha_notM : a ∉ M := fun haM ↦ hq_ne1 (hπa ▸ (QuotientGroup.eq_one_iff a).mpr haM)
    have ha1 : a ≠ 1 := fun h ↦ ha_notM (h ▸ M.one_mem)
    have ha_quad : ρ.IsQuadraticElem a := hEquad.isQuadraticElem hfaith haE ha1
    let N : Subgroup G := Subgroup.zpowers a ⊔ M
    have hM_le_N : M ≤ N := le_sup_right
    have hN_eq_comap : N = (Subgroup.zpowers q).comap π := by
      ext x
      simp only [Subgroup.mem_comap, Subgroup.mem_zpowers_iff, ← hπa]
      constructor
      · intro hx
        have hx' : x ∈ (Subgroup.zpowers a : Set G) * (M : Set G) := by
          rw [← subgroup_mul_eq_sup_of_normal]; exact hx
        rcases Set.mem_mul.mp hx' with ⟨_, ⟨k, rfl⟩, t, htM, rfl⟩
        have hπt : π t = 1 := (QuotientGroup.eq_one_iff t).mpr htM
        exact ⟨k, by rw [map_mul, map_zpow, hπt, mul_one]⟩
      · rintro ⟨k, hk⟩
        have hmemM : (a ^ k)⁻¹ * x ∈ M := by
          rw [← QuotientGroup.eq_one_iff]
          change π ((a ^ k)⁻¹ * x) = 1
          rw [map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
        rw [show x = a ^ k * ((a ^ k)⁻¹ * x) by group]
        exact N.mul_mem (Subgroup.mem_sup_left ⟨k, rfl⟩) (Subgroup.mem_sup_right hmemM)
    have hN_norm : N.Normal := by
      rw [hN_eq_comap]
      have hZq_norm : (Subgroup.zpowers q).Normal :=
        ⟨fun _ ⟨k, hk⟩ g ↦ ⟨k, by
          rw [← hk]
          have hc : Commute g q := Subgroup.mem_center_iff.mp hqZ g
          have hcp : g * q ^ k = q ^ k * g := hc.zpow_right k
          rw [hcp, mul_inv_cancel_right]⟩⟩
      exact hZq_norm.comap π
    have hN_EG : Subgroup.normalClosure (E : Set G) = E ⊔ N := le_antisymm
      (hMEQ ▸ sup_le_sup_left hM_le_N E)
      (sup_le Subgroup.subset_normalClosure
        (sup_le (Subgroup.zpowers_le.mpr (Subgroup.subset_normalClosure haE)) hM_le_EG))
    have hN_not_comm : ¬ IsMulCommutative ↥N := by
      intro hNcomm
      have hNS : N ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN_norm, hNcomm, hN_EG⟩
      have hM_lt_N : M < N := lt_of_le_of_ne hM_le_N fun heq ↦
        ha_notM (heq ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers a))
      have hlt : Nat.card ↥M < Nat.card ↥N :=
        lt_of_le_of_ne (Nat.card_le_card_of_injective (Subgroup.inclusion hM_le_N)
          (Subgroup.inclusion_injective hM_le_N)) fun heq ↦
            hM_lt_N.ne (eq_of_le_of_natCard_eq hM_le_N heq)
      exact hlt.not_ge (hMmax N hNS)
    have hNN_ne : ⁅N, N⁆ ≠ ⊥ := fun hbot ↦ hN_not_comm ⟨⟨fun x y ↦ Subtype.ext <|
      commutatorElement_eq_one_iff_mul_comm.mp <|
        Subgroup.mem_bot.mp (hbot ▸ Subgroup.commutator_mem_commutator x.2 y.2)⟩⟩
    obtain ⟨c, ⟨hcNN, hcZ⟩, hcord⟩ := hG.exists_mem_inf_center_orderOf_eq_prime hNN_ne
    have hc1 : c ≠ 1 := fun h ↦ by
      rw [h, orderOf_one] at hcord
      exact (Fact.out : p.Prime).ne_one hcord.symm
    let φ : ↥M →* G :=
      { toFun := fun x ↦ ⁅a, x.1⁆
        map_one' := by simp
        map_mul' := fun x y ↦ by
          change ⁅a, x.1 * y.1⁆ = ⁅a, x.1⁆ * ⁅a, y.1⁆
          have hcyM : ⁅a, y.1⁆ ∈ M := by
            rw [commutatorElement_def]
            exact M.mul_mem (hMnorm.conj_mem y.1 y.2 a) (M.inv_mem y.2)
          have hcomm_xy : ⁅a, y.1⁆ * x.1⁻¹ = x.1⁻¹ * ⁅a, y.1⁆ := congrArg Subtype.val
            (@mul_comm' ↥M _ hMcomm ⟨⁅a, y.1⁆, hcyM⟩ ⟨x.1⁻¹, M.inv_mem x.2⟩)
          calc ⁅a, x.1 * y.1⁆ = (a * x.1 * a⁻¹) * ⁅a, y.1⁆ * x.1⁻¹ := by
                  simp [commutatorElement_def, mul_assoc]
            _ = (a * x.1 * a⁻¹) * (x.1⁻¹ * ⁅a, y.1⁆) := by rw [mul_assoc, hcomm_xy]
            _ = ⁅a, x.1⁆ * ⁅a, y.1⁆ := by simp [commutatorElement_def, mul_assoc] }
    have hR_conj_a : ∀ z ∈ φ.range, a * z * a⁻¹ ∈ φ.range ∧ a⁻¹ * z * a ∈ φ.range := by
      rintro _ ⟨x, rfl⟩
      refine ⟨⟨⟨a * x.1 * a⁻¹, hMnorm.conj_mem x.1 x.2 a⟩, ?_⟩,
        ⟨⟨a⁻¹ * x.1 * a, by simpa using hMnorm.conj_mem x.1 x.2 a⁻¹⟩, ?_⟩⟩
      · change ⁅a, a * x.1 * a⁻¹⁆ = a * ⁅a, x.1⁆ * a⁻¹
        simp [commutatorElement_def, mul_assoc]
      · change ⁅a, a⁻¹ * x.1 * a⁆ = a⁻¹ * ⁅a, x.1⁆ * a
        simp [commutatorElement_def, mul_assoc]
    have hR_conj_zpow : ∀ k : ℤ, ∀ z ∈ φ.range, a ^ k * z * a ^ (-k) ∈ φ.range := by
      intro k
      induction k using Int.induction_on with
      | zero => intro z hz; simpa using hz
      | succ k ih =>
          intro z hz
          have h1 := (hR_conj_a _ (ih z hz)).1
          rwa [show a * (a ^ (k : ℤ) * z * a ^ (-(k : ℤ))) * a⁻¹ =
            a ^ ((k : ℤ) + 1) * z * a ^ (-((k : ℤ) + 1)) by
              rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, neg_add, zpow_add,
                zpow_neg_one]; group] at h1
      | pred k ih =>
          intro z hz
          have h1 := (hR_conj_a _ (ih z hz)).2
          rwa [show a⁻¹ * (a ^ (-(k : ℤ)) * z * a ^ (-(-(k : ℤ)))) * a =
            a ^ (-(k : ℤ) - 1) * z * a ^ (-(-(k : ℤ) - 1)) by
              rw [show -(k : ℤ) - 1 = (-1) + -(k : ℤ) by ring, neg_neg, zpow_add, zpow_neg_one,
                neg_add, neg_neg, zpow_add, zpow_one]; group] at h1
    have hcomm_zpow : ∀ k : ℤ, ∀ x ∈ M, ⁅a ^ k, x⁆ ∈ φ.range := by
      intro k
      induction k using Int.induction_on with
      | zero => intro x _; simp
      | succ k ih =>
          intro x hx
          have hEq : ⁅a ^ ((k : ℤ) + 1), x⁆ = (a * ⁅a ^ (k : ℤ), x⁆ * a⁻¹) * ⁅a, x⁆ := by
            rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one]
            simp only [commutatorElement_def]; group
          rw [hEq]
          exact φ.range.mul_mem (hR_conj_a _ (ih x hx)).1 ⟨⟨x, hx⟩, rfl⟩
      | pred k ih =>
          intro x hx
          have hEq : ⁅a ^ (-(k : ℤ) - 1), x⁆ =
              a⁻¹ * (⁅a ^ (-(k : ℤ)), x⁆ * ⁅a, x⁆⁻¹) * a := by
            rw [show -(k : ℤ) - 1 = (-1) + -(k : ℤ) by ring, zpow_add, zpow_neg_one]
            simp only [commutatorElement_def]; group
          rw [hEq]
          exact (hR_conj_a _ (φ.range.mul_mem (ih x hx) (φ.range.inv_mem ⟨⟨x, hx⟩, rfl⟩))).2
    have hNN_le_R : ⁅N, N⁆ ≤ φ.range := by
      rw [Subgroup.commutator_le]
      intro u hu v hv
      have hu' : u ∈ (Subgroup.zpowers a : Set G) * (M : Set G) := by
        rw [← subgroup_mul_eq_sup_of_normal]; exact hu
      have hv' : v ∈ (Subgroup.zpowers a : Set G) * (M : Set G) := by
        rw [← subgroup_mul_eq_sup_of_normal]; exact hv
      rcases Set.mem_mul.mp hu' with ⟨_, ⟨i, rfl⟩, m₁, hm₁, rfl⟩
      rcases Set.mem_mul.mp hv' with ⟨_, ⟨j, rfl⟩, m₂, hm₂, rfl⟩
      have hm12 : m₁ * m₂ = m₂ * m₁ :=
        congrArg Subtype.val (@mul_comm' ↥M _ hMcomm ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩)
      have huv_eq : ⁅a ^ i * m₁, a ^ j * m₂⁆ =
          a ^ (i + j) * (⁅a ^ (-j), m₁⁆ * ⁅a ^ (-i), m₂⁆⁻¹) * a ^ (-(i + j)) := by
        have hL : (a ^ i * m₁) * (a ^ j * m₂) = a ^ (i + j) * ⁅a ^ (-j), m₁⁆ * (m₁ * m₂) := by
          rw [zpow_add, commutatorElement_def, zpow_neg, inv_inv]; group
        have hR : (a ^ j * m₂) * (a ^ i * m₁) = a ^ (i + j) * ⁅a ^ (-i), m₂⁆ * (m₁ * m₂) := by
          rw [add_comm i j, zpow_add, commutatorElement_def, zpow_neg, inv_inv, hm12]; group
        calc ⁅a ^ i * m₁, a ^ j * m₂⁆
            = ((a ^ i * m₁) * (a ^ j * m₂)) * ((a ^ j * m₂) * (a ^ i * m₁))⁻¹ := by
                simp [commutatorElement_def, mul_assoc]
          _ = (a ^ (i + j) * ⁅a ^ (-j), m₁⁆ * (m₁ * m₂)) *
                (a ^ (i + j) * ⁅a ^ (-i), m₂⁆ * (m₁ * m₂))⁻¹ := by rw [hL, hR]
          _ = a ^ (i + j) * (⁅a ^ (-j), m₁⁆ * ⁅a ^ (-i), m₂⁆⁻¹) * a ^ (-(i + j)) := by
                rw [zpow_neg]; group
      rw [huv_eq]
      exact hR_conj_zpow (i + j) _
        (φ.range.mul_mem (hcomm_zpow (-j) m₁ hm₁) (φ.range.inv_mem (hcomm_zpow (-i) m₂ hm₂)))
    obtain ⟨x, hx⟩ := hNN_le_R hcNN
    change ⁅a, x.1⁆ = c at hx
    have hca : ⁅a, x.1⁆ * a = a * ⁅a, x.1⁆ := (Subgroup.mem_center_iff.mp (hx ▸ hcZ) a).symm
    have hcx : ⁅a, x.1⁆ * x.1 = x.1 * ⁅a, x.1⁆ := (Subgroup.mem_center_iff.mp (hx ▸ hcZ) x.1).symm
    have hc_quad : ρ.IsQuadraticElem c := hx ▸
      isQuadraticElem_commutator_of_mem_centralizer hp_odd ρ hfaith (hx.symm ▸ hc1) hca hcx ha_quad
    exact no_isQuadraticElem_center hfaith hno hcZ hc_quad

end Theorems34And35

/-- Metabelian case of the Quadratic Conjecture (`[GHM, Theorem 6.2]`): every finite metabelian
$p$-group (i.e., with abelian derived subgroup $G'$) satisfies the Quadratic Conjecture. -/
theorem satisfiesQuadraticConjecture_of_isMulCommutative_commutator.{u, v} {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hcomm : IsMulCommutative ↥(_root_.commutator G)) :
    Group.SatisfiesQuadraticConjecture.{u, v} p G := by
  rw [Group.satisfiesQuadraticConjecture_iff]
  intro V _ _ _ ρ hF
  have hfaith : Function.Injective ρ := (Representation.isFModule_iff.mp hF).1
  obtain ⟨E, hEq, _, _⟩ := ρ.exists_weaklyClosed_isQuadraticOffender hF
  let K : Subgroup G := Subgroup.normalClosure (E : Set G) ⊓ _root_.commutator G
  have hK_comm : IsMulCommutative ↥K := ⟨⟨fun x y ↦ Subtype.ext <|
    congrArg (Subtype.val : ↥(_root_.commutator G) → G)
      (@mul_comm' ↥(_root_.commutator G) _ hcomm ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩)⟩⟩
  have hsup_norm : (E ⊔ _root_.commutator G).Normal := ⟨fun x hx g ↦ by
    rw [show g * x * g⁻¹ = ⁅g, x⁆ * x by simp [commutatorElement_def, mul_assoc]]
    exact (E ⊔ _root_.commutator G).mul_mem
      (Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator (Subgroup.mem_top g)
        (Subgroup.mem_top x))) hx⟩
  have hEG_le : Subgroup.normalClosure (E : Set G) ≤ E ⊔ _root_.commutator G :=
    Subgroup.normalClosure_le_normal (SetLike.coe_subset_coe.mpr le_sup_left)
  have hEG_eq : Subgroup.normalClosure (E : Set G) = E ⊔ K := by
    refine le_antisymm ?_ (sup_le Subgroup.subset_normalClosure inf_le_left)
    intro x hx
    have hx' : x ∈ (E : Set G) * (_root_.commutator G : Set G) := by
      rw [← subgroup_mul_eq_sup_of_normal]; exact hEG_le hx
    rcases Set.mem_mul.mp hx' with ⟨e, heE, c, hcG', rfl⟩
    have hc_EG : c ∈ Subgroup.normalClosure (E : Set G) := by
      have := (Subgroup.normalClosure (E : Set G)).mul_mem
        ((Subgroup.normalClosure (E : Set G)).inv_mem (Subgroup.subset_normalClosure heE)) hx
      simpa [mul_assoc] using this
    exact (E ⊔ K).mul_mem (Subgroup.mem_sup_left heE) (Subgroup.mem_sup_right ⟨hc_EG, hcG'⟩)
  exact exists_isQuadraticElem_center_of_normalClosure_eq_sup_abelian hG ρ hfaith hEq hK_comm hEG_eq

end Papers.arxiv_2309_10474

end
