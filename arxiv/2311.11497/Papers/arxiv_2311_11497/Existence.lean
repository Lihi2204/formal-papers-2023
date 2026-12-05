module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Demirhan, Jacob Miller, Yixu Qiu,
   Thomas J. Tucker, Zheng Zhu, "Transitive and non-transitive subgroups of permutation groups",
   arXiv:2311.11497 (v1), https://arxiv.org/abs/2311.11497v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
# Transitive and Non-Transitive Normal Subgroups of Equal Prime Index

This module formalizes the existence construction from Section 2 (Theorem 1.1) of
`arXiv:2311.11497v1` under standard Lean axioms: whenever a positive
integer `n` has a prime factor `p` dividing `φ(n)`, there exists a transitive subgroup `G ≤ S_n`
admitting two normal subgroups `N₁` and `N₂` of index `p` with isomorphic quotients
`G ⧸ N₁ ≃* G ⧸ N₂`, such that `N₁` acts transitively on `Fin n` while `N₂` does not.

## Main declarations

- `Papers.arxiv_2311_11497.exists_transitive_subgroup_normal_transitive_and_nonTransitive`:
  existence of `G ≤ Equiv.Perm (Fin n)` and normal index-`p` subgroups `N₁, N₂ ⊴ G` with
  `G ⧸ N₁ ≃* G ⧸ N₂`, `N₁` transitive, and `N₂` non-transitive.
- `Papers.arxiv_2311_11497.exists_transitive_subgroup_witness_six`:
  concrete intended-domain instantiation at `n = 6` and `p = 2`.

## Source correspondence

- Theorem 1.1 (`\label{example-thing}`, Section 1 / Section 2 of
  `main.tex`, `arXiv:2311.11497v1`): formalized as
  `Papers.arxiv_2311_11497.exists_transitive_subgroup_normal_transitive_and_nonTransitive`
  (with `[NeZero n]` making explicit the positive degree of the symmetric group, excluding the
  totalized value `Nat.totient 0 = 0`, and binding the normality witnesses so the quotient groups
  are well-typed).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11497

open scoped Pointwise

private lemma card_sup_of_disjoint_of_le_normalizer {H : Type*} [Group H]
    (A B : Subgroup H) (hdisj : Disjoint A B) (hnorm : B ≤ Subgroup.normalizer A) :
    Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  let M := A ⊔ B
  let A' : Subgroup M := A.subgroupOf M
  let B' : Subgroup M := B.subgroupOf M
  have hA' : Nat.card A' = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
  have hB' : Nat.card B' = Nat.card B :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have hdisj' : Disjoint A' B' := by
    rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at hx
    have hxbot : (x : H) ∈ A ⊓ B := ⟨hx.1, hx.2⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hxbot
    exact Subtype.ext hxbot
  have hmul' : (A' : Set M) * (B' : Set M) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
    have hxM : (x : H) ∈ (↑(A ⊔ B) : Set H) := x.2
    rw [Subgroup.coe_mul_of_right_le_normalizer_left A B hnorm] at hxM
    obtain ⟨a, ha, b, hb, hab⟩ := hxM
    exact ⟨⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩, ha,
      ⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩, hb, Subtype.ext hab⟩
  have hcomp : Subgroup.IsComplement' A' B' :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj' hmul'
  simpa [hA', hB'] using hcomp.card_mul_card.symm

private lemma conj_pow_eq_pow_mul_conj {H : Type*} [Group H]
    (g σ : H) (k : ℕ) (hconj : σ * g * σ⁻¹ = g ^ k) :
    ∀ r : ℕ, σ ^ r * g = g ^ (k ^ r) * σ ^ r
  | 0 => by simp
  | r + 1 => by
    have ih := conj_pow_eq_pow_mul_conj g σ k hconj r
    have hsg : σ * g = g ^ k * σ := by
      calc
        σ * g = (σ * g * σ⁻¹) * σ := by simp [mul_assoc]
        _ = g ^ k * σ := by rw [hconj]
    have hsg_pow : ∀ m : ℕ, σ * g ^ m = g ^ (k * m) * σ := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        calc
          σ * g ^ (m + 1) = (σ * g ^ m) * g := by rw [pow_succ, mul_assoc]
          _ = g ^ (k * m) * (σ * g) := by rw [ihm, mul_assoc]
          _ = g ^ (k * m) * (g ^ k * σ) := by rw [hsg]
          _ = g ^ (k * (m + 1)) * σ := by
            rw [← mul_assoc, ← pow_add, Nat.mul_add, Nat.mul_one]
    calc
      σ ^ (r + 1) * g = σ * (σ ^ r * g) := by rw [pow_succ', mul_assoc]
      _ = σ * (g ^ (k ^ r) * σ ^ r) := by rw [ih]
      _ = (σ * g ^ (k ^ r)) * σ ^ r := by rw [← mul_assoc]
      _ = (g ^ (k * k ^ r) * σ) * σ ^ r := by rw [hsg_pow]
      _ = g ^ (k ^ (r + 1)) * σ ^ (r + 1) := by rw [mul_assoc, ← pow_succ', ← pow_succ']

private lemma mem_normalizer_of_conj_mem {H : Type*} [Group H]
    (K : Subgroup H) (g : H)
    (hfwd : ∀ x ∈ K, g * x * g⁻¹ ∈ K)
    (hbwd : ∀ y ∈ K, g⁻¹ * y * g ∈ K) :
    g ∈ Subgroup.normalizer K := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨hfwd x, fun hx => ?_⟩
  have hx' := hbwd (g * x * g⁻¹) hx
  have hid : g⁻¹ * (g * x * g⁻¹) * g = x := by simp [mul_assoc]
  rwa [hid] at hx'

private lemma mem_normalizer_closure_singleton {H : Type*} [Group H]
    (g σ : H) {k p : ℕ} (hp : 0 < p) (hσp : σ ^ p = 1) (hconj : σ * g * σ⁻¹ = g ^ k) :
    σ ∈ Subgroup.normalizer (Subgroup.closure ({g} : Set H)) := by
  let K := Subgroup.closure ({g} : Set H)
  have hσinv_conj : σ⁻¹ * g * σ = g ^ (k ^ (p - 1)) := by
    have hσinv : σ⁻¹ = σ ^ (p - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel hp, hσp]
    rw [hσinv, conj_pow_eq_pow_mul_conj g σ k hconj (p - 1), mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hp, hσp, mul_one]
  refine mem_normalizer_of_conj_mem K σ (fun x hx => ?_) (fun y hy => ?_)
  · induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [hconj]
      exact K.pow_mem (Subgroup.subset_closure rfl) k
    | one => simp
    | mul x y _ _ hx' hy' =>
      have hmul : σ * (x * y) * σ⁻¹ = (σ * x * σ⁻¹) * (σ * y * σ⁻¹) := by simp [mul_assoc]
      rw [hmul]
      exact K.mul_mem hx' hy'
    | inv x _ hx' =>
      have hinv : σ * x⁻¹ * σ⁻¹ = (σ * x * σ⁻¹)⁻¹ := by simp [mul_assoc]
      rw [hinv]
      exact K.inv_mem hx'
  · induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [hσinv_conj]
      exact K.pow_mem (Subgroup.subset_closure rfl) (k ^ (p - 1))
    | one => simp
    | mul x y _ _ hx' hy' =>
      have hmul : σ⁻¹ * (x * y) * σ = (σ⁻¹ * x * σ) * (σ⁻¹ * y * σ) := by simp [mul_assoc]
      rw [hmul]
      exact K.mul_mem hx' hy'
    | inv x _ hx' =>
      have hinv : σ⁻¹ * x⁻¹ * σ = (σ⁻¹ * x * σ)⁻¹ := by simp [mul_assoc]
      rw [hinv]
      exact K.inv_mem hx'

private lemma mem_normalizer_closure_pair {H : Type*} [Group H]
    (a b g : H)
    (ha1 : g * a * g⁻¹ ∈ Subgroup.closure ({a, b} : Set H))
    (hb1 : g * b * g⁻¹ ∈ Subgroup.closure ({a, b} : Set H))
    (ha2 : g⁻¹ * a * g ∈ Subgroup.closure ({a, b} : Set H))
    (hb2 : g⁻¹ * b * g ∈ Subgroup.closure ({a, b} : Set H)) :
    g ∈ Subgroup.normalizer (Subgroup.closure ({a, b} : Set H)) := by
  let K := Subgroup.closure ({a, b} : Set H)
  refine mem_normalizer_of_conj_mem K g (fun x hx => ?_) (fun y hy => ?_)
  · induction hx using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ha1
      · exact hb1
    | one => simp
    | mul x y _ _ hx' hy' =>
      have hmul : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by simp [mul_assoc]
      rw [hmul]
      exact K.mul_mem hx' hy'
    | inv x _ hx' =>
      have hinv : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by simp [mul_assoc]
      rw [hinv]
      exact K.inv_mem hx'
  · induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ha2
      · exact hb2
    | one => simp
    | mul x y _ _ hx' hy' =>
      have hmul : g⁻¹ * (x * y) * g = (g⁻¹ * x * g) * (g⁻¹ * y * g) := by simp [mul_assoc]
      rw [hmul]
      exact K.mul_mem hx' hy'
    | inv x _ hx' =>
      have hinv : g⁻¹ * x⁻¹ * g = (g⁻¹ * x * g)⁻¹ := by simp [mul_assoc]
      rw [hinv]
      exact K.inv_mem hx'

private lemma subgroupOf_normal_of_le_normalizer {H : Type*} [Group H]
    (G K : Subgroup H) (hnorm : G ≤ Subgroup.normalizer K) :
    (K.subgroupOf G).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  exact (Subgroup.mem_normalizer_iff.mp (hnorm g.2) x).mp hx

private lemma subgroupOf_index_eq_of_card_eq {H : Type*} [Group H]
    (G K : Subgroup H) (hKG : K ≤ G) {n p : ℕ} (hn : 0 < n)
    (hG : Nat.card G = n * p) (hK : Nat.card K = n) :
    (K.subgroupOf G).index = p := by
  have hK' : Nat.card (K.subgroupOf G) = n :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKG).toEquiv).trans hK
  have hidx := (K.subgroupOf G).index_mul_card
  rw [hK', hG, mul_comm n p] at hidx
  exact Nat.eq_of_mul_eq_mul_right hn hidx

private lemma zmod_unit_order_prime_mod_eq_one {n p : ℕ} [NeZero n]
    (hp : p.Prime) (hdvd : p ∣ n) (u : (ZMod n)ˣ) (hu : orderOf u = p) :
    ∃ m : ℕ, (u : ZMod n).val = 1 + p * m := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  let v : (ZMod p)ˣ := ZMod.unitsMap hdvd u
  have hvp : orderOf v ∣ p := by simpa [hu] using orderOf_map_dvd (ZMod.unitsMap hdvd) u
  have hvcard : orderOf v ∣ p - 1 := by
    simpa [ZMod.card_units_eq_totient, Nat.totient_prime hp] using orderOf_dvd_card (x := v)
  have hcop : Nat.Coprime p (p - 1) := by
    have hp_pos : 0 < p := hp.pos
    refine Nat.coprime_of_dvd' fun q _ hqp hqp1 => ?_
    have hdvd1 : q ∣ p - (p - 1) := Nat.dvd_sub hqp hqp1
    have hsub1 : p - (p - 1) = 1 := by omega
    rwa [hsub1] at hdvd1
  have hv1 : v = 1 :=
    orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hvp hvcard))
  have hcast : ((u : ZMod n).val : ZMod p) = 1 := by
    calc
      ((u : ZMod n).val : ZMod p)
          = (ZMod.castHom hdvd (ZMod p)) ((u : ZMod n).val : ZMod n) :=
        (ZMod.cast_natCast hdvd (u : ZMod n).val).symm
      _ = (ZMod.castHom hdvd (ZMod p)) (u : ZMod n) := by rw [ZMod.natCast_zmod_val]
      _ = ((v : (ZMod p)ˣ) : ZMod p) := rfl
      _ = 1 := by rw [hv1, Units.val_one]
  have hmod : (u : ZMod n).val % p = 1 := by
    have hcast' : ((u : ZMod n).val : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hcast
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp.one_lt] at hcast'
    exact hcast'
  refine ⟨(u : ZMod n).val / p, ?_⟩
  have hdiv := Nat.div_add_mod (u : ZMod n).val p
  omega

private lemma mem_closure_singleton_of_pow_eq_one {H : Type*} [Group H]
    {g : H} {k : ℕ} (hk : 0 < k) (hgk : g ^ k = 1) {x : H}
    (hx : x ∈ Subgroup.closure ({g} : Set H)) : ∃ a : ℕ, g ^ a = x := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    exact ⟨1, by simp [hy]⟩
  | one => exact ⟨0, pow_zero g⟩
  | mul x y _ _ hx' hy' =>
    obtain ⟨a, rfl⟩ := hx'
    obtain ⟨b, rfl⟩ := hy'
    exact ⟨a + b, pow_add g a b⟩
  | inv x _ hx' =>
    obtain ⟨a, rfl⟩ := hx'
    have hinv : g⁻¹ = g ^ (k - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel hk, hgk]
    refine ⟨(k - 1) * a, ?_⟩
    rw [← inv_pow, hinv, ← pow_mul]

private lemma not_pretransitive_subgroupOf_pair {n p k : ℕ} [NeZero n]
    (hp : p.Prime) (hdvd : p ∣ n) (e : ZMod n ≃ Fin n)
    (τ σ : Equiv.Perm (Fin n))
    (hτ_pow : ∀ (a : ℕ) (x : ZMod n), (τ ^ a) (e x) = e (x + (a : ZMod n)))
    (hσ_act : ∀ x : ZMod n, σ (e x) = e ((k : ZMod n) * x))
    (hτ_n : τ ^ n = 1) (hσ_p : σ ^ p = 1)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    ¬ MulAction.IsPretransitive ((Subgroup.closure {σ, τ ^ p}).subgroupOf G) (Fin n) := by
  intro htrans
  have hn_pos : 0 < n := NeZero.pos n
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    ((Subgroup.closure {σ, τ ^ p}).subgroupOf G) (e 0) (e 1)
  have hg_mem : ((g : G) : Equiv.Perm (Fin n)) ∈ Subgroup.closure {σ, τ ^ p} := g.2
  let P : Equiv.Perm (Fin n) → Prop :=
    fun f => ∀ c : ℕ, ∃ c' : ℕ, f (e ((p * c : ℕ) : ZMod n)) = e ((p * c' : ℕ) : ZMod n)
  have hP_one : P 1 := fun c => ⟨c, rfl⟩
  have hP_mul : ∀ {f₁ f₂}, P f₁ → P f₂ → P (f₁ * f₂) := by
    intro f₁ f₂ hf₁ hf₂ c
    obtain ⟨c₁, hc₁⟩ := hf₂ c
    obtain ⟨c₂, hc₂⟩ := hf₁ c₁
    exact ⟨c₂, by rw [Equiv.Perm.mul_apply, hc₁, hc₂]⟩
  have hP_pow : ∀ {f}, P f → ∀ r : ℕ, P (f ^ r) := by
    intro f hf r
    induction r with
    | zero => simpa using hP_one
    | succ r ih =>
      rw [pow_succ']
      exact hP_mul hf ih
  have hP_σ : P σ := by
    intro c
    refine ⟨k * c, ?_⟩
    rw [hσ_act]
    congr 1
    push_cast
    ring
  have hP_τp : P (τ ^ p) := by
    intro c
    refine ⟨c + 1, ?_⟩
    rw [hτ_pow]
    congr 1
    push_cast
    ring
  have hP_σ_inv : P σ⁻¹ := by
    have hinv : σ⁻¹ = σ ^ (p - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel hp.pos, hσ_p]
    rw [hinv]
    exact hP_pow hP_σ (p - 1)
  have hP_τp_inv : P (τ ^ p)⁻¹ := by
    have hτp_n : (τ ^ p) ^ n = 1 := by
      rw [← pow_mul, mul_comm p n, pow_mul, hτ_n, one_pow]
    have hinv : (τ ^ p)⁻¹ = (τ ^ p) ^ (n - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel hn_pos, hτp_n]
    rw [hinv]
    exact hP_pow hP_τp (n - 1)
  have hQ : ∀ f ∈ Subgroup.closure ({σ, τ ^ p} : Set (Equiv.Perm (Fin n))), P f ∧ P f⁻¹ := by
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨hP_σ, hP_σ_inv⟩
      · exact ⟨hP_τp, hP_τp_inv⟩
    | one => exact ⟨hP_one, by simpa using hP_one⟩
    | mul f₁ f₂ _ _ hf₁ hf₂ =>
      exact ⟨hP_mul hf₁.1 hf₂.1, by rw [mul_inv_rev]; exact hP_mul hf₂.2 hf₁.2⟩
    | inv f _ hf' => exact ⟨hf'.2, by simpa using hf'.1⟩
  obtain ⟨c', hc'⟩ := (hQ _ hg_mem).1 0
  have h0_eq : ((p * 0 : ℕ) : ZMod n) = 0 := by simp
  rw [h0_eq] at hc'
  have hact : ((g : G) : Equiv.Perm (Fin n)) (e 0) = e 1 := hg
  rw [hc'] at hact
  have hzmod : ((p * c' : ℕ) : ZMod n) = 1 := e.injective hact
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hcontra : (0 : ZMod p) = 1 := by
    calc
      (0 : ZMod p) = (p : ZMod p) * (c' : ZMod p) := by simp
      _ = ((p * c' : ℕ) : ZMod p) := by push_cast; ring
      _ = (ZMod.castHom hdvd (ZMod p)) ((p * c' : ℕ) : ZMod n) :=
        (ZMod.cast_natCast hdvd (p * c')).symm
      _ = (ZMod.castHom hdvd (ZMod p)) (1 : ZMod n) := by rw [hzmod]
      _ = 1 := map_one _
  exact zero_ne_one hcontra

private lemma tau_mem_normalizer_closure_pair {H : Type*} [Group H]
    (τ σ : H) {n p k m : ℕ} (hn : 0 < n) (hk : k = 1 + p * m)
    (hτ_n : τ ^ n = 1) (hconj : σ * τ * σ⁻¹ = τ ^ k) :
    τ ∈ Subgroup.normalizer (Subgroup.closure ({σ, τ ^ p} : Set H)) := by
  let K := Subgroup.closure ({σ, τ ^ p} : Set H)
  have hτpK : τ ^ p ∈ K := Subgroup.subset_closure (by simp)
  have hσK : σ ∈ K := Subgroup.subset_closure (by simp)
  have hτ_σ_conj : τ * σ * τ⁻¹ ∈ K := by
    have hτinv : τ⁻¹ = τ ^ (n - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel hn, hτ_n]
    have hpow_eq : 1 + k * (n - 1) = n + p * (m * (n - 1)) := by
      have h1n : 1 + (n - 1) = n := Nat.add_sub_cancel' hn
      calc
        1 + k * (n - 1) = 1 + (1 + p * m) * (n - 1) := by rw [hk]
        _ = 1 + (n - 1) + p * (m * (n - 1)) := by ring
        _ = n + p * (m * (n - 1)) := by rw [h1n]
    have heq : τ * σ * τ⁻¹ = (τ ^ p) ^ (m * (n - 1)) * σ := by
      calc
        τ * σ * τ⁻¹ = τ * (σ * τ⁻¹ * σ⁻¹) * σ := by simp [mul_assoc]
        _ = τ * (σ * τ ^ (n - 1) * σ⁻¹) * σ := by rw [hτinv]
        _ = τ * ((σ * τ * σ⁻¹) ^ (n - 1)) * σ := by rw [conj_pow]
        _ = τ * ((τ ^ k) ^ (n - 1)) * σ := by rw [hconj]
        _ = (τ * τ ^ (k * (n - 1))) * σ := by rw [← pow_mul]
        _ = τ ^ (k * (n - 1) + 1) * σ := by rw [← pow_succ']
        _ = τ ^ (1 + k * (n - 1)) * σ := by rw [Nat.add_comm (k * (n - 1)) 1]
        _ = τ ^ (n + p * (m * (n - 1))) * σ := by rw [hpow_eq]
        _ = (τ ^ n * (τ ^ p) ^ (m * (n - 1))) * σ := by rw [pow_add, pow_mul]
        _ = (τ ^ p) ^ (m * (n - 1)) * σ := by rw [hτ_n, one_mul]
    rw [heq]
    exact K.mul_mem (K.pow_mem hτpK _) hσK
  have hτinv_σ_conj : τ⁻¹ * σ * τ ∈ K := by
    have hστ : σ * τ = τ * (τ ^ p) ^ m * σ := by
      calc
        σ * τ = (σ * τ * σ⁻¹) * σ := by simp [mul_assoc]
        _ = τ ^ k * σ := by rw [hconj]
        _ = τ ^ (1 + p * m) * σ := by rw [hk]
        _ = τ * (τ ^ p) ^ m * σ := by rw [pow_add, pow_one, pow_mul]
    have heq : τ⁻¹ * σ * τ = (τ ^ p) ^ m * σ := by
      calc
        τ⁻¹ * σ * τ = τ⁻¹ * (σ * τ) := by rw [mul_assoc]
        _ = τ⁻¹ * (τ * (τ ^ p) ^ m * σ) := by rw [hστ]
        _ = (τ⁻¹ * τ) * ((τ ^ p) ^ m * σ) := by simp [mul_assoc]
        _ = (τ ^ p) ^ m * σ := by rw [inv_mul_cancel, one_mul]
    rw [heq]
    exact K.mul_mem (K.pow_mem hτpK _) hσK
  have hτ_τp_conj : τ * τ ^ p * τ⁻¹ ∈ K := by
    have heq : τ * τ ^ p * τ⁻¹ = τ ^ p := by
      rw [← pow_succ', pow_succ, mul_assoc, mul_inv_cancel, mul_one]
    rwa [heq]
  have hτinv_τp_conj : τ⁻¹ * τ ^ p * τ ∈ K := by
    have heq : τ⁻¹ * τ ^ p * τ = τ ^ p := by
      calc
        τ⁻¹ * τ ^ p * τ = τ⁻¹ * (τ ^ p * τ) := by rw [mul_assoc]
        _ = τ⁻¹ * (τ * τ ^ p) := by rw [pow_mul_comm']
        _ = (τ⁻¹ * τ) * τ ^ p := by rw [mul_assoc]
        _ = τ ^ p := by rw [inv_mul_cancel, one_mul]
    rwa [heq]
  exact mem_normalizer_closure_pair σ (τ ^ p) τ hτ_σ_conj hτ_τp_conj hτinv_σ_conj hτinv_τp_conj

private lemma pretransitive_subgroupOf_singleton {n : ℕ} [NeZero n]
    (e : ZMod n ≃ Fin n) (τ : Equiv.Perm (Fin n))
    (hτ_pow : ∀ (a : ℕ) (x : ZMod n), (τ ^ a) (e x) = e (x + (a : ZMod n)))
    (G : Subgroup (Equiv.Perm (Fin n))) (hTG : Subgroup.closure {τ} ≤ G) :
    MulAction.IsPretransitive ((Subgroup.closure {τ}).subgroupOf G) (Fin n) := by
  refine ⟨fun x y => ?_⟩
  let a : ℕ := (e.symm y - e.symm x).val
  have ha_mem : τ ^ a ∈ Subgroup.closure ({τ} : Set (Equiv.Perm (Fin n))) :=
    (Subgroup.closure {τ}).pow_mem (Subgroup.subset_closure rfl) a
  refine ⟨⟨⟨τ ^ a, hTG ha_mem⟩, ha_mem⟩, ?_⟩
  change (τ ^ a) x = y
  conv_lhs => rw [← e.apply_symm_apply x]
  rw [hτ_pow, ZMod.natCast_zmod_val, add_sub_cancel, e.apply_symm_apply]

private lemma perm_addRight_mulLeft_properties {n p : ℕ} [NeZero n]
    (hp : p.Prime) (u : (ZMod n)ˣ) (hu_ord : orderOf u = p) :
    let e : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
    let τ : Equiv.Perm (Fin n) := Equiv.permCongrHom e (Equiv.addRight (1 : ZMod n))
    let σ : Equiv.Perm (Fin n) :=
      Equiv.permCongrHom e (MulAction.toPermHom (ZMod n)ˣ (ZMod n) u)
    (∀ (a : ℕ) (x : ZMod n), (τ ^ a) (e x) = e (x + (a : ZMod n))) ∧
    (∀ (a : ℕ) (x : ZMod n), (σ ^ a) (e x) = e (((u ^ a : (ZMod n)ˣ) : ZMod n) * x)) ∧
    τ ^ n = 1 ∧
    orderOf τ = n ∧
    σ ^ p = 1 ∧
    orderOf σ = p ∧
    σ * τ * σ⁻¹ = τ ^ (u : ZMod n).val := by
  intro e τ σ
  let φe : Equiv.Perm (ZMod n) ≃* Equiv.Perm (Fin n) := Equiv.permCongrHom e
  let τ₀ : Equiv.Perm (ZMod n) := Equiv.addRight (1 : ZMod n)
  let σ₀ : Equiv.Perm (ZMod n) := MulAction.toPermHom (ZMod n)ˣ (ZMod n) u
  have hτ₀_pow : ∀ (a : ℕ) (x : ZMod n), (τ₀ ^ a) x = x + (a : ZMod n) := by
    intro a x
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [τ₀, add_assoc]
  have hτ_pow : ∀ (a : ℕ) (x : ZMod n), (τ ^ a) (e x) = e (x + (a : ZMod n)) := by
    intro a x
    change ((φe τ₀) ^ a) (e x) = e (x + (a : ZMod n))
    rw [← map_pow φe τ₀ a]
    change e ((τ₀ ^ a) (e.symm (e x))) = e (x + (a : ZMod n))
    rw [e.symm_apply_apply, hτ₀_pow]
  have hσ₀_pow : ∀ (a : ℕ) (x : ZMod n), (σ₀ ^ a) x = ((u ^ a : (ZMod n)ˣ) : ZMod n) * x := by
    intro a x
    rw [← map_pow]
    rfl
  have hσ_pow : ∀ (a : ℕ) (x : ZMod n),
      (σ ^ a) (e x) = e (((u ^ a : (ZMod n)ˣ) : ZMod n) * x) := by
    intro a x
    change ((φe σ₀) ^ a) (e x) = e (((u ^ a : (ZMod n)ˣ) : ZMod n) * x)
    rw [← map_pow φe σ₀ a]
    change e ((σ₀ ^ a) (e.symm (e x))) = e (((u ^ a : (ZMod n)ˣ) : ZMod n) * x)
    rw [e.symm_apply_apply, hσ₀_pow]
  have hτ₀_n : τ₀ ^ n = 1 := by
    ext x
    simp [hτ₀_pow]
  have hτ_n : τ ^ n = 1 := by
    change (φe τ₀) ^ n = 1
    rw [← map_pow φe τ₀ n, hτ₀_n, map_one]
  have hτ_ord : orderOf τ = n := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hτ_n) ?_
    have h0 : (τ ^ orderOf τ) (e 0) = (1 : Equiv.Perm (Fin n)) (e 0) := by
      rw [pow_orderOf_eq_one]
    rw [hτ_pow, zero_add, Equiv.Perm.one_apply] at h0
    exact (ZMod.natCast_eq_zero_iff (orderOf τ) n).mp (e.injective h0)
  have hσ₀_p : σ₀ ^ p = 1 := by
    ext x
    rw [hσ₀_pow, ← hu_ord, pow_orderOf_eq_one, Units.val_one, one_mul, Equiv.Perm.one_apply]
  have hσ_p : σ ^ p = 1 := by
    change (φe σ₀) ^ p = 1
    rw [← map_pow φe σ₀ p, hσ₀_p, map_one]
  have hσ_ord : orderOf σ = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hσ_p) with h1 | hp'
    · exfalso
      have hev : σ (e 1) = (1 : Equiv.Perm (Fin n)) (e 1) := by
        rw [orderOf_eq_one_iff.mp h1]
      have hσ1' := hσ_pow 1 1
      rw [pow_one, pow_one, mul_one] at hσ1'
      rw [hσ1', Equiv.Perm.one_apply] at hev
      have hu1' : u = 1 := Units.ext (e.injective hev)
      rw [hu1', orderOf_one] at hu_ord
      exact hp.ne_one hu_ord.symm
    · exact hp'
  have hconj₀ : σ₀ * τ₀ * σ₀⁻¹ = τ₀ ^ (u : ZMod n).val := by
    ext x
    have hσ₀_inv : σ₀⁻¹ x = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x := by
      rw [← map_inv]
      rfl
    have hσ₀_apply : ∀ y : ZMod n, σ₀ y = (u : ZMod n) * y := fun _ => rfl
    have hτ₀_apply : ∀ y : ZMod n, τ₀ y = y + 1 := fun _ => rfl
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ₀_inv, hτ₀_apply, hσ₀_apply, hτ₀_pow]
    rw [mul_add, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      mul_one, ZMod.natCast_zmod_val]
  have hconj : σ * τ * σ⁻¹ = τ ^ (u : ZMod n).val := by
    change (φe σ₀) * (φe τ₀) * (φe σ₀)⁻¹ = (φe τ₀) ^ (u : ZMod n).val
    rw [← map_inv φe σ₀, ← map_mul φe σ₀ τ₀, ← map_mul φe (σ₀ * τ₀) σ₀⁻¹, hconj₀, map_pow]
  exact ⟨hτ_pow, hσ_pow, hτ_n, hτ_ord, hσ_p, hσ_ord, hconj⟩

/-- Whenever a positive integer `n` has a prime factor `p` dividing `Nat.totient n`, there is a
transitive subgroup `G ≤ Equiv.Perm (Fin n)` containing normal subgroups `N₁` and `N₂` of index
`p` with `Nonempty ((↥G ⧸ N₁) ≃* (↥G ⧸ N₂))`, such that `N₁` acts transitively on `Fin n` and
`N₂` does not act transitively on `Fin n`. -/
theorem exists_transitive_subgroup_normal_transitive_and_nonTransitive
    {n p : ℕ} [NeZero n] (hp : p.Prime) (hdvd : p ∣ n) (hphi : p ∣ Nat.totient n) :
    ∃ (G : Subgroup (Equiv.Perm (Fin n))) (N₁ N₂ : Subgroup G)
      (_ : N₁.Normal) (_ : N₂.Normal),
      MulAction.IsPretransitive G (Fin n) ∧
      MulAction.IsPretransitive N₁ (Fin n) ∧
      ¬ MulAction.IsPretransitive N₂ (Fin n) ∧
      N₁.index = p ∧ N₂.index = p ∧
      Nonempty ((↥G ⧸ N₁) ≃* (↥G ⧸ N₂)) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hcard_units : p ∣ Fintype.card (ZMod n)ˣ := by
    rwa [ZMod.card_units_eq_totient n]
  obtain ⟨u, hu_ord⟩ := @exists_prime_orderOf_dvd_card _ _ _ p ⟨hp⟩ hcard_units
  obtain ⟨m, hm_val⟩ := zmod_unit_order_prime_mod_eq_one hp hdvd u hu_ord
  let k : ℕ := (u : ZMod n).val
  have huk : (u : ZMod n) = (k : ZMod n) := (ZMod.natCast_zmod_val (u : ZMod n)).symm
  let e : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
  let τ : Equiv.Perm (Fin n) := Equiv.permCongrHom e (Equiv.addRight (1 : ZMod n))
  let σ : Equiv.Perm (Fin n) :=
    Equiv.permCongrHom e (MulAction.toPermHom (ZMod n)ˣ (ZMod n) u)
  obtain ⟨hτ_pow, hσ_pow, hτ_n, hτ_ord, hσ_p, hσ_ord, hconj⟩ :=
    perm_addRight_mulLeft_properties hp u hu_ord
  let T : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {τ}
  let S : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {σ}
  let Tp : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {τ ^ p}
  let G : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {τ, σ}
  have hTG_eq : T ⊔ S = G := by
    rw [← Subgroup.closure_union]
    rfl
  have hTG : T ≤ G := hTG_eq ▸ le_sup_left
  have hSG : S ≤ G := hTG_eq ▸ le_sup_right
  have hTpT : Tp ≤ T := (Subgroup.closure_le T).mpr (Set.singleton_subset_iff.mpr
    (T.pow_mem (Subgroup.subset_closure rfl) p))
  have hN₂_eq : Tp ⊔ S = Subgroup.closure {σ, τ ^ p} := by
    rw [sup_comm, ← Subgroup.closure_union]
    rfl
  have hN₂G : Subgroup.closure {σ, τ ^ p} ≤ G := by
    rw [← hN₂_eq]
    exact sup_le (hTpT.trans hTG) hSG
  have hdisj_TS : Disjoint T S := by
    rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_inf] at hx
    obtain ⟨a, rfl⟩ := mem_closure_singleton_of_pow_eq_one hn_pos hτ_n hx.1
    obtain ⟨b, hab⟩ := mem_closure_singleton_of_pow_eq_one hp.pos hσ_p hx.2
    have h0 : (τ ^ a) (e 0) = (σ ^ b) (e 0) := by rw [hab]
    rw [hτ_pow, hσ_pow, zero_add, mul_zero] at h0
    obtain ⟨q, rfl⟩ := (ZMod.natCast_eq_zero_iff a n).mp (e.injective h0)
    rw [Subgroup.mem_bot, pow_mul, hτ_n, one_pow]
  have hS_norm_T : S ≤ Subgroup.normalizer T := by
    dsimp only [S]
    refine (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
      (mem_normalizer_closure_singleton τ σ hp.pos hσ_p hconj))
  have hG_norm_T : G ≤ Subgroup.normalizer T := by
    rw [← hTG_eq]
    exact sup_le Subgroup.le_normalizer hS_norm_T
  have hconj_p : σ * (τ ^ p) * σ⁻¹ = (τ ^ p) ^ k := by
    rw [← conj_pow, hconj, ← pow_mul, mul_comm k p, pow_mul]
  have hS_norm_Tp : S ≤ Subgroup.normalizer Tp := by
    dsimp only [S]
    refine (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
      (mem_normalizer_closure_singleton (τ ^ p) σ hp.pos hσ_p hconj_p))
  have hτ_norm_N₂ :
      τ ∈ Subgroup.normalizer (Subgroup.closure ({σ, τ ^ p} : Set (Equiv.Perm (Fin n)))) :=
    tau_mem_normalizer_closure_pair τ σ hn_pos hm_val hτ_n hconj
  have hG_norm_N₂ : G ≤ Subgroup.normalizer (Subgroup.closure {σ, τ ^ p}) := by
    dsimp only [G]
    refine (Subgroup.closure_le (Subgroup.normalizer _)).mpr ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact hτ_norm_N₂
    · exact Subgroup.le_normalizer (Subgroup.subset_closure (by simp))
  let N₁ : Subgroup G := T.subgroupOf G
  let N₂ : Subgroup G := (Subgroup.closure {σ, τ ^ p}).subgroupOf G
  have hN₁_norm : N₁.Normal := subgroupOf_normal_of_le_normalizer G T hG_norm_T
  have hN₂_norm : N₂.Normal := subgroupOf_normal_of_le_normalizer G _ hG_norm_N₂
  have hcard_T : Nat.card T = n := by
    dsimp only [T]
    rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers, hτ_ord]
  have hcard_S : Nat.card S = p := by
    dsimp only [S]
    rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers, hσ_ord]
  have hcard_Tp : Nat.card Tp = n / p := by
    dsimp only [Tp]
    rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers, orderOf_pow, hτ_ord,
      Nat.gcd_eq_right hdvd]
  have hcard_G : Nat.card G = n * p := by
    rw [← hTG_eq, card_sup_of_disjoint_of_le_normalizer T S hdisj_TS hS_norm_T,
      hcard_T, hcard_S]
  have hcard_N₂_amb : Nat.card ↥(Subgroup.closure {σ, τ ^ p}) = n := by
    rw [← hN₂_eq, card_sup_of_disjoint_of_le_normalizer Tp S (hdisj_TS.mono_left hTpT) hS_norm_Tp,
      hcard_Tp, hcard_S, Nat.div_mul_cancel hdvd]
  have hN₁_idx : N₁.index = p :=
    subgroupOf_index_eq_of_card_eq G T hTG hn_pos hcard_G hcard_T
  have hN₂_idx : N₂.index = p :=
    subgroupOf_index_eq_of_card_eq G _ hN₂G hn_pos hcard_G hcard_N₂_amb
  have hN₁_trans : MulAction.IsPretransitive N₁ (Fin n) :=
    pretransitive_subgroupOf_singleton e τ hτ_pow G hTG
  have hG_trans : MulAction.IsPretransitive G (Fin n) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N₁ x y
    exact ⟨(g : G), hg⟩
  have hσ_act : ∀ x : ZMod n, σ (e x) = e ((k : ZMod n) * x) := by
    intro x
    have h1 := hσ_pow 1 x
    rw [pow_one, pow_one, huk] at h1
    exact h1
  have hN₂_nontrans : ¬ MulAction.IsPretransitive N₂ (Fin n) :=
    not_pretransitive_subgroupOf_pair hp hdvd e τ σ hτ_pow hσ_act hτ_n hσ_p G
  have hquot_equiv : Nonempty ((↥G ⧸ N₁) ≃* (↥G ⧸ N₂)) := by
    have hp_fact : Fact p.Prime := ⟨hp⟩
    have hcard₁ : Nat.card (↥G ⧸ N₁) = p := (Subgroup.index_eq_card N₁).symm.trans hN₁_idx
    have hcard₂ : Nat.card (↥G ⧸ N₂) = p := (Subgroup.index_eq_card N₂).symm.trans hN₂_idx
    exact ⟨mulEquivOfPrimeCardEq hcard₁ hcard₂⟩
  exact ⟨G, N₁, N₂, hN₁_norm, hN₂_norm, hG_trans, hN₁_trans, hN₂_nontrans,
    hN₁_idx, hN₂_idx, hquot_equiv⟩

/-- Concrete intended-domain witness at `n = 6` and `p = 2` (`φ(6) = 2`): there exists a
transitive subgroup `G ≤ Equiv.Perm (Fin 6)` with normal subgroups `N₁` and `N₂` of index `2`
such that `↥G ⧸ N₁ ≃* ↥G ⧸ N₂`, `N₁` is transitive on `Fin 6`, and `N₂` is not transitive. -/
theorem exists_transitive_subgroup_witness_six :
    ∃ (G : Subgroup (Equiv.Perm (Fin 6))) (N₁ N₂ : Subgroup G)
      (_ : N₁.Normal) (_ : N₂.Normal),
      MulAction.IsPretransitive G (Fin 6) ∧
      MulAction.IsPretransitive N₁ (Fin 6) ∧
      ¬ MulAction.IsPretransitive N₂ (Fin 6) ∧
      N₁.index = 2 ∧ N₂.index = 2 ∧
      Nonempty ((↥G ⧸ N₁) ≃* (↥G ⧸ N₂)) :=
  exists_transitive_subgroup_normal_transitive_and_nonTransitive
    Nat.prime_two (by decide) (by decide)

end Papers.arxiv_2311_11497
