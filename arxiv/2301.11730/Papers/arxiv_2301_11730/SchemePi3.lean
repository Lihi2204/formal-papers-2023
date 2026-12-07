module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Kruglik, Son Hoang Dau, Han Mao
   Kiah, Huaxiong Wang, "Two-Server Private Information Retrieval with Optimized Download Rate
   and Result Verification", arXiv:2301.11730 (v3), https://arxiv.org/abs/2301.11730v3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11730.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Scheme $\Pi_3$: Homomorphic-Hash Privately Verifiable PIR (`arXiv:2301.11730v3`, Section 3.3)

This module formalizes Section 3.3 of Kruglik–Dau–Kiah–Wang (`arXiv:2301.11730v3`), including the
order-$p$ subgroup of $(\mathbb{Z}/r\mathbb{Z})^\times$, the homomorphic hash function, scheme
$\Pi_3$, its correctness, 1-privacy, asymptotic download rate $1/2$, Theorem 3 (hash-collision
split, explicit discrete-logarithm reduction, concrete and asymptotic security bounds), Remark 1
(generalization to linearly homomorphic vector commitments), and a concrete non-vacuity instance.
All results are proved under standard Lean axioms.

## Main declarations

- `OrderPElem`, `exists_orderOf_eq_prime_of_dvd_sub_one`, `orderPElemEquiv`, `card_orderPElem`,
  `map_uniform_orderPElemEquiv`: order-$p$ elements of $(\mathbb{Z}/r\mathbb{Z})^\times$.
- `homHash`, `homHash_zero`, `homHash_add`, `homHash_smul`, `homHash_pow_p`,
  `orderOf_homHash_of_ne_one`, `homHash_pow_injective_of_ne_one`: homomorphic hash algebra.
- `schemePi3`, `schemePi3_isCorrect`, `schemePi3_isPrivate`, `pi3DownloadRate`,
  `pi3DownloadRate_lt_half`, `tendsto_pi3_downloadRate`: scheme $\Pi_3$ and its download rate.
- `hashCollisionProb`, `schemePi3_expPriV_le_hashCollision_add`, `dlogReductionPi3`,
  `hashCollisionProb_le_mul_dlogAdvantage`, `schemePi3_expPriV_le_dlogAdvantage`,
  `schemePi3_isNegligible_of_dlog`: Theorem 3 concrete and asymptotic security proofs.
- `linearCommitment_hom`, `schemePi3Commitment`, `schemePi3Commitment_isCorrect`,
  `schemePi3Commitment_isPrivate`, `bindingCollisionProb`,
  `schemePi3Commitment_expPriV_le_bindingCollision_add`: Remark 1.
- `schemePi3_nonvacuous_example`: concrete instantiation on $p = 5$, $r = 11$, $t = 1$, $m = 2$.

## Source correspondence

- `full_version.tex`, Section 3.3 (`arXiv:2301.11730v3`),
  lines 499–597 (Theorem 3 and Remark 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11730

open scoped BigOperators ENNReal

/-! ### Private PMF and Shamir Equivalence Utilities -/

private theorem pmf_bind_map_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a ↦ q.map (f a)) = q.bind fun b ↦ p.map fun a ↦ f a b :=
  PMF.bind_comm p q fun a b ↦ PMF.pure (f a b)

private theorem map_uniform_prod_fst {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype (α × β)).map Prod.fst = PMF.uniformFintype α := by
  rw [uniformFintype_prod_eq_bind, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have h : ∀ a : α, (PMF.uniformFintype β).map (fun _ : β ↦ a) = PMF.pure a :=
    fun a ↦ PMF.map_const _ _
  simp_rw [h]
  exact PMF.bind_pure _

private theorem map_uniform_prod_snd {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype (α × β)).map Prod.snd = PMF.uniformFintype β := by
  rw [uniformFintype_prod_eq_bind, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have h : (PMF.uniformFintype β).map (fun x : β ↦ x) = PMF.uniformFintype β := PMF.map_id _
  simp_rw [h]
  exact PMF.bind_const _ _

private theorem pmf_bind_add_const_le {α : Type*} (p : PMF α) (f g : α → PMF Bool) (c : ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + c) :
    (p.bind f) true ≤ (p.bind g) true + c := by
  rw [PMF.bind_apply, PMF.bind_apply]
  calc
    ∑' a, p a * f a true ≤ ∑' a, p a * (g a true + c) :=
      tsum_le_tsum fun a ↦ by gcongr; exact h a
    _ = (∑' a, p a * g a true) + (∑' a, p a * c) := by
      simp_rw [mul_add]
      exact CompleteLattice.summable.tsum_add CompleteLattice.summable
    _ = (∑' a, p a * g a true) + c := by
      rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private theorem pmf_bind_mul_left_le {α : Type*} (p : PMF α) (f g : α → PMF Bool) (c : ℝ≥0∞)
    (h : ∀ a, c * f a true ≤ g a true) :
    c * (p.bind f) true ≤ (p.bind g) true := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a ↦ ?_
  rw [mul_left_comm]
  gcongr
  exact h a

private theorem toReal_le_toReal_add_inv_sub_one {p : ℕ} [Fact p.Prime] {x y : PMF Bool}
    (h : x true ≤ y true + ((p - 1 : ℕ) : ℝ≥0∞)⁻¹) :
    (x true).toReal ≤ (y true).toReal + 1 / ((p : ℝ) - 1) := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hinv_ne : ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hp1.ne')
  have htop : y true + ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨pmf_apply_ne_top _ _, hinv_ne⟩
  have hreal := ENNReal.toReal_mono htop h
  rwa [ENNReal.toReal_add (pmf_apply_ne_top _ _) hinv_ne, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one,
    ← one_div] at hreal

private theorem map_uniform_unit_eq_le_inv {p : ℕ} [Fact p.Prime] {α : Type*}
    (f : (ZMod p)ˣ → α) (hf : Function.Injective f) (target : α) :
    ((PMF.uniformFintype (ZMod p)ˣ).map fun v ↦
      @decide (f v = target) (Classical.propDecidable _)) true ≤
      ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply]
  by_cases hex : ∃ v₀ : (ZMod p)ˣ, f v₀ = target
  · obtain ⟨v₀, hv₀⟩ := hex
    rw [tsum_eq_single v₀]
    · simp [PMF.uniformFintype_apply, ZMod.card_units_eq_totient,
        Nat.totient_prime (Fact.out : p.Prime), hv₀]
    · intro v hv
      have hne : f v ≠ target := fun h ↦ hv (hf (h.trans hv₀.symm))
      simp [hne]
  · push Not at hex
    simp [hex]

private def localShamirEquiv {K : Type*} [Field K] {m : ℕ} (v : K) (i : Fin m)
    {u : K} (hu : u ≠ 0) : (Fin m → K) ≃ (Fin m → K) where
  toFun r := scaledShamirQuery v i r u
  invFun q k := u⁻¹ * (q k - if k = i then v else 0)
  left_inv r := by ext k; simp [scaledShamirQuery_apply, hu]
  right_inv q := by ext k; simp [scaledShamirQuery_apply, mul_inv_cancel_left₀ hu]

/-! ### Order-$p$ Subgroup of `(ZMod r)ˣ` -/

/-- Elements of `(ZMod r)ˣ` having exact multiplicative order `p`. -/
abbrev OrderPElem (p r : ℕ) : Type :=
  {h : (ZMod r)ˣ // orderOf h = p}

/-- If `p` and `r` are primes with `p ∣ r - 1`, then `(ZMod r)ˣ` contains an element of exact
multiplicative order `p`. -/
theorem exists_orderOf_eq_prime_of_dvd_sub_one {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hdiv : p ∣ r - 1) : ∃ g : (ZMod r)ˣ, orderOf g = p := by
  have hcard : Fintype.card (ZMod r)ˣ = r - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : r.Prime)]
  exact exists_prime_orderOf_dvd_card p (hcard.symm ▸ hdiv)

/-- Whenever `p` and `r` are primes with `p ∣ r - 1`, the type `OrderPElem p r` is nonempty. -/
theorem nonempty_orderPElem {p r : ℕ} [Fact p.Prime] [Fact r.Prime] (hdiv : p ∣ r - 1) :
    Nonempty (OrderPElem p r) := by
  obtain ⟨g, hg⟩ := exists_orderOf_eq_prime_of_dvd_sub_one hdiv
  exact ⟨⟨g, hg⟩⟩

private theorem pow_eq_pow_of_pow_eq_one_of_modEq {G : Type*} [Monoid G] {a : G} {p m n : ℕ}
    (ha : a ^ p = 1) (hmn : m ≡ n [MOD p]) : a ^ m = a ^ n := by
  calc
    a ^ m = a ^ (m % p + p * (m / p)) := by rw [Nat.mod_add_div]
    _ = a ^ (m % p) * (a ^ p) ^ (m / p) := by rw [pow_add, pow_mul]
    _ = a ^ (m % p) := by rw [ha, one_pow, mul_one]
    _ = a ^ (n % p) := by rw [hmn]
    _ = a ^ (n % p) * (a ^ p) ^ (n / p) := by rw [ha, one_pow, mul_one]
    _ = a ^ (n % p + p * (n / p)) := by rw [pow_add, pow_mul]
    _ = a ^ n := by rw [Nat.mod_add_div]

private theorem orderOf_pow_unit_val {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    {g : G} (hg : orderOf g = p) (e : (ZMod p)ˣ) :
    orderOf (g ^ (e : ZMod p).val) = p := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < (e : ZMod p).val := Nat.pos_of_ne_zero fun h0 ↦
    e.ne_zero ((ZMod.val_eq_zero _).1 h0)
  have hcop : p.Coprime (e : ZMod p).val :=
    hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hpos (ZMod.val_lt _))
  rw [orderOf_pow' g hpos.ne', hg, hcop.gcd_eq_one, Nat.div_one]

/-- Bijection between `(ZMod p)ˣ` and `OrderPElem p r` induced by a fixed order-`p` generator `g`
of `(ZMod r)ˣ`: `e ↦ g ^ e.val`. -/
noncomputable def orderPElemEquiv {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (g : (ZMod r)ˣ) (hg : orderOf g = p) : (ZMod p)ˣ ≃ OrderPElem p r := by
  refine Equiv.ofBijective (fun e ↦ ⟨g ^ (e : ZMod p).val, orderOf_pow_unit_val hg e⟩) ⟨?_, ?_⟩
  · intro e₁ e₂ heq
    have hmod : (e₁ : ZMod p).val ≡ (e₂ : ZMod p).val [MOD p] := by
      simpa [hg] using (pow_eq_pow_iff_modEq (x := g)).1 (congrArg Subtype.val heq)
    have hval : (e₁ : ZMod p).val = (e₂ : ZMod p).val := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
    exact Units.ext (ZMod.val_injective p hval)
  · intro ⟨h, hh⟩
    have hp : p.Prime := Fact.out
    obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
    have hγ_ord : orderOf γ = Fintype.card (ZMod r)ˣ :=
      (orderOf_eq_card_of_forall_mem_zpowers hγ).trans Nat.card_eq_fintype_card
    have hp_dvd : p ∣ orderOf γ := by rw [hγ_ord, ← hg]; exact orderOf_dvd_card
    set q := orderOf γ / p
    have hqp : q * p = orderOf γ := Nat.div_mul_cancel hp_dvd
    have hpow_form : ∀ x : (ZMod r)ˣ, orderOf x = p → ∃ m : ℕ, (γ ^ q) ^ m = x := by
      intro x hx
      obtain ⟨k, rfl⟩ := hγ x
      have hpos : 0 < orderOf γ := orderOf_pos γ
      have hnn : 0 ≤ k % (orderOf γ : ℤ) :=
        Int.emod_nonneg k (Int.natCast_ne_zero.2 hpos.ne')
      set k' : ℕ := (k % (orderOf γ : ℤ)).toNat
      have hk' : γ ^ k' = γ ^ k := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
        exact zpow_mod_orderOf γ k
      have hkp : orderOf γ ∣ k' * p := by
        rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hk', ← hx]
        exact pow_orderOf_eq_one (γ ^ k)
      obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_right hp.pos (hqp.symm ▸ hkp)
      exact ⟨m, by rw [← pow_mul, ← hm, hk']⟩
    obtain ⟨a, ha⟩ := hpow_form g hg
    obtain ⟨b, hb⟩ := hpow_form h hh
    have hγ₀_p : (γ ^ q) ^ p = 1 := by rw [← pow_mul, hqp]; exact pow_orderOf_eq_one γ
    have hne0 : ∀ m : ℕ, (γ ^ q) ^ m ≠ 1 → (m : ZMod p) ≠ 0 := by
      intro m hm h0
      obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff m p).1 h0
      exact hm (by rw [pow_mul, hγ₀_p, one_pow])
    have ha0 : (a : ZMod p) ≠ 0 :=
      hne0 a (ha.symm ▸ fun h1 ↦ hp.ne_one (by rw [h1, orderOf_one] at hg; exact hg.symm))
    have hb0 : (b : ZMod p) ≠ 0 :=
      hne0 b (hb.symm ▸ fun h1 ↦ hp.ne_one (by rw [h1, orderOf_one] at hh; exact hh.symm))
    let e : (ZMod p)ˣ :=
      Units.mk0 ((b : ZMod p) * (a : ZMod p)⁻¹) (mul_ne_zero hb0 (inv_ne_zero ha0))
    refine ⟨e, Subtype.ext ?_⟩
    dsimp only
    have heq_mod : (a * (e : ZMod p).val : ZMod p) = (b : ZMod p) := by
      rw [ZMod.natCast_zmod_val]
      change (a : ZMod p) * ((b : ZMod p) * (a : ZMod p)⁻¹) = (b : ZMod p)
      rw [mul_comm (b : ZMod p), ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    have hmod : a * (e : ZMod p).val ≡ b [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ p).1 (by simpa [Nat.cast_mul] using heq_mod)
    rw [← ha, ← pow_mul, pow_eq_pow_of_pow_eq_one_of_modEq hγ₀_p hmod, hb]

@[simp]
theorem orderPElemEquiv_apply {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (g : (ZMod r)ˣ) (hg : orderOf g = p) (e : (ZMod p)ˣ) :
    (orderPElemEquiv g hg e).val = g ^ (e : ZMod p).val := by
  rfl

/-- There are exactly `p - 1` elements of order `p` in `(ZMod r)ˣ` when `p ∣ r - 1`. -/
theorem card_orderPElem {p r : ℕ} [Fact p.Prime] [Fact r.Prime] [Fintype (OrderPElem p r)]
    (hdiv : p ∣ r - 1) : Fintype.card (OrderPElem p r) = p - 1 := by
  obtain ⟨g, hg⟩ := exists_orderOf_eq_prime_of_dvd_sub_one hdiv
  rw [Fintype.card_congr (orderPElemEquiv g hg).symm, ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : p.Prime)]

/-- Pushing forward the uniform distribution on `(ZMod p)ˣ` along `orderPElemEquiv g hg` produces
the uniform distribution on `OrderPElem p r`. -/
theorem map_uniform_orderPElemEquiv {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    [Fintype (OrderPElem p r)] (g : (ZMod r)ˣ) (hg : orderOf g = p) :
    have : Nonempty (OrderPElem p r) := ⟨⟨g, hg⟩⟩
    (PMF.uniformFintype (ZMod p)ˣ).map (orderPElemEquiv g hg) =
      PMF.uniformFintype (OrderPElem p r) := by
  have : Nonempty (OrderPElem p r) := ⟨⟨g, hg⟩⟩
  exact map_uniformFintype_equiv (orderPElemEquiv g hg)

/-! ### Homomorphic Hash Function -/

/-- Homomorphic hash $h(w) = \prod_{l=1}^t g_l^{w_l} \bmod r$ on a `ZMod p`-vector space `F`
with fixed basis `B` of dimension `t` and order-`p` elements `gs : Fin t → OrderPElem p r`. -/
def homHash {p r t : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) (gs : Fin t → OrderPElem p r) (w : F) : (ZMod r)ˣ :=
  ∏ l : Fin t, (gs l).val ^ (B.repr w l).val

theorem homHash_def {p r t : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) (gs : Fin t → OrderPElem p r) (w : F) :
    homHash B gs w = ∏ l : Fin t, (gs l).val ^ (B.repr w l).val := by
  rfl

@[simp]
theorem homHash_zero {p r t : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) (gs : Fin t → OrderPElem p r) :
    homHash B gs 0 = 1 := by
  simp [homHash]

private theorem orderPElem_pow_p {p r : ℕ} (x : OrderPElem p r) : x.val ^ p = 1 := by
  have h := pow_orderOf_eq_one x.val
  rwa [x.property] at h

theorem homHash_add {p r t : ℕ} [Fact p.Prime] {F : Type*} [AddCommGroup F] [Module (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) (gs : Fin t → OrderPElem p r) (w₁ w₂ : F) :
    homHash B gs (w₁ + w₂) = homHash B gs w₁ * homHash B gs w₂ := by
  rw [homHash_def, homHash_def, homHash_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hmod :
      (B.repr w₁ l + B.repr w₂ l).val ≡ (B.repr w₁ l).val + (B.repr w₂ l).val [MOD p] := by
    rw [ZMod.val_add]; exact Nat.mod_modEq _ _
  rw [map_add, Finsupp.add_apply,
    pow_eq_pow_of_pow_eq_one_of_modEq (orderPElem_pow_p (gs l)) hmod, pow_add]

theorem homHash_smul {p r t : ℕ} [Fact p.Prime] {F : Type*} [AddCommGroup F] [Module (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) (gs : Fin t → OrderPElem p r) (c : ZMod p) (w : F) :
    homHash B gs (c • w) = (homHash B gs w) ^ c.val := by
  rw [homHash_def, homHash_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hmod : (c * B.repr w l).val ≡ (B.repr w l).val * c.val [MOD p] := by
    rw [ZMod.val_mul, mul_comm]; exact Nat.mod_modEq _ _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
    pow_eq_pow_of_pow_eq_one_of_modEq (orderPElem_pow_p (gs l)) hmod, pow_mul]

theorem homHash_pow_p {p r t : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) (gs : Fin t → OrderPElem p r) (w : F) :
    (homHash B gs w) ^ p = 1 := by
  rw [homHash_def, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  rw [← pow_mul, mul_comm, pow_mul, orderPElem_pow_p (gs l), one_pow]

theorem homHash_smul_eq_one_iff {p r t : ℕ} [Fact p.Prime] {F : Type*} [AddCommGroup F]
    [Module (ZMod p) F] (B : Module.Basis (Fin t) (ZMod p) F) (gs : Fin t → OrderPElem p r)
    {c : ZMod p} (hc : c ≠ 0) (w : F) :
    homHash B gs (c • w) = 1 ↔ homHash B gs w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [homHash_smul, h, one_pow]⟩
  have h1 : homHash B gs (c⁻¹ • (c • w)) = 1 := by rw [homHash_smul, h, one_pow]
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1

theorem orderOf_homHash_of_ne_one {p r t : ℕ} [Fact p.Prime] {F : Type*} [AddCommGroup F]
    [Module (ZMod p) F] (B : Module.Basis (Fin t) (ZMod p) F) (gs : Fin t → OrderPElem p r)
    {w : F} (hw : homHash B gs w ≠ 1) :
    orderOf (homHash B gs w) = p := by
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).1
      (orderOf_dvd_iff_pow_eq_one.2 (homHash_pow_p B gs w)) with h1 | hp
  · exact absurd (orderOf_eq_one_iff.1 h1) hw
  · exact hp

theorem homHash_pow_injective_of_ne_one {p r t : ℕ} [Fact p.Prime] {F : Type*} [AddCommGroup F]
    [Module (ZMod p) F] (B : Module.Basis (Fin t) (ZMod p) F) (gs : Fin t → OrderPElem p r)
    {w : F} (hw : homHash B gs w ≠ 1) {v₁ v₂ : ZMod p}
    (h : (homHash B gs w) ^ v₁.val = (homHash B gs w) ^ v₂.val) :
    v₁ = v₂ := by
  have hmod : v₁.val ≡ v₂.val [MOD p] := by
    simpa [orderOf_homHash_of_ne_one B gs hw] using
      (pow_eq_pow_iff_modEq (x := homHash B gs w)).1 h
  have hval : v₁.val = v₂.val := by
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
  exact ZMod.val_injective p hval

/-! ### Scheme $\Pi_3$: Construction, Correctness, Privacy, and Download Rate -/

/-- Scheme $\Pi_3$ (Section 3.3): computational privately verifiable two-server PIR scheme using
homomorphic hashes over `(ZMod r)ˣ` to compress verification tags. -/
noncomputable def schemePi3 (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hdiv : p ∣ r - 1)
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) :
    TwoServerVerifiablePIR F m (ZMod p)ˣ
      ((Fin m → ZMod p) × (Fin m → ZMod p))
      (Fin t → OrderPElem p r)
      ((Fin t → OrderPElem p r) × (ZMod p × ZMod p))
      (F × (ZMod r)ˣ) where
  queriesGen i :=
    let _ : Fintype (OrderPElem p r) := Fintype.ofFinite _
    let _ : Nonempty (OrderPElem p r) := nonempty_orderPElem hdiv
    (PMF.uniformFintype
      ((Fin t → OrderPElem p r) × (ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map
      fun ⟨gs, v, r₁, r₂⟩ ↦
        (v,
          (shamirQuery i r₁ (u₁ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p)),
          (shamirQuery i r₁ (u₂ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p)),
          gs, (gs, ((u₁ : ZMod p), (u₂ : ZMod p))))
  answerGen _ σ x gs := (innerProd σ.1 x, homHash B gs (innerProd σ.2 x))
  verify _ v π₁ π₂ auxV :=
    let a := reconCoeffA auxV.2.1 auxV.2.2
    let b := reconCoeffB auxV.2.1 auxV.2.2
    let A := a • π₁.1 + b • π₂.1
    @ite _ ((homHash B auxV.1 A) ^ (v : ZMod p).val = π₁.2 ^ a.val * π₂.2 ^ b.val)
      (Classical.propDecidable _) (some A) none

theorem schemePi3_queriesGen_def (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hdiv : p ∣ r - 1)
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (i : Fin m) :
    (schemePi3 p r hdiv F B m u₁ u₂).queriesGen i =
      let _ : Fintype (OrderPElem p r) := Fintype.ofFinite _
      let _ : Nonempty (OrderPElem p r) := nonempty_orderPElem hdiv
      (PMF.uniformFintype
        ((Fin t → OrderPElem p r) × (ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map
        fun ⟨gs, v, r₁, r₂⟩ ↦
          (v,
            (shamirQuery i r₁ (u₁ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p)),
            (shamirQuery i r₁ (u₂ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p)),
            gs, (gs, ((u₁ : ZMod p), (u₂ : ZMod p)))) := by
  rfl

theorem schemePi3_answerGen_def (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hdiv : p ∣ r - 1)
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ)
    (j : Fin 2) (σ : (Fin m → ZMod p) × (Fin m → ZMod p)) (x : Fin m → F)
    (gs : Fin t → OrderPElem p r) :
    (schemePi3 p r hdiv F B m u₁ u₂).answerGen j σ x gs =
      (innerProd σ.1 x, homHash B gs (innerProd σ.2 x)) := by
  rfl

theorem schemePi3_verify_def (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hdiv : p ∣ r - 1)
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ)
    (i : Fin m) (v : (ZMod p)ˣ) (π₁ π₂ : F × (ZMod r)ˣ)
    (auxV : (Fin t → OrderPElem p r) × (ZMod p × ZMod p)) :
    (schemePi3 p r hdiv F B m u₁ u₂).verify i v π₁ π₂ auxV =
      let a := reconCoeffA auxV.2.1 auxV.2.2
      let b := reconCoeffB auxV.2.1 auxV.2.2
      let A := a • π₁.1 + b • π₂.1
      @ite _ ((homHash B auxV.1 A) ^ (v : ZMod p).val = π₁.2 ^ a.val * π₂.2 ^ b.val)
        (Classical.propDecidable _) (some A) none := by
  rfl

/-- Scheme $\Pi_3$ is correct whenever the evaluation points `u₁, u₂ : (ZMod p)ˣ` are distinct. -/
theorem schemePi3_isCorrect (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hdiv : p ∣ r - 1)
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂) :
    (schemePi3 p r hdiv F B m u₁ u₂).IsCorrect := by
  rw [TwoServerVerifiablePIR.isCorrect_iff]
  intro i x out hout
  rw [schemePi3_queriesGen_def, PMF.mem_support_map_iff] at hout
  obtain ⟨⟨gs, v, r₁, r₂⟩, _, rfl⟩ := hout
  have hu' : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  rw [schemePi3_answerGen_def, schemePi3_answerGen_def, schemePi3_verify_def]
  dsimp only
  have hA := recon_shamirQuery hu' i r₁ x
  have hV := recon_scaledShamirQuery hu' (v : ZMod p) i r₂ x
  have hchk : (homHash B gs (x i)) ^ (v : ZMod p).val =
      (homHash B gs (innerProd (scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p)) x)) ^
        (reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p)).val *
      (homHash B gs (innerProd (scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p)) x)) ^
        (reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p)).val := by
    rw [← homHash_smul, ← hV, homHash_add, homHash_smul, homHash_smul]
  rw [hA]
  split_ifs with h
  · rfl
  · exact absurd hchk h

private def pi3ViewEquiv {p r t m : ℕ} [Fact p.Prime] (i : Fin m) (u : (ZMod p)ˣ) :
    ((Fin t → OrderPElem p r) × (ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p)) ≃
      ((Fin t → OrderPElem p r) × ((Fin m → ZMod p) × (Fin m → ZMod p)) × (ZMod p)ˣ) where
  toFun := fun ⟨gs, v, r₁, r₂⟩ ↦
    (gs, (shamirQuery i r₁ (u : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u : ZMod p)), v)
  invFun := fun ⟨gs, ⟨q₁, q₂⟩, v⟩ ↦
    (gs, v,
      (localShamirEquiv (1 : ZMod p) i u.ne_zero).symm q₁,
      (localShamirEquiv (v : ZMod p) i u.ne_zero).symm q₂)
  left_inv := fun ⟨_, v, r₁, r₂⟩ ↦ by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · dsimp only
      rw [shamirQuery_eq_scaledShamirQuery]
      exact (localShamirEquiv (1 : ZMod p) i u.ne_zero).left_inv r₁
    · exact (localShamirEquiv (v : ZMod p) i u.ne_zero).left_inv r₂
  right_inv := fun ⟨_, ⟨q₁, q₂⟩, v⟩ ↦ by
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) rfl)
    · dsimp only
      rw [shamirQuery_eq_scaledShamirQuery]
      exact (localShamirEquiv (1 : ZMod p) i u.ne_zero).right_inv q₁
    · exact (localShamirEquiv (v : ZMod p) i u.ne_zero).right_inv q₂

/-- Scheme $\Pi_3$ is information-theoretically 1-private: each server's query marginal is
uniform on `(Fin m → ZMod p) × (Fin m → ZMod p)`, independently of `i`. -/
theorem schemePi3_isPrivate (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hdiv : p ∣ r - 1)
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) :
    (schemePi3 p r hdiv F B m u₁ u₂).IsPrivate := by
  let _ : Fintype (OrderPElem p r) := Fintype.ofFinite _
  let _ : Nonempty (OrderPElem p r) := nonempty_orderPElem hdiv
  have hmarg : ∀ (j : Fin 2) (i : Fin m),
      (schemePi3 p r hdiv F B m u₁ u₂).queryMarginal j i =
        PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p)) := by
    intro j i
    let u : (ZMod p)ˣ := if j = 0 then u₁ else u₂
    rw [TwoServerVerifiablePIR.queryMarginal_def, schemePi3_queriesGen_def, PMF.map_comp]
    trans (((PMF.uniformFintype
        ((Fin t → OrderPElem p r) × (ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map
        (pi3ViewEquiv (r := r) (t := t) i u)).map (Prod.fst ∘ Prod.snd))
    · rw [PMF.map_comp]
      congr 1; funext ⟨gs, v, r₁, r₂⟩
      by_cases hj : j = 0 <;> simp [hj, u, pi3ViewEquiv]
    · rw [map_uniformFintype_equiv (pi3ViewEquiv (r := r) (t := t) i u),
        ← PMF.map_comp, map_uniform_prod_snd, map_uniform_prod_fst]
  rw [TwoServerVerifiablePIR.isPrivate_iff]
  intro i i' j
  rw [hmarg j i, hmarg j i']

/-- Download rate of scheme $\Pi_3$: $\frac{t \log p}{2 (t \log p + \log r)}$. -/
noncomputable def pi3DownloadRate (t p r : ℝ) : ℝ :=
  (t * Real.log p) / (2 * (t * Real.log p + Real.log r))

theorem pi3DownloadRate_def (t p r : ℝ) :
    pi3DownloadRate t p r = (t * Real.log p) / (2 * (t * Real.log p + Real.log r)) := by
  rfl

/-- For any `t > 0`, `p > 1`, and `r > 1`, the download rate of $\Pi_3$ is strictly below $1/2$. -/
theorem pi3DownloadRate_lt_half {t p r : ℝ} (ht : 0 < t) (hp : 1 < p) (hr : 1 < r) :
    pi3DownloadRate t p r < 1 / 2 := by
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hden : 0 < 2 * (t * Real.log p + Real.log r) := by positivity
  rw [pi3DownloadRate_def, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- As the extension degree $t \to \infty$, the download rate of $\Pi_3$ approaches $1/2$ from
strictly below for any $p > 1$ and $r > 1$. -/
theorem tendsto_pi3_downloadRate {p r : ℝ} (hp : 1 < p) (hr : 1 < r) :
    Filter.Tendsto (fun t : ℕ ↦ pi3DownloadRate t p r) Filter.atTop
      (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hlogp : 0 < Real.log p := Real.log_pos hp
    have hinv : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hden : Filter.Tendsto
        (fun t : ℕ ↦ 2 * (1 + (Real.log r / Real.log p) * (t : ℝ)⁻¹))
        Filter.atTop (nhds 2) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (Real.log r / Real.log p))
      simpa using h1.const_mul 2
    have hlim : Filter.Tendsto
        (fun t : ℕ ↦ (1 : ℝ) / (2 * (1 + (Real.log r / Real.log p) * (t : ℝ)⁻¹)))
        Filter.atTop (nhds (1 / 2)) := by
      simpa [one_div] using hden.inv₀ (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hlp0 : Real.log p ≠ 0 := hlogp.ne'
    rw [pi3DownloadRate_def]
    field_simp [ht0, hlp0]
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    exact pi3DownloadRate_lt_half ht0 hp hr

/-! ### Theorem 3: Hash-Collision Split, DLog Reduction, and Asymptotic Security -/

/-- Distribution of the hash-collision indicator $\Delta_0 \neq 0 \land h(\Delta_0) = 1$
generated by adversary `A` on random `(gs, σ)`. -/
noncomputable def hashCollisionEvent (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hdiv : p ∣ r - 1)
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p))
      (Fin t → OrderPElem p r) (F × (ZMod r)ˣ))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) : PMF Bool :=
  let _ : Fintype (OrderPElem p r) := Fintype.ofFinite _
  let _ : Nonempty (OrderPElem p r) := nonempty_orderPElem hdiv
  (PMF.uniformFintype (Fin t → OrderPElem p r)).bind fun gs ↦
    (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
      (A j σ x i gs).map fun π_hat ↦
        @decide (π_hat.1 - innerProd σ.1 x ≠ 0 ∧
          homHash B gs (π_hat.1 - innerProd σ.1 x) = 1) (Classical.propDecidable _)

/-- Probability $\Pr[\mathrm{HC}]$ that adversary `A` induces a nontrivial homomorphic hash
collision $\Delta_0 \neq 0$ with $h(\Delta_0) = 1$. -/
noncomputable def hashCollisionProb (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hdiv : p ∣ r - 1)
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p))
      (Fin t → OrderPElem p r) (F × (ZMod r)ˣ))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) : ℝ :=
  ((hashCollisionEvent p r hdiv F B m A x i j) true).toReal

theorem hashCollisionProb_def (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hdiv : p ∣ r - 1)
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p))
      (Fin t → OrderPElem p r) (F × (ZMod r)ˣ))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    hashCollisionProb p r hdiv F B m A x i j =
      ((hashCollisionEvent p r hdiv F B m A x i j) true).toReal := by
  rfl

private theorem pi3_forged_iff {p r t m : ℕ} [Fact p.Prime] [Fact r.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂)
    (i : Fin m) (x : Fin m → F) (gs : Fin t → OrderPElem p r) (v : (ZMod p)ˣ)
    (r₁ r₂ : Fin m → ZMod p) (j : Fin 2) (π_hat : F × (ZMod r)ˣ) :
    let σ₁ := (shamirQuery i r₁ (u₁ : ZMod p),
      scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p))
    let σ₂ := (shamirQuery i r₁ (u₂ : ZMod p),
      scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p))
    let σ_j := if j = 0 then σ₁ else σ₂
    let σ_h := if j = 0 then σ₂ else σ₁
    let π_h := (innerProd σ_h.1 x, homHash B gs (innerProd σ_h.2 x))
    let a := reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p)
    let b := reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p)
    let c := if j = 0 then a else b
    let Δ₀ := π_hat.1 - innerProd σ_j.1 x
    let rhs := π_hat.2 ^ c.val * ((homHash B gs (innerProd σ_j.2 x)) ^ c.val)⁻¹
    let ver := fun p1 p2 : F × (ZMod r)ˣ ↦
      let A := a • p1.1 + b • p2.1
      @ite _ ((homHash B gs A) ^ (v : ZMod p).val = p1.2 ^ a.val * p2.2 ^ b.val)
        (Classical.propDecidable _) (some A) none
    isForgedOutput (x i) (if j = 0 then ver π_hat π_h else ver π_h π_hat) =
      @decide (c • Δ₀ ≠ 0 ∧ (homHash B gs (c • Δ₀)) ^ (v : ZMod p).val = rhs)
        (Classical.propDecidable _) := by
  have hu' : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  dsimp only
  set a := reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p)
  set b := reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p)
  set z₁ := innerProd (shamirQuery i r₁ (u₁ : ZMod p)) x
  set z₂ := innerProd (shamirQuery i r₁ (u₂ : ZMod p)) x
  set w₁ := innerProd (scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p)) x
  set w₂ := innerProd (scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p)) x
  have hA : a • z₁ + b • z₂ = x i := recon_shamirQuery hu' i r₁ x
  have hV : a • w₁ + b • w₂ = (v : ZMod p) • x i :=
    recon_scaledShamirQuery hu' (v : ZMod p) i r₂ x
  have hhon : (homHash B gs (x i)) ^ (v : ZMod p).val =
      (homHash B gs w₁) ^ a.val * (homHash B gs w₂) ^ b.val := by
    rw [← homHash_smul, ← hV, homHash_add, homHash_smul, homHash_smul]
  apply Bool.eq_iff_iff.2
  rw [isForgedOutput_eq_true_iff, @decide_eq_true_iff _ (Classical.propDecidable _)]
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · simp only [↓reduceIte]
    have hAhat : a • π_hat.1 + b • z₂ = x i + a • (π_hat.1 - z₁) := by rw [← hA, smul_sub]; abel
    have hne : a • π_hat.1 + b • z₂ ≠ x i ↔ a • (π_hat.1 - z₁) ≠ 0 := by
      rw [hAhat, ne_eq, add_eq_left]
    have hEq : ((homHash B gs (a • π_hat.1 + b • z₂)) ^ (v : ZMod p).val =
        π_hat.2 ^ a.val * (homHash B gs w₂) ^ b.val) ↔
        (homHash B gs (a • (π_hat.1 - z₁))) ^ (v : ZMod p).val =
        π_hat.2 ^ a.val * ((homHash B gs w₁) ^ a.val)⁻¹ := by
      rw [hAhat, homHash_add, mul_pow, hhon, mul_right_comm, mul_left_inj,
        eq_mul_inv_iff_mul_eq, mul_comm]
    split_ifs with hcond
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and]
      exact ⟨fun h ↦ ⟨hne.1 h, hEq.1 hcond⟩, fun ⟨h, _⟩ ↦ hne.2 h⟩
    · simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_and]
      exact fun _ h ↦ hcond (hEq.2 h)
  · simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
    have hAhat : a • z₁ + b • π_hat.1 = x i + b • (π_hat.1 - z₂) := by rw [← hA, smul_sub]; abel
    have hne : a • z₁ + b • π_hat.1 ≠ x i ↔ b • (π_hat.1 - z₂) ≠ 0 := by
      rw [hAhat, ne_eq, add_eq_left]
    have hEq : ((homHash B gs (a • z₁ + b • π_hat.1)) ^ (v : ZMod p).val =
        (homHash B gs w₁) ^ a.val * π_hat.2 ^ b.val) ↔
        (homHash B gs (b • (π_hat.1 - z₂))) ^ (v : ZMod p).val =
        π_hat.2 ^ b.val * ((homHash B gs w₂) ^ b.val)⁻¹ := by
      rw [hAhat, homHash_add, mul_pow, hhon, mul_assoc, mul_right_inj,
        eq_mul_inv_iff_mul_eq, mul_comm]
    split_ifs with hcond
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and]
      exact ⟨fun h ↦ ⟨hne.1 h, hEq.1 hcond⟩, fun ⟨h, _⟩ ↦ hne.2 h⟩
    · simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_and]
      exact fun _ h ↦ hcond (hEq.2 h)

/-- Theorem 3, hash-collision split (eq. (12)): the adversary's winning probability in $\Pi_3$ is
at most the homomorphic hash-collision probability plus $1/(p - 1)$. -/
theorem schemePi3_expPriV_le_hashCollision_add (p r : ℕ) [Fact p.Prime] [Fact r.Prime]
    (hdiv : p ∣ r - 1) (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p))
      (Fin t → OrderPElem p r) (F × (ZMod r)ˣ))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    (((schemePi3 p r hdiv F B m u₁ u₂).expPriV A x i j) true).toReal ≤
      hashCollisionProb p r hdiv F B m A x i j + 1 / ((p : ℝ) - 1) := by
  let _ : Fintype (OrderPElem p r) := Fintype.ofFinite _
  let _ : Nonempty (OrderPElem p r) := nonempty_orderPElem hdiv
  have hu' : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  let c : ZMod p :=
    if j = 0 then reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p)
    else reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p)
  have hc : c ≠ 0 := by
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · exact reconCoeffA_ne_zero hu' u₂.ne_zero
    · exact reconCoeffB_ne_zero hu' u₁.ne_zero
  let u : (ZMod p)ˣ := if j = 0 then u₁ else u₂
  let winFn : (Fin t → OrderPElem p r) → ((Fin m → ZMod p) × (Fin m → ZMod p)) →
      (ZMod p)ˣ → F × (ZMod r)ˣ → Bool := fun gs σ v π_hat ↦
    let Δ₀ := π_hat.1 - innerProd σ.1 x
    let rhs := π_hat.2 ^ c.val * ((homHash B gs (innerProd σ.2 x)) ^ c.val)⁻¹
    @decide (c • Δ₀ ≠ 0 ∧ (homHash B gs (c • Δ₀)) ^ (v : ZMod p).val = rhs)
      (Classical.propDecidable _)
  have hexp_eq :
      (schemePi3 p r hdiv F B m u₁ u₂).expPriV A x i j =
        (PMF.uniformFintype (Fin t → OrderPElem p r)).bind fun gs ↦
          (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
            (A j σ x i gs).bind fun π_hat ↦
              (PMF.uniformFintype (ZMod p)ˣ).map fun v ↦ winFn gs σ v π_hat := by
    rw [TwoServerVerifiablePIR.expPriV_def, schemePi3_queriesGen_def, PMF.bind_map]
    trans (((PMF.uniformFintype
        ((Fin t → OrderPElem p r) × (ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map
        (pi3ViewEquiv (r := r) (t := t) i u)).bind fun w ↦
          (A j w.2.1 x i w.1).map fun π_hat ↦ winFn w.1 w.2.1 w.2.2 π_hat)
    · rw [PMF.bind_map]
      congr 1; funext ⟨gs, v, r₁, r₂⟩
      dsimp only [Function.comp_apply, pi3ViewEquiv]
      have hσ : (if j = 0 then
            (shamirQuery i r₁ (u₁ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p))
          else
            (shamirQuery i r₁ (u₂ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p))) =
          (shamirQuery i r₁ (u : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u : ZMod p)) := by
        by_cases hj : j = 0 <;> simp [hj, u]
      simp only [hσ]
      congr 1; funext π_hat
      have h1 := pi3_forged_iff B hu i x gs v r₁ r₂ j π_hat
      dsimp only at h1
      rw [hσ] at h1
      dsimp only [winFn, c]
      rw [schemePi3_answerGen_def, schemePi3_verify_def, schemePi3_verify_def]
      convert h1 using 2
    · rw [map_uniformFintype_equiv (pi3ViewEquiv (r := r) (t := t) i u),
        uniformFintype_prod_eq_bind, PMF.bind_bind]
      congr 1; funext gs
      rw [PMF.bind_map, uniformFintype_prod_eq_bind, PMF.bind_bind]
      congr 1; funext σ
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      exact pmf_bind_map_comm _ _ fun v π_hat ↦ winFn gs σ v π_hat
  refine toReal_le_toReal_add_inv_sub_one ?_
  rw [hexp_eq, hashCollisionEvent]
  refine pmf_bind_add_const_le _ _ _ _ fun gs ↦ pmf_bind_add_const_le _ _ _ _ fun σ ↦ ?_
  change ((A j σ x i gs).bind _) true ≤ ((A j σ x i gs).bind _) true + _
  refine pmf_bind_add_const_le _ _ _ _ fun π_hat ↦ ?_
  dsimp only [Function.comp_apply]
  set Δ₀ := π_hat.1 - innerProd σ.1 x
  set rhs := π_hat.2 ^ c.val * ((homHash B gs (innerProd σ.2 x)) ^ c.val)⁻¹
  by_cases hΔ : Δ₀ = 0
  · have h0 : ((PMF.uniformFintype (ZMod p)ˣ).map fun v ↦ winFn gs σ v π_hat) true = 0 := by
      rw [PMF.map_apply]; simp [winFn, Δ₀, hΔ]
    rw [h0]; exact zero_le
  · by_cases hcol : homHash B gs Δ₀ = 1
    · have h1 : (PMF.pure (@decide (Δ₀ ≠ 0 ∧ homHash B gs Δ₀ = 1)
          (Classical.propDecidable _))) true = 1 := by simp [hΔ, hcol]
      rw [h1]; exact le_trans (PMF.coe_le_one _ _) le_self_add
    · have hne1 : homHash B gs (c • Δ₀) ≠ 1 := mt (homHash_smul_eq_one_iff B gs hc Δ₀).1 hcol
      have hcΔ : c • Δ₀ ≠ 0 := smul_ne_zero hc hΔ
      have hf_inj : Function.Injective
          (fun v : (ZMod p)ˣ ↦ (homHash B gs (c • Δ₀)) ^ (v : ZMod p).val) :=
        fun _ _ hv ↦ Units.ext (homHash_pow_injective_of_ne_one B gs hne1 hv)
      have hfn : (fun (v : (ZMod p)ˣ) ↦ winFn gs σ v π_hat) =
          fun (v : (ZMod p)ˣ) ↦
            @decide ((homHash B gs (c • Δ₀)) ^ (v : ZMod p).val = rhs)
              (Classical.propDecidable _) := by
        funext v
        apply Bool.eq_iff_iff.2
        dsimp only [winFn]
        rw [@decide_eq_true_iff _ (Classical.propDecidable _),
          @decide_eq_true_iff _ (Classical.propDecidable _)]
        exact and_iff_right hcΔ
      rw [hfn]
      exact le_trans (map_uniform_unit_eq_le_inv _ hf_inj rhs) le_add_self

/-- Explicit discrete-logarithm reduction from a homomorphic hash-collision finder for $\Pi_3$
(following Krohn–Freedman–Mazières 2004). Given challenge $h = g^\alpha$, it embeds $h$ at a
random basis coordinate $k \in \mathrm{Fin}\, t$, sets the remaining $g_l = g^{e_l}$, runs `A`,
and solves the resulting linear relation mod `p` for $\alpha$. -/
noncomputable def dlogReductionPi3 (p r : ℕ) [Fact p.Prime] [Fact r.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p))
      (Fin t → OrderPElem p r) (F × (ZMod r)ˣ))
    (x : Fin m → F) (i : Fin m) (j : Fin 2)
    (g : (ZMod r)ˣ) (hg : orderOf g = p) : (ZMod r)ˣ → PMF (ZMod p) :=
  fun h ↦
    if ht : 0 < t then
      let _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
      if hh : orderOf h = p then
        (PMF.uniformFintype (Fin t)).bind fun k ↦
          (PMF.uniformFintype (Fin t → (ZMod p)ˣ)).bind fun es ↦
            (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
              let gs : Fin t → OrderPElem p r := fun l ↦
                if l = k then ⟨h, hh⟩ else orderPElemEquiv g hg (es l)
              (A j σ x i gs).map fun π_hat ↦
                let y := B.repr (π_hat.1 - innerProd σ.1 x);
                -(y k)⁻¹ * (∑ l ∈ Finset.univ.erase k, (es l : ZMod p) * y l)
      else PMF.pure 0
    else PMF.pure 0

theorem dlogReductionPi3_def (p r : ℕ) [Fact p.Prime] [Fact r.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p))
      (Fin t → OrderPElem p r) (F × (ZMod r)ˣ))
    (x : Fin m → F) (i : Fin m) (j : Fin 2)
    (g : (ZMod r)ˣ) (hg : orderOf g = p) (h : (ZMod r)ˣ) :
    dlogReductionPi3 p r F B m A x i j g hg h =
      if ht : 0 < t then
        let _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
        if hh : orderOf h = p then
          (PMF.uniformFintype (Fin t)).bind fun k ↦
            (PMF.uniformFintype (Fin t → (ZMod p)ˣ)).bind fun es ↦
              (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
                let gs : Fin t → OrderPElem p r := fun l ↦
                  if l = k then ⟨h, hh⟩ else orderPElemEquiv g hg (es l)
                (A j σ x i gs).map fun π_hat ↦
                  let y := B.repr (π_hat.1 - innerProd σ.1 x);
                  -(y k)⁻¹ * (∑ l ∈ Finset.univ.erase k, (es l : ZMod p) * y l)
        else PMF.pure 0
      else PMF.pure 0 := by
  rfl

private def coordSwapEquiv {α : Type*} {t : ℕ} (k : Fin t) :
    (α × (Fin t → α)) ≃ (α × (Fin t → α)) where
  toFun := fun ⟨a, f⟩ ↦ (f k, Function.update f k a)
  invFun := fun ⟨a, f⟩ ↦ (f k, Function.update f k a)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp [Function.update_idem])
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp [Function.update_idem])

private theorem homHash_orderPElemEquiv_eq_pow {p r t : ℕ} [Fact p.Prime] [Fact r.Prime]
    {F : Type*} [AddCommGroup F] [Module (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) (g : (ZMod r)ˣ) (hg : orderOf g = p)
    (es : Fin t → (ZMod p)ˣ) (w : F) :
    homHash B (fun l ↦ orderPElemEquiv g hg (es l)) w =
      g ^ (∑ l : Fin t, (es l : ZMod p) * B.repr w l).val := by
  have hgp : g ^ p = 1 := hg ▸ pow_orderOf_eq_one g
  rw [homHash_def]
  have hprod :
      ∏ l : Fin t, (orderPElemEquiv g hg (es l)).val ^ (B.repr w l).val =
        g ^ (∑ l : Fin t, (es l : ZMod p).val * (B.repr w l).val) := by
    simp only [orderPElemEquiv_apply, ← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  refine pow_eq_pow_of_pow_eq_one_of_modEq hgp ?_
  apply (ZMod.natCast_eq_natCast_iff _ _ p).1
  simp

private theorem dlog_extract_of_collision {p r t : ℕ} [Fact p.Prime] [Fact r.Prime]
    {F : Type*} [AddCommGroup F] [Module (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) (g : (ZMod r)ˣ) (hg : orderOf g = p)
    (es : Fin t → (ZMod p)ˣ) (w : F) (k : Fin t)
    (hcol : homHash B (fun l ↦ orderPElemEquiv g hg (es l)) w = 1)
    (hyk : B.repr w k ≠ 0) :
    -(B.repr w k)⁻¹ * (∑ l ∈ Finset.univ.erase k, (es l : ZMod p) * B.repr w l) =
      (es k : ZMod p) := by
  rw [homHash_orderPElemEquiv_eq_pow B g hg es w] at hcol
  have hdvd : p ∣ (∑ l : Fin t, (es l : ZMod p) * B.repr w l).val := by
    have h := orderOf_dvd_iff_pow_eq_one.2 hcol
    rwa [hg] at h
  have hsum0 : ∑ l : Fin t, (es l : ZMod p) * B.repr w l = 0 :=
    (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _))
  have hsplit := Finset.add_sum_erase Finset.univ (fun l ↦ (es l : ZMod p) * B.repr w l)
    (Finset.mem_univ k)
  rw [hsum0] at hsplit
  have hneg := eq_neg_of_add_eq_zero_right hsplit
  rw [hneg, neg_mul_neg, ← mul_assoc, mul_comm (B.repr w k)⁻¹, mul_assoc,
    inv_mul_cancel₀ hyk, mul_one]

/-- Collision resistance from DLog (Krohn–Freedman–Mazières 2004): the probability that adversary
`A` induces a homomorphic hash collision is at most `t` times the DLog advantage of
`dlogReductionPi3`. -/
theorem hashCollisionProb_le_mul_dlogAdvantage (p r : ℕ) [Fact p.Prime] [Fact r.Prime]
    (hdiv : p ∣ r - 1) (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p))
      (Fin t → OrderPElem p r) (F × (ZMod r)ˣ))
    (x : Fin m → F) (i : Fin m) (j : Fin 2)
    (g : (ZMod r)ˣ) (hg : orderOf g = p) :
    hashCollisionProb p r hdiv F B m A x i j ≤
      (t : ℝ) * dlogAdvantage p g (dlogReductionPi3 p r F B m A x i j g hg) := by
  let _ : Fintype (OrderPElem p r) := Fintype.ofFinite _
  let _ : Nonempty (OrderPElem p r) := nonempty_orderPElem hdiv
  by_cases ht : t = 0
  · subst ht
    have hzero : (hashCollisionEvent p r hdiv F B m A x i j) true = 0 := by
      rw [hashCollisionEvent]
      have hinner : ∀ (gs : Fin 0 → OrderPElem p r)
          (σ : (Fin m → ZMod p) × (Fin m → ZMod p)),
          ((A j σ x i gs).map fun π_hat ↦
            @decide (π_hat.1 - innerProd σ.1 x ≠ 0 ∧
              homHash B gs (π_hat.1 - innerProd σ.1 x) = 1)
              (Classical.propDecidable _)) true = 0 := by
        intro gs σ
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.2 fun π_hat ↦ ?_
        have hΔ0 : π_hat.1 - innerProd σ.1 x = 0 :=
          B.repr.injective (by ext l; exact Fin.elim0 l)
        simp [hΔ0]
      simp [PMF.bind_apply, hinner]
    rw [hashCollisionProb_def, hzero]
    simp
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht
    let _ : Nonempty (Fin t) := ⟨⟨0, ht_pos⟩⟩
    let piEquiv : (Fin t → (ZMod p)ˣ) ≃ (Fin t → OrderPElem p r) :=
      Equiv.piCongrRight fun _ ↦ orderPElemEquiv g hg
    let checkFn : (Fin t → (ZMod p)ˣ) → ((Fin m → ZMod p) × (Fin m → ZMod p)) →
        F × (ZMod r)ˣ → Fin t → Bool := fun es σ π_hat k ↦
      let y := B.repr (π_hat.1 - innerProd σ.1 x);
      decide (-(y k)⁻¹ * (∑ l ∈ Finset.univ.erase k, (es l : ZMod p) * y l) = (es k : ZMod p))
    have hdlog_eq :
        dlogExperiment p g (dlogReductionPi3 p r F B m A x i j g hg) =
          (PMF.uniformFintype (Fin t → (ZMod p)ˣ)).bind fun es ↦
            (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
              (A j σ x i (piEquiv es)).bind fun π_hat ↦
                (PMF.uniformFintype (Fin t)).map fun k ↦ checkFn es σ π_hat k := by
      rw [dlogExperiment_def]
      have hstep1 :
          (fun α : (ZMod p)ˣ ↦
            (dlogReductionPi3 p r F B m A x i j g hg (g ^ (α : ZMod p).val)).map
              fun α' ↦ decide (α' = (α : ZMod p))) =
          fun α : (ZMod p)ˣ ↦
            (PMF.uniformFintype (Fin t)).bind fun k ↦
              (PMF.uniformFintype (Fin t → (ZMod p)ˣ)).bind fun es ↦
                (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
                  (A j σ x i (piEquiv (Function.update es k α))).map fun π_hat ↦
                    checkFn (Function.update es k α) σ π_hat k := by
        funext α
        have hord : orderOf (g ^ (α : ZMod p).val) = p := orderOf_pow_unit_val hg α
        simp only [dlogReductionPi3_def, ht_pos, hord, ↓reduceDIte, PMF.map_bind, PMF.map_comp]
        congr 1; funext k; congr 1; funext es; congr 1; funext σ
        have hgs : (fun l ↦ if l = k then ⟨g ^ (α : ZMod p).val, hord⟩
            else orderPElemEquiv g hg (es l)) = piEquiv (Function.update es k α) := by
          funext l
          by_cases hl : l = k
          · subst hl; exact Subtype.ext (by simp [piEquiv])
          · simp [piEquiv, hl]
        rw [hgs]
        congr 1; funext π_hat
        have hsum_eq :
            ∑ l ∈ Finset.univ.erase k, (es l : ZMod p) * B.repr (π_hat.1 - innerProd σ.1 x) l =
            ∑ l ∈ Finset.univ.erase k,
              (Function.update es k α l : ZMod p) * B.repr (π_hat.1 - innerProd σ.1 x) l :=
          Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.mem_erase.1 hl).1]
        dsimp only [Function.comp_apply, checkFn]
        rw [hsum_eq, Function.update_self]
      rw [hstep1, PMF.bind_comm]
      have hswap : ∀ k : Fin t,
          ((PMF.uniformFintype (ZMod p)ˣ).bind fun α ↦
            (PMF.uniformFintype (Fin t → (ZMod p)ˣ)).bind fun es ↦
              (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
                (A j σ x i (piEquiv (Function.update es k α))).map fun π_hat ↦
                  checkFn (Function.update es k α) σ π_hat k) =
          (PMF.uniformFintype (Fin t → (ZMod p)ˣ)).bind fun es' ↦
            (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
              (A j σ x i (piEquiv es')).map fun π_hat ↦ checkFn es' σ π_hat k := by
        intro k
        let Fk : (Fin t → (ZMod p)ˣ) → PMF Bool := fun es' ↦
          (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
            (A j σ x i (piEquiv es')).map fun π_hat ↦ checkFn es' σ π_hat k
        calc
          (PMF.uniformFintype (ZMod p)ˣ).bind (fun α ↦
              (PMF.uniformFintype (Fin t → (ZMod p)ˣ)).bind fun es ↦
                Fk (Function.update es k α))
            = (PMF.uniformFintype ((ZMod p)ˣ × (Fin t → (ZMod p)ˣ))).bind fun p ↦
                Fk (coordSwapEquiv k p).2 := by
              rw [uniformFintype_prod_eq_bind, PMF.bind_bind]
              congr 1; funext α; rw [PMF.bind_map]; rfl
          _ = (((PMF.uniformFintype ((ZMod p)ˣ × (Fin t → (ZMod p)ˣ))).map
                (coordSwapEquiv k)).map Prod.snd).bind Fk := by
              rw [PMF.bind_map, PMF.bind_map]; rfl
          _ = (PMF.uniformFintype (Fin t → (ZMod p)ˣ)).bind Fk := by
              rw [map_uniformFintype_equiv (coordSwapEquiv k), map_uniform_prod_snd]
      simp_rw [hswap]
      rw [PMF.bind_comm]
      congr 1; funext es; rw [PMF.bind_comm]
      congr 1; funext σ
      exact pmf_bind_map_comm _ _ fun k π_hat ↦ checkFn es σ π_hat k
    have hhc_eq :
        hashCollisionEvent p r hdiv F B m A x i j =
          (PMF.uniformFintype (Fin t → (ZMod p)ˣ)).bind fun es ↦
            (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
              (A j σ x i (piEquiv es)).map fun π_hat ↦
                @decide (π_hat.1 - innerProd σ.1 x ≠ 0 ∧
                  homHash B (piEquiv es) (π_hat.1 - innerProd σ.1 x) = 1)
                  (Classical.propDecidable _) := by
      rw [hashCollisionEvent, ← map_uniformFintype_equiv piEquiv, PMF.bind_map]
      rfl
    have henn :
        (t : ℝ≥0∞)⁻¹ * (hashCollisionEvent p r hdiv F B m A x i j) true ≤
          (dlogExperiment p g (dlogReductionPi3 p r F B m A x i j g hg)) true := by
      rw [hhc_eq, hdlog_eq]
      refine pmf_bind_mul_left_le _ _ _ _ fun es ↦ pmf_bind_mul_left_le _ _ _ _ fun σ ↦ ?_
      change _ * ((A j σ x i (piEquiv es)).bind _) true ≤ ((A j σ x i (piEquiv es)).bind _) true
      refine pmf_bind_mul_left_le _ _ _ _ fun π_hat ↦ ?_
      dsimp only [Function.comp_apply]
      set Δ₀ := π_hat.1 - innerProd σ.1 x
      by_cases hcond : Δ₀ ≠ 0 ∧ homHash B (piEquiv es) Δ₀ = 1
      · have hexk : ∃ k₀ : Fin t, B.repr Δ₀ k₀ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hcond.1 (B.repr.injective (by ext l; simpa using hall l))
        obtain ⟨k₀, hk₀⟩ := hexk
        have hwin := dlog_extract_of_collision B g hg es Δ₀ k₀ hcond.2 hk₀
        have hlhs :
            (t : ℝ≥0∞)⁻¹ * (PMF.pure (@decide (Δ₀ ≠ 0 ∧ homHash B (piEquiv es) Δ₀ = 1)
              (Classical.propDecidable _))) true = (t : ℝ≥0∞)⁻¹ := by
          simp [hcond]
        have hchk0 : checkFn es σ π_hat k₀ = true := by
          dsimp only [checkFn]
          exact decide_eq_true hwin
        rw [hlhs, PMF.map_apply]
        have hterm : (t : ℝ≥0∞)⁻¹ =
            @ite ℝ≥0∞ (true = checkFn es σ π_hat k₀) (Classical.propDecidable _)
              ((PMF.uniformFintype (Fin t)) k₀) 0 := by
          simp [PMF.uniformFintype_apply, hchk0]
        rw [hterm, tsum_fintype]
        exact Finset.single_le_sum
          (f := fun k : Fin t ↦
            @ite ℝ≥0∞ (true = checkFn es σ π_hat k) (Classical.propDecidable _)
              ((PMF.uniformFintype (Fin t)) k) 0)
          (fun _ _ ↦ zero_le) (Finset.mem_univ k₀)
      · have h0 : (PMF.pure (@decide (Δ₀ ≠ 0 ∧ homHash B (piEquiv es) Δ₀ = 1)
            (Classical.propDecidable _))) true = 0 := by simp [hcond]
        rw [h0, mul_zero]
        exact zero_le
    have hmul :
        (hashCollisionEvent p r hdiv F B m A x i j) true ≤
          (t : ℝ≥0∞) * (dlogExperiment p g (dlogReductionPi3 p r F B m A x i j g hg)) true := by
      calc
        (hashCollisionEvent p r hdiv F B m A x i j) true
          = (t : ℝ≥0∞) * ((t : ℝ≥0∞)⁻¹ * (hashCollisionEvent p r hdiv F B m A x i j) true) := by
            rw [← mul_assoc,
              ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 ht) (ENNReal.natCast_ne_top t), one_mul]
        _ ≤ _ := by gcongr
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top t) (pmf_apply_ne_top _ _)) hmul
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← hashCollisionProb_def,
      ← dlogAdvantage_def] at hreal

/-- Theorem 3 (concrete bound): for any adversary `A` and distinct evaluation points `u₁ ≠ u₂`,
the forging probability in $\Pi_3$ is at most `t · Adv^DLog(dlogReductionPi3) + 1 / (p - 1)`. -/
theorem schemePi3_expPriV_le_dlogAdvantage (p r : ℕ) [Fact p.Prime] [Fact r.Prime]
    (hdiv : p ∣ r - 1) (F : Type*) [Field F] [Algebra (ZMod p) F] {t : ℕ}
    (B : Module.Basis (Fin t) (ZMod p) F) (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p))
      (Fin t → OrderPElem p r) (F × (ZMod r)ˣ))
    (x : Fin m → F) (i : Fin m) (j : Fin 2)
    (g : (ZMod r)ˣ) (hg : orderOf g = p) :
    (((schemePi3 p r hdiv F B m u₁ u₂).expPriV A x i j) true).toReal ≤
      (t : ℝ) * dlogAdvantage p g (dlogReductionPi3 p r F B m A x i j g hg) +
        1 / ((p : ℝ) - 1) :=
  le_trans (schemePi3_expPriV_le_hashCollision_add p r hdiv F B m hu A x i j)
    (add_le_add (hashCollisionProb_le_mul_dlogAdvantage p r hdiv F B m A x i j g hg) le_rfl)

/-- Theorem 3 (asymptotic security): for any security-parameter-indexed family with
$p(\lambda) > 2^\lambda$, $p(\lambda) \mid r(\lambda) - 1$, and polynomially bounded dimension
$t(\lambda) \le C \lambda^d + C$, if the DLog advantage of `dlogReductionPi3` is negligible,
then the forging probability in $\Pi_3$ is negligible. -/
theorem schemePi3_isNegligible_of_dlog
    (p r : ℕ → ℕ) [∀ lam, Fact (p lam).Prime] [∀ lam, Fact (r lam).Prime]
    (hp : ∀ lam, 2 ^ lam < p lam) (hdiv : ∀ lam, p lam ∣ r lam - 1)
    (g : ∀ lam, (ZMod (r lam))ˣ) (hg : ∀ lam, orderOf (g lam) = p lam)
    (F : ℕ → Type*) [∀ lam, Field (F lam)] [∀ lam, Algebra (ZMod (p lam)) (F lam)]
    (t : ℕ → ℕ) (C d : ℕ) (ht : ∀ lam, t lam ≤ C * lam ^ d + C)
    (B : ∀ lam, Module.Basis (Fin (t lam)) (ZMod (p lam)) (F lam))
    (m : ℕ → ℕ) (u₁ u₂ : ∀ lam, (ZMod (p lam))ˣ) (hu : ∀ lam, u₁ lam ≠ u₂ lam)
    (A : ∀ lam, PriVAdversary (F lam) (m lam)
      ((Fin (m lam) → ZMod (p lam)) × (Fin (m lam) → ZMod (p lam)))
      (Fin (t lam) → OrderPElem (p lam) (r lam)) (F lam × (ZMod (r lam))ˣ))
    (x : ∀ lam, Fin (m lam) → F lam) (i : ∀ lam, Fin (m lam)) (j : ℕ → Fin 2)
    (hdlog : Computability.IsNegligible fun lam ↦
      dlogAdvantage (p lam) (g lam)
        (dlogReductionPi3 (p lam) (r lam) (F lam) (B lam) (m lam)
          (A lam) (x lam) (i lam) (j lam) (g lam) (hg lam))) :
    Computability.IsNegligible fun lam ↦
      (((schemePi3 (p lam) (r lam) (hdiv lam) (F lam) (B lam) (m lam)
          (u₁ lam) (u₂ lam)).expPriV (A lam) (x lam) (i lam) (j lam)) true).toReal := by
  have hsum := (isNegligible_poly_mul hdlog C d).add (isNegligible_inv_sub_one_of_two_pow_lt hp)
  refine hsum.mono ⟨0, fun lam _ ↦ ?_⟩
  have hadv_nn := dlogAdvantage_nonneg (p lam) (g lam)
    (dlogReductionPi3 (p lam) (r lam) (F lam) (B lam) (m lam)
      (A lam) (x lam) (i lam) (j lam) (g lam) (hg lam))
  have hp1 : (1 : ℝ) < (p lam : ℝ) := by exact_mod_cast (Fact.out : (p lam).Prime).one_lt
  rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (by positivity)]
  have ht_le : (t lam : ℝ) ≤ ((C * lam ^ d + C : ℕ) : ℝ) := by exact_mod_cast ht lam
  exact le_trans
    (schemePi3_expPriV_le_dlogAdvantage (p lam) (r lam) (hdiv lam) (F lam) (B lam) (m lam)
      (hu lam) (A lam) (x lam) (i lam) (j lam) (g lam) (hg lam))
    (add_le_add (mul_le_mul_of_nonneg_right ht_le hadv_nn) le_rfl)

/-! ### Remark 1: Linearly Homomorphic Vector Commitment Generalization -/

/-- Homomorphic property (eq. (13)) for any `ZMod p`-linear commitment map
`comm : F →ₗ[ZMod p] M`. -/
theorem linearCommitment_hom {p : ℕ} {F M : Type*} [AddCommGroup F] [Module (ZMod p) F]
    [AddCommGroup M] [Module (ZMod p) M] (comm : F →ₗ[ZMod p] M)
    (α₁ α₂ : ZMod p) (y₁ y₂ : F) :
    comm (α₁ • y₁ + α₂ • y₂) = α₁ • comm y₁ + α₂ • comm y₂ := by
  rw [map_add, map_smul, map_smul]

/-- Remark 1 generalization of $\Pi_3$ replacing homomorphic hashes by an arbitrary
`ZMod p`-linear vector commitment `comm : F →ₗ[ZMod p] M`. -/
noncomputable def schemePi3Commitment (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) :
    TwoServerVerifiablePIR F m (ZMod p)ˣ
      ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (ZMod p × ZMod p) (F × M) where
  queriesGen i :=
    (PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map
      fun ⟨v, r₁, r₂⟩ ↦
        (v,
          (shamirQuery i r₁ (u₁ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p)),
          (shamirQuery i r₁ (u₂ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p)),
          (), ((u₁ : ZMod p), (u₂ : ZMod p)))
  answerGen _ σ x _ := (innerProd σ.1 x, comm (innerProd σ.2 x))
  verify _ v π₁ π₂ auxV :=
    let a := reconCoeffA auxV.1 auxV.2
    let b := reconCoeffB auxV.1 auxV.2
    let A := a • π₁.1 + b • π₂.1
    @ite _ ((v : ZMod p) • comm A = a • π₁.2 + b • π₂.2)
      (Classical.propDecidable _) (some A) none

theorem schemePi3Commitment_queriesGen_def (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (i : Fin m) :
    (schemePi3Commitment p F M comm m u₁ u₂).queriesGen i =
      (PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map
        fun ⟨v, r₁, r₂⟩ ↦
          (v,
            (shamirQuery i r₁ (u₁ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p)),
            (shamirQuery i r₁ (u₂ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p)),
            (), ((u₁ : ZMod p), (u₂ : ZMod p))) := by
  rfl

theorem schemePi3Commitment_answerGen_def (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ)
    (j : Fin 2) (σ : (Fin m → ZMod p) × (Fin m → ZMod p)) (x : Fin m → F) :
    (schemePi3Commitment p F M comm m u₁ u₂).answerGen j σ x () =
      (innerProd σ.1 x, comm (innerProd σ.2 x)) := by
  rfl

theorem schemePi3Commitment_verify_def (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ)
    (i : Fin m) (v : (ZMod p)ˣ) (π₁ π₂ : F × M) (auxV : ZMod p × ZMod p) :
    (schemePi3Commitment p F M comm m u₁ u₂).verify i v π₁ π₂ auxV =
      let a := reconCoeffA auxV.1 auxV.2
      let b := reconCoeffB auxV.1 auxV.2
      let A := a • π₁.1 + b • π₂.1
      @ite _ ((v : ZMod p) • comm A = a • π₁.2 + b • π₂.2)
        (Classical.propDecidable _) (some A) none := by
  rfl

/-- Correctness of `schemePi3Commitment` for distinct evaluation points `u₁ ≠ u₂`. -/
theorem schemePi3Commitment_isCorrect (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂) :
    (schemePi3Commitment p F M comm m u₁ u₂).IsCorrect := by
  rw [TwoServerVerifiablePIR.isCorrect_iff]
  intro i x out hout
  rw [schemePi3Commitment_queriesGen_def, PMF.mem_support_map_iff] at hout
  obtain ⟨⟨v, r₁, r₂⟩, _, rfl⟩ := hout
  have hu' : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  rw [schemePi3Commitment_answerGen_def, schemePi3Commitment_answerGen_def,
    schemePi3Commitment_verify_def]
  dsimp only
  have hA := recon_shamirQuery hu' i r₁ x
  have hV := recon_scaledShamirQuery hu' (v : ZMod p) i r₂ x
  have hchk : (v : ZMod p) • comm (x i) =
      reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
        comm (innerProd (scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p)) x) +
      reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
        comm (innerProd (scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p)) x) := by
    rw [← map_smul, ← hV, linearCommitment_hom]
  rw [hA]
  simp only [hchk, ↓reduceIte]

private def commViewEquiv {p m : ℕ} [Fact p.Prime] (i : Fin m) (u : (ZMod p)ˣ) :
    ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p)) ≃
      (((Fin m → ZMod p) × (Fin m → ZMod p)) × (ZMod p)ˣ) where
  toFun := fun ⟨v, r₁, r₂⟩ ↦
    ((shamirQuery i r₁ (u : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u : ZMod p)), v)
  invFun := fun ⟨⟨q₁, q₂⟩, v⟩ ↦
    (v,
      (localShamirEquiv (1 : ZMod p) i u.ne_zero).symm q₁,
      (localShamirEquiv (v : ZMod p) i u.ne_zero).symm q₂)
  left_inv := fun ⟨v, r₁, r₂⟩ ↦ by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only
      rw [shamirQuery_eq_scaledShamirQuery]
      exact (localShamirEquiv (1 : ZMod p) i u.ne_zero).left_inv r₁
    · exact (localShamirEquiv (v : ZMod p) i u.ne_zero).left_inv r₂
  right_inv := fun ⟨⟨q₁, q₂⟩, v⟩ ↦ by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · dsimp only
      rw [shamirQuery_eq_scaledShamirQuery]
      exact (localShamirEquiv (1 : ZMod p) i u.ne_zero).right_inv q₁
    · exact (localShamirEquiv (v : ZMod p) i u.ne_zero).right_inv q₂

/-- Privacy of `schemePi3Commitment`: each server's query marginal is uniform. -/
theorem schemePi3Commitment_isPrivate (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) :
    (schemePi3Commitment p F M comm m u₁ u₂).IsPrivate := by
  have hmarg : ∀ (j : Fin 2) (i : Fin m),
      (schemePi3Commitment p F M comm m u₁ u₂).queryMarginal j i =
        PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p)) := by
    intro j i
    let u : (ZMod p)ˣ := if j = 0 then u₁ else u₂
    rw [TwoServerVerifiablePIR.queryMarginal_def, schemePi3Commitment_queriesGen_def,
      PMF.map_comp]
    trans (((PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map
        (commViewEquiv i u)).map Prod.fst)
    · rw [PMF.map_comp]
      congr 1; funext ⟨v, r₁, r₂⟩
      by_cases hj : j = 0 <;> simp [hj, u, commViewEquiv]
    · rw [map_uniformFintype_equiv (commViewEquiv i u), map_uniform_prod_fst]
  rw [TwoServerVerifiablePIR.isPrivate_iff]
  intro i i' j
  rw [hmarg j i, hmarg j i']

/-- Distribution of the binding-collision indicator
$\Delta_0 \neq 0 \land \mathrm{comm}(\Delta_0) = 0$ for a linear commitment `comm`. -/
noncomputable def bindingCollisionEvent (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) (m : ℕ)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × M))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) : PMF Bool :=
  (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
    (A j σ x i ()).map fun π_hat ↦
      @decide (π_hat.1 - innerProd σ.1 x ≠ 0 ∧ comm (π_hat.1 - innerProd σ.1 x) = 0)
        (Classical.propDecidable _)

/-- Probability that adversary `A` breaks binding of the linear commitment `comm` by producing
$\Delta_0 \neq 0$ with $\mathrm{comm}(\Delta_0) = 0$. -/
noncomputable def bindingCollisionProb (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) (m : ℕ)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × M))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) : ℝ :=
  ((bindingCollisionEvent p F M comm m A x i j) true).toReal

theorem bindingCollisionProb_def (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) (m : ℕ)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × M))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    bindingCollisionProb p F M comm m A x i j =
      ((bindingCollisionEvent p F M comm m A x i j) true).toReal := by
  rfl

private theorem comm_forged_iff {p m : ℕ} [Fact p.Prime]
    {F M : Type*} [Field F] [Algebra (ZMod p) F] [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂)
    (i : Fin m) (x : Fin m → F) (v : (ZMod p)ˣ)
    (r₁ r₂ : Fin m → ZMod p) (j : Fin 2) (π_hat : F × M) :
    let σ₁ := (shamirQuery i r₁ (u₁ : ZMod p),
      scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p))
    let σ₂ := (shamirQuery i r₁ (u₂ : ZMod p),
      scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p))
    let σ_j := if j = 0 then σ₁ else σ₂
    let σ_h := if j = 0 then σ₂ else σ₁
    let π_h := (innerProd σ_h.1 x, comm (innerProd σ_h.2 x))
    let a := reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p)
    let b := reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p)
    let c := if j = 0 then a else b
    let Δ₀ := π_hat.1 - innerProd σ_j.1 x
    let rhs := c • (π_hat.2 - comm (innerProd σ_j.2 x))
    let ver := fun p1 p2 : F × M ↦
      let A := a • p1.1 + b • p2.1
      @ite _ ((v : ZMod p) • comm A = a • p1.2 + b • p2.2)
        (Classical.propDecidable _) (some A) none
    isForgedOutput (x i) (if j = 0 then ver π_hat π_h else ver π_h π_hat) =
      @decide (c • Δ₀ ≠ 0 ∧ (v : ZMod p) • comm (c • Δ₀) = rhs)
        (Classical.propDecidable _) := by
  have hu' : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  dsimp only
  set a := reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p)
  set b := reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p)
  set z₁ := innerProd (shamirQuery i r₁ (u₁ : ZMod p)) x
  set z₂ := innerProd (shamirQuery i r₁ (u₂ : ZMod p)) x
  set w₁ := innerProd (scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p)) x
  set w₂ := innerProd (scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p)) x
  have hA : a • z₁ + b • z₂ = x i := recon_shamirQuery hu' i r₁ x
  have hV : a • w₁ + b • w₂ = (v : ZMod p) • x i :=
    recon_scaledShamirQuery hu' (v : ZMod p) i r₂ x
  have hhon : (v : ZMod p) • comm (x i) = a • comm w₁ + b • comm w₂ := by
    rw [← map_smul, ← hV, linearCommitment_hom]
  apply Bool.eq_iff_iff.2
  rw [isForgedOutput_eq_true_iff, @decide_eq_true_iff _ (Classical.propDecidable _)]
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · change (@ite _ ((v : ZMod p) • comm (a • π_hat.1 + b • z₂) = a • π_hat.2 + b • comm w₂)
        (Classical.propDecidable _) (some (a • π_hat.1 + b • z₂)) none ≠ none ∧
      @ite _ ((v : ZMod p) • comm (a • π_hat.1 + b • z₂) = a • π_hat.2 + b • comm w₂)
        (Classical.propDecidable _) (some (a • π_hat.1 + b • z₂)) none ≠ some (x i)) ↔
      (a • (π_hat.1 - z₁) ≠ 0 ∧
        (v : ZMod p) • comm (a • (π_hat.1 - z₁)) = a • (π_hat.2 - comm w₁))
    have hAhat : a • π_hat.1 + b • z₂ = x i + a • (π_hat.1 - z₁) := by rw [← hA, smul_sub]; abel
    have hne : a • π_hat.1 + b • z₂ ≠ x i ↔ a • (π_hat.1 - z₁) ≠ 0 := by
      rw [hAhat, ne_eq, add_eq_left]
    have hEq : ((v : ZMod p) • comm (a • π_hat.1 + b • z₂) = a • π_hat.2 + b • comm w₂) ↔
        (v : ZMod p) • comm (a • (π_hat.1 - z₁)) = a • (π_hat.2 - comm w₁) := by
      rw [hAhat, map_add, smul_add, hhon, add_right_comm, add_left_inj,
        add_comm, ← eq_sub_iff_add_eq, ← smul_sub]
    by_cases hcond : (v : ZMod p) • comm (a • π_hat.1 + b • z₂) = a • π_hat.2 + b • comm w₂
    · simp only [hcond, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq,
        true_and]
      exact ⟨fun h ↦ ⟨hne.1 h, hEq.1 hcond⟩, fun ⟨h, _⟩ ↦ hne.2 h⟩
    · simp only [hcond, ↓reduceIte, ne_eq, not_true_eq_false, false_and, false_iff, not_and]
      exact fun _ h ↦ hcond (hEq.2 h)
  · change (@ite _ ((v : ZMod p) • comm (a • z₁ + b • π_hat.1) = a • comm w₁ + b • π_hat.2)
        (Classical.propDecidable _) (some (a • z₁ + b • π_hat.1)) none ≠ none ∧
      @ite _ ((v : ZMod p) • comm (a • z₁ + b • π_hat.1) = a • comm w₁ + b • π_hat.2)
        (Classical.propDecidable _) (some (a • z₁ + b • π_hat.1)) none ≠ some (x i)) ↔
      (b • (π_hat.1 - z₂) ≠ 0 ∧
        (v : ZMod p) • comm (b • (π_hat.1 - z₂)) = b • (π_hat.2 - comm w₂))
    have hAhat : a • z₁ + b • π_hat.1 = x i + b • (π_hat.1 - z₂) := by rw [← hA, smul_sub]; abel
    have hne : a • z₁ + b • π_hat.1 ≠ x i ↔ b • (π_hat.1 - z₂) ≠ 0 := by
      rw [hAhat, ne_eq, add_eq_left]
    have hEq : ((v : ZMod p) • comm (a • z₁ + b • π_hat.1) = a • comm w₁ + b • π_hat.2) ↔
        (v : ZMod p) • comm (b • (π_hat.1 - z₂)) = b • (π_hat.2 - comm w₂) := by
      rw [hAhat, map_add, smul_add, hhon, add_assoc, add_right_inj,
        add_comm, ← eq_sub_iff_add_eq, ← smul_sub]
    by_cases hcond : (v : ZMod p) • comm (a • z₁ + b • π_hat.1) = a • comm w₁ + b • π_hat.2
    · simp only [hcond, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq,
        true_and]
      exact ⟨fun h ↦ ⟨hne.1 h, hEq.1 hcond⟩, fun ⟨h, _⟩ ↦ hne.2 h⟩
    · simp only [hcond, ↓reduceIte, ne_eq, not_true_eq_false, false_and, false_iff, not_and]
      exact fun _ h ↦ hcond (hEq.2 h)

/-- Remark 1 security bound: for any linearly homomorphic vector commitment
`comm : F →ₗ[ZMod p] M`, the forging probability in `schemePi3Commitment` is at most the
binding-collision probability plus $1 / (p - 1)$. -/
theorem schemePi3Commitment_expPriV_le_bindingCollision_add (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (comm : F →ₗ[ZMod p] M) (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × M))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    (((schemePi3Commitment p F M comm m u₁ u₂).expPriV A x i j) true).toReal ≤
      bindingCollisionProb p F M comm m A x i j + 1 / ((p : ℝ) - 1) := by
  have hu' : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  let c : ZMod p :=
    if j = 0 then reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p)
    else reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p)
  have hc : c ≠ 0 := by
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · exact reconCoeffA_ne_zero hu' u₂.ne_zero
    · exact reconCoeffB_ne_zero hu' u₁.ne_zero
  let u : (ZMod p)ˣ := if j = 0 then u₁ else u₂
  let winFn : ((Fin m → ZMod p) × (Fin m → ZMod p)) → (ZMod p)ˣ → F × M → Bool :=
    fun σ v π_hat ↦
      let Δ₀ := π_hat.1 - innerProd σ.1 x
      let rhs := c • (π_hat.2 - comm (innerProd σ.2 x))
      @decide (c • Δ₀ ≠ 0 ∧ (v : ZMod p) • comm (c • Δ₀) = rhs) (Classical.propDecidable _)
  have hexp_eq :
      (schemePi3Commitment p F M comm m u₁ u₂).expPriV A x i j =
        (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
          (A j σ x i ()).bind fun π_hat ↦
            (PMF.uniformFintype (ZMod p)ˣ).map fun v ↦ winFn σ v π_hat := by
    rw [TwoServerVerifiablePIR.expPriV_def, schemePi3Commitment_queriesGen_def, PMF.bind_map]
    trans (((PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map
        (commViewEquiv i u)).bind fun w ↦
          (A j w.1 x i ()).map fun π_hat ↦ winFn w.1 w.2 π_hat)
    · rw [PMF.bind_map]
      congr 1; funext ⟨v, r₁, r₂⟩
      dsimp only [Function.comp_apply, commViewEquiv]
      have hσ : (if j = 0 then
            (shamirQuery i r₁ (u₁ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₁ : ZMod p))
          else
            (shamirQuery i r₁ (u₂ : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u₂ : ZMod p))) =
          (shamirQuery i r₁ (u : ZMod p), scaledShamirQuery (v : ZMod p) i r₂ (u : ZMod p)) := by
        by_cases hj : j = 0 <;> simp [hj, u]
      simp only [hσ]
      congr 1; funext π_hat
      have h1 := comm_forged_iff comm hu i x v r₁ r₂ j π_hat
      dsimp only at h1
      rw [hσ] at h1
      dsimp only [winFn, c]
      rw [schemePi3Commitment_answerGen_def, schemePi3Commitment_verify_def,
        schemePi3Commitment_verify_def]
      convert h1 using 2
    · rw [map_uniformFintype_equiv (commViewEquiv i u), uniformFintype_prod_eq_bind,
        PMF.bind_bind]
      congr 1; funext σ
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      exact pmf_bind_map_comm _ _ fun v π_hat ↦ winFn σ v π_hat
  refine toReal_le_toReal_add_inv_sub_one ?_
  rw [hexp_eq, bindingCollisionEvent]
  refine pmf_bind_add_const_le _ _ _ _ fun σ ↦ ?_
  change ((A j σ x i ()).bind _) true ≤ ((A j σ x i ()).bind _) true + _
  refine pmf_bind_add_const_le _ _ _ _ fun π_hat ↦ ?_
  dsimp only [Function.comp_apply]
  set Δ₀ := π_hat.1 - innerProd σ.1 x
  set rhs := c • (π_hat.2 - comm (innerProd σ.2 x))
  by_cases hΔ : Δ₀ = 0
  · have h0 : ((PMF.uniformFintype (ZMod p)ˣ).map fun v ↦ winFn σ v π_hat) true = 0 := by
      rw [PMF.map_apply]; simp [winFn, Δ₀, hΔ]
    rw [h0]; exact zero_le
  · by_cases hcol : comm Δ₀ = 0
    · have h1 : (PMF.pure (@decide (Δ₀ ≠ 0 ∧ comm Δ₀ = 0)
          (Classical.propDecidable _))) true = 1 := by simp [hΔ, hcol]
      rw [h1]; exact le_trans (PMF.coe_le_one _ _) le_self_add
    · have hne0 : comm (c • Δ₀) ≠ 0 := by rw [map_smul]; exact smul_ne_zero hc hcol
      have hcΔ : c • Δ₀ ≠ 0 := smul_ne_zero hc hΔ
      have hf_inj : Function.Injective
          (fun v : (ZMod p)ˣ ↦ (v : ZMod p) • comm (c • Δ₀)) := by
        intro v₁ v₂ hv
        dsimp only at hv
        have hsub : ((v₁ : ZMod p) - (v₂ : ZMod p)) • comm (c • Δ₀) = 0 := by
          rw [sub_smul, hv, sub_self]
        rcases smul_eq_zero.1 hsub with h0 | h0
        · exact Units.ext (sub_eq_zero.1 h0)
        · exact absurd h0 hne0
      have hfn : (fun (v : (ZMod p)ˣ) ↦ winFn σ v π_hat) =
          fun (v : (ZMod p)ˣ) ↦
            @decide ((v : ZMod p) • comm (c • Δ₀) = rhs) (Classical.propDecidable _) := by
        funext v
        apply Bool.eq_iff_iff.2
        dsimp only [winFn]
        rw [@decide_eq_true_iff _ (Classical.propDecidable _),
          @decide_eq_true_iff _ (Classical.propDecidable _)]
        exact and_iff_right hcΔ
      rw [hfn]
      exact le_trans (map_uniform_unit_eq_le_inv _ hf_inj rhs) le_add_self

/-! ### Concrete Non-Vacuity Instantiation -/

/-- Concrete non-vacuity check for $\Pi_3$ on $p = 5$, $r = 11$ ($5 \mid 10$), $F = \mathbb{F}_5$
($t = 1$), $m = 2$, $u_1 = 1$, $u_2 = 2$: the scheme is correct and private, and `(ZMod 11)ˣ`
contains an element of exact order `5` with `Nat.card (OrderPElem 5 11) = 4`. -/
theorem schemePi3_nonvacuous_example :
    ∃ (_ : Fact (Nat.Prime 5)) (_ : Fact (Nat.Prime 11)) (hdiv : 5 ∣ 11 - 1)
      (B : Module.Basis (Fin 1) (ZMod 5) (ZMod 5)) (u₁ u₂ : (ZMod 5)ˣ),
      (schemePi3 5 11 hdiv (ZMod 5) B 2 u₁ u₂).IsCorrect ∧
      (schemePi3 5 11 hdiv (ZMod 5) B 2 u₁ u₂).IsPrivate ∧
      (∃ g : (ZMod 11)ˣ, orderOf g = 5) ∧
      Nat.card (OrderPElem 5 11) = 4 := by
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  let hdiv : 5 ∣ 11 - 1 := ⟨2, by decide⟩
  let B : Module.Basis (Fin 1) (ZMod 5) (ZMod 5) := Module.Basis.singleton (Fin 1) (ZMod 5)
  let u₁ : (ZMod 5)ˣ := 1
  let u₂ : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide +revert)
  let _ : Fintype (OrderPElem 5 11) := Fintype.ofFinite _
  have hu : u₁ ≠ u₂ := by
    intro h
    have hv : (1 : ZMod 5) = (2 : ZMod 5) := congrArg Units.val h
    exact absurd hv (by decide +revert)
  refine ⟨h5, h11, hdiv, B, u₁, u₂,
    schemePi3_isCorrect 5 11 hdiv (ZMod 5) B 2 hu,
    schemePi3_isPrivate 5 11 hdiv (ZMod 5) B 2 u₁ u₂,
    exists_orderOf_eq_prime_of_dvd_sub_one hdiv, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact card_orderPElem hdiv

end Papers.arxiv_2301_11730
