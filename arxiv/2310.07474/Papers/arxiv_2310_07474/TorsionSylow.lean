module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.Torsion

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Sylow Characterization, Cyclic Generators, $\pi$-Freeness, and Exponent Bounds

Remaining results of Section 4.1 of arXiv:2310.07474:
1. Sylow ideal direct-product characterization and uniqueness of
   Sylow $p$-subbraces for locally finite, locally centrally nilpotent braces;
2. Existence of a common generator for skew left braces whose additive and multiplicative groups
   are both cyclic;
3. $\pi$-freeness of transfinite upper central factors and the hypercenter
   together with its torsion-free corollary;
4. Exponent bounds for upper central factors and centrally nilpotent braces.

## Main declarations

- **Sylow ideal characterization**: `Papers.arxiv_2310_07474.sylowIdealOfLocallyFinite`,
  `Papers.arxiv_2310_07474.mem_sylowIdealOfLocallyFinite_iff`,
  `Papers.arxiv_2310_07474.mem_sylowIdealOfLocallyFinite_iff_isPiElem`,
  `Papers.arxiv_2310_07474.sylowPiEquivOfLocallyFinite`,
  `Papers.arxiv_2310_07474.isAddSylowPSubgroup_iff_eq_sylowIdealOfLocallyFinite`,
  `Papers.arxiv_2310_07474.isMulSylowPSubgroup_iff_eq_sylowIdealOfLocallyFinite`,
  `Papers.arxiv_2310_07474.isSylowPSubbrace_iff_eq_sylowIdealOfLocallyFinite`,
  `Papers.arxiv_2310_07474.isLocallyCentrallyNilpotent_iff_sylowIdeals`.
- **Common cyclic generator**: `Papers.arxiv_2310_07474.exists_common_cyclic_generator`.
- **$\pi$-freeness and torsion-freeness**:
  `Papers.arxiv_2310_07474.isPiFree_upperCentralFactors_and_hypercenter`,
  `Papers.arxiv_2310_07474.isTorsionFree_upperCentralFactors_of_center`.
- **Exponent bounds**: `Papers.arxiv_2310_07474.exists_exponent_upperCentralFactor_dvd`,
  `Papers.arxiv_2310_07474.exists_exponent_dvd_of_isCentrallyNilpotent`.

## Source correspondence

- `main.tex` (arXiv:2310.07474):
  - Section 4.1, prose (L590–591) & Theorem `\label{prop:car_sylideals}`
    (L592–598): `sylowIdealOfLocallyFinite`, `sylowPiEquivOfLocallyFinite`,
    `isSylowPSubbrace_iff_eq_sylowIdealOfLocallyFinite`,
    `isLocallyCentrallyNilpotent_iff_sylowIdeals`.
  - Proposition (L602–609): `exists_common_cyclic_generator`.
  - Theorem `\label{moltobello}` (L630–643) & Corollary (L645–647):
    `isPiFree_upperCentralFactors_and_hypercenter`,
    `isTorsionFree_upperCentralFactors_of_center`.
  - Theorem `\label{dixmier}` (L654–659) & Corollary (L661–663):
    `exists_exponent_upperCentralFactor_dvd`,
    `exists_exponent_dvd_of_isCentrallyNilpotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

universe u

/-! ### 1. Sylow Ideals and Direct-Product Characterization -/

section SylowCharacterization

variable {A : Type*} [SkewLeftBrace A]

private lemma mem_sylowIdeal_iff_addOrderOf_prime_eq {S : Type*} [SkewLeftBrace S] [Finite S]
    [IsCentrallyNilpotent S] {p : ℕ} {x : S} :
    x ∈ sylowIdeal p S ↔ ∀ q : ℕ, q.Prime → q ∣ addOrderOf x → q = p := by
  have hcore : (sylowIdeal p S).toAddSubgroup.toSubgroup =
      Subgroup.piCore {p} (Multiplicative S) := by
    rw [sylowIdeal_def]
    change ((centrallyNilpotentHallIdeal {p} S).toSubbrace).toAddSubgroup.toSubgroup = _
    rw [toSubbrace_centrallyNilpotentHallIdeal, toSubgroup_toAddSubgroup_nilpotentHallSubbrace]
  have hmem : x ∈ sylowIdeal p S ↔
      Multiplicative.ofAdd x ∈ Subgroup.piCore {p} (Multiplicative S) := by rw [← hcore]; rfl
  have : Group.IsNilpotent (Multiplicative S) := IsCentrallyNilpotent.isNilpotent_addGroup (A := S)
  rw [hmem, mem_piCore_iff_of_isNilpotent, orderOf_ofAdd_eq_addOrderOf]
  simp only [Set.mem_singleton_iff]

private lemma mem_sylowIdeal_iff_orderOf_prime_eq {S : Type*} [SkewLeftBrace S] [Finite S]
    [IsCentrallyNilpotent S] {p : ℕ} {x : S} :
    x ∈ sylowIdeal p S ↔ ∀ q : ℕ, q.Prime → q ∣ orderOf x → q = p := by
  have hcore : (sylowIdeal p S).toSubgroup = Subgroup.piCore {p} S := by
    rw [sylowIdeal_def, toSubgroup_centrallyNilpotentHallIdeal]
  change x ∈ (sylowIdeal p S).toSubgroup ↔ _
  have : Group.IsNilpotent S := IsCentrallyNilpotent.isNilpotent_mulGroup (A := S)
  rw [hcore, mem_piCore_iff_of_isNilpotent]; simp only [Set.mem_singleton_iff]

private lemma addOrderOf_prime_eq_iff_orderOf_prime_eq (hA : IsLocallyCentrallyNilpotent A)
    (hfin : IsLocallyFinite A) {p : ℕ} {a : A} :
    (∀ q : ℕ, q.Prime → q ∣ addOrderOf a → q = p) ↔
      (∀ q : ℕ, q.Prime → q ∣ orderOf a → q = p) := by
  let S : Subbrace A := Subbrace.closure ({a} : Set A)
  have hfg : IsFGSubbrace S := isFGSubbrace_iff.mpr ⟨{a}, by rw [Finset.coe_singleton]⟩
  have : Finite S := (isLocallyFinite_iff A).mp hfin S hfg
  have : IsCentrallyNilpotent S := (isLocallyCentrallyNilpotent_iff A).mp hA S hfg
  let x : S := ⟨a, Subbrace.subset_closure rfl⟩
  have ha : addOrderOf a = addOrderOf x :=
    addOrderOf_injective S.subtype.toAddMonoidHom Subtype.val_injective x
  have hm : orderOf a = orderOf x :=
    orderOf_injective S.subtype.toMonoidHom Subtype.val_injective x
  rw [ha, hm, ← mem_sylowIdeal_iff_addOrderOf_prime_eq (S := S),
    mem_sylowIdeal_iff_orderOf_prime_eq (S := S)]

private lemma pair_sylow_add_mul (hA : IsLocallyCentrallyNilpotent A) (hfin : IsLocallyFinite A)
    {p : ℕ} {a b : A}
    (ha : ∀ q : ℕ, q.Prime → q ∣ addOrderOf a → q = p)
    (hb : ∀ q : ℕ, q.Prime → q ∣ addOrderOf b → q = p) :
    (∀ q : ℕ, q.Prime → q ∣ addOrderOf (a + b) → q = p) ∧
    (∀ q : ℕ, q.Prime → q ∣ addOrderOf (a * b) → q = p) := by
  classical
  let S : Subbrace A := Subbrace.closure (({a, b} : Finset A) : Set A)
  have : Finite S := (isLocallyFinite_iff A).mp hfin S (isFGSubbrace_iff.mpr ⟨{a, b}, rfl⟩)
  have : IsCentrallyNilpotent S :=
    (isLocallyCentrallyNilpotent_iff A).mp hA S (isFGSubbrace_iff.mpr ⟨{a, b}, rfl⟩)
  let xa : S := ⟨a, Subbrace.subset_closure (by simp)⟩
  let xb : S := ⟨b, Subbrace.subset_closure (by simp)⟩
  have hord : ∀ y : S, addOrderOf (y : A) = addOrderOf y := fun y ↦
    addOrderOf_injective S.subtype.toAddMonoidHom Subtype.val_injective y
  have haS : xa ∈ sylowIdeal p S :=
    mem_sylowIdeal_iff_addOrderOf_prime_eq.mpr fun q hq hdvd ↦ ha q hq ((hord xa).symm ▸ hdvd)
  have hbS : xb ∈ sylowIdeal p S :=
    mem_sylowIdeal_iff_addOrderOf_prime_eq.mpr fun q hq hdvd ↦ hb q hq ((hord xb).symm ▸ hdvd)
  exact ⟨fun q hq hdvd ↦ (mem_sylowIdeal_iff_addOrderOf_prime_eq.mp (add_mem haS hbS)) q hq
      ((hord (xa + xb)) ▸ hdvd),
    fun q hq hdvd ↦ (mem_sylowIdeal_iff_addOrderOf_prime_eq.mp (mul_mem haS hbS)) q hq
      ((hord (xa * xb)) ▸ hdvd)⟩

/-- The **Sylow $p$-ideal** of a locally finite, locally centrally nilpotent skew left brace $A$,
consisting of all additive (equivalently multiplicative) $p$-elements of $A$. -/
def sylowIdealOfLocallyFinite (hA : IsLocallyCentrallyNilpotent A) (hfin : IsLocallyFinite A)
    (p : ℕ) : SkewLeftBrace.Ideal A where
  carrier := {a : A | ∀ q : ℕ, q.Prime → q ∣ addOrderOf a → q = p}
  zero_mem' q hq hdvd := by rw [addOrderOf_zero] at hdvd; exact (hq.not_dvd_one hdvd).elim
  add_mem' ha hb := (pair_sylow_add_mul hA hfin ha hb).1
  neg_mem' ha q hq hdvd := ha q hq (by rwa [addOrderOf_neg] at hdvd)
  mul_mem' ha hb := (pair_sylow_add_mul hA hfin ha hb).2
  inv_mem' ha := (addOrderOf_prime_eq_iff_orderOf_prime_eq hA hfin).mpr fun q hq hdvd ↦
    (addOrderOf_prime_eq_iff_orderOf_prime_eq hA hfin).mp ha q hq (by rwa [orderOf_inv] at hdvd)
  add_normal' n hn g q hq hdvd := by
    let φ : A ≃+ A := AddEquiv.mk ⟨fun x ↦ g + x + -g, fun x ↦ -g + x + g,
      fun x ↦ by simp [add_assoc], fun x ↦ by simp [add_assoc]⟩ (fun x y ↦ by simp [add_assoc])
    exact hn q hq (addOrderOf_injective φ.toAddMonoidHom φ.injective n ▸ hdvd)
  lambda_mem' g x hx q hq hdvd := hx q hq
    (addOrderOf_injective (lambdaAddAut g).toAddMonoidHom (lambdaAddAut g).injective x ▸ hdvd)
  star_right_mem' u hu g := by
    have hstar : star u g = -u + lambdaFun g (-g⁻¹ + g⁻¹ * u * g + g⁻¹) := by
      simpa using star_inv_eq_neg_add_lambdaFun_inv_conj g⁻¹ u
    rw [hstar]
    have hconj_a := (addOrderOf_prime_eq_iff_orderOf_prime_eq hA hfin).mpr fun q hq hdvd ↦ by
      have hord := orderOf_injective (MulAut.conj g⁻¹).toMonoidHom (MulAut.conj g⁻¹).injective u
      have hEq : MulAut.conj g⁻¹ u = g⁻¹ * u * g := by simp
      exact (addOrderOf_prime_eq_iff_orderOf_prime_eq hA hfin).mp hu q hq (hord ▸ hEq ▸ hdvd)
    let φ : A ≃+ A := AddEquiv.mk ⟨fun x ↦ -g⁻¹ + x + g⁻¹, fun x ↦ g⁻¹ + x + -g⁻¹,
      fun x ↦ by simp [add_assoc], fun x ↦ by simp [add_assoc]⟩ (fun x y ↦ by simp [add_assoc])
    exact (pair_sylow_add_mul hA hfin
      (fun q hq hdvd ↦ hu q hq (by rwa [addOrderOf_neg] at hdvd))
      (fun q hq hdvd ↦ hconj_a q hq (addOrderOf_injective φ.toAddMonoidHom φ.injective _ ▸
        addOrderOf_injective (lambdaAddAut g).toAddMonoidHom (lambdaAddAut g).injective
          (φ (g⁻¹ * u * g)) ▸ hdvd))).1

@[simp, grind =]
theorem mem_sylowIdealOfLocallyFinite_iff (hA : IsLocallyCentrallyNilpotent A)
    (hfin : IsLocallyFinite A) {p : ℕ} {a : A} :
    a ∈ sylowIdealOfLocallyFinite hA hfin p ↔
      ∀ q : ℕ, q.Prime → q ∣ addOrderOf a → q = p := Iff.rfl

/-- Membership in `sylowIdealOfLocallyFinite` characterized by `IsPiElem {p}`. -/
theorem mem_sylowIdealOfLocallyFinite_iff_isPiElem (hA : IsLocallyCentrallyNilpotent A)
    (hfin : IsLocallyFinite A) {p : ℕ} {a : A} :
    a ∈ sylowIdealOfLocallyFinite hA hfin p ↔ IsPiElem {p} a := by
  rw [mem_sylowIdealOfLocallyFinite_iff, isPiElem_iff, isPiNumber_iff]
  refine ⟨fun ha ↦ ?_, fun ⟨hper, _, hpi⟩ q hq hdvd ↦
    Set.mem_singleton_iff.mp (hpi q hq (hdvd.trans hper.addOrderOf_dvd_elemOrder))⟩
  have hper : IsPeriodicElem a := (isPeriodic_iff A).mp hfin.isPeriodic a
  have : Finite (Subbrace.closure ({a} : Set A)) := isPeriodicElem_iff.mp hper
  refine ⟨hper, by rw [elemOrder_def]; exact Nat.card_pos.ne', fun q hq hdvd ↦ ?_⟩
  let S := Subbrace.closure ({a} : Set A)
  have : IsCentrallyNilpotent S := (isLocallyCentrallyNilpotent_iff A).mp hA S
    (isFGSubbrace_iff.mpr ⟨{a}, by rw [Finset.coe_singleton]⟩)
  let xS : S := ⟨a, Subbrace.subset_closure rfl⟩
  have haS : xS ∈ sylowIdeal p S := mem_sylowIdeal_iff_addOrderOf_prime_eq.mpr fun r hr hr' ↦
    ha r hr ((addOrderOf_injective S.subtype.toAddMonoidHom Subtype.val_injective xS).symm ▸ hr')
  have htop : (sylowIdeal p S).toSubgroup = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, hy, hEq⟩ := (Subbrace.closure_le.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]; exact ⟨xS, haS, rfl⟩ :
      Subbrace.closure ({a} : Set A) ≤ ((sylowIdeal p S).toSubbrace).map S.subtype) x.2
    exact Subtype.ext hEq ▸ hy
  have hpi := Subgroup.isPiGroup_piCore (π := {p}) (G := S)
  rw [← toSubgroup_centrallyNilpotentHallIdeal {p} S, ← sylowIdeal_def] at hpi
  rw [elemOrder_def] at hdvd
  exact (isPiGroup_iff_prime_dvd_card.mp hpi) q hq (by rwa [htop, Subgroup.card_top])

private lemma prime_dvd_addOrderOf_of_mem_finset_sup (hA : IsLocallyCentrallyNilpotent A)
    (hfin : IsLocallyFinite A) (t : Finset Nat.Primes) {a : A}
    (ha : a ∈ t.sup fun q : Nat.Primes ↦ sylowIdealOfLocallyFinite hA hfin q.1) :
    ∀ r : ℕ, r.Prime → r ∣ addOrderOf a → ∃ q ∈ t, r = q.1 := by
  classical
  let B : Nat.Primes → SkewLeftBrace.Ideal A := fun q ↦ sylowIdealOfLocallyFinite hA hfin q.1
  induction t using Finset.induction_on generalizing a with
  | empty =>
    intro r hr hdvd; rw [Finset.sup_empty, SkewLeftBrace.Ideal.mem_bot] at ha
    rw [ha, addOrderOf_zero] at hdvd; exact (hr.not_dvd_one hdvd).elim
  | @insert q u hqu ih =>
    rw [Finset.sup_insert] at ha
    have : (B q).toAddSubgroup.toSubgroup.Normal := ⟨fun n hn g ↦ by
      change Multiplicative.toAdd (g * n * g⁻¹) ∈ B q
      rw [toAdd_mul, toAdd_mul, toAdd_inv]; exact (B q).add_normal' _ hn _⟩
    have hx' : Multiplicative.ofAdd a ∈
        (B q).toAddSubgroup.toSubgroup ⊔ (u.sup B).toAddSubgroup.toSubgroup := by
      rw [← map_sup AddSubgroup.toSubgroup, ← SkewLeftBrace.Ideal.toAddSubgroup_sup]; exact ha
    obtain ⟨y', hy', z', hz', hEq⟩ := Subgroup.mem_sup_of_normal_left.mp hx'
    let y : A := Multiplicative.toAdd y'; let z : A := Multiplicative.toAdd z'
    have ha_eq : a = y + z := (Equiv.injective Multiplicative.ofAdd hEq).symm; subst ha_eq
    let S : Subbrace A := Subbrace.closure (({y, z} : Finset A) : Set A)
    have : Finite S := (isLocallyFinite_iff A).mp hfin S (isFGSubbrace_iff.mpr ⟨{y, z}, rfl⟩)
    have : IsCentrallyNilpotent S :=
      (isLocallyCentrallyNilpotent_iff A).mp hA S (isFGSubbrace_iff.mpr ⟨{y, z}, rfl⟩)
    have : Group.IsNilpotent (Multiplicative S) :=
      IsCentrallyNilpotent.isNilpotent_addGroup (A := S)
    let π : Set ℕ := {r : ℕ | ∃ p ∈ insert q u, r = p.1}
    let xy : S := ⟨y, Subbrace.subset_closure (by simp)⟩
    let xz : S := ⟨z, Subbrace.subset_closure (by simp)⟩
    have hord : ∀ w : S, addOrderOf (w : A) = addOrderOf w := fun w ↦
      addOrderOf_injective S.subtype.toAddMonoidHom Subtype.val_injective w
    have hy_pi : Multiplicative.ofAdd xy ∈ Subgroup.piCore π (Multiplicative S) :=
      mem_piCore_iff_of_isNilpotent.mpr fun r hr hdvd ↦ by
        rw [orderOf_ofAdd_eq_addOrderOf, ← hord xy] at hdvd
        exact ⟨q, Finset.mem_insert_self q u,
          (mem_sylowIdealOfLocallyFinite_iff hA hfin).mp hy' r hr hdvd⟩
    have hz_pi : Multiplicative.ofAdd xz ∈ Subgroup.piCore π (Multiplicative S) :=
      mem_piCore_iff_of_isNilpotent.mpr fun r hr hdvd ↦ by
        rw [orderOf_ofAdd_eq_addOrderOf, ← hord xz] at hdvd
        let ⟨p, hp, hEq⟩ := ih hz' r hr hdvd; exact ⟨p, Finset.mem_insert_of_mem hp, hEq⟩
    intro r hr hdvd
    have hmem := mem_piCore_iff_of_isNilpotent.mp (mul_mem hy_pi hz_pi) r hr
    rw [show Multiplicative.ofAdd xy * Multiplicative.ofAdd xz =
        Multiplicative.ofAdd (xy + xz) from rfl,
      orderOf_ofAdd_eq_addOrderOf, ← hord (xy + xz)] at hmem
    exact hmem hdvd

private lemma disjoint_sylowIdealOfLocallyFinite_finset_sup (hA : IsLocallyCentrallyNilpotent A)
    (hfin : IsLocallyFinite A) {p : Nat.Primes} {t : Finset Nat.Primes} (hpt : p ∉ t) :
    Disjoint (sylowIdealOfLocallyFinite hA hfin p.1)
      (t.sup fun q : Nat.Primes ↦ sylowIdealOfLocallyFinite hA hfin q.1) := by
  rw [disjoint_iff]; ext a
  simp only [SkewLeftBrace.Ideal.mem_inf, SkewLeftBrace.Ideal.mem_bot]
  refine ⟨fun ⟨hp, ht⟩ ↦ ?_, fun h0 ↦ h0 ▸ ⟨zero_mem _, zero_mem _⟩⟩
  by_contra ha0
  have hne1 : addOrderOf a ≠ 1 := fun h1 ↦ ha0 (by simpa [h1] using addOrderOf_nsmul_eq_zero a)
  obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hrp_eq := (mem_sylowIdealOfLocallyFinite_iff hA hfin).mp hp r hrp hrdvd
  obtain ⟨q, hqt, hrq_eq⟩ := prime_dvd_addOrderOf_of_mem_finset_sup hA hfin t ht r hrp hrdvd
  exact hpt (Subtype.ext (hrp_eq.symm.trans hrq_eq) ▸ hqt)

/-- Explicit restricted direct product isomorphism `finitelySupportedPi (fun p ↦ B_p) ≃ A` for a
locally finite, locally centrally nilpotent skew left brace $A$. -/
noncomputable def sylowPiEquivOfLocallyFinite (hA : IsLocallyCentrallyNilpotent A)
    (hfin : IsLocallyFinite A) :
    SkewLeftBraceEquiv
      (finitelySupportedPi (fun p : Nat.Primes ↦ sylowIdealOfLocallyFinite hA hfin p.1)) A := by
  classical
  let B : Nat.Primes → SkewLeftBrace.Ideal A := fun p ↦ sylowIdealOfLocallyFinite hA hfin p.1
  let P := finitelySupportedPi (fun p : Nat.Primes ↦ (B p : Type _))
  have hdisj_pair : ∀ p q : Nat.Primes, p ≠ q → Disjoint (B p) (B q) := fun p q hpq ↦ by
    have hq : B q = ({q} : Finset Nat.Primes).sup B := by simp
    rw [hq]; exact disjoint_sylowIdealOfLocallyFinite_finset_sup hA hfin (by simp [hpq])
  have hcomm_mul : ∀ (f : P) (s : Finset Nat.Primes),
      (s : Set Nat.Primes).Pairwise fun p q ↦ Commute (f.1 p : A) (f.1 q : A) :=
    fun f _ p _ q _ hpq ↦ (disjoint_ideals_commute (hdisj_pair p q hpq) (f.1 p).2 (f.1 q).2).2.2.1
  have hcomm_add : ∀ (f : P) (s : Finset Nat.Primes),
      (s : Set Nat.Primes).Pairwise fun p q ↦
        Commute (Multiplicative.ofAdd (f.1 p : A)) (Multiplicative.ofAdd (f.1 q : A)) :=
    fun f _ p _ q _ hpq ↦ (disjoint_ideals_commute (hdisj_pair p q hpq) (f.1 p).2 (f.1 q).2).2.2.2
  let supp : P → Finset Nat.Primes := fun f ↦ (mem_finitelySupportedPi_iff.mp f.2).toFinset
  have hsupp_spec : ∀ (f : P) (p : Nat.Primes), (f.1 p : A) ≠ 0 → p ∈ supp f := fun f p hp ↦
    (mem_finitelySupportedPi_iff.mp f.2).mem_toFinset.mpr fun h0 ↦ hp (congrArg Subtype.val h0)
  let ev : P → A := fun f ↦ (supp f).noncommProd (fun p ↦ (f.1 p : A)) (hcomm_mul f (supp f))
  have hev_eq : ∀ (f : P) (t : Finset Nat.Primes),
      supp f ⊆ t → ev f = t.noncommProd (fun p ↦ (f.1 p : A)) (hcomm_mul f t) := fun f t ht ↦
    (noncommProd_eq_of_subset ht (fun p ↦ (f.1 p : A)) (hcomm_mul f t) fun p _ hps ↦
      (by_contra fun hne ↦ hps (hsupp_spec f p hne) : (f.1 p : A) = 0).trans
        one_eq_zero.symm).symm
  have hev_add_eq : ∀ (f : P) (t : Finset Nat.Primes),
      supp f ⊆ t → ev f = Multiplicative.toAdd (t.noncommProd
        (fun p ↦ Multiplicative.ofAdd (f.1 p : A)) (hcomm_add f t)) := fun f t ht ↦
    (hev_eq f t ht).trans (noncommProd_eq_toAdd_noncommProd t B
      (fun p _ ↦ disjoint_sylowIdealOfLocallyFinite_finset_sup hA hfin (Finset.notMem_erase p t))
      (fun p ↦ (f.1 p : A)) (fun p _ ↦ (f.1 p).2) (hcomm_mul f t) (hcomm_add f t))
  let hom : SkewLeftBraceHom P A :=
    { toFun := ev
      map_zero' := by
        rw [hev_eq 0 ∅ fun p hp ↦
          ((mem_finitelySupportedPi_iff.mp (0 : P).2).mem_toFinset.mp hp rfl).elim,
          Finset.noncommProd_empty, one_eq_zero]
      map_one' := by
        rw [hev_eq 1 ∅ fun p hp ↦
          ((mem_finitelySupportedPi_iff.mp (1 : P).2).mem_toFinset.mp hp one_eq_zero).elim,
          Finset.noncommProd_empty]
      map_mul' := fun f g ↦ by
        let t := supp f ∪ supp g ∪ supp (f * g)
        rw [hev_eq (f * g) t Finset.subset_union_right,
          hev_eq f t (Finset.subset_union_left.trans Finset.subset_union_left),
          hev_eq g t (Finset.subset_union_right.trans Finset.subset_union_left)]
        exact noncommProd_pointwise_mul t (fun p ↦ (f.1 p : A)) (fun p ↦ (g.1 p : A))
          (hcomm_mul f t) (hcomm_mul g t)
          (fun p _ q _ hpq ↦
            (disjoint_ideals_commute (hdisj_pair p q hpq) (f.1 p).2 (g.1 q).2).2.2.1)
          (hcomm_mul (f * g) t)
      map_add' := fun f g ↦ by
        let t := supp f ∪ supp g ∪ supp (f + g)
        rw [hev_add_eq (f + g) t Finset.subset_union_right,
          hev_add_eq f t (Finset.subset_union_left.trans Finset.subset_union_left),
          hev_add_eq g t (Finset.subset_union_right.trans Finset.subset_union_left), ← toAdd_mul]
        exact congrArg Multiplicative.toAdd (noncommProd_pointwise_mul t
          (fun p ↦ Multiplicative.ofAdd (f.1 p : A)) (fun p ↦ Multiplicative.ofAdd (g.1 p : A))
          (hcomm_add f t) (hcomm_add g t)
          (fun p _ q _ hpq ↦
            (disjoint_ideals_commute (hdisj_pair p q hpq) (f.1 p).2 (g.1 q).2).2.2.2)
          (hcomm_add (f + g) t)) }
  refine SkewLeftBraceEquiv.ofBijective hom ⟨fun f g hfg ↦ ?_, fun a ↦ ?_⟩
  · have htriv : ∀ h : P, hom h = 1 → h = 1 := fun h hh ↦ by
      apply Subtype.ext; funext p
      by_cases hp : p ∈ supp h
      · have hsplit := Finset.mul_noncommProd_erase (supp h) hp
          (fun q ↦ (h.1 q : A)) (hcomm_mul h (supp h))
        change (supp h).noncommProd (fun q ↦ (h.1 q : A)) (hcomm_mul h (supp h)) = 1 at hh
        rw [hh] at hsplit
        have hmem_erase := noncommProd_mem_sup B ((supp h).erase p) (fun q ↦ (h.1 q : A))
          (fun q _ ↦ (h.1 q).2) (hcomm_mul h ((supp h).erase p))
        have hdisj := disjoint_sylowIdealOfLocallyFinite_finset_sup hA hfin
          (Finset.notMem_erase p (supp h))
        exact (Subtype.ext (SkewLeftBrace.Ideal.mem_bot.mp (hdisj.eq_bot ▸
          (⟨(h.1 p).2, eq_inv_of_mul_eq_one_left hsplit ▸ inv_mem hmem_erase⟩ :
            (h.1 p : A) ∈ B p ⊓ ((supp h).erase p).sup B))) : h.1 p = 0).trans one_eq_zero.symm
      · exact (Subtype.ext (by_contra fun hne ↦ hp (hsupp_spec h p hne)) :
          h.1 p = 0).trans one_eq_zero.symm
    exact inv_mul_eq_one.mp (htriv (f⁻¹ * g)
      (by rw [hom.map_mul, hom.map_inv, hfg, inv_mul_cancel]))
  · let S : Subbrace A := Subbrace.closure ({a} : Set A)
    have hfg : IsFGSubbrace S := isFGSubbrace_iff.mpr ⟨{a}, by rw [Finset.coe_singleton]⟩
    have : Finite S := (isLocallyFinite_iff A).mp hfin S hfg
    have : IsCentrallyNilpotent S := (isLocallyCentrallyNilpotent_iff A).mp hA S hfg
    let y := (sylowPiEquiv S).symm ⟨a, Subbrace.subset_closure rfl⟩
    let f0 : ∀ p : Nat.Primes, B p := fun p ↦
      if h : p.1 ∈ (Nat.card S).primeFactors then
        ⟨((y ⟨p.1, h⟩ : sylowIdeal p.1 S) : S).1, fun q hq hdvd ↦
          (mem_sylowIdeal_iff_addOrderOf_prime_eq.mp (y ⟨p.1, h⟩).2) q hq
            ((addOrderOf_injective S.subtype.toAddMonoidHom Subtype.val_injective _).symm ▸ hdvd)⟩
      else 0
    let e : (Nat.card S).primeFactors ↪ Nat.Primes :=
      ⟨fun q ↦ ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Nat.Primes → ℕ) h)⟩
    let sS : Finset Nat.Primes := Finset.univ.map e
    have hsub_sS : ∀ p : Nat.Primes, f0 p ≠ 0 → p ∈ sS := fun p hp ↦ by
      have hmem : p.1 ∈ (Nat.card S).primeFactors := by
        by_contra h; exact hp (dite_eq_right_iff.mpr fun h' ↦ (h h').elim)
      simp only [sS, Finset.mem_map, Finset.mem_univ, true_and, e]
      exact ⟨⟨p.1, hmem⟩, Subtype.ext rfl⟩
    let f : P := ⟨f0, mem_finitelySupportedPi_iff.mpr (sS.finite_toSet.subset hsub_sS)⟩
    refine ⟨f, ?_⟩; change ev f = a
    rw [hev_eq f sS fun p hp ↦ hsub_sS p ((mem_finitelySupportedPi_iff.mp f.2).mem_toFinset.mp hp)]
    let ψ : (∀ q : (Nat.card S).primeFactors, sylowIdeal q.1 S) →* A :=
      S.subtype.toMonoidHom.comp (sylowPiEquiv S).toMonoidHom
    have hmap_prod : a = Finset.univ.noncommProd
        (fun q : (Nat.card S).primeFactors ↦ ((y q : S) : A))
        (fun p₁ _ p₂ _ _ ↦ by
          simpa [ψ, sylowPiEquiv_apply_single] using (Pi.mulSingle_apply_commute y p₁ p₂).map ψ) :=
      calc a = ψ y := by
            change a = ((sylowPiEquiv S ((sylowPiEquiv S).symm ⟨a, Subbrace.subset_closure rfl⟩)) :
              A)
            rw [(sylowPiEquiv S).apply_symm_apply]
        _ = ψ (Finset.univ.noncommProd (fun i ↦ Pi.mulSingle i (y i)) _) :=
            congrArg ψ (Finset.noncommProd_mulSingle y).symm
        _ = Finset.univ.noncommProd (fun q ↦ ψ (Pi.mulSingle q (y q))) _ :=
            Finset.map_noncommProd _ _ _ _
        _ = Finset.univ.noncommProd (fun q ↦ ((y q : S) : A)) _ :=
            Finset.noncommProd_congr rfl (fun q _ ↦ by
              change S.subtype (sylowPiEquiv S (Pi.mulSingle q (y q))) = ((y q : S) : A)
              rw [sylowPiEquiv_apply_single]; rfl) _
    rw [hmap_prod]
    have hmap_emb : ∀ (u : Finset (Nat.card S).primeFactors)
        (hu : ((u.map e : Finset Nat.Primes) : Set Nat.Primes).Pairwise
          fun p q ↦ Commute (f.1 p : A) (f.1 q : A))
        (hu' : (u : Set (Nat.card S).primeFactors).Pairwise
          fun p q ↦ Commute ((y p : S) : A) ((y q : S) : A)),
        (u.map e).noncommProd (fun p ↦ (f.1 p : A)) hu =
          u.noncommProd (fun q ↦ ((y q : S) : A)) hu' := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert q u hqu ihu =>
        intro hu hu'; have hqe : e q ∉ u.map e := by simpa using hqu
        calc (Finset.map e (insert q u)).noncommProd (fun p ↦ (f.1 p : A)) hu
            = (insert (e q) (u.map e)).noncommProd (fun p ↦ (f.1 p : A))
                (hcomm_mul f (insert (e q) (u.map e))) :=
              Finset.noncommProd_congr (Finset.map_insert e q u) (fun _ _ ↦ rfl) _
          _ = (f.1 (e q) : A) *
                (u.map e).noncommProd (fun p ↦ (f.1 p : A)) (hcomm_mul f (u.map e)) :=
              Finset.noncommProd_insert_of_notMem _ _ _ _ hqe
          _ = ((y q : S) : A) * u.noncommProd (fun q ↦ ((y q : S) : A))
                (hu'.mono (Finset.subset_insert q u)) := by
              have hfq : (f.1 (e q) : A) = ((y q : S) : A) := by
                change (if h : q.1 ∈ (Nat.card S).primeFactors then _ else (0 : B (e q))).1 = _
                split_ifs with h
                · rfl
                · exact (h q.2).elim
              rw [hfq, ihu (hcomm_mul f (u.map e)) (hu'.mono (Finset.subset_insert q u))]
          _ = (insert q u).noncommProd (fun q ↦ ((y q : S) : A)) hu' :=
              (Finset.noncommProd_insert_of_notMem u q (fun q ↦ ((y q : S) : A)) hu' hqu).symm
    exact hmap_emb Finset.univ (hcomm_mul f sS) _

/-- In a locally finite, locally centrally nilpotent skew left brace $A$, the Sylow $p$-ideal
`sylowIdealOfLocallyFinite` is the unique additive Sylow $p$-subgroup of $(A, +)$. -/
theorem isAddSylowPSubgroup_iff_eq_sylowIdealOfLocallyFinite (hA : IsLocallyCentrallyNilpotent A)
    (hfin : IsLocallyFinite A) {p : ℕ} (H : AddSubgroup A) :
    IsAddSylowPSubgroup p H ↔ H = (sylowIdealOfLocallyFinite hA hfin p).toAddSubgroup := by
  have hBp_pi :
      IsPiGroup {p} (Multiplicative (sylowIdealOfLocallyFinite hA hfin p).toAddSubgroup) := by
    rw [isPiGroup_iff]; intro g
    let a : A := (Multiplicative.toAdd g).1
    have hord : orderOf g = addOrderOf a := by
      change orderOf (Multiplicative.ofAdd (Multiplicative.toAdd g)) = _
      rw [orderOf_ofAdd_eq_addOrderOf]
      exact (addOrderOf_injective (sylowIdealOfLocallyFinite hA hfin p).toAddSubgroup.subtype
        Subtype.val_injective (Multiplicative.toAdd g)).symm
    obtain ⟨k, hk, hka⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((isPeriodic_iff A).mp hfin.isPeriodic a).isOfFinAddOrder
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, Equiv.injective Multiplicative.toAdd
      (Subtype.ext hka)⟩, fun q hq hdvd ↦ Set.mem_singleton_iff.mpr
        ((mem_sylowIdealOfLocallyFinite_iff hA hfin).mp (Multiplicative.toAdd g).2 q hq
          (hord ▸ hdvd))⟩
  have hle_Bp : ∀ K : AddSubgroup A, IsPiGroup {p} (Multiplicative K) →
      K ≤ (sylowIdealOfLocallyFinite hA hfin p).toAddSubgroup := fun K hK a ha q hq hdvd ↦ by
    have hord : orderOf (Multiplicative.ofAdd (⟨a, ha⟩ : K)) = addOrderOf a := by
      rw [orderOf_ofAdd_eq_addOrderOf]
      exact (addOrderOf_injective K.subtype Subtype.val_injective ⟨a, ha⟩).symm
    exact Set.mem_singleton_iff.mp (hK.mem_of_prime_dvd_orderOf hq (hord ▸ hdvd))
  rw [isAddSylowPSubgroup_iff]
  refine ⟨fun ⟨hHpi, hHmax⟩ ↦ hHmax _ hBp_pi (hle_Bp H hHpi), fun hEq ↦ ?_⟩
  subst hEq; exact ⟨hBp_pi, fun K hK hle ↦ le_antisymm hle (hle_Bp K hK)⟩

/-- In a locally finite, locally centrally nilpotent skew left brace $A$, the Sylow $p$-ideal
`sylowIdealOfLocallyFinite` is the unique multiplicative Sylow $p$-subgroup of $(A, \cdot)$. -/
theorem isMulSylowPSubgroup_iff_eq_sylowIdealOfLocallyFinite (hA : IsLocallyCentrallyNilpotent A)
    (hfin : IsLocallyFinite A) {p : ℕ} (H : Subgroup A) :
    IsMulSylowPSubgroup p H ↔ H = (sylowIdealOfLocallyFinite hA hfin p).toSubgroup := by
  have hBp_pi : IsPiGroup {p} (sylowIdealOfLocallyFinite hA hfin p).toSubgroup := by
    rw [isPiGroup_iff]; intro g
    obtain ⟨k, hk, hka⟩ := isOfFinOrder_iff_pow_eq_one.mp
      ((isPeriodic_iff A).mp hfin.isPeriodic g.1).isOfFinOrder
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, Subtype.ext hka⟩, fun q hq hdvd ↦
      Set.mem_singleton_iff.mpr ((addOrderOf_prime_eq_iff_orderOf_prime_eq hA hfin).mp g.2 q hq
        ((Subgroup.orderOf_coe g).symm ▸ hdvd))⟩
  have hle_Bp : ∀ K : Subgroup A, IsPiGroup {p} K →
      K ≤ (sylowIdealOfLocallyFinite hA hfin p).toSubgroup := fun K hK a ha ↦ by
    change a ∈ sylowIdealOfLocallyFinite hA hfin p
    rw [mem_sylowIdealOfLocallyFinite_iff, addOrderOf_prime_eq_iff_orderOf_prime_eq hA hfin]
    exact fun q hq hdvd ↦ Set.mem_singleton_iff.mp (hK.mem_of_prime_dvd_orderOf hq
      ((Subgroup.orderOf_coe (⟨a, ha⟩ : K)).symm ▸ hdvd))
  rw [isMulSylowPSubgroup_iff]
  refine ⟨fun ⟨hHpi, hHmax⟩ ↦ hHmax _ hBp_pi (hle_Bp H hHpi), fun hEq ↦ ?_⟩
  subst hEq; exact ⟨hBp_pi, fun K hK hle ↦ le_antisymm hle (hle_Bp K hK)⟩

/-- Prose statement (Section 4.1, L590–591): In a locally finite, locally centrally nilpotent
skew left brace $A$, `sylowIdealOfLocallyFinite` is the unique Sylow $p$-subbrace of $A$. -/
theorem isSylowPSubbrace_iff_eq_sylowIdealOfLocallyFinite (hA : IsLocallyCentrallyNilpotent A)
    (hfin : IsLocallyFinite A) {p : ℕ} (S : Subbrace A) :
    IsSylowPSubbrace p S ↔ S = (sylowIdealOfLocallyFinite hA hfin p).toSubbrace := by
  have hBp_pi : IsPiSubbrace {p} (sylowIdealOfLocallyFinite hA hfin p).toSubbrace :=
    isPiSubbrace_iff.mpr fun _ ha ↦ (mem_sylowIdealOfLocallyFinite_iff_isPiElem hA hfin).mp ha
  have hle_Bp : ∀ T : Subbrace A, IsPiSubbrace {p} T →
      T ≤ (sylowIdealOfLocallyFinite hA hfin p).toSubbrace := fun T hT a ha ↦
    (mem_sylowIdealOfLocallyFinite_iff_isPiElem hA hfin).mpr (isPiSubbrace_iff.mp hT a ha)
  rw [isSylowPSubbrace_iff]
  refine ⟨fun ⟨hSpi, hSmax⟩ ↦ hSmax _ hBp_pi (hle_Bp S hSpi), fun hEq ↦ ?_⟩
  subst hEq; exact ⟨hBp_pi, fun T hT hle ↦ le_antisymm hle (hle_Bp T hT)⟩

/-- **Theorem `\label{prop:car_sylideals}` (Section 4.1, L592–598)**: A locally finite skew left
brace $A$ is locally centrally nilpotent if and only if, for every prime $p$, there is a locally
centrally nilpotent ideal $B_p$ of $A$ which is simultaneously the unique additive Sylow
$p$-subgroup and the unique multiplicative Sylow $p$-subgroup, and $A$ is isomorphic to the
restricted direct product of the $B_p$'s. -/
theorem isLocallyCentrallyNilpotent_iff_sylowIdeals (hfin : IsLocallyFinite A) :
    IsLocallyCentrallyNilpotent A ↔
      ∃ B : Nat.Primes → SkewLeftBrace.Ideal A,
        (∀ p : Nat.Primes,
          (∀ H : AddSubgroup A, IsAddSylowPSubgroup p.1 H ↔ H = (B p).toAddSubgroup) ∧
          (∀ H : Subgroup A, IsMulSylowPSubgroup p.1 H ↔ H = (B p).toSubgroup) ∧
          IsLocallyCentrallyNilpotent (B p)) ∧
        Nonempty (SkewLeftBraceEquiv (finitelySupportedPi (fun p : Nat.Primes ↦ B p)) A) := by
  refine ⟨fun hA ↦ ⟨fun p ↦ sylowIdealOfLocallyFinite hA hfin p.1, fun p ↦
    ⟨isAddSylowPSubgroup_iff_eq_sylowIdealOfLocallyFinite hA hfin,
     isMulSylowPSubgroup_iff_eq_sylowIdealOfLocallyFinite hA hfin,
     hA.subbrace (sylowIdealOfLocallyFinite hA hfin p.1).toSubbrace⟩,
    ⟨sylowPiEquivOfLocallyFinite hA hfin⟩⟩, fun ⟨B, hB, ⟨e⟩⟩ ↦ ?_⟩
  exact (isLocallyCentrallyNilpotent_finitelySupportedPi fun p ↦ (hB p).2.2).of_surjective
    e.toSkewLeftBraceHom e.surjective

end SylowCharacterization

/-! ### 2. Common Cyclic Generator Proposition (L602–609) -/

section CommonCyclicGenerator

variable {A : Type*} [SkewLeftBrace A]

private lemma exists_common_cyclic_generator_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, ∀ (B : Type _) [SkewLeftBrace B] [Finite B] [IsAddCyclic B] [IsCyclic B]
      [IsCentrallyNilpotent B], Nat.card B = p ^ k →
      ∃ x : B, AddSubgroup.zmultiples x = ⊤ ∧ Subgroup.zpowers x = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  intro k; induction k with
  | zero =>
    intro B _ _ _ _ _ hcard
    have : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp (by rw [hcard, pow_zero])
    exact ⟨0, eq_top_iff.mpr fun y _ ↦ by rw [Subsingleton.elim y 0]; exact zero_mem _,
      eq_top_iff.mpr fun y _ ↦ by rw [Subsingleton.elim y (1 : B)]; exact one_mem _⟩
  | succ k ih =>
    intro B _ _ _ _ _ hcard
    cases k with
    | zero =>
      rw [pow_one] at hcard
      have : Fact (Nat.card B).Prime := ⟨hcard.symm ▸ hp⟩
      have : Fact (Nat.card (Multiplicative B)).Prime :=
        ⟨by rw [Nat.card_congr Multiplicative.toAdd, hcard]; exact hp⟩
      have : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp (hcard.symm ▸ hp.one_lt)
      obtain ⟨x, hx0⟩ := exists_ne (0 : B)
      refine ⟨x, ?_, zpowers_eq_top_of_prime_card hcard fun h1 ↦ hx0 (h1.trans one_eq_zero)⟩
      have hmul_top : Subgroup.zpowers (Multiplicative.ofAdd x) = ⊤ :=
        zpowers_eq_top_of_prime_card (by rw [Nat.card_congr Multiplicative.toAdd, hcard])
          (fun h ↦ hx0 (Equiv.injective Multiplicative.ofAdd h))
      exact eq_top_iff.mpr fun y _ ↦ by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
          (hmul_top.symm ▸ Subgroup.mem_top (Multiplicative.ofAdd y))
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, Equiv.injective Multiplicative.ofAdd hn⟩
    | succ k =>
      have : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp
        (hcard.symm ▸ one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _))
      have hcent_dvd : p ∣ Nat.card (center B).toAddSubgroup := by
        have hdvd_B : Nat.card (center B).toAddSubgroup ∣ p ^ (k + 2) :=
          hcard ▸ AddSubgroup.card_addSubgroup_dvd_card (center B).toAddSubgroup
        have hne1 : Nat.card (center B).toAddSubgroup ≠ 1 := fun h1 ↦ by
          have : Subsingleton (center B).toAddSubgroup :=
            Finite.card_le_one_iff_subsingleton.mp h1.le
          apply center_ne_bot_of_isCentrallyNilpotent_nontrivial (A := B)
          ext z; simp only [SkewLeftBrace.Ideal.mem_bot]
          exact ⟨fun hz ↦ congrArg Subtype.val
            (Subsingleton.elim (⟨z, hz⟩ : (center B).toAddSubgroup) 0), fun h0 ↦ h0 ▸ zero_mem _⟩
        obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
        exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp
          (hq.dvd_of_dvd_pow (hqdvd.trans hdvd_B))) ▸ hqdvd
      have : Fintype (center B).toAddSubgroup := Fintype.ofFinite _
      obtain ⟨z, hz_ord⟩ := exists_prime_addOrderOf_dvd_card p
        (Nat.card_eq_fintype_card (α := (center B).toAddSubgroup) ▸ hcent_dvd)
      let I : SkewLeftBrace.Ideal B := idealOfLeCenter (AddSubgroup.zmultiples_le.mpr z.2)
      have hI_card : Nat.card I.toAddSubgroup = p := by
        rw [toAddSubgroup_idealOfLeCenter, Nat.card_zmultiples]
        change addOrderOf ((center B).toAddSubgroup.subtype z) = p
        rw [addOrderOf_injective (center B).toAddSubgroup.subtype Subtype.val_injective z, hz_ord]
      set Q := B ⧸ I.toAddSubgroup
      have hQcard : Nat.card Q = p ^ (k + 1) := by
        have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup I.toAddSubgroup
        rw [hI_card, hcard, pow_succ] at hlag; exact Nat.eq_of_mul_eq_mul_right hp.pos hlag.symm
      have : IsAddCyclic Q := isAddCyclic_of_surjective
        (SkewLeftBrace.Ideal.Quotient.mk I).toAddMonoidHom
        (SkewLeftBrace.Ideal.Quotient.mk_surjective I)
      have : IsCyclic Q := isCyclic_of_surjective
        (SkewLeftBrace.Ideal.Quotient.mk I).toMonoidHom
        (SkewLeftBrace.Ideal.Quotient.mk_surjective I)
      obtain ⟨q, hq_add, hq_mul⟩ := ih Q hQcard
      obtain ⟨x, hx⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective I q
      refine ⟨x, ?_, ?_⟩
      · have : IsCyclic (Multiplicative B) := isCyclic_multiplicative_of_isAddCyclic
        have htop := zpowers_eq_top_of_quotient_prime_pow hp
          ((Nat.card_congr Multiplicative.toAdd).trans hcard)
          (AddMonoidHom.toMultiplicative (SkewLeftBrace.Ideal.Quotient.mk I).toAddMonoidHom)
          ((Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
            SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff I)).trans hI_card)
          (by change orderOf (Multiplicative.ofAdd (SkewLeftBrace.Ideal.Quotient.mk I x)) = _
              rw [orderOf_ofAdd_eq_addOrderOf, hx, ← hQcard]
              exact addOrderOf_eq_card_of_zmultiples_eq_top hq_add)
        exact eq_top_iff.mpr fun y _ ↦ by
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
            (htop.symm ▸ Subgroup.mem_top (Multiplicative.ofAdd y))
          exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, Equiv.injective Multiplicative.ofAdd hm⟩
      · exact zpowers_eq_top_of_quotient_prime_pow hp hcard
          (SkewLeftBrace.Ideal.Quotient.mk I).toMonoidHom
          ((Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
            SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff I)).trans hI_card)
          (by change orderOf (SkewLeftBrace.Ideal.Quotient.mk I x) = _
              rw [hx, ← hQcard]; exact orderOf_eq_card_of_zpowers_eq_top hq_mul)

/-- **Proposition (Section 4.1, L602–609)**: If $A$ is a skew left brace whose additive group
$(A, +)$ and multiplicative group $(A, \cdot)$ are both cyclic, then there exists $x \in A$ which
simultaneously generates $(A, +)$ and $(A, \cdot)$. -/
theorem exists_common_cyclic_generator [IsAddCyclic A] [IsCyclic A] :
    ∃ x : A, AddSubgroup.zmultiples x = ⊤ ∧ Subgroup.zpowers x = ⊤ := by
  by_cases hfin : Finite A
  · have : IsCentrallyNilpotent A := isCentrallyNilpotent_of_finite_cyclic
    let ps := (Nat.card A).primeFactors; let e := sylowPiEquiv A
    have hcard_p : ∀ p : ps, Nat.card (sylowIdeal p.1 A) = p.1 ^ (Nat.card A).factorization p.1 :=
      fun p ↦ by
        have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        obtain ⟨P, hP⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp
          ((Subbrace.isHallPiSubbrace_iff_subgroup_of_finite {p.1} _).mp
            (isHallPiIdeal_centrallyNilpotentHallIdeal {p.1} A))
        rw [sylowIdeal_def]
        change Nat.card (centrallyNilpotentHallIdeal {p.1} A).toSubbrace.toSubgroup = _
        rw [← hP, P.card_eq_multiplicity]
    have hgen_p : ∀ p : ps, ∃ x : sylowIdeal p.1 A,
        AddSubgroup.zmultiples x = ⊤ ∧ Subgroup.zpowers x = ⊤ := fun p ↦ by
      classical
      let proj : SkewLeftBraceHom A (sylowIdeal p.1 A) :=
        (SkewLeftBraceHom.proj (fun q : ps ↦ sylowIdeal q.1 A) p).comp e.symm.toSkewLeftBraceHom
      have hproj_surj : Function.Surjective proj := fun y ↦ ⟨e (Function.update 0 p y), by
        change (e.symm (e (Function.update (0 : ∀ q : ps, sylowIdeal q.1 A) p y))) p = y
        rw [e.symm_apply_apply, Function.update_self]⟩
      have : IsAddCyclic (sylowIdeal p.1 A) :=
        isAddCyclic_of_surjective proj.toAddMonoidHom hproj_surj
      have : IsCyclic (sylowIdeal p.1 A) := isCyclic_of_surjective proj.toMonoidHom hproj_surj
      have : IsCentrallyNilpotent (sylowIdeal p.1 A) := by
        rw [sylowIdeal_def]; exact instIsCentrallyNilpotentHallIdeal {p.1} A
      exact exists_common_cyclic_generator_prime_pow (Nat.prime_of_mem_primeFactors p.2)
        _ (sylowIdeal p.1 A) (hcard_p p)
    choose xp hxp_add hxp_mul using hgen_p
    have hcard_pi : Nat.card (∀ p : ps, sylowIdeal p.1 A) = Nat.card A := Nat.card_congr e.toEquiv
    have hprod_dvd : ∀ {m : ℕ}, (∀ p : ps, p.1 ^ (Nat.card A).factorization p.1 ∣ m) →
        Nat.card A ∣ m := fun {m} hm ↦ by
      have hprod := Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := A)).ne'
      rw [hprod, ← Finset.prod_attach ps fun p ↦ p ^ (Nat.card A).factorization p]
      have haux : ∀ (u : Finset ps), (∀ p ∈ u, p.1 ^ (Nat.card A).factorization p.1 ∣ m) →
          (∏ p ∈ u, p.1 ^ (Nat.card A).factorization p.1) ∣ m := fun u ↦ by
        classical
        induction u using Finset.induction_on with
        | empty => intro _; simp
        | @insert p u hpu ihu =>
          intro hmu; rw [Finset.prod_insert hpu]
          exact (Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow _ _ ((Nat.coprime_primes
            (Nat.prime_of_mem_primeFactors p.2) (Nat.prime_of_mem_primeFactors q.2)).mpr
            (Subtype.coe_ne_coe.mpr fun h ↦ hpu (h ▸ hq)))).mul_dvd_of_dvd_of_dvd
            (hmu p (Finset.mem_insert_self p u))
            (ihu fun q hq ↦ hmu q (Finset.mem_insert_of_mem hq))
      exact haux ps.attach fun p _ ↦ hm p
    refine ⟨e xp, ?_, ?_⟩
    · have hord_xp : addOrderOf xp = Nat.card (∀ p : ps, sylowIdeal p.1 A) := by
        rw [hcard_pi]; refine Nat.dvd_antisymm (hcard_pi ▸ addOrderOf_dvd_natCard xp) (hprod_dvd ?_)
        intro p; rw [← hcard_p p, ← addOrderOf_eq_card_of_zmultiples_eq_top (hxp_add p)]
        exact addOrderOf_map_dvd (Pi.evalAddMonoidHom (fun q : ps ↦ sylowIdeal q.1 A) p) xp
      have : IsAddCyclic (∀ p : ps, sylowIdeal p.1 A) :=
        isAddCyclic_of_surjective e.symm.toAddMonoidHom e.symm.surjective
      have hpi_add : AddSubgroup.zmultiples xp = ⊤ := addSubgroup_eq_of_card_eq_of_isAddCyclic
        ((Nat.card_zmultiples xp).trans (hord_xp.trans AddSubgroup.card_top.symm))
      exact eq_top_iff.mpr fun y _ ↦ by
        obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
          (hpi_add.symm ▸ AddSubgroup.mem_top (e.symm y))
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by rw [← map_zsmul, hm, e.apply_symm_apply]⟩
    · have hord_xp : orderOf xp = Nat.card (∀ p : ps, sylowIdeal p.1 A) := by
        rw [hcard_pi]; refine Nat.dvd_antisymm (hcard_pi ▸ orderOf_dvd_natCard xp) (hprod_dvd ?_)
        intro p; rw [← hcard_p p, ← orderOf_eq_card_of_zpowers_eq_top (hxp_mul p)]
        exact orderOf_map_dvd (Pi.evalMonoidHom (fun q : ps ↦ sylowIdeal q.1 A) p) xp
      have : IsCyclic (∀ p : ps, sylowIdeal p.1 A) :=
        isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
      have hpi_mul : Subgroup.zpowers xp = ⊤ := subgroup_eq_of_card_eq_of_isCyclic
        ((Nat.card_zpowers xp).trans (hord_xp.trans Subgroup.card_top.symm))
      exact eq_top_iff.mpr fun y _ ↦ by
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hpi_mul.symm ▸ Subgroup.mem_top (e.symm y))
        exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← map_zpow, hm, e.apply_symm_apply]⟩
  · have : Infinite A := not_finite_iff_infinite.mp hfin
    have : Infinite (Multiplicative A) := Infinite.of_surjective _ Multiplicative.ofAdd.surjective
    have : IsCyclic (Multiplicative A) := isCyclic_multiplicative_of_isAddCyclic
    obtain ⟨eAdd'⟩ := mulEquiv_multiplicative_int_of_infinite_isCyclic (G := Multiplicative A)
    let eAdd : ℤ ≃+ A := MulEquiv.toAdditive eAdd'
    obtain ⟨eMul⟩ := mulEquiv_multiplicative_int_of_infinite_isCyclic (G := A)
    have htriv : ∀ b a : A, lambdaFun b a = a := fun b ↦ by
      let f : AddAut ℤ := (eAdd.trans (lambdaAddAut b)).trans eAdd.symm
      rcases addAut_int_eq_id_or_neg f with hid | hneg
      · exact fun a ↦ eAdd.symm.injective (by simpa [f] using hid (eAdd.symm a))
      · exfalso
        have hsq : b * b = 1 := by
          have hlam_b : lambdaFun b b = -b := eAdd.symm.injective
            ((by simpa [f] using hneg (eAdd.symm b) :
              eAdd.symm (lambdaFun b b) = -eAdd.symm b).trans (map_neg eAdd.symm b).symm)
          rw [mul_eq_add_lambdaFun, hlam_b, add_neg_cancel, one_eq_zero]
        have hb1 : b = 1 := by
          have h2 : Multiplicative.toAdd (eMul.symm b) + Multiplicative.toAdd (eMul.symm b) = 0 :=
            congrArg Multiplicative.toAdd (by rw [← map_mul, hsq, map_one] :
              eMul.symm b * eMul.symm b = 1)
          exact eMul.symm.injective ((Equiv.injective Multiplicative.toAdd
            (by rw [toAdd_one]; omega)).trans (map_one eMul.symm).symm)
        have h1 : f 1 = 1 := by
          simp only [f, AddEquiv.trans_apply, hb1]
          change eAdd.symm (lambdaFun 1 (eAdd 1)) = 1
          rw [one_eq_zero, lambdaFun_zero, eAdd.symm_apply_apply]
        have hneg1 := hneg 1; omega
    obtain ⟨gAdd, hgAdd⟩ := IsAddCyclic.exists_generator (α := A)
    let eqv : A ≃* Multiplicative A :=
      ⟨Multiplicative.ofAdd, fun a b ↦ by rw [mul_eq_add_lambdaFun, htriv]; rfl⟩
    refine ⟨gAdd, eq_top_iff.mpr fun y _ ↦ hgAdd y, eq_top_iff.mpr fun y _ ↦ ?_⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hgAdd y)
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, (Equiv.injective Multiplicative.ofAdd
      (map_zpow eqv gAdd n)).trans hn⟩

end CommonCyclicGenerator

/-! ### 3. $\pi$-Freeness of Upper Central Factors and the Hypercenter -/

section PiFreeUpperCentral

/-- **Theorem `\label{moltobello}` (Section 4.1, L630–643)**: Let $A$ be a skew left brace and
$\pi$ a set of primes. If $\zeta(A)$ is $\pi$-free, then every factor $\zeta_{\alpha+1}(A) /
\zeta_\alpha(A)$ of the transfinite upper central series of $A$, and hence the hypercenter
$\overline{\zeta}(A)$, is $\pi$-free. -/
theorem isPiFree_upperCentralFactors_and_hypercenter {A : Type u} [SkewLeftBrace A] {π : Set ℕ}
    (hfree : IsPiFree (center A) π) :
    (∀ α : Ordinal.{u},
      IsPiFree ((transfiniteUpperCentral A (α + 1)).map
        (SkewLeftBrace.Ideal.Quotient.mk_surjective (transfiniteUpperCentral A α))) π) ∧
    IsPiFree (hypercenter A) π := by
  have hfactors : ∀ α : Ordinal.{u},
      IsPiFree ((transfiniteUpperCentral A (α + 1)).map
        (SkewLeftBrace.Ideal.Quotient.mk_surjective (transfiniteUpperCentral A α))) π := by
    intro α; induction α using WellFoundedLT.induction with
    | ind α ih =>
      obtain ⟨eα⟩ := center_quotient_equiv_factor (B := A) α; rw [isPiFree_congr eα]
      have ih_cent :
          ∀ β < α, IsPiFree (center (A ⧸ (transfiniteUpperCentral A β).toAddSubgroup)) π :=
        fun β hβ ↦ let ⟨eβ⟩ := center_quotient_equiv_factor (B := A) β
          (isPiFree_congr eβ π).mp (ih β hβ)
      rcases ordinal_trichotomy α with rfl | hne0
      · exact (isPiFree_congr (centerEquivOfEquiv
          (SkewLeftBrace.Ideal.quotientEquivOfKerSurj (transfiniteUpperCentral A 0)
            (SkewLeftBraceHom.id A)
            (fun _ ↦ by simp [SkewLeftBraceHom.id_apply, transfiniteUpperCentral_zero])
            Function.surjective_id :
            SkewLeftBraceEquiv (A ⧸ (transfiniteUpperCentral A 0).toAddSubgroup) A)) π).mpr hfree
      · rw [isPiFree_iff]; intro q hq0 hqpi
        obtain ⟨hqper, hm_pi⟩ := isPiElem_iff.mp hqpi
        obtain ⟨x, hx⟩ :=
          SkewLeftBrace.Ideal.Quotient.mk_surjective (transfiniteUpperCentral A α) q.1
        have hx_mem := (mk_mem_center_iff_mem_transfinite_add_one α).mp (hx.symm ▸ q.2)
        have hx_not : x ∉ transfiniteUpperCentral A α := fun hmem ↦ hq0 (Subtype.ext
          (hx.symm.trans ((SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff _).mpr hmem)))
        let m := elemOrder q
        have hxm_pow : x ^ m ∈ transfiniteUpperCentral A α :=
          (SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff _).mp
            (by rw [map_pow, hx]; exact congrArg Subtype.val hqper.pow_elemOrder_eq_one)
        have hxm_nsmul : m • x ∈ transfiniteUpperCentral A α :=
          (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff _).mp
            (by rw [map_nsmul, hx]; exact congrArg Subtype.val hqper.nsmul_elemOrder_eq_zero)
        rcases hne0 with ⟨β, rfl⟩ | hlim
        · let qβ := SkewLeftBrace.Ideal.Quotient.mk (transfiniteUpperCentral A β)
          have hBfree := ih_cent β (Order.succ_eq_add_one β ▸ Order.lt_succ β)
          have hxB_pow : (qβ x) ^ m ∈ center (A ⧸ (transfiniteUpperCentral A β).toAddSubgroup) := by
            rw [← map_pow]; exact (mk_mem_center_iff_mem_transfinite_add_one β).mpr hxm_pow
          have hxB_nsmul :
              m • (qβ x) ∈ center (A ⧸ (transfiniteUpperCentral A β).toAddSubgroup) := by
            rw [← map_nsmul]; exact (mk_mem_center_iff_mem_transfinite_add_one β).mpr hxm_nsmul
          have hcent_all : ∀ b : A ⧸ (transfiniteUpperCentral A β).toAddSubgroup,
              star (qβ x) b ∈ center _ ∧ star b (qβ x) ∈ center _ ∧
                qβ x + b - qβ x - b ∈ center _ := fun b ↦ by
            obtain ⟨a, rfl⟩ :=
              SkewLeftBrace.Ideal.Quotient.mk_surjective (transfiniteUpperCentral A β) b
            have hm1 := (mem_transfiniteUpperCentral_add_one_iff (α := β + 1)).mp hx_mem
            exact ⟨by rw [← qβ.map_star]
                      exact (mk_mem_center_iff_mem_transfinite_add_one β).mpr (hm1.1 a),
              by rw [← qβ.map_star]
                 exact (mk_mem_center_iff_mem_transfinite_add_one β).mpr (hm1.2.1 a),
              by rw [← qβ.map_add, ← qβ.map_sub, ← qβ.map_sub]
                 exact (mk_mem_center_iff_mem_transfinite_add_one β).mpr (hm1.2.2 a)⟩
          apply hx_not
          rw [← mk_mem_center_iff_mem_transfinite_add_one β, mem_center_iff_star_eq_zero]
          exact ⟨fun b ↦ eq_zero_of_nsmul_eq_zero_of_isPiFree_center hBfree (hcent_all b).1 hm_pi
              (by rw [← star_pow_left_of_mem_center (hcent_all b).1 m]
                  exact (mem_center_iff_star_eq_zero.mp hxB_pow).1 b),
            fun b ↦ eq_zero_of_nsmul_eq_zero_of_isPiFree_center hBfree (hcent_all b).2.1 hm_pi
              (by rw [← star_nsmul_right_of_mem_center (hcent_all b).2.1 m]
                  exact (mem_center_iff_star_eq_zero.mp hxB_nsmul).2.1 b),
            fun b ↦ eq_zero_of_nsmul_eq_zero_of_isPiFree_center hBfree (hcent_all b).2.2 hm_pi
              (by rw [← addComm_nsmul_left_of_mem_center (hcent_all b).2.2 m]
                  exact (mem_center_iff_star_eq_zero.mp hxB_nsmul).2.2 b)⟩
        · obtain ⟨β₁, hβ₁, hxpow_β₁⟩ := (mem_transfiniteUpperCentral_limit_iff hlim).mp hxm_pow
          obtain ⟨β₂, hβ₂, hxnsmul_β₂⟩ := (mem_transfiniteUpperCentral_limit_iff hlim).mp hxm_nsmul
          let β := max β₁ β₂
          have hxpow_β := transfiniteUpperCentral_mono (le_max_left β₁ β₂) hxpow_β₁
          have hxnsmul_β := transfiniteUpperCentral_mono (le_max_right β₁ β₂) hxnsmul_β₂
          have hx_not_β1 : x ∉ transfiniteUpperCentral A (β + 1) := fun h ↦
            hx_not (transfiniteUpperCentral_mono (hlim.succ_lt (max_lt hβ₁ hβ₂)).le h)
          have hmem_α := (mem_transfiniteUpperCentral_add_one_iff (α := α)).mp hx_mem
          have hkill_contra : ∀ c : A, c ∈ transfiniteUpperCentral A α →
              c ∉ transfiniteUpperCentral A β →
              (∀ δ : Ordinal.{u}, β ≤ δ →
                SkewLeftBrace.Ideal.Quotient.mk (transfiniteUpperCentral A δ) c ∈ center _ →
                m • SkewLeftBrace.Ideal.Quotient.mk (transfiniteUpperCentral A δ) c = 0) →
              False := fun c hcα hcβ hkill ↦ by
            let S : Set Ordinal.{u} := {ξ : Ordinal.{u} | c ∈ transfiniteUpperCentral A ξ}
            let γ : Ordinal.{u} := sInf S; have hγ_mem : γ ∈ S := csInf_mem ⟨α, hcα⟩
            have hβ_lt_γ : β < γ := by
              by_contra hnot; push Not at hnot; exact hcβ (transfiniteUpperCentral_mono hnot hγ_mem)
            rcases ordinal_trichotomy γ with hγ0 | ⟨⟨δ, hδEq⟩ | hγlim⟩
            · rw [hγ0] at hβ_lt_γ; exact not_lt_bot hβ_lt_γ
            · have hδ_lt_γ : δ < γ := hδEq ▸ (Order.succ_eq_add_one δ ▸ Order.lt_succ δ)
              have hc_cent := (mk_mem_center_iff_mem_transfinite_add_one δ).mpr (hδEq ▸ hγ_mem)
              exact (not_le_of_gt hδ_lt_γ) (csInf_le' (s := S)
                ((SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff _).mp
                  (eq_zero_of_nsmul_eq_zero_of_isPiFree_center
                    (ih_cent δ (lt_of_lt_of_le hδ_lt_γ (csInf_le' hcα))) hc_cent hm_pi
                    (hkill δ (Order.lt_add_one_iff.mp (hδEq ▸ hβ_lt_γ)) hc_cent))))
            · obtain ⟨ξ, hξ_lt, hcξ⟩ := (mem_transfiniteUpperCentral_limit_iff hγlim).mp hγ_mem
              exact (not_le_of_gt hξ_lt) (csInf_le' (s := S) hcξ)
          by_cases h1 : ∀ b : A, star x b ∈ transfiniteUpperCentral A β
          · by_cases h2 : ∀ b : A, star b x ∈ transfiniteUpperCentral A β
            · have h3 : ∃ b : A, x + b - x - b ∉ transfiniteUpperCentral A β := by
                by_contra h3'; push Not at h3'
                exact hx_not_β1 ((mem_transfiniteUpperCentral_add_one_iff (α := β)).mpr
                  ⟨h1, h2, h3'⟩)
              obtain ⟨b, hb⟩ := h3
              refine hkill_contra (x + b - x - b) (hmem_α.2.2 b) hb fun δ hβδ hc_cent ↦ ?_
              let qδ := SkewLeftBrace.Ideal.Quotient.mk (transfiniteUpperCentral A δ)
              have hc_eq : qδ (x + b - x - b) = qδ x + qδ b - qδ x - qδ b := by
                rw [qδ.map_sub, qδ.map_sub, qδ.map_add]
              rw [hc_eq, ← addComm_nsmul_left_of_mem_center (hc_eq ▸ hc_cent) m, ← map_nsmul,
                (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff _).mpr
                  (transfiniteUpperCentral_mono hβδ hxnsmul_β)]; simp
            · push Not at h2; obtain ⟨b, hb⟩ := h2
              refine hkill_contra (star b x) (hmem_α.2.1 b) hb fun δ hβδ hc_cent ↦ ?_
              let qδ := SkewLeftBrace.Ideal.Quotient.mk (transfiniteUpperCentral A δ)
              rw [qδ.map_star, ← star_nsmul_right_of_mem_center (qδ.map_star b x ▸ hc_cent) m,
                ← map_nsmul, (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff _).mpr
                  (transfiniteUpperCentral_mono hβδ hxnsmul_β)]; simp
          · push Not at h1; obtain ⟨b, hb⟩ := h1
            refine hkill_contra (star x b) (hmem_α.1 b) hb fun δ hβδ hc_cent ↦ ?_
            let qδ := SkewLeftBrace.Ideal.Quotient.mk (transfiniteUpperCentral A δ)
            rw [qδ.map_star, ← star_pow_left_of_mem_center (qδ.map_star x b ▸ hc_cent) m,
              ← map_pow, (SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff _).mpr
                (transfiniteUpperCentral_mono hβδ hxpow_β)]; simp
  refine ⟨hfactors, (isPiFree_iff (hypercenter A)).mpr fun x hx0 hxpi ↦ ?_⟩
  obtain ⟨hxper, hxnum⟩ := isPiElem_iff.mp hxpi; obtain ⟨α₀, hα₀⟩ := mem_hypercenter_iff.mp x.2
  let S : Set Ordinal.{u} := {ξ : Ordinal.{u} | x.1 ∈ transfiniteUpperCentral A ξ}
  let γ : Ordinal.{u} := sInf S; have hγ_mem : γ ∈ S := csInf_mem ⟨α₀, hα₀⟩
  rcases ordinal_trichotomy γ with hγ0 | ⟨⟨δ, hδEq⟩ | hγlim⟩
  · have hx' : x.1 ∈ transfiniteUpperCentral A 0 := hγ0 ▸ hγ_mem
    rw [transfiniteUpperCentral_zero, SkewLeftBrace.Ideal.mem_bot] at hx'
    exact hx0 (Subtype.ext hx')
  · have hδ_lt : δ < γ := hδEq ▸ (Order.succ_eq_add_one δ ▸ Order.lt_succ δ)
    obtain ⟨eδ⟩ := center_quotient_equiv_factor (B := A) δ
    let qδ := SkewLeftBrace.Ideal.Quotient.mk (transfiniteUpperCentral A δ)
    have hkill : elemOrder x • qδ x.1 = 0 := by
      rw [← map_nsmul, show elemOrder x • x.1 = (elemOrder x • x).1 from rfl,
        hxper.nsmul_elemOrder_eq_zero]; exact map_zero qδ
    exact (not_le_of_gt hδ_lt) (csInf_le' (s := S) ((SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff
      _).mp (eq_zero_of_nsmul_eq_zero_of_isPiFree_center ((isPiFree_congr eδ π).mp (hfactors δ))
      ((mk_mem_center_iff_mem_transfinite_add_one δ).mpr (hδEq ▸ hγ_mem)) hxnum hkill)))
  · obtain ⟨ξ, hξ, hxξ⟩ := (mem_transfiniteUpperCentral_limit_iff hγlim).mp hγ_mem
    exact (not_le_of_gt hξ) (csInf_le' (s := S) hxξ)

/-- **Corollary (Section 4.1, L645–647)**: If $\zeta(A)$ is torsion-free, then every factor
$\zeta_{\alpha+1}(A) / \zeta_\alpha(A)$ of the transfinite upper central series of $A$ is
torsion-free. -/
theorem isTorsionFree_upperCentralFactors_of_center {A : Type u} [SkewLeftBrace A]
    (htf : IsTorsionFree (center A)) :
    ∀ α : Ordinal.{u},
      IsTorsionFree ((transfiniteUpperCentral A (α + 1)).map
        (SkewLeftBrace.Ideal.Quotient.mk_surjective (transfiniteUpperCentral A α))) :=
  fun α ↦ isPiFree_univ_iff_isTorsionFree.mp
    ((isPiFree_upperCentralFactors_and_hypercenter (A := A) (π := Set.univ)
      (isPiFree_univ_iff_isTorsionFree.mpr htf)).1 α)

end PiFreeUpperCentral

/-! ### 4. Exponent Bounds for Upper Central Factors -/

section DixmierExponent

variable {A : Type u} [SkewLeftBrace A]

/-- **Theorem `\label{dixmier}` (Section 4.1, L654–659)**: If $\zeta(A)$ has finite exponent $n$,
then for every $i \in \mathbb{N}$ the upper central factor $\zeta_{i+1}(A) / \zeta_i(A)$ has finite
exponent dividing $n^{2^i}$. -/
theorem exists_exponent_upperCentralFactor_dvd {n : ℕ} (hexp : HasFiniteExponent (center A) n)
    (i : ℕ) :
    ∃ e : ℕ,
      HasFiniteExponent
        ((upperCentralSeries A (i + 1)).map
          (SkewLeftBrace.Ideal.Quotient.mk_surjective (upperCentralSeries A i))) e ∧
      e ∣ n ^ (2 ^ i) := by
  have hind : ∀ j : ℕ, ∀ (B : Type u) [SkewLeftBrace B] (m : ℕ),
      HasFiniteExponent (center B) m →
      ∃ e : ℕ, HasFiniteExponent (center (B ⧸ (upperCentralSeries B j).toAddSubgroup)) e ∧
        e ∣ m ^ (2 ^ j) := fun j ↦ by
    induction j with
    | zero =>
      intro B _ m hm
      exact ⟨m, (hasFiniteExponent_congr (centerEquivOfEquiv
        (SkewLeftBrace.Ideal.quotientEquivOfKerSurj (upperCentralSeries B 0)
          (SkewLeftBraceHom.id B)
          (fun _ ↦ by simp [SkewLeftBraceHom.id_apply, upperCentralSeries_zero])
          Function.surjective_id :
          SkewLeftBraceEquiv (B ⧸ (upperCentralSeries B 0).toAddSubgroup) B))).mpr hm, by simp⟩
    | succ j ih =>
      intro B _ m hm
      obtain ⟨e1, he1, hdvd1⟩ := exists_exponent_center_quotient_center_dvd hm
      obtain ⟨e, he, hdvd⟩ := ih (B ⧸ (center B).toAddSubgroup) e1 he1
      let J := upperCentralSeries (B ⧸ (center B).toAddSubgroup) j
      let φ : SkewLeftBraceHom B ((B ⧸ (center B).toAddSubgroup) ⧸ J.toAddSubgroup) :=
        (SkewLeftBrace.Ideal.Quotient.mk J).comp (SkewLeftBrace.Ideal.Quotient.mk (center B))
      let eQ := SkewLeftBrace.Ideal.quotientEquivOfKerSurj (upperCentralSeries B (j + 1)) φ
        (fun a ↦ by rw [← comap_upperCentralSeries_quotient_center (A := B) j]
                    exact SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff J)
        ((SkewLeftBrace.Ideal.Quotient.mk_surjective J).comp
          (SkewLeftBrace.Ideal.Quotient.mk_surjective (center B)))
      refine ⟨e, (hasFiniteExponent_congr (centerEquivOfEquiv eQ)).mpr he, ?_⟩
      calc e ∣ e1 ^ (2 ^ j) := hdvd
        _ ∣ (m ^ 2) ^ (2 ^ j) := pow_dvd_pow_of_dvd hdvd1 (2 ^ j)
        _ = m ^ (2 ^ (j + 1)) := by rw [← pow_mul, pow_succ']
  obtain ⟨e, he, hdvd⟩ := hind i A n hexp
  obtain ⟨ef⟩ := upperCentralFactor_equiv_center (A := A) i
  exact ⟨e, (hasFiniteExponent_congr ef).mpr he, hdvd⟩

/-- **Corollary (Section 4.1, L661–663)**: If $A$ is a centrally nilpotent skew left brace of class
$c = \mathrm{centralNilpotencyClass}(A)$ whose center $\zeta(A)$ has finite exponent $n$, then $A$
has finite exponent $e$ dividing $n^{2^c - 1}$ (and in particular $e \le n^{2^c - 1}$). -/
theorem exists_exponent_dvd_of_isCentrallyNilpotent [IsCentrallyNilpotent A] {n : ℕ}
    (hexp : HasFiniteExponent (center A) n) :
    ∃ e : ℕ, HasFiniteExponent A e ∧ e ∣ n ^ (2 ^ centralNilpotencyClass A - 1) ∧
      e ≤ n ^ (2 ^ centralNilpotencyClass A - 1) := by
  have hind : ∀ c : ℕ, ∀ (B : Type u) [SkewLeftBrace B] (m : ℕ),
      upperCentralSeries B c = ⊤ → HasFiniteExponent (center B) m →
      ∃ e : ℕ, HasFiniteExponent B e ∧ e ∣ m ^ (2 ^ c - 1) := fun c ↦ by
    induction c with
    | zero =>
      intro B _ m htop _
      have : Subsingleton B := ⟨fun x y ↦
        (SkewLeftBrace.Ideal.mem_bot.mp (upperCentralSeries_zero (A := B) ▸
          (htop ▸ SkewLeftBrace.Ideal.mem_top x))).trans
        (SkewLeftBrace.Ideal.mem_bot.mp (upperCentralSeries_zero (A := B) ▸
          (htop ▸ SkewLeftBrace.Ideal.mem_top y))).symm⟩
      refine exists_hasFiniteExponent_dvd ((isPeriodic_iff B).mpr fun b ↦ by
        rw [Subsingleton.elim b 0]; exact isPeriodicElem_zero) one_pos fun b ↦ by
        rw [Subsingleton.elim b 0]; simp [one_eq_zero]
    | succ c ih =>
      intro B _ m htop hm
      have hcnB : IsCentrallyNilpotent B := (isCentrallyNilpotent_iff B).mpr ⟨c + 1, htop⟩
      have hm_pos : 0 < m := ((hasFiniteExponent_iff (center B)).mp hm).2.1
      have hkill_c : ∀ z : B, z ∈ center B → z ^ m = 1 ∧ m • z = 0 := fun z hz ↦
        let h := ((hasFiniteExponent_iff (center B)).mp hm).2.2.1 ⟨z, hz⟩
        ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
      obtain ⟨e1, he1, hdvd1⟩ := exists_exponent_center_quotient_center_dvd hm
      have hQtop : upperCentralSeries (B ⧸ (center B).toAddSubgroup) c = ⊤ := eq_top_iff.mpr
        fun y _ ↦ by
          obtain ⟨b, rfl⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective (center B) y
          change b ∈ (upperCentralSeries (B ⧸ (center B).toAddSubgroup) c).comap
            (SkewLeftBrace.Ideal.Quotient.mk (center B))
          rw [comap_upperCentralSeries_quotient_center, htop]; exact SkewLeftBrace.Ideal.mem_top b
      obtain ⟨eQ, heQ, hdvdQ⟩ := ih (B ⧸ (center B).toAddSubgroup) e1 hQtop he1
      have heQ_pos : 0 < eQ := ((hasFiniteExponent_iff _).mp heQ).2.1
      have hkillQ := ((hasFiniteExponent_iff _).mp heQ).2.2.1
      have hkill_B : ∀ b : B, b ^ (m * eQ) = 1 ∧ (m * eQ) • b = 0 := fun b ↦
        ⟨by rw [mul_comm, pow_mul]
            exact (hkill_c _ ((SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff (center B)).mp
              (by rw [map_pow]; exact (hkillQ _).1))).1,
         by rw [mul_nsmul']
            exact (hkill_c _ ((SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff (center B)).mp
              (by rw [map_nsmul]; exact (hkillQ _).2))).2⟩
      have hper : IsPeriodic B := (isPeriodic_iff B).mpr fun b ↦
        (isPeriodicElem_iff_isOfFinAddOrder
          (@isCentrallyNilpotent_isLocallyCentrallyNilpotent B _ hcnB)).mpr
          (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * eQ, mul_pos hm_pos heQ_pos, (hkill_B b).2⟩)
      obtain ⟨e, he, hdvd_meQ⟩ := exists_hasFiniteExponent_dvd hper (mul_pos hm_pos heQ_pos) hkill_B
      refine ⟨e, he, ?_⟩
      have hexp_eq : 2 * (2 ^ c - 1) + 1 = 2 ^ (c + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow; have h2 : 2 ^ (c + 1) = 2 * 2 ^ c := pow_succ' ..
        omega
      calc e ∣ m * eQ := hdvd_meQ
        _ ∣ m * e1 ^ (2 ^ c - 1) := mul_dvd_mul_left m hdvdQ
        _ ∣ m * (m ^ 2) ^ (2 ^ c - 1) := mul_dvd_mul_left m (pow_dvd_pow_of_dvd hdvd1 _)
        _ = m ^ (2 ^ (c + 1) - 1) := by rw [← pow_mul, ← pow_succ', hexp_eq]
  obtain ⟨e, he, hdvd⟩ := hind (centralNilpotencyClass A) A n
    upperCentralSeries_centralNilpotencyClass_eq_top hexp
  exact ⟨e, he, hdvd, Nat.le_of_dvd (pow_pos ((hasFiniteExponent_iff (center A)).mp hexp).2.1 _)
    hdvd⟩

end DixmierExponent

end Papers.arxiv_2310_07474
