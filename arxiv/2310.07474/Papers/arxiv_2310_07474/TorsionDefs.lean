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

public import Papers.arxiv_2310_07474.GeneralizedNilpotency
public import TauCeti.GroupTheory.LocallyFinite
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Aut

/-!
# Torsion, Periodicity, Exponent, and Sylow Definitions for Skew Left Braces

Foundational definitions and basic APIs for periodic elements, element orders, $\pi$-numbers,
$\pi$-elements, $\pi$-subbraces, local finiteness, finite exponents, $\pi$-freeness, and Sylow
$p$-subbraces and subgroups from Section 4.1 of arXiv:2310.07474.

## Main declarations

- **Torsion and periodicity**: `Papers.arxiv_2310_07474.addPeriodicSet`,
  `Papers.arxiv_2310_07474.mulPeriodicSet`, `Papers.arxiv_2310_07474.IsPeriodicElem`,
  `Papers.arxiv_2310_07474.elemOrder`, `Papers.arxiv_2310_07474.IsPeriodic`,
  `Papers.arxiv_2310_07474.IsTorsionFree`, `Papers.arxiv_2310_07474.IsLocallyFinite`.
- **$\pi$-elements, exponents, and Sylow predicates**: `Papers.arxiv_2310_07474.IsPiNumber`,
  `Papers.arxiv_2310_07474.IsPiElem`, `Papers.arxiv_2310_07474.IsPiSubbrace`,
  `Papers.arxiv_2310_07474.HasFiniteExponent`, `Papers.arxiv_2310_07474.IsPiFree`,
  `Papers.arxiv_2310_07474.IsSylowPSubbrace`, `Papers.arxiv_2310_07474.IsAddSylowPSubgroup`,
  `Papers.arxiv_2310_07474.IsMulSylowPSubgroup`, `Papers.arxiv_2310_07474.idealOfLeCenter`,
  `Papers.arxiv_2310_07474.exists_hasFiniteExponent_dvd`,
  `Papers.arxiv_2310_07474.centerEquivOfEquiv`,
  `Papers.arxiv_2310_07474.mem_piCore_iff_of_isNilpotent`,
  `Papers.arxiv_2310_07474.star_pow_left_of_mem_center`,
  `Papers.arxiv_2310_07474.star_nsmul_right_of_mem_center`,
  `Papers.arxiv_2310_07474.addComm_nsmul_left_of_mem_center`,
  `Papers.arxiv_2310_07474.closure_singleton_eq_zmultiples_center`,
  `Papers.arxiv_2310_07474.pow_eq_nsmul_of_star_left_eq_zero`,
  `Papers.arxiv_2310_07474.comap_upperCentralSeries_quotient_center`.

## Source correspondence

- `main.tex` (arXiv:2310.07474):
  - Section 4.1, Definition (L559–568), prose (L590–591), and Definition
    `\label{free}` (L620–622): torsion, periodicity, $\pi$-element, local finiteness, exponent,
    $\pi$-freeness, and Sylow definitions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

/-! ### 1. Torsion, Periodicity, $\pi$-Element, Exponent, and Sylow Definitions -/

section TorsionDefs

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

variable (A) in
/-- The subset $T_+(A)$ of all periodic elements of the additive group $(A, +)$. -/
def addPeriodicSet : Set A := {b : A | IsOfFinAddOrder b}

variable (A) in
theorem addPeriodicSet_def : addPeriodicSet A = {b : A | IsOfFinAddOrder b} := by rfl

@[simp, grind =]
theorem mem_addPeriodicSet_iff {b : A} : b ∈ addPeriodicSet A ↔ IsOfFinAddOrder b := Iff.rfl

variable (A) in
/-- The subset $T_\cdot(A)$ of all periodic elements of the multiplicative group $(A, \cdot)$. -/
def mulPeriodicSet : Set A := {b : A | IsOfFinOrder b}

variable (A) in
theorem mulPeriodicSet_def : mulPeriodicSet A = {b : A | IsOfFinOrder b} := by rfl

@[simp, grind =]
theorem mem_mulPeriodicSet_iff {b : A} : b ∈ mulPeriodicSet A ↔ IsOfFinOrder b := Iff.rfl

/-- An element $b \in A$ is **periodic** if the subbrace $\langle b \rangle$ is finite. -/
def IsPeriodicElem (b : A) : Prop := Finite (Subbrace.closure ({b} : Set A))

theorem isPeriodicElem_def (b : A) :
    IsPeriodicElem b = Finite (Subbrace.closure ({b} : Set A)) := by rfl

@[simp, grind =]
theorem isPeriodicElem_iff {b : A} :
    IsPeriodicElem b ↔ Finite (Subbrace.closure ({b} : Set A)) := Iff.rfl

/-- The **order** $|\langle b \rangle|$ of an element $b \in A$ in the skew left brace $A$. -/
noncomputable def elemOrder (b : A) : ℕ := Nat.card (Subbrace.closure ({b} : Set A))

theorem elemOrder_def (b : A) :
    elemOrder b = Nat.card (Subbrace.closure ({b} : Set A)) := by rfl

/-- A positive natural number $n$ is a **$\pi$-number** if every prime divisor of $n$ belongs to
$\pi$. -/
def IsPiNumber (π : Set ℕ) (n : ℕ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ π

theorem isPiNumber_def (π : Set ℕ) (n : ℕ) :
    IsPiNumber π n = (n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ π) := by rfl

@[simp, grind =]
theorem isPiNumber_iff {π : Set ℕ} {n : ℕ} :
    IsPiNumber π n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ π := Iff.rfl

/-- An element $b \in A$ is a **$\pi$-element** if $b$ is periodic and its order is a
$\pi$-number. -/
def IsPiElem (π : Set ℕ) (b : A) : Prop := IsPeriodicElem b ∧ IsPiNumber π (elemOrder b)

theorem isPiElem_def (π : Set ℕ) (b : A) :
    IsPiElem π b = (IsPeriodicElem b ∧ IsPiNumber π (elemOrder b)) := by rfl

@[simp, grind =]
theorem isPiElem_iff {π : Set ℕ} {b : A} :
    IsPiElem π b ↔ IsPeriodicElem b ∧ IsPiNumber π (elemOrder b) := Iff.rfl

/-- A subbrace $S$ of $A$ is a **$\pi$-subbrace** if every element of $S$ is a $\pi$-element. -/
def IsPiSubbrace (π : Set ℕ) (S : Subbrace A) : Prop := ∀ b ∈ S, IsPiElem π b

theorem isPiSubbrace_def (π : Set ℕ) (S : Subbrace A) :
    IsPiSubbrace π S = (∀ b ∈ S, IsPiElem π b) := by rfl

@[simp, grind =]
theorem isPiSubbrace_iff {π : Set ℕ} {S : Subbrace A} :
    IsPiSubbrace π S ↔ ∀ b ∈ S, IsPiElem π b := Iff.rfl

variable (A) in
/-- A skew left brace $A$ is **periodic** if every element of $A$ is periodic. -/
def IsPeriodic : Prop := ∀ b : A, IsPeriodicElem b

variable (A) in
theorem isPeriodic_def : IsPeriodic A = (∀ b : A, IsPeriodicElem b) := by rfl

variable (A) in
@[simp, grind =]
theorem isPeriodic_iff : IsPeriodic A ↔ ∀ b : A, IsPeriodicElem b := Iff.rfl

variable (A) in
/-- A skew left brace $A$ is **torsion-free** if every nonzero element is non-periodic. -/
def IsTorsionFree : Prop := ∀ b : A, b ≠ 0 → ¬ IsPeriodicElem b

variable (A) in
theorem isTorsionFree_def : IsTorsionFree A = (∀ b : A, b ≠ 0 → ¬ IsPeriodicElem b) := by rfl

variable (A) in
@[simp, grind =]
theorem isTorsionFree_iff : IsTorsionFree A ↔ ∀ b : A, b ≠ 0 → ¬ IsPeriodicElem b := Iff.rfl

variable (A) in
/-- A skew left brace $A$ is **locally finite** if every finitely generated subbrace is finite. -/
def IsLocallyFinite : Prop := ∀ S : Subbrace A, IsFGSubbrace S → Finite S

variable (A) in
theorem isLocallyFinite_def :
    IsLocallyFinite A = (∀ S : Subbrace A, IsFGSubbrace S → Finite S) := by rfl

variable (A) in
@[simp, grind =]
theorem isLocallyFinite_iff :
    IsLocallyFinite A ↔ ∀ S : Subbrace A, IsFGSubbrace S → Finite S := Iff.rfl

variable (A) in
/-- A skew left brace $A$ has **finite exponent $n$** if $A$ is periodic and $n$ is the smallest
positive integer killing all elements both multiplicatively and additively. -/
def HasFiniteExponent (n : ℕ) : Prop :=
  IsPeriodic A ∧ 0 < n ∧ (∀ b : A, b ^ n = 1 ∧ n • b = 0) ∧
    ∀ m : ℕ, 0 < m → (∀ b : A, b ^ m = 1 ∧ m • b = 0) → n ≤ m

variable (A) in
theorem hasFiniteExponent_def (n : ℕ) :
    HasFiniteExponent A n = (IsPeriodic A ∧ 0 < n ∧ (∀ b : A, b ^ n = 1 ∧ n • b = 0) ∧
      ∀ m : ℕ, 0 < m → (∀ b : A, b ^ m = 1 ∧ m • b = 0) → n ≤ m) := by rfl

variable (A) in
@[simp, grind =]
theorem hasFiniteExponent_iff {n : ℕ} :
    HasFiniteExponent A n ↔ IsPeriodic A ∧ 0 < n ∧ (∀ b : A, b ^ n = 1 ∧ n • b = 0) ∧
      ∀ m : ℕ, 0 < m → (∀ b : A, b ^ m = 1 ∧ m • b = 0) → n ≤ m := Iff.rfl

variable (A) in
/-- A skew left brace $A$ is **$\pi$-free** if it contains no nonzero $\pi$-elements. -/
def IsPiFree (π : Set ℕ) : Prop := ∀ b : A, b ≠ 0 → ¬ IsPiElem π b

variable (A) in
theorem isPiFree_def (π : Set ℕ) : IsPiFree A π = (∀ b : A, b ≠ 0 → ¬ IsPiElem π b) := by rfl

variable (A) in
@[simp, grind =]
theorem isPiFree_iff {π : Set ℕ} : IsPiFree A π ↔ ∀ b : A, b ≠ 0 → ¬ IsPiElem π b := Iff.rfl

/-- A **Sylow $p$-subbrace** of $A$ is a maximal $\{p\}$-subbrace with respect to inclusion. -/
def IsSylowPSubbrace (p : ℕ) (S : Subbrace A) : Prop :=
  IsPiSubbrace {p} S ∧ ∀ T : Subbrace A, IsPiSubbrace {p} T → S ≤ T → S = T

theorem isSylowPSubbrace_def (p : ℕ) (S : Subbrace A) :
    IsSylowPSubbrace p S =
      (IsPiSubbrace {p} S ∧ ∀ T : Subbrace A, IsPiSubbrace {p} T → S ≤ T → S = T) := by rfl

@[simp, grind =]
theorem isSylowPSubbrace_iff {p : ℕ} {S : Subbrace A} :
    IsSylowPSubbrace p S ↔
      IsPiSubbrace {p} S ∧ ∀ T : Subbrace A, IsPiSubbrace {p} T → S ≤ T → S = T := Iff.rfl

/-- A **Sylow $p$-subgroup** of $(A, +)$ is a maximal additive $p$-subgroup under inclusion. -/
def IsAddSylowPSubgroup (p : ℕ) (H : AddSubgroup A) : Prop :=
  IsPiGroup {p} (Multiplicative H) ∧
    ∀ K : AddSubgroup A, IsPiGroup {p} (Multiplicative K) → H ≤ K → H = K

theorem isAddSylowPSubgroup_def (p : ℕ) (H : AddSubgroup A) :
    IsAddSylowPSubgroup p H = (IsPiGroup {p} (Multiplicative H) ∧
      ∀ K : AddSubgroup A, IsPiGroup {p} (Multiplicative K) → H ≤ K → H = K) := by rfl

@[simp, grind =]
theorem isAddSylowPSubgroup_iff {p : ℕ} {H : AddSubgroup A} :
    IsAddSylowPSubgroup p H ↔ IsPiGroup {p} (Multiplicative H) ∧
      ∀ K : AddSubgroup A, IsPiGroup {p} (Multiplicative K) → H ≤ K → H = K := Iff.rfl

/-- A **Sylow $p$-subgroup** of $(A, \cdot)$ is a maximal multiplicative $p$-subgroup under
inclusion. -/
def IsMulSylowPSubgroup (p : ℕ) (H : Subgroup A) : Prop :=
  IsPiGroup {p} H ∧ ∀ K : Subgroup A, IsPiGroup {p} K → H ≤ K → H = K

theorem isMulSylowPSubgroup_def (p : ℕ) (H : Subgroup A) :
    IsMulSylowPSubgroup p H =
      (IsPiGroup {p} H ∧ ∀ K : Subgroup A, IsPiGroup {p} K → H ≤ K → H = K) := by rfl

@[simp, grind =]
theorem isMulSylowPSubgroup_iff {p : ℕ} {H : Subgroup A} :
    IsMulSylowPSubgroup p H ↔
      IsPiGroup {p} H ∧ ∀ K : Subgroup A, IsPiGroup {p} K → H ≤ K → H = K := Iff.rfl

/-- Every additive subgroup contained in `center A` is an ideal of $A$. -/
def idealOfLeCenter {H : AddSubgroup A} (hH : H ≤ (center A).toAddSubgroup) :
    SkewLeftBrace.Ideal A where
  carrier := H
  zero_mem' := H.zero_mem
  add_mem' := H.add_mem
  neg_mem' := H.neg_mem
  mul_mem' {x y} hx hy := by
    rw [(mem_center_iff_eq.mp (hH hx) y).1]; exact H.add_mem hx hy
  inv_mem' {x} hx := by
    have hinv : x⁻¹ = -x := by
      have h0 := (mem_center_iff_eq.mp (hH hx) x⁻¹).1
      rw [mul_inv_cancel, one_eq_zero] at h0; exact eq_neg_of_add_eq_zero_right h0.symm
    rw [hinv]; exact H.neg_mem hx
  add_normal' n hn g := by
    rw [← (mem_center_iff.mp (hH hn)).2.1 g, add_assoc, add_neg_cancel, add_zero]; exact hn
  lambda_mem' g x hx := by
    have hfix := (mem_center_iff_star_eq_zero.mp (hH hx)).2.1 g
    rw [star_eq_lambdaFun_sub, sub_eq_zero] at hfix; rw [hfix]; exact hx
  star_right_mem' u hu g := by
    rw [(mem_center_iff_star_eq_zero.mp (hH hu)).1 g]; exact H.zero_mem

@[simp, grind =]
theorem mem_idealOfLeCenter_iff {H : AddSubgroup A} (hH : H ≤ (center A).toAddSubgroup) {a : A} :
    a ∈ idealOfLeCenter hH ↔ a ∈ H := Iff.rfl

@[simp, grind =]
theorem toAddSubgroup_idealOfLeCenter {H : AddSubgroup A} (hH : H ≤ (center A).toAddSubgroup) :
    (idealOfLeCenter hH).toAddSubgroup = H := AddSubgroup.ext fun _ ↦ Iff.rfl

/-- `1` is a $\pi$-number for every set of primes $\pi$. -/
theorem isPiNumber_one (π : Set ℕ) : IsPiNumber π 1 :=
  ⟨one_ne_zero, fun _ hp hdvd ↦ (hp.not_dvd_one hdvd).elim⟩

/-- Any positive divisor of a $\pi$-number is a $\pi$-number. -/
theorem IsPiNumber.of_dvd {π : Set ℕ} {m n : ℕ} (hn : IsPiNumber π n) (hm : m ≠ 0) (hdvd : m ∣ n) :
    IsPiNumber π m := ⟨hm, fun _ hp hpm ↦ hn.2 _ hp (hpm.trans hdvd)⟩

private lemma subsingleton_bot_subbrace : Subsingleton (⊥ : Subbrace A) :=
  ⟨fun x y ↦ Subtype.ext ((Subbrace.mem_bot.mp x.2).trans (Subbrace.mem_bot.mp y.2).symm)⟩

/-- `0` is periodic with order `1`. -/
theorem isPeriodicElem_zero : IsPeriodicElem (0 : A) := by
  have hbot : Subbrace.closure ({(0 : A)} : Set A) = ⊥ :=
    le_antisymm (Subbrace.closure_le.mpr (by simp)) bot_le
  have : Subsingleton (⊥ : Subbrace A) := subsingleton_bot_subbrace
  rw [isPeriodicElem_iff, hbot]; exact inferInstance

/-- The brace order of `0` is `1`. -/
theorem elemOrder_zero : elemOrder (0 : A) = 1 := by
  have hbot : Subbrace.closure ({(0 : A)} : Set A) = ⊥ :=
    le_antisymm (Subbrace.closure_le.mpr (by simp)) bot_le
  have : Subsingleton (⊥ : Subbrace A) := subsingleton_bot_subbrace
  rw [elemOrder_def, hbot]; exact Nat.card_unique

/-- Every periodic element has finite additive order dividing `elemOrder b`. -/
theorem IsPeriodicElem.addOrderOf_dvd_elemOrder {b : A} (hb : IsPeriodicElem b) :
    addOrderOf b ∣ elemOrder b := by
  have : Finite (Subbrace.closure ({b} : Set A)) := hb
  let x : Subbrace.closure ({b} : Set A) := ⟨b, Subbrace.subset_closure rfl⟩
  have hcoe : addOrderOf b = addOrderOf x :=
    addOrderOf_injective (Subbrace.closure ({b} : Set A)).subtype.toAddMonoidHom
      Subtype.val_injective x
  rw [hcoe, elemOrder_def]; exact addOrderOf_dvd_natCard x

/-- Every periodic element has finite multiplicative order dividing `elemOrder b`. -/
theorem IsPeriodicElem.orderOf_dvd_elemOrder {b : A} (hb : IsPeriodicElem b) :
    orderOf b ∣ elemOrder b := by
  have : Finite (Subbrace.closure ({b} : Set A)) := hb
  let x : Subbrace.closure ({b} : Set A) := ⟨b, Subbrace.subset_closure rfl⟩
  have hcoe : orderOf b = orderOf x :=
    orderOf_injective (Subbrace.closure ({b} : Set A)).subtype.toMonoidHom Subtype.val_injective x
  rw [hcoe, elemOrder_def]; exact orderOf_dvd_natCard x

/-- Every periodic element has finite additive order. -/
theorem IsPeriodicElem.isOfFinAddOrder {b : A} (hb : IsPeriodicElem b) : IsOfFinAddOrder b := by
  have : Finite (Subbrace.closure ({b} : Set A)) := hb
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨elemOrder b, Nat.card_pos, addOrderOf_dvd_iff_nsmul_eq_zero.mp hb.addOrderOf_dvd_elemOrder⟩

/-- Every periodic element has finite multiplicative order. -/
theorem IsPeriodicElem.isOfFinOrder {b : A} (hb : IsPeriodicElem b) : IsOfFinOrder b := by
  have : Finite (Subbrace.closure ({b} : Set A)) := hb
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨elemOrder b, Nat.card_pos, orderOf_dvd_iff_pow_eq_one.mp hb.orderOf_dvd_elemOrder⟩

/-- Every periodic element satisfies `(elemOrder b) • b = 0`. -/
theorem IsPeriodicElem.nsmul_elemOrder_eq_zero {b : A} (hb : IsPeriodicElem b) :
    elemOrder b • b = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp hb.addOrderOf_dvd_elemOrder

/-- Every periodic element satisfies `b ^ (elemOrder b) = 1`. -/
theorem IsPeriodicElem.pow_elemOrder_eq_one {b : A} (hb : IsPeriodicElem b) :
    b ^ elemOrder b = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp hb.orderOf_dvd_elemOrder

/-- Every locally finite skew left brace is periodic. -/
theorem IsLocallyFinite.isPeriodic (hA : IsLocallyFinite A) : IsPeriodic A := fun b ↦
  hA (Subbrace.closure ({b} : Set A)) (isFGSubbrace_iff.mpr ⟨{b}, by rw [Finset.coe_singleton]⟩)

/-- Torsion-freeness is equivalent to `Set.univ`-freeness. -/
theorem isPiFree_univ_iff_isTorsionFree : IsPiFree A Set.univ ↔ IsTorsionFree A := by
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ not_congr
    ⟨fun h ↦ h.1, fun hb ↦ by
      have : Finite (Subbrace.closure ({b} : Set A)) := hb
      exact ⟨hb, Nat.card_pos.ne', fun _ _ _ ↦ trivial⟩⟩

/-- Skew left brace equivalences preserve `IsPeriodicElem` and `elemOrder`. -/
theorem isPeriodicElem_and_elemOrder_congr (e : SkewLeftBraceEquiv A B) (a : A) :
    (IsPeriodicElem a ↔ IsPeriodicElem (e a)) ∧ elemOrder a = elemOrder (e a) := by
  have hmap : (Subbrace.closure ({a} : Set A)).map e.toSkewLeftBraceHom =
      Subbrace.closure ({e a} : Set B) := by
    rw [map_subbrace_closure, Set.image_singleton]; rfl
  let f : Subbrace.closure ({a} : Set A) ≃ Subbrace.closure ({e a} : Set B) :=
    { toFun := fun x ↦ ⟨e x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        have hy : y.1 ∈ (Subbrace.closure ({a} : Set A)).map e.toSkewLeftBraceHom := hmap.symm ▸ y.2
        obtain ⟨x, hx, hEq⟩ := (Subbrace.mem_map).mp hy
        have hxa : e.symm y.1 = x := by rw [← hEq]; exact e.symm_apply_apply x
        exact hxa ▸ hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  exact ⟨Equiv.finite_iff f, Nat.card_congr f⟩

/-- Skew left brace equivalences preserve `IsPiFree`. -/
theorem isPiFree_congr (e : SkewLeftBraceEquiv A B) (π : Set ℕ) :
    IsPiFree A π ↔ IsPiFree B π := by
  refine ⟨fun hA b hb hpi ↦ ?_, fun hB a ha hpi ↦ ?_⟩
  · have ha : e.symm b ≠ 0 := fun h0 ↦ hb (by rw [← e.apply_symm_apply b, h0, map_zero])
    have hc := isPeriodicElem_and_elemOrder_congr e (e.symm b); rw [e.apply_symm_apply] at hc
    exact hA (e.symm b) ha ⟨hc.1.mpr hpi.1, hc.2 ▸ hpi.2⟩
  · have hb : e a ≠ 0 := fun h0 ↦ ha (e.injective (h0.trans (map_zero e).symm))
    have hc := isPeriodicElem_and_elemOrder_congr e a
    exact hB (e a) hb ⟨hc.1.mp hpi.1, hc.2 ▸ hpi.2⟩

/-- Skew left brace equivalences preserve `HasFiniteExponent`. -/
theorem hasFiniteExponent_congr (e : SkewLeftBraceEquiv A B) {n : ℕ} :
    HasFiniteExponent A n ↔ HasFiniteExponent B n := by
  have hper : IsPeriodic A ↔ IsPeriodic B :=
    ⟨fun h b ↦ by simpa using (isPeriodicElem_and_elemOrder_congr e (e.symm b)).1.mp (h (e.symm b)),
     fun h a ↦ (isPeriodicElem_and_elemOrder_congr e a).1.mpr (h (e a))⟩
  have hkill : ∀ k : ℕ, (∀ a : A, a ^ k = 1 ∧ k • a = 0) ↔ (∀ b : B, b ^ k = 1 ∧ k • b = 0) :=
    fun k ↦ ⟨fun h b ↦ ⟨by
        calc b ^ k = (e.toSkewLeftBraceHom (e.symm b)) ^ k := by simp
          _ = e.toSkewLeftBraceHom ((e.symm b) ^ k) := (map_pow e.toSkewLeftBraceHom _ _).symm
          _ = 1 := by rw [(h (e.symm b)).1, map_one],
        by
        calc k • b = k • e.toSkewLeftBraceHom (e.symm b) := by simp
          _ = e.toSkewLeftBraceHom (k • e.symm b) := (map_nsmul e.toSkewLeftBraceHom _ _).symm
          _ = 0 := by rw [(h (e.symm b)).2, map_zero]⟩,
      fun h a ↦ ⟨e.injective (show e.toSkewLeftBraceHom (a ^ k) = e.toSkewLeftBraceHom 1 by
        rw [map_pow]; exact (h (e a)).1.trans (map_one e.toSkewLeftBraceHom).symm),
        e.injective (show e.toSkewLeftBraceHom (k • a) = e.toSkewLeftBraceHom 0 by
        rw [map_nsmul]; exact (h (e a)).2.trans (map_zero e.toSkewLeftBraceHom).symm)⟩⟩
  simp only [hasFiniteExponent_iff, hper, hkill]

/-- A periodic skew left brace annihilated by `N > 0` has a finite exponent `m` dividing `N`. -/
theorem exists_hasFiniteExponent_dvd {N : ℕ} (hper : IsPeriodic A) (hN : 0 < N)
    (hkill : ∀ b : A, b ^ N = 1 ∧ N • b = 0) :
    ∃ m : ℕ, HasFiniteExponent A m ∧ m ∣ N := by
  let S : Set ℕ := {k : ℕ | 0 < k ∧ ∀ b : A, b ^ k = 1 ∧ k • b = 0}
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨N, hN, hkill⟩
  refine ⟨sInf S, ⟨hper, hm.1, hm.2, fun k hk hkb ↦ Nat.sInf_le ⟨hk, hkb⟩⟩, ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]; by_contra hmod
  have hmem : N % sInf S ∈ S := ⟨Nat.pos_of_ne_zero hmod, fun b ↦ by
    have hdiv : sInf S * (N / sInf S) + N % sInf S = N := Nat.div_add_mod N (sInf S)
    refine ⟨?_, ?_⟩
    · have h := (hkill b).1; rwa [← hdiv, pow_add, pow_mul, (hm.2 b).1, one_pow, one_mul] at h
    · have h := (hkill b).2
      rwa [← hdiv, add_nsmul, mul_comm, mul_nsmul', (hm.2 b).2, nsmul_zero, zero_add] at h⟩
  exact not_lt_of_ge (Nat.sInf_le hmem) (Nat.mod_lt N hm.1)

/-- Any skew left brace equivalence induces an equivalence of centers. -/
noncomputable def centerEquivOfEquiv (e : SkewLeftBraceEquiv A B) :
    SkewLeftBraceEquiv (center A) (center B) :=
  SkewLeftBraceEquiv.ofBijective
    { toFun := fun x ↦ ⟨e x.1, (mem_center_iff_star_eq_zero).mpr
        ⟨fun b ↦ by rw [← e.apply_symm_apply b, ← e.map_star,
            (mem_center_iff_star_eq_zero.mp x.2).1, e.map_zero],
         fun b ↦ by rw [← e.apply_symm_apply b, ← e.map_star,
            (mem_center_iff_star_eq_zero.mp x.2).2.1, e.map_zero],
         fun b ↦ by rw [← e.apply_symm_apply b, ← e.map_add, ← e.map_sub, ← e.map_sub,
            (mem_center_iff_star_eq_zero.mp x.2).2.2, e.map_zero]⟩⟩
      map_zero' := Subtype.ext e.map_zero, map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_one' := Subtype.ext e.map_one, map_mul' := fun x y ↦ Subtype.ext (e.map_mul x.1 y.1) }
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
     fun y ↦ ⟨⟨e.symm y.1, (mem_center_iff_star_eq_zero).mpr
       ⟨fun b ↦ e.injective (by
          change e (star (e.symm y.1) b) = e 0
          rw [e.map_star, e.apply_symm_apply, (mem_center_iff_star_eq_zero.mp y.2).1, e.map_zero]),
        fun b ↦ e.injective (by
          change e (star b (e.symm y.1)) = e 0
          rw [e.map_star, e.apply_symm_apply, (mem_center_iff_star_eq_zero.mp y.2).2.1,
            e.map_zero]),
        fun b ↦ e.injective (by
          change e (e.symm y.1 + b - e.symm y.1 - b) = e 0
          rw [e.map_sub, e.map_sub, e.map_add, e.apply_symm_apply,
            (mem_center_iff_star_eq_zero.mp y.2).2.2, e.map_zero])⟩⟩,
       Subtype.ext (e.apply_symm_apply y.1)⟩⟩

/-- In any finite nilpotent group `G`, an element lies in `piCore π G` iff all prime divisors of
its order lie in `π`. -/
theorem mem_piCore_iff_of_isNilpotent {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {π : Set ℕ} {x : G} :
    x ∈ Subgroup.piCore π G ↔ ∀ q : ℕ, q.Prime → q ∣ orderOf x → q ∈ π := by
  refine ⟨fun hx q hq hdvd ↦ (Subgroup.isPiGroup_piCore (π := π) (G := G)).mem_of_prime_dvd_orderOf
      hq (Subgroup.orderOf_coe (⟨x, hx⟩ : Subgroup.piCore π G) ▸ hdvd), fun hx ↦ ?_⟩
  have hhall : (Subgroup.piCore π G).IsHallPiSubgroup π := by
    let h := (Group.isPiNilpotent_iff_isHallPiSubgroup_piCore (π := πᶜ) (G := G)).mp
      (IsNilpotent.isPiNilpotent πᶜ)
    rwa [compl_compl] at h
  have hcyc : IsPiGroup π (Subgroup.zpowers x) := by
    rw [isPiGroup_iff_prime_dvd_card]; intro q hq hdvd
    rw [Nat.card_zpowers] at hdvd; exact hx q hq hdvd
  obtain ⟨H, hH, hle⟩ := (Group.IsSolvable.satisfiesPiSylow (G := G) π).1 (Subgroup.zpowers x) hcyc
  obtain ⟨g, hg⟩ :=
    (Group.IsSolvable.satisfiesPiSylow (G := G) π).2 (Subgroup.piCore π G) H hhall hH
  have hxH : x ∈ H := hle (Subgroup.mem_zpowers x)
  rw [← hg, Subgroup.mem_smul_pointwise_iff_exists] at hxH
  obtain ⟨z, hz, hEq⟩ := hxH
  have hEq' : g * z * g⁻¹ = x := by simpa [MulAut.conj_apply] using hEq
  exact hEq' ▸ (Subgroup.instNormalPiCore (π := π) (G := G)).conj_mem z hz g

/-- Central-commutator left-power identity: if `star x b ∈ center A`, then
`star (x ^ k) b = k • star x b`. -/
theorem star_pow_left_of_mem_center {x b : A} (h : star x b ∈ center A) (k : ℕ) :
    star (x ^ k) b = k • star x b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_star, (mem_center_iff_star_eq_zero.mp h).2.1 (x ^ k), zero_add, ih,
      (mem_center_iff.mp h).2.1 (k • star x b), succ_nsmul]

/-- Central-commutator right-nsmul identity: if `star b x ∈ center A`, then
`star b (k • x) = k • star b x`. -/
theorem star_nsmul_right_of_mem_center {b x : A} (h : star b x ∈ center A) (k : ℕ) :
    star b (k • x) = k • star b x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, SkewLeftBrace.star_add, ih, add_assoc, ← (mem_center_iff.mp h).2.1 (k • x),
      ← add_assoc, add_sub_cancel_right, succ_nsmul]

/-- Central additive-commutator nsmul identity: if `x + b - x - b ∈ center A`, then
`(k • x) + b - (k • x) - b = k • (x + b - x - b)`. -/
theorem addComm_nsmul_left_of_mem_center {x b : A} (h : x + b - x - b ∈ center A) (k : ℕ) :
    (k • x) + b - (k • x) - b = k • (x + b - x - b) := by
  set c := x + b - x - b
  have hc : ∀ u : A, c + u = u + c := (mem_center_iff.mp h).2.1
  have hjc : ∀ j : ℕ, x + j • c = j • c + x := fun j ↦ by
    induction j with
    | zero => simp
    | succ m ihm => rw [succ_nsmul, ← add_assoc, ihm, add_assoc, ← hc x, ← add_assoc]
  have hsum : ∀ j : ℕ, j • x + b = j • c + b + j • x := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [succ_nsmul', add_assoc, ihj, ← add_assoc, ← add_assoc, hjc j, add_assoc (j • c) x b,
        show x + b = c + b + x by simp [c], succ_nsmul]; simp only [add_assoc]
  rw [hsum k]; simp only [add_sub_cancel_right]

/-- In `center A`, the subbrace generated by a singleton coincides with its additive cyclic
subgroup. -/
theorem closure_singleton_eq_zmultiples_center (c : center A) :
    (Subbrace.closure ({c} : Set (center A))).toAddSubgroup = AddSubgroup.zmultiples c := by
  refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr (Subbrace.subset_closure rfl))
  let S : Subbrace (center A) :=
    { carrier := AddSubgroup.zmultiples c
      zero_mem' := zero_mem _, add_mem' := add_mem, neg_mem' := neg_mem
      mul_mem' := fun {u v} hu hv ↦ by
        have hEq : u * v = u + v := Subtype.ext (mem_center_iff_eq.mp u.2 v.1).1
        rw [hEq]; exact add_mem hu hv
      inv_mem' := fun {u} hu ↦ by
        have hEq : u⁻¹ = -u := by
          have h0 : u * u⁻¹ = u + u⁻¹ := Subtype.ext (mem_center_iff_eq.mp u.2 u⁻¹.1).1
          rw [mul_inv_cancel, one_eq_zero] at h0; exact eq_neg_of_add_eq_zero_right h0.symm
        rw [hEq]; exact neg_mem hu }
  exact Subbrace.closure_le (S := S).mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]; exact AddSubgroup.mem_zmultiples c

/-- If `∀ a, star x a = 0`, then `x ^ k = k • x`. -/
theorem pow_eq_nsmul_of_star_left_eq_zero {x : A} (hx : ∀ a : A, star x a = 0) (k : ℕ) :
    x ^ k = k • x := by
  induction k with
  | zero => simp [one_eq_zero]
  | succ k ih => rw [pow_succ', ih, mul_eq_add_star_add, hx, add_zero, succ_nsmul']

/-- Pulling back `upperCentralSeries (A ⧸ center A) i` along the quotient map gives
`upperCentralSeries A (i + 1)`. -/
theorem comap_upperCentralSeries_quotient_center (i : ℕ) :
    (upperCentralSeries (A ⧸ (center A).toAddSubgroup) i).comap
      (SkewLeftBrace.Ideal.Quotient.mk (center A)) = upperCentralSeries A (i + 1) := by
  induction i with
  | zero =>
    rw [upperCentralSeries_zero, upperCentralSeries_one]
    ext a; simp only [SkewLeftBrace.Ideal.mem_comap, SkewLeftBrace.Ideal.mem_bot,
      SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff]
  | succ i ih =>
    rw [upperCentralSeries_succ, upperCentralSeries_succ]
    set q0 := SkewLeftBrace.Ideal.Quotient.mk (center A)
    set J := upperCentralSeries (A ⧸ (center A).toAddSubgroup) i
    set I := upperCentralSeries A (i + 1)
    let φ : SkewLeftBraceHom A ((A ⧸ (center A).toAddSubgroup) ⧸ J.toAddSubgroup) :=
      (SkewLeftBrace.Ideal.Quotient.mk J).comp q0
    have hker : ∀ a : A, φ a = 0 ↔ a ∈ I := fun a ↦ by
      rw [← ih]; exact SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff J
    have hφ_surj : Function.Surjective φ :=
      (SkewLeftBrace.Ideal.Quotient.mk_surjective J).comp
        (SkewLeftBrace.Ideal.Quotient.mk_surjective (center A))
    let e := SkewLeftBrace.Ideal.quotientEquivOfKerSurj I φ hker hφ_surj
    have he_mk : ∀ b : A, e (SkewLeftBrace.Ideal.Quotient.mk I b) = φ b :=
      SkewLeftBrace.Ideal.quotientEquivOfKerSurj_mk I φ hker hφ_surj
    ext a
    simp only [SkewLeftBrace.Ideal.mem_comap, mem_center_iff_star_eq_zero]
    refine ⟨fun h ↦ ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩,
      fun h ↦ ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩⟩
    · exact e.injective (by
        obtain ⟨c, rfl⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective I b
        change e (star _ _) = e 0; rw [e.map_star, he_mk, he_mk, e.map_zero]; exact h.1 (q0 c))
    · exact e.injective (by
        obtain ⟨c, rfl⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective I b
        change e (star _ _) = e 0; rw [e.map_star, he_mk, he_mk, e.map_zero]; exact h.2.1 (q0 c))
    · exact e.injective (by
        obtain ⟨c, rfl⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective I b
        change e (_ + _ - _ - _) = e 0
        rw [e.map_sub, e.map_sub, e.map_add, he_mk, he_mk, e.map_zero]; exact h.2.2 (q0 c))
    · obtain ⟨c, rfl⟩ := hφ_surj b; change star (φ a) (φ c) = 0
      rw [← he_mk a, ← he_mk c, ← e.map_star, h.1 (SkewLeftBrace.Ideal.Quotient.mk I c), e.map_zero]
    · obtain ⟨c, rfl⟩ := hφ_surj b; change star (φ c) (φ a) = 0
      rw [← he_mk a, ← he_mk c, ← e.map_star, h.2.1 (SkewLeftBrace.Ideal.Quotient.mk I c),
        e.map_zero]
    · obtain ⟨c, rfl⟩ := hφ_surj b; change φ a + φ c - φ a - φ c = 0
      rw [← he_mk a, ← he_mk c, ← e.map_add, ← e.map_sub, ← e.map_sub,
        h.2.2 (SkewLeftBrace.Ideal.Quotient.mk I c), e.map_zero]

end TorsionDefs

/-! ### 2. Auxiliary Lemmas for Sylow Products, Cyclic Braces, and Upper Central Factors -/

section TorsionAux

universe u

variable {A : Type*} [SkewLeftBrace A]

private noncomputable def idealEquivOfEq {B : Type*} [SkewLeftBrace B]
    {I J : SkewLeftBrace.Ideal B} (h : I = J) : SkewLeftBraceEquiv I J :=
  SkewLeftBraceEquiv.ofBijective
    { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    ⟨fun _ _ hxy ↦ Subtype.ext (congrArg (Subtype.val : J → B) hxy),
     fun y ↦ ⟨⟨y.1, h.symm ▸ y.2⟩, rfl⟩⟩

/-- A noncommutative product of elements from ideals `I i` (`i ∈ u`) lies in `u.sup I`. -/
theorem noncommProd_mem_sup {ι : Type*} (I : ι → SkewLeftBrace.Ideal A)
    (u : Finset ι) (g : ι → A) (hg : ∀ i ∈ u, g i ∈ I i)
    (hcomm : (u : Set ι).Pairwise fun i j ↦ Commute (g i) (g j)) :
    u.noncommProd g hcomm ∈ u.sup I := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [one_eq_zero, zero_mem]
  | @insert k u hk ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hk, Finset.sup_insert]
    exact mul_mem (le_sup_left (a := I k) (hg k (Finset.mem_insert_self k u)))
      (le_sup_right (b := u.sup I) (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) _))

/-- Dropping indices where `f i = 1` does not change a `Finset.noncommProd`. -/
theorem noncommProd_eq_of_subset {ι M : Type*} [Monoid M]
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → M)
    (ht : (t : Set ι).Pairwise fun i j ↦ Commute (f i) (f j)) (h1 : ∀ i ∈ t, i ∉ s → f i = 1) :
    t.noncommProd f ht = s.noncommProd f (ht.mono hst) := by
  classical
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  have hcomm_u : ((s ∪ (t \ s) : Finset ι) : Set ι).Pairwise fun i j ↦ Commute (f i) (f j) := by
    rwa [hunion]
  rw [Finset.noncommProd_congr hunion.symm (fun _ _ ↦ rfl) ht,
    Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff f hcomm_u,
    Finset.noncommProd_eq_pow_card _ _ _ 1 (fun i hi ↦
      h1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2), one_pow, mul_one]

/-- On independent ideals, multiplicative and additive `Finset.noncommProd` agree. -/
theorem noncommProd_eq_toAdd_noncommProd {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (I : ι → SkewLeftBrace.Ideal A) (hdisj : ∀ i ∈ s, Disjoint (I i) ((s.erase i).sup I))
    (g : ι → A) (hg : ∀ i ∈ s, g i ∈ I i)
    (hmul : (s : Set ι).Pairwise fun i j ↦ Commute (g i) (g j))
    (hadd : (s : Set ι).Pairwise fun i j ↦
      Commute (Multiplicative.ofAdd (g i)) (Multiplicative.ofAdd (g j))) :
    s.noncommProd g hmul =
      Multiplicative.toAdd (s.noncommProd (fun i ↦ Multiplicative.ofAdd (g i)) hadd) := by
  induction s using Finset.induction_on with
  | empty => simp [one_eq_zero]
  | @insert i s hi ih =>
    have hdisj_s : ∀ j ∈ s, Disjoint (I j) ((s.erase j).sup I) := fun j hj ↦
      (hdisj j (Finset.mem_insert_of_mem hj)).mono_right (Finset.sup_mono fun k hk ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
          Finset.mem_insert_of_mem (Finset.mem_erase.mp hk).2⟩)
    have hg_s : ∀ j ∈ s, g j ∈ I j := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hprod_mem : s.noncommProd g (hmul.mono (Finset.subset_insert i s)) ∈
        ((insert i s).erase i).sup I := by
      rw [Finset.erase_insert hi]; exact noncommProd_mem_sup I s g hg_s _
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi, toAdd_mul, ← ih hdisj_s hg_s]
    exact (disjoint_ideals_commute (hdisj i (Finset.mem_insert_self i s))
      (hg i (Finset.mem_insert_self i s)) hprod_mem).2.1

/-- Pointwise multiplication of commuting families preserves `Finset.noncommProd`. -/
theorem noncommProd_pointwise_mul {ι M : Type*} [Monoid M] (t : Finset ι)
    (f g : ι → M)
    (hf : (t : Set ι).Pairwise fun i j ↦ Commute (f i) (f j))
    (hg : (t : Set ι).Pairwise fun i j ↦ Commute (g i) (g j))
    (hfg : (t : Set ι).Pairwise fun i j ↦ Commute (f i) (g j))
    (hprod : (t : Set ι).Pairwise fun i j ↦ Commute (f i * g i) (f j * g j)) :
    t.noncommProd (fun i ↦ f i * g i) hprod = t.noncommProd f hf * t.noncommProd g hg := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hft := hf.mono (Finset.subset_insert i t); have hgt := hg.mono (Finset.subset_insert i t)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      ih hft hgt (hfg.mono (Finset.subset_insert i t)) (hprod.mono (Finset.subset_insert i t))]
    have hcomm_gt : Commute (g i) (t.noncommProd f hft) :=
      Finset.noncommProd_commute t f hft (g i) fun j hj ↦
        (hfg (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i t)
          (fun h ↦ hi (h ▸ hj))).symm
    rw [mul_assoc, ← mul_assoc (g i), hcomm_gt.eq, mul_assoc, ← mul_assoc]

/-- `Multiplicative G` is cyclic whenever `G` is additively cyclic. -/
theorem isCyclic_multiplicative_of_isAddCyclic {G : Type*} [AddGroup G] [IsAddCyclic G] :
    IsCyclic (Multiplicative G) := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := G)
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨Multiplicative.ofAdd g, eq_top_iff.mpr fun x _ ↦
    let ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg (Multiplicative.toAdd x))
    Subgroup.mem_zpowers_iff.mpr ⟨m, Equiv.injective Multiplicative.toAdd hm⟩⟩

private lemma addEquiv_zmod_of_card_eq {G : Type*} [AddGroup G] [IsAddCyclic G] [Finite G]
    {n : ℕ} (hn : 0 < n) (hcard : Nat.card G = n) : Nonempty (G ≃+ ZMod n) := by
  have : NeZero n := ⟨hn.ne'⟩; have : Fintype G := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := G)
  have hord : addOrderOf g = n :=
    hcard ▸ addOrderOf_eq_card_of_zmultiples_eq_top (eq_top_iff.mpr fun x _ ↦ hg x)
  let f : ZMod n →+ G := ZMod.lift n ⟨zmultiplesHom G g, by
    rw [zmultiplesHom_apply, ← hord, addOrderOf_dvd_iff_zsmul_eq_zero.mp dvd_rfl]⟩
  exact ⟨(AddEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨fun x ↦ let ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg x)
      ⟨(m : ZMod n), by rw [ZMod.lift_coe, zmultiplesHom_apply, hm]⟩,
     by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩)).symm⟩

/-- In a finite cyclic group, subgroups of equal cardinality coincide. -/
theorem subgroup_eq_of_card_eq_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {H K : Subgroup G} (hcard : Nat.card H = Nat.card K) : H = K := by
  classical
  have : Fintype G := Fintype.ofFinite G; set d := Nat.card H
  let S : Finset G := Finset.univ.filter fun a : G ↦ a ^ d = 1
  have hS_le : S.card ≤ d := IsCyclic.card_pow_eq_one_le Nat.card_pos
  have heqS : ∀ (L : Subgroup G), Nat.card L = d → Finset.univ.filter (· ∈ L) = S := fun L hL ↦
    Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, orderOf_dvd_iff_pow_eq_one.mp
        ((Subgroup.orderOf_coe (⟨x, (Finset.mem_filter.mp hx).2⟩ : L)).symm ▸
          hL ▸ orderOf_dvd_natCard (⟨x, (Finset.mem_filter.mp hx).2⟩ : L))⟩)
      ((by rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hL] :
        (Finset.univ.filter (· ∈ L)).card = d).symm ▸ hS_le)
  ext x; simpa using Finset.ext_iff.mp ((heqS H rfl).trans (heqS K hcard.symm).symm) x

/-- In a finite additively cyclic group, additive subgroups of equal cardinality coincide. -/
theorem addSubgroup_eq_of_card_eq_of_isAddCyclic {G : Type*} [AddGroup G] [Finite G]
    [IsAddCyclic G] {H K : AddSubgroup G} (hcard : Nat.card H = Nat.card K) : H = K := by
  have : IsCyclic (Multiplicative G) := isCyclic_multiplicative_of_isAddCyclic
  have h := subgroup_eq_of_card_eq_of_isCyclic (G := Multiplicative G)
    (H := H.toSubgroup) (K := K.toSubgroup) hcard
  exact AddSubgroup.ext fun x ↦ SetLike.ext_iff.mp h (Multiplicative.ofAdd x)

/-- Every additive automorphism of `ℤ` is either the identity or negation. -/
theorem addAut_int_eq_id_or_neg (f : AddAut ℤ) :
    (∀ x : ℤ, f x = x) ∨ (∀ x : ℤ, f x = -x) := by
  have hmap : ∀ n : ℤ, f n = n * f 1 := fun n ↦ by
    simpa [smul_eq_mul] using map_zsmul f n (1 : ℤ)
  have h1 : f 1 * f.symm 1 = 1 := by
    have h := f.apply_symm_apply 1; rw [hmap (f.symm 1), mul_comm] at h; exact h
  rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1).imp And.left And.left with hpos | hneg
  · left; intro x; rw [hmap x, hpos, mul_one]
  · right; intro x; rw [hmap x, hneg, mul_neg_one]

/-- Every infinite cyclic group is isomorphic to `Multiplicative ℤ`. -/
theorem mulEquiv_multiplicative_int_of_infinite_isCyclic {G : Type*} [Group G] [Infinite G]
    [IsCyclic G] : Nonempty (Multiplicative ℤ ≃* G) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hinf : orderOf g = 0 := by
    by_contra h0
    have : Finite (Subgroup.zpowers g) := finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨orderOf g, Nat.pos_of_ne_zero h0, pow_orderOf_eq_one g⟩)
    have : Finite G := Finite.of_equiv (Subgroup.zpowers g)
      ((MulEquiv.ofBijective (Subgroup.subtype _)
        ⟨Subtype.val_injective, fun y ↦ ⟨⟨y, hg y⟩, rfl⟩⟩).toEquiv)
    exact not_finite G
  refine ⟨MulEquiv.ofBijective (zpowersHom G g) ⟨fun i j hij ↦ ?_, fun y ↦
    let ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg y); ⟨Multiplicative.ofAdd m, hm⟩⟩⟩
  have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr (show g ^ (Multiplicative.toAdd i -
    Multiplicative.toAdd j) = 1 by rw [zpow_sub, mul_inv_eq_one]; exact hij)
  rw [hinf, Nat.cast_zero, zero_dvd_iff] at hdvd
  exact Equiv.injective Multiplicative.toAdd (sub_eq_zero.mp hdvd)

/-- Every finite skew left brace with both additive and multiplicative groups cyclic is centrally
nilpotent. -/
theorem isCentrallyNilpotent_of_finite_cyclic [Finite A] [IsAddCyclic A] [IsCyclic A] :
    IsCentrallyNilpotent A := by
  have hind : ∀ n : ℕ, ∀ (B : Type _) [SkewLeftBrace B] [Finite B] [IsAddCyclic B] [IsCyclic B],
      Nat.card B = n → IsCentrallyNilpotent B := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B _ _ _ _ hcard
      by_cases h1 : n ≤ 1
      · have : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp (hcard ▸ h1)
        exact (isCentrallyNilpotent_iff B).mpr ⟨0, eq_top_iff.mpr fun x _ ↦
          SkewLeftBrace.Ideal.mem_bot.mpr (Subsingleton.elim x 0)⟩
      · have hn1 : 1 < n := Nat.lt_of_not_ge h1; have : NeZero n := ⟨Nat.ne_zero_of_lt hn1⟩
        obtain ⟨e⟩ := addEquiv_zmod_of_card_eq (G := B) (Nat.zero_lt_of_lt hn1) hcard
        let eUnits : AddAut B ≃ (ZMod n)ˣ :=
          (⟨fun f ↦ (e.symm.trans f).trans e, fun g ↦ (e.trans g).trans e.symm,
            fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩ : AddAut B ≃ AddAut (ZMod n)).trans
            ((ZMod.AddAutEquivUnits n).toEquiv.trans Additive.toMul)
        have hlt_card : Nat.card (Multiplicative (AddAut B)) < Nat.card B := by
          classical
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr eUnits, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, hcard]; exact Nat.totient_lt n hn1
        have hex : ∃ x y : B, lambda x = lambda y ∧ x ≠ y := by
          by_contra h; push Not at h
          exact hlt_card.not_ge (Nat.card_le_card_of_injective lambda fun x y hxy ↦ h x y hxy)
        obtain ⟨x, y, hxy, hne⟩ := hex; let s : B := x⁻¹ * y
        have hs_ne : s ≠ 0 := fun h0 ↦ hne (inv_mul_eq_one.mp (h0.trans one_eq_zero.symm))
        have hs_lam : ∀ b : B, lambdaFun s b = b := fun b ↦ by
          have hs_ker : lambda s = 1 := by simp only [s, map_mul, map_inv, hxy, inv_mul_cancel]
          change Multiplicative.toAdd (lambda s) b = b; rw [hs_ker]; rfl
        have hadd_comm : ∀ a b : B, a + b = b + a := fun a b ↦ by
          obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := B)
          obtain ⟨i, rfl⟩ := hg a; obtain ⟨j, rfl⟩ := hg b
          rw [← add_zsmul, add_comm i j, add_zsmul]
        have hmul_comm : ∀ a b : B, a * b = b * a := fun a b ↦ by
          obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := B)
          obtain ⟨i, rfl⟩ := hg a; obtain ⟨j, rfl⟩ := hg b; rw [← zpow_add, add_comm i j, zpow_add]
        have hs_center : s ∈ center B := (mem_center_iff_star_eq_zero).mpr
          ⟨fun b ↦ by rw [star_eq_lambdaFun_sub, hs_lam b, sub_self],
           fun b ↦ by
             have hmul_eq : b + lambdaFun b s = b + s :=
               calc b + lambdaFun b s = b * s := (mul_eq_add_lambdaFun b s).symm
                 _ = s * b := hmul_comm b s
                 _ = s + lambdaFun s b := mul_eq_add_lambdaFun s b
                 _ = b + s := by rw [hs_lam b, hadd_comm s b]
             rw [star_eq_lambdaFun_sub, add_left_cancel hmul_eq, sub_self],
           fun b ↦ by rw [hadd_comm s b]; simp⟩
        have hcent_gt : 1 < Nat.card (center B).toAddSubgroup :=
          @Finite.one_lt_card _ _ ⟨⟨⟨s, hs_center⟩, ⟨0, zero_mem _⟩,
            fun h ↦ hs_ne (congrArg Subtype.val h)⟩⟩
        set Q := B ⧸ (center B).toAddSubgroup
        have hQcard_lt : Nat.card Q < n := by
          have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
            (center B).toAddSubgroup
          rw [hcard] at hlag; have hQpos : 0 < Nat.card Q := Nat.card_pos; nlinarith
        have : IsAddCyclic Q := isAddCyclic_of_surjective
          (SkewLeftBrace.Ideal.Quotient.mk (center B)).toAddMonoidHom
          (SkewLeftBrace.Ideal.Quotient.mk_surjective (center B))
        have : IsCyclic Q := isCyclic_of_surjective
          (SkewLeftBrace.Ideal.Quotient.mk (center B)).toMonoidHom
          (SkewLeftBrace.Ideal.Quotient.mk_surjective (center B))
        obtain ⟨m, hm⟩ := (isCentrallyNilpotent_iff Q).mp (ih (Nat.card Q) hQcard_lt Q rfl)
        refine (isCentrallyNilpotent_iff B).mpr ⟨m + 1, eq_top_iff.mpr fun b _ ↦ ?_⟩
        rw [← comap_upperCentralSeries_quotient_center, SkewLeftBrace.Ideal.mem_comap, hm]
        exact SkewLeftBrace.Ideal.mem_top _
  exact hind (Nat.card A) A rfl

/-- Lifting a generator through a kernel of prime order $p$ in a cyclic group of order $p^{k+2}$. -/
theorem zpowers_eq_top_of_quotient_prime_pow {G Q : Type*} [Group G] [Group Q] [Finite G]
    [IsCyclic G] {p k : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ (k + 2))
    (f : G →* Q) (hker : Nat.card f.ker = p) {x : G} (hfx : orderOf (f x) = p ^ (k + 1)) :
    Subgroup.zpowers x = ⊤ := by
  have hdvd1 : p ^ (k + 1) ∣ orderOf x := hfx ▸ orderOf_map_dvd f x
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard x)
  have hk_le : k + 1 ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hj_eq ▸ hdvd1)
  by_cases hj : j = k + 1
  · exfalso
    have hy_ord : orderOf (x ^ (p ^ k)) = p := by
      rw [orderOf_pow, hj_eq, hj, pow_succ, Nat.gcd_eq_right (dvd_mul_right _ _),
        Nat.mul_div_cancel_left p (pow_pos hp.pos k)]
    have hEq := subgroup_eq_of_card_eq_of_isCyclic
      ((Nat.card_zpowers (x ^ (p ^ k))).trans (hy_ord.trans hker.symm))
    have hdvd_k := orderOf_dvd_of_pow_eq_one (by
      rw [← map_pow]; exact f.mem_ker.mp (show x ^ (p ^ k) ∈ f.ker from
        hEq ▸ Subgroup.mem_zpowers (x ^ (p ^ k))) : (f x) ^ (p ^ k) = 1)
    rw [hfx] at hdvd_k
    exact absurd ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_k) (Nat.not_succ_le_self k)
  · have hj_top : j = k + 2 := by omega
    exact subgroup_eq_of_card_eq_of_isCyclic
      ((Nat.card_zpowers x).trans (by rw [hj_eq, hj_top, ← hcard, ← Subgroup.card_top]))

/-- Every nontrivial centrally nilpotent skew left brace has a nontrivial center. -/
theorem center_ne_bot_of_isCentrallyNilpotent_nontrivial [IsCentrallyNilpotent A] [Nontrivial A] :
    center A ≠ ⊥ := by
  intro hbot; obtain ⟨m, hm⟩ := (isCentrallyNilpotent_iff A).mp inferInstance
  have hsub_c : Subsingleton (center A) := ⟨fun u v ↦ Subtype.ext
    ((SkewLeftBrace.Ideal.mem_bot.mp (hbot ▸ u.2)).trans
      (SkewLeftBrace.Ideal.mem_bot.mp (hbot ▸ v.2)).symm)⟩
  have hall : ∀ j : ℕ, upperCentralSeries A j = ⊥ := fun j ↦ by
    induction j with
    | zero => exact upperCentralSeries_zero
    | succ j ihj =>
      rw [upperCentralSeries_succ, ihj]
      let e := SkewLeftBrace.Ideal.quotientEquivOfKerSurj (⊥ : SkewLeftBrace.Ideal A)
        (SkewLeftBraceHom.id A) (fun _ ↦ by simp [SkewLeftBraceHom.id_apply]) Function.surjective_id
      have hsub_q : Subsingleton (center (A ⧸ (⊥ : SkewLeftBrace.Ideal A).toAddSubgroup)) :=
        (centerEquivOfEquiv e).toEquiv.subsingleton
      ext y; simp only [SkewLeftBrace.Ideal.mem_comap, SkewLeftBrace.Ideal.mem_bot]
      exact ⟨fun hy ↦ (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff _).mp
        (congrArg Subtype.val (Subsingleton.elim (⟨_, hy⟩ : center _) 0)), fun h0 ↦ h0 ▸ zero_mem _⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact hx (SkewLeftBrace.Ideal.mem_bot.mp
    ((hm.symm.trans (hall m)) ▸ SkewLeftBrace.Ideal.mem_top x))

/-- Every ordinal is zero, a successor, or a limit ordinal. -/
theorem ordinal_trichotomy (α : Ordinal.{u}) :
    α = 0 ∨ (∃ β : Ordinal.{u}, α = β + 1) ∨ Order.IsSuccLimit α :=
  Ordinal.limitRecOn α (Or.inl rfl) (fun β _ ↦ Or.inr (Or.inl ⟨β, rfl⟩))
    (fun _ hlim _ ↦ Or.inr (Or.inr hlim))

/-- Membership of the quotient image of `a` in `center (A ⧸ ζ_α(A))` characterizes `ζ_{α+1}(A)`. -/
theorem mk_mem_center_iff_mem_transfinite_add_one {B : Type u} [SkewLeftBrace B]
    (α : Ordinal.{u}) {a : B} :
    SkewLeftBrace.Ideal.Quotient.mk (transfiniteUpperCentral B α) a ∈
      center (B ⧸ (transfiniteUpperCentral B α).toAddSubgroup) ↔
      a ∈ transfiniteUpperCentral B (α + 1) := by
  rw [transfiniteUpperCentral_add_one]; rfl

/-- If `center B` is `π`-free, then any central element killed by a `π`-number `m` is zero. -/
theorem eq_zero_of_nsmul_eq_zero_of_isPiFree_center {B : Type*} [SkewLeftBrace B]
    {π : Set ℕ} (hfree : IsPiFree (center B) π) {c : B} (hc : c ∈ center B) {m : ℕ}
    (hm : IsPiNumber π m) (hkill : m • c = 0) : c = 0 := by
  by_contra hc0; let c' : center B := ⟨c, hc⟩
  let eqv : Subbrace.closure ({c'} : Set (center B)) ≃ AddSubgroup.zmultiples c' :=
    Equiv.subtypeEquivRight fun x ↦ SetLike.ext_iff.mp (closure_singleton_eq_zmultiples_center c') x
  have hfin_z : Finite (AddSubgroup.zmultiples c') := finite_zmultiples.mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨m, Nat.pos_of_ne_zero (isPiNumber_iff.mp hm).1, Subtype.ext hkill⟩)
  have hfin_cl : Finite (Subbrace.closure ({c'} : Set (center B))) :=
    Finite.of_equiv (AddSubgroup.zmultiples c') eqv.symm
  have hord_eq : elemOrder c' = addOrderOf c' := by
    rw [elemOrder_def, ← Nat.card_zmultiples]; exact Nat.card_congr eqv
  exact (isPiFree_iff (center B)).mp hfree c' (fun h ↦ hc0 (congrArg Subtype.val h))
    (isPiElem_iff.mpr ⟨isPeriodicElem_iff.mpr hfin_cl, hm.of_dvd
      (by rw [elemOrder_def]; exact (@Nat.card_pos _ ⟨⟨0, zero_mem _⟩⟩ hfin_cl).ne')
      (hord_eq ▸ addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hkill))⟩)

/-- Canonical isomorphism `ζ_{α+1}(B) / ζ_α(B) ≃ ζ(B / ζ_α(B))`. -/
theorem center_quotient_equiv_factor {B : Type u} [SkewLeftBrace B] (α : Ordinal.{u}) :
    Nonempty (SkewLeftBraceEquiv
      ((transfiniteUpperCentral B (α + 1)).map
        (SkewLeftBrace.Ideal.Quotient.mk_surjective (transfiniteUpperCentral B α)))
      (center (B ⧸ (transfiniteUpperCentral B α).toAddSubgroup))) :=
  ⟨idealEquivOfEq (by
    ext y; simp only [SkewLeftBrace.Ideal.mem_map]
    refine ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ (mk_mem_center_iff_mem_transfinite_add_one α).mpr ha,
      fun hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective (transfiniteUpperCentral B α) y
    exact ⟨a, (mk_mem_center_iff_mem_transfinite_add_one α).mp hy, rfl⟩)⟩

/-- In the center of a skew left brace, powers coincide with natural multiples. -/
theorem pow_eq_nsmul_center {B : Type*} [SkewLeftBrace B] (c : center B) (k : ℕ) :
    c ^ k = k • c :=
  pow_eq_nsmul_of_star_left_eq_zero (x := c) (fun a ↦ Subtype.ext
    (((center B).toSubbrace.subtype.map_star c a).trans
      ((mem_center_iff_star_eq_zero.mp c.2).1 a.1))) k

/-- If `N > 0` annihilates `center B` additively, then `center B` has exponent dividing `N`. -/
theorem hasFiniteExponent_center_of_nsmul_eq_zero {B : Type*} [SkewLeftBrace B] {N : ℕ}
    (hN : 0 < N) (hkill : ∀ c : center B, N • c = 0) :
    ∃ e : ℕ, HasFiniteExponent (center B) e ∧ e ∣ N := by
  have hper : IsPeriodic (center B) := (isPeriodic_iff (center B)).mpr fun c ↦ by
    have : Finite (AddSubgroup.zmultiples c) :=
      finite_zmultiples.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN, hkill c⟩)
    exact isPeriodicElem_iff.mpr (Finite.of_equiv (AddSubgroup.zmultiples c)
      (Equiv.subtypeEquivRight fun x ↦
        (SetLike.ext_iff.mp (closure_singleton_eq_zmultiples_center c) x).symm))
  exact exists_hasFiniteExponent_dvd hper hN fun c ↦
    ⟨by rw [pow_eq_nsmul_center c N, hkill c, one_eq_zero], hkill c⟩

/-- Base step of Dixmier's exponent bound: if `ζ(A)` has exponent `n`, then `ζ(A / ζ(A))` has
exponent dividing `n ^ 2`. -/
theorem exists_exponent_center_quotient_center_dvd {n : ℕ}
    (hexp : HasFiniteExponent (center A) n) :
    ∃ e : ℕ, HasFiniteExponent (center (A ⧸ (center A).toAddSubgroup)) e ∧ e ∣ n ^ 2 := by
  have hn_pos : 0 < n := ((hasFiniteExponent_iff (center A)).mp hexp).2.1
  have hkill_c : ∀ c : A, c ∈ center A → c ^ n = 1 ∧ n • c = 0 := fun c hc ↦
    let h := ((hasFiniteExponent_iff (center A)).mp hexp).2.2.1 ⟨c, hc⟩
    ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
  refine hasFiniteExponent_center_of_nsmul_eq_zero (pow_pos hn_pos 2) fun y ↦ ?_
  obtain ⟨b, hb⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective (center A) y.1
  have hb2 : b ∈ upperCentralSeries A 2 := by
    rw [upperCentralSeries_succ, upperCentralSeries_one]
    change SkewLeftBrace.Ideal.Quotient.mk (center A) b ∈ center _; rw [hb]; exact y.2
  have hb_comm : ∀ a : A, star b a ∈ center A := fun a ↦
    (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff (center A)).mp (by
      rw [(SkewLeftBrace.Ideal.Quotient.mk (center A)).map_star, hb]
      exact (mem_center_iff_star_eq_zero.mp y.2).1 _)
  have hbn_star_left : ∀ a : A, star (b ^ n) a = 0 := fun a ↦ by
    rw [star_pow_left_of_mem_center (hb_comm a) n, (hkill_c _ (hb_comm a)).2]
  have hbn_comm : ∀ a : A, star a (b ^ n) ∈ center A ∧ b ^ n + a - b ^ n - a ∈ center A :=
    fun a ↦ by
      have hbn_c : SkewLeftBrace.Ideal.Quotient.mk (center A) (b ^ n) ∈
          center (A ⧸ (center A).toAddSubgroup) := by
        have h : b ^ n ∈ upperCentralSeries A 2 := pow_mem hb2 n
        rw [upperCentralSeries_succ, upperCentralSeries_one] at h; exact h
      have hq := mem_center_iff_star_eq_zero.mp hbn_c
      let q := SkewLeftBrace.Ideal.Quotient.mk (center A)
      exact ⟨(SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff (center A)).mp
          (by rw [q.map_star]; exact hq.2.1 _),
        (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff (center A)).mp
          (by rw [q.map_sub, q.map_sub, q.map_add]; exact hq.2.2 _)⟩
  have hc_eq_pow : n • (b ^ n) = b ^ (n ^ 2) := by
    rw [sq, pow_mul, pow_eq_nsmul_of_star_left_eq_zero hbn_star_left n]
  have hc_mem : n • (b ^ n) ∈ center A := (mem_center_iff_star_eq_zero).mpr
    ⟨fun a ↦ by
       rw [hc_eq_pow, sq, pow_mul,
         star_pow_left_of_mem_center (by rw [hbn_star_left a]; exact zero_mem _) n,
         hbn_star_left a, nsmul_zero],
     fun a ↦ by rw [star_nsmul_right_of_mem_center (hbn_comm a).1 n, (hkill_c _ (hbn_comm a).1).2],
     fun a ↦ by
       rw [addComm_nsmul_left_of_mem_center (hbn_comm a).2 n, (hkill_c _ (hbn_comm a).2).2]⟩
  rw [← pow_eq_nsmul_center y (n ^ 2)]; apply Subtype.ext; change y.1 ^ (n ^ 2) = 0
  rw [← hb, ← map_pow, ← hc_eq_pow,
    (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff (center A)).mpr hc_mem]

/-- Canonical isomorphism `ζ_{i+1}(A) / ζ_i(A) ≃ ζ(A / ζ_i(A))`. -/
theorem upperCentralFactor_equiv_center (i : ℕ) :
    Nonempty (SkewLeftBraceEquiv
      ((upperCentralSeries A (i + 1)).map
        (SkewLeftBrace.Ideal.Quotient.mk_surjective (upperCentralSeries A i)))
      (center (A ⧸ (upperCentralSeries A i).toAddSubgroup))) :=
  ⟨idealEquivOfEq (by
    ext y; simp only [SkewLeftBrace.Ideal.mem_map]
    refine ⟨fun ⟨a, ha, hEq⟩ ↦ by rw [upperCentralSeries_succ] at ha; rwa [← hEq], fun hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective (upperCentralSeries A i) y
    exact ⟨a, by rw [upperCentralSeries_succ]; exact hy, rfl⟩)⟩

end TorsionAux

end Papers.arxiv_2310_07474
