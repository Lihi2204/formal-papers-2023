module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic

/-!
# Multivalued Canalizing Functions and Integer-Box Peeling

Defines finite integer-box domains `Domain Ω`, soft and weak nested canalization
(`IsSoftlyNestedCanalizing`, `IsWeaklyNestedCanalizing`), peeling data (`peelLen`, `peeledSet`,
`IsPeelingData`), and lifting bridges from `Fin (k i)` and `ZMod k` domains.
-/

@[expose] public section

namespace MultivaluedFunction

open Finset

/-! ### Finite Integer-Box Domains and Integer Ranges -/

/-- Product box domain $\prod_{i : \mathrm{Fin}\, n} \Omega_i$. -/
abbrev Domain {n : ℕ} (Ω : Fin n → Finset ℤ) : Type :=
  (i : Fin n) → {z : ℤ // z ∈ Ω i}

/-- Cardinality of `Domain Ω` equals `∏ i, (Ω i).card`. -/
lemma card_domain {n : ℕ} (Ω : Fin n → Finset ℤ) :
    Fintype.card (Domain Ω) = ∏ i : Fin n, (Ω i).card := by
  simp [Fintype.card_pi]

/-- `Fintype.card (Domain Ω) = 1` iff every coordinate box has cardinality `1`. -/
lemma card_domain_eq_one_iff {n : ℕ} (Ω : Fin n → Finset ℤ) :
    Fintype.card (Domain Ω) = 1 ↔ ∀ i : Fin n, (Ω i).card = 1 := by
  rw [card_domain, Finset.prod_eq_one_iff]
  simp

/-- On a nonempty box `Ω`, `1 < Fintype.card (Domain Ω)` iff some coordinate has `2 ≤ (Ω i).card`.
-/
lemma one_lt_card_domain_iff {n : ℕ} (Ω : Fin n → Finset ℤ) (hne : ∀ i, (Ω i).Nonempty) :
    1 < Fintype.card (Domain Ω) ↔ ∃ i : Fin n, 2 ≤ (Ω i).card := by
  have hpos : 0 < Fintype.card (Domain Ω) := by
    rw [card_domain]
    exact Finset.prod_pos fun i _ ↦ (hne i).card_pos
  constructor
  · intro hgt
    by_contra hall
    push Not at hall
    have hone : ∀ i : Fin n, (Ω i).card = 1 := fun i ↦ by
      have h1 := (hne i).card_pos
      have h2 := hall i
      omega
    have hcard : Fintype.card (Domain Ω) = 1 := (card_domain_eq_one_iff Ω).mpr hone
    omega
  · rintro ⟨i, hi⟩
    by_contra hle
    have hcard : Fintype.card (Domain Ω) = 1 := by omega
    have hi1 := (card_domain_eq_one_iff Ω).mp hcard i
    omega

/-- If every `Ω i` is nonempty and `Fintype.card (Domain Ω) ≠ 1`, then
`1 < Fintype.card (Domain Ω)`. -/
lemma one_lt_card_domain_of_nonempty {n : ℕ} {Ω : Fin n → Finset ℤ}
    (hne : ∀ i, (Ω i).Nonempty) (h1 : Fintype.card (Domain Ω) ≠ 1) :
    1 < Fintype.card (Domain Ω) := by
  have hpos : 0 < Fintype.card (Domain Ω) := by
    rw [card_domain]
    exact Finset.prod_pos fun i _ ↦ (hne i).card_pos
  omega

/-- Standard integer box `{0, 1, ..., k - 1} ⊆ ℤ`. -/
def intRange (k : ℕ) : Finset ℤ :=
  (Finset.range k).map Nat.castEmbedding

/-- Definitional unfolding of `intRange`. -/
lemma intRange_def (k : ℕ) :
    intRange k = (Finset.range k).map Nat.castEmbedding := rfl

/-- Membership characterization of `intRange k`. -/
lemma mem_intRange_iff {k : ℕ} {z : ℤ} :
    z ∈ intRange k ↔ 0 ≤ z ∧ z < (k : ℤ) := by
  simp only [intRange_def, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨Int.natCast_nonneg m, Int.ofNat_lt.mpr hm⟩
  · rintro ⟨h0, hlt⟩
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg h0⟩
    omega

/-- Cardinality of `intRange k` is `k`. -/
@[simp]
lemma card_intRange (k : ℕ) : (intRange k).card = k := by
  simp [intRange_def]

/-- `intRange k` is nonempty whenever `0 < k`. -/
lemma intRange_nonempty {k : ℕ} (hk : 0 < k) : (intRange k).Nonempty :=
  ⟨0, mem_intRange_iff.mpr ⟨le_rfl, Int.natCast_pos.mpr hk⟩⟩

/-- Minimum element of `intRange k` is `0`. -/
@[simp]
lemma min'_intRange {k : ℕ} (hne : (intRange k).Nonempty) :
    (intRange k).min' hne = 0 := by
  have hpos : 0 < k := by
    have := hne.card_pos
    simpa using this
  apply le_antisymm
  · exact Finset.min'_le _ _ (mem_intRange_iff.mpr ⟨le_rfl, Int.natCast_pos.mpr hpos⟩)
  · exact Finset.le_min' _ _ _ fun z hz ↦ (mem_intRange_iff.mp hz).1

/-- Maximum element of `intRange k` is `(k : ℤ) - 1`. -/
@[simp]
lemma max'_intRange {k : ℕ} (hne : (intRange k).Nonempty) :
    (intRange k).max' hne = (k : ℤ) - 1 := by
  have hpos : 0 < k := by
    have := hne.card_pos
    simpa using this
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun z hz ↦ by
      have := (mem_intRange_iff.mp hz).2
      omega
  · exact Finset.le_max' _ _ (mem_intRange_iff.mpr ⟨by omega, by omega⟩)

/-- Canonical equivalence `Fin k ≃ {z : ℤ // z ∈ intRange k}`. -/
def finEquivIntRange {k : ℕ} : Fin k ≃ {z : ℤ // z ∈ intRange k} where
  toFun x := ⟨(x.1 : ℤ), mem_intRange_iff.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr x.2⟩⟩
  invFun z := ⟨z.1.toNat, by have := mem_intRange_iff.mp z.2; omega⟩
  left_inv x := by ext; simp
  right_inv z := by
    ext
    have := (mem_intRange_iff.mp z.2).1
    exact Int.toNat_of_nonneg this

/-- Coercion value of `finEquivIntRange x`. -/
@[simp]
lemma finEquivIntRange_apply {k : ℕ} (x : Fin k) :
    (finEquivIntRange x).1 = (x.1 : ℤ) := rfl

/-- Value of `finEquivIntRange.symm z`. -/
@[simp]
lemma finEquivIntRange_symm_apply {k : ℕ} (z : {y : ℤ // y ∈ intRange k}) :
    (finEquivIntRange.symm z).1 = z.1.toNat := rfl

/-- Integer cast of `(finEquivIntRange.symm z : ℕ)` equals `z.1`. -/
@[simp]
lemma coe_finEquivIntRange_symm {k : ℕ} (z : {y : ℤ // y ∈ intRange k}) :
    ((finEquivIntRange.symm z).1 : ℤ) = z.1 := by
  have := (mem_intRange_iff.mp z.2).1
  simpa [finEquivIntRange_symm_apply] using Int.toNat_of_nonneg this

/-- Lift a mixed-arity `Fin` function to `Domain (fun i ↦ intRange (k i))`. -/
def liftFun {n : ℕ} {k : Fin n → ℕ} {β : Type*}
    (f : ((i : Fin n) → Fin (k i)) → β) :
    Domain (fun i ↦ intRange (k i)) → β :=
  fun x ↦ f (fun i ↦ finEquivIntRange.symm (x i))

/-- Evaluation of `liftFun`. -/
lemma liftFun_apply {n : ℕ} {k : Fin n → ℕ} {β : Type*}
    (f : ((i : Fin n) → Fin (k i)) → β) (x : Domain (fun i ↦ intRange (k i))) :
    liftFun f x = f (fun i ↦ finEquivIntRange.symm (x i)) := rfl

/-- Transport a function `(Fin n → ZMod k) → ZMod k` to `(Fin n → Fin k) → Fin k`. -/
def zmodFunToFin {n k : ℕ} [NeZero k] (f : (Fin n → ZMod k) → ZMod k) :
    (Fin n → Fin k) → Fin k :=
  fun x ↦ (ZMod.finEquiv k).symm (f (fun i ↦ ZMod.finEquiv k (x i)))

/-- Evaluation of `zmodFunToFin`. -/
lemma zmodFunToFin_apply {n k : ℕ} [NeZero k] (f : (Fin n → ZMod k) → ZMod k)
    (x : Fin n → Fin k) :
    zmodFunToFin f x = (ZMod.finEquiv k).symm (f (fun i ↦ ZMod.finEquiv k (x i))) := rfl

/-- Lift a function `(Fin n → ZMod k) → β` to `Domain (fun _ ↦ intRange k)`. -/
def liftZModFun {n k : ℕ} [NeZero k] {β : Type*} (f : (Fin n → ZMod k) → β) :
    Domain (fun _ : Fin n ↦ intRange k) → β :=
  fun x ↦ f (fun i ↦ ZMod.finEquiv k (finEquivIntRange.symm (x i)))

/-- Evaluation of `liftZModFun`. -/
lemma liftZModFun_apply {n k : ℕ} [NeZero k] {β : Type*} (f : (Fin n → ZMod k) → β)
    (x : Domain (fun _ : Fin n ↦ intRange k)) :
    liftZModFun f x = f (fun i ↦ ZMod.finEquiv k (finEquivIntRange.symm (x i))) := rfl

/-! ### Subbox Inclusion and Coordinate Restriction -/

/-- Canonical inclusion `Domain Ω₁ → Domain Ω₂` induced by coordinatewise subsets. -/
def subsetIncl {n : ℕ} {Ω₁ Ω₂ : Fin n → Finset ℤ} (hsub : ∀ i, Ω₁ i ⊆ Ω₂ i)
    (x : Domain Ω₁) : Domain Ω₂ :=
  fun i ↦ ⟨(x i).1, hsub i (x i).2⟩

/-- Coercion value of `subsetIncl`. -/
@[simp]
lemma subsetIncl_apply_coe {n : ℕ} {Ω₁ Ω₂ : Fin n → Finset ℤ} (hsub : ∀ i, Ω₁ i ⊆ Ω₂ i)
    (x : Domain Ω₁) (i : Fin n) :
    (subsetIncl hsub x i).1 = (x i).1 := rfl

/-- Restriction of a function along a subbox inclusion. -/
def subsetFun {n : ℕ} {β : Type*} {Ω₁ Ω₂ : Fin n → Finset ℤ} (hsub : ∀ i, Ω₁ i ⊆ Ω₂ i)
    (f : Domain Ω₂ → β) : Domain Ω₁ → β :=
  fun x ↦ f (subsetIncl hsub x)

/-- Evaluation of `subsetFun`. -/
lemma subsetFun_apply {n : ℕ} {β : Type*} {Ω₁ Ω₂ : Fin n → Finset ℤ}
    (hsub : ∀ i, Ω₁ i ⊆ Ω₂ i) (f : Domain Ω₂ → β) (x : Domain Ω₁) :
    subsetFun hsub f x = f (subsetIncl hsub x) := rfl

/-- Erase value `a` from coordinate `i` of box `Ω`. -/
def restrictDomain {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ) : Fin n → Finset ℤ :=
  Function.update Ω i ((Ω i).erase a)

/-- Restricted box at the erased coordinate. -/
@[simp]
lemma restrictDomain_same {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ) :
    restrictDomain Ω i a i = (Ω i).erase a := by
  simp [restrictDomain]

/-- Restricted box at any other coordinate. -/
@[simp]
lemma restrictDomain_of_ne {n : ℕ} (Ω : Fin n → Finset ℤ) {i j : Fin n} (h : j ≠ i) (a : ℤ) :
    restrictDomain Ω i a j = Ω j := by
  simp [restrictDomain, h]

/-- `restrictDomain Ω i a` is a coordinatewise subset of `Ω`. -/
lemma restrictDomain_subset {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ) (j : Fin n) :
    restrictDomain Ω i a j ⊆ Ω j := by
  by_cases h : j = i
  · subst h; simp [Finset.erase_subset]
  · simp [h]

/-- `restrictDomain Ω i a` remains nonempty when `2 ≤ (Ω i).card`. -/
lemma restrictDomain_nonempty {n : ℕ} {Ω : Fin n → Finset ℤ} (hne : ∀ j, (Ω j).Nonempty)
    {i : Fin n} (hi : 2 ≤ (Ω i).card) (a : ℤ) :
    ∀ j, (restrictDomain Ω i a j).Nonempty := by
  intro j
  by_cases h : j = i
  · subst h
    rw [restrictDomain_same, ← Finset.card_pos]
    by_cases ha : a ∈ Ω j
    · rw [Finset.card_erase_of_mem ha]; omega
    · rw [Finset.erase_eq_of_notMem ha]; omega
  · rw [restrictDomain_of_ne _ h]
    exact hne j

/-- Erasing a member `a ∈ Ω i` strictly decreases `Fintype.card (Domain Ω)` when `Ω` is nonempty.
-/
lemma card_domain_restrict_lt {n : ℕ} {Ω : Fin n → Finset ℤ} (hne : ∀ j, (Ω j).Nonempty)
    {i : Fin n} (a : ℤ) (ha : a ∈ Ω i) :
    Fintype.card (Domain (restrictDomain Ω i a)) < Fintype.card (Domain Ω) := by
  rw [card_domain, card_domain, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod :
      ∏ j ∈ Finset.univ.erase i, (restrictDomain Ω i a j).card =
        ∏ j ∈ Finset.univ.erase i, (Ω j).card :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [restrictDomain_of_ne _ (Finset.mem_erase.mp hj).1]
  rw [hprod, restrictDomain_same, Finset.card_erase_of_mem ha]
  have hpos : 0 < ∏ j ∈ Finset.univ.erase i, (Ω j).card :=
    Finset.prod_pos fun j _ ↦ (hne j).card_pos
  have hi : 0 < (Ω i).card := (hne i).card_pos
  exact Nat.mul_lt_mul_of_pos_right (by omega) hpos

/-- Inclusion from `Domain (restrictDomain Ω i a)` into `Domain Ω`. -/
def restrictIncl {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (x : Domain (restrictDomain Ω i a)) : Domain Ω :=
  subsetIncl (restrictDomain_subset Ω i a) x

/-- Coercion value of `restrictIncl Ω i a x j`. -/
@[simp]
lemma restrictIncl_apply_coe {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (x : Domain (restrictDomain Ω i a)) (j : Fin n) :
    (restrictIncl Ω i a x j).1 = (x j).1 := rfl

/-- Points in `Domain (restrictDomain Ω i a)` avoid value `a` at coordinate `i`. -/
lemma restrictIncl_ne {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (x : Domain (restrictDomain Ω i a)) :
    (restrictIncl Ω i a x i).1 ≠ a := by
  have hm : (x i).1 ∈ (Ω i).erase a := by
    simpa [restrictDomain_same] using (x i).2
  exact (Finset.mem_erase.mp hm).1

/-- Restriction of `f : Domain Ω → β` to `Domain (restrictDomain Ω i a)`. -/
def restrictFun {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (f : Domain Ω → β) : Domain (restrictDomain Ω i a) → β :=
  fun x ↦ f (restrictIncl Ω i a x)

/-- Evaluation of `restrictFun`. -/
lemma restrictFun_apply {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (f : Domain Ω → β) (x : Domain (restrictDomain Ω i a)) :
    restrictFun Ω i a f x = f (restrictIncl Ω i a x) := rfl

/-! ### Soft and Weak Nested Canalization -/

/-- Inductive definition of soft nested canalization (SNC) on a finite integer box `Ω`. -/
inductive IsSoftlyNestedCanalizing {n : ℕ} {β : Type*} :
    (Ω : Fin n → Finset ℤ) → (Domain Ω → β) → Prop
  | base (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
      (hne : ∀ i, (Ω i).Nonempty) (hcard : Fintype.card (Domain Ω) = 1) :
      IsSoftlyNestedCanalizing Ω f
  | step (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
      (hne : ∀ i, (Ω i).Nonempty) (hgt : 1 < Fintype.card (Domain Ω))
      (i : Fin n) (hi : 2 ≤ (Ω i).card) (a : ℤ) (ha : a ∈ Ω i)
      (hext : a = (Ω i).min' (hne i) ∨ a = (Ω i).max' (hne i)) (b : β)
      (hcan : ∀ x : Domain Ω, (x i).1 = a → f x = b)
      (hrest : IsSoftlyNestedCanalizing (restrictDomain Ω i a) (restrictFun Ω i a f)) :
      IsSoftlyNestedCanalizing Ω f

/-- Inductive definition of weak nested canalization (WNC) on a finite integer box `Ω`. -/
inductive IsWeaklyNestedCanalizing {n : ℕ} {β : Type*} :
    (Ω : Fin n → Finset ℤ) → (Domain Ω → β) → Prop
  | base (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
      (hne : ∀ i, (Ω i).Nonempty) (hcard : Fintype.card (Domain Ω) = 1) :
      IsWeaklyNestedCanalizing Ω f
  | step (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
      (hne : ∀ i, (Ω i).Nonempty) (hgt : 1 < Fintype.card (Domain Ω))
      (i : Fin n) (hi : 2 ≤ (Ω i).card) (a : ℤ) (ha : a ∈ Ω i) (b : β)
      (hcan : ∀ x : Domain Ω, (x i).1 = a → f x = b)
      (hrest : IsWeaklyNestedCanalizing (restrictDomain Ω i a) (restrictFun Ω i a f)) :
      IsWeaklyNestedCanalizing Ω f

/-- Congruence of `IsSoftlyNestedCanalizing` under equality of domains and values. -/
lemma IsSoftlyNestedCanalizing.congr_domain {n : ℕ} {β : Type*}
    {Ω₁ Ω₂ : Fin n → Finset ℤ} {f₁ : Domain Ω₁ → β} {f₂ : Domain Ω₂ → β}
    (hf : IsSoftlyNestedCanalizing Ω₁ f₁) (hΩ : Ω₁ = Ω₂)
    (heq : ∀ (x₁ : Domain Ω₁) (x₂ : Domain Ω₂), (∀ i, (x₁ i).1 = (x₂ i).1) → f₁ x₁ = f₂ x₂) :
    IsSoftlyNestedCanalizing Ω₂ f₂ := by
  subst hΩ
  have hfun : f₁ = f₂ := funext fun x ↦ heq x x (fun _ ↦ rfl)
  subst hfun
  exact hf

/-- Pointwise function extensionality for `IsSoftlyNestedCanalizing`. -/
lemma IsSoftlyNestedCanalizing.of_fun_eq {n : ℕ} {β : Type*}
    {Ω : Fin n → Finset ℤ} {f g : Domain Ω → β}
    (hf : IsSoftlyNestedCanalizing Ω f) (heq : ∀ x, f x = g x) :
    IsSoftlyNestedCanalizing Ω g := by
  rwa [show g = f from funext fun x ↦ (heq x).symm]

/-- Post-composition preserves `IsSoftlyNestedCanalizing`. -/
lemma IsSoftlyNestedCanalizing.comp {n : ℕ} {β γ : Type*}
    {Ω : Fin n → Finset ℤ} {f : Domain Ω → β}
    (hf : IsSoftlyNestedCanalizing Ω f) (φ : β → γ) :
    IsSoftlyNestedCanalizing Ω (φ ∘ f) := by
  induction hf with
  | base Ω f hne hcard => exact .base Ω (φ ∘ f) hne hcard
  | step Ω f hne hgt i hi a ha hext b hcan _ ih =>
    exact .step Ω (φ ∘ f) hne hgt i hi a ha hext (φ b)
      (fun x hx ↦ congrArg φ (hcan x hx)) ih

/-- Every constant function on a nonempty box `Ω` is SNC. -/
lemma isSoftlyNestedCanalizing_const {n : ℕ} {β : Type*}
    (Ω : Fin n → Finset ℤ) (hne : ∀ i, (Ω i).Nonempty) (c : β) :
    IsSoftlyNestedCanalizing Ω (fun _ ↦ c) := by
  generalize hcard : Fintype.card (Domain Ω) = m
  induction m using Nat.strong_induction_on generalizing Ω with
  | ind m ih =>
    by_cases h1 : Fintype.card (Domain Ω) = 1
    · exact .base Ω (fun _ ↦ c) hne h1
    · have hpos : 0 < Fintype.card (Domain Ω) := by
        rw [card_domain]
        exact Finset.prod_pos fun i _ ↦ (hne i).card_pos
      have hgt : 1 < Fintype.card (Domain Ω) := by omega
      obtain ⟨i, hi⟩ := (one_lt_card_domain_iff Ω hne).mp hgt
      let a := (Ω i).min' (hne i)
      have ha : a ∈ Ω i := Finset.min'_mem _ (hne i)
      refine .step Ω (fun _ ↦ c) hne hgt i hi a ha (Or.inl rfl) c (fun _ _ ↦ rfl) ?_
      have hlt : Fintype.card (Domain (restrictDomain Ω i a)) < m :=
        hcard ▸ card_domain_restrict_lt hne a ha
      exact ih _ hlt (restrictDomain Ω i a) (restrictDomain_nonempty hne hi a) rfl

/-- Every SNC function is WNC. -/
lemma IsSoftlyNestedCanalizing.isWeaklyNestedCanalizing {n : ℕ} {β : Type*}
    {Ω : Fin n → Finset ℤ} {f : Domain Ω → β} (hf : IsSoftlyNestedCanalizing Ω f) :
    IsWeaklyNestedCanalizing Ω f := by
  induction hf with
  | base Ω f hne hcard => exact .base Ω f hne hcard
  | step Ω f hne hgt i hi a ha _ b hcan _ ih =>
    exact .step Ω f hne hgt i hi a ha b hcan ih

/-- Congruence of `IsWeaklyNestedCanalizing` under equality of domains and values. -/
lemma IsWeaklyNestedCanalizing.congr_domain {n : ℕ} {β : Type*}
    {Ω₁ Ω₂ : Fin n → Finset ℤ} {f₁ : Domain Ω₁ → β} {f₂ : Domain Ω₂ → β}
    (hf : IsWeaklyNestedCanalizing Ω₁ f₁) (hΩ : Ω₁ = Ω₂)
    (heq : ∀ (x₁ : Domain Ω₁) (x₂ : Domain Ω₂), (∀ i, (x₁ i).1 = (x₂ i).1) → f₁ x₁ = f₂ x₂) :
    IsWeaklyNestedCanalizing Ω₂ f₂ := by
  subst hΩ
  have hfun : f₁ = f₂ := funext fun x ↦ heq x x (fun _ ↦ rfl)
  subst hfun
  exact hf

/-- Pointwise function extensionality for `IsWeaklyNestedCanalizing`. -/
lemma IsWeaklyNestedCanalizing.of_fun_eq {n : ℕ} {β : Type*}
    {Ω : Fin n → Finset ℤ} {f g : Domain Ω → β}
    (hf : IsWeaklyNestedCanalizing Ω f) (heq : ∀ x, f x = g x) :
    IsWeaklyNestedCanalizing Ω g := by
  rwa [show g = f from funext fun x ↦ (heq x).symm]

/-- Post-composition preserves `IsWeaklyNestedCanalizing`. -/
lemma IsWeaklyNestedCanalizing.comp {n : ℕ} {β γ : Type*}
    {Ω : Fin n → Finset ℤ} {f : Domain Ω → β}
    (hf : IsWeaklyNestedCanalizing Ω f) (φ : β → γ) :
    IsWeaklyNestedCanalizing Ω (φ ∘ f) := by
  induction hf with
  | base Ω f hne hcard => exact .base Ω (φ ∘ f) hne hcard
  | step Ω f hne hgt i hi a ha b hcan _ ih =>
    exact .step Ω (φ ∘ f) hne hgt i hi a ha (φ b)
      (fun x hx ↦ congrArg φ (hcan x hx)) ih

/-- Restriction of a WNC function to any nonempty subbox remains WNC. -/
lemma IsWeaklyNestedCanalizing.restrict_subset {n : ℕ} {β : Type*}
    {Ω : Fin n → Finset ℤ} {f : Domain Ω → β} (hf : IsWeaklyNestedCanalizing Ω f)
    {Ω' : Fin n → Finset ℤ} (hsub : ∀ j, Ω' j ⊆ Ω j) (hne' : ∀ j, (Ω' j).Nonempty) :
    IsWeaklyNestedCanalizing Ω' (subsetFun hsub f) := by
  induction hf generalizing Ω' with
  | base Ω f hne hcard =>
    have h1 : ∀ j, (Ω j).card = 1 := (card_domain_eq_one_iff Ω).mp hcard
    have h1' : ∀ j, (Ω' j).card = 1 := fun j ↦ by
      have hpos := (hne' j).card_pos
      have hle := Finset.card_le_card (hsub j)
      have := h1 j
      omega
    exact .base Ω' (subsetFun hsub f) hne' ((card_domain_eq_one_iff Ω').mpr h1')
  | step Ω f hne hgt i hi a ha b hcan _ ih =>
    by_cases ha' : a ∈ Ω' i
    · by_cases hi' : 2 ≤ (Ω' i).card
      · have hgt' : 1 < Fintype.card (Domain Ω') :=
          (one_lt_card_domain_iff Ω' hne').mpr ⟨i, hi'⟩
        refine .step Ω' (subsetFun hsub f) hne' hgt' i hi' a ha' b
          (fun x hx ↦ hcan (subsetIncl hsub x) hx) ?_
        have hsub' : ∀ j, restrictDomain Ω' i a j ⊆ restrictDomain Ω i a j := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [Finset.erase_subset_erase _ (hsub j)]
          · simp [hji, hsub j]
        have hres := ih hsub' (restrictDomain_nonempty hne' hi' a)
        exact hres.of_fun_eq fun x ↦ rfl
      · have hcard1 : (Ω' i).card = 1 := by have := (hne' i).card_pos; omega
        have hconst : subsetFun hsub f = fun _ ↦ b := funext fun x ↦ by
          have hmem : (x i).1 = a := by
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
            have ha_u : a = u := Finset.mem_singleton.mp (hu ▸ ha')
            have hx_u : (x i).1 = u := Finset.mem_singleton.mp (hu ▸ (x i).2)
            exact hx_u.trans ha_u.symm
          exact hcan (subsetIncl hsub x) hmem
        rw [hconst]
        exact (isSoftlyNestedCanalizing_const Ω' hne' b).isWeaklyNestedCanalizing
    · have hsub' : ∀ j, Ω' j ⊆ restrictDomain Ω i a j := fun j ↦ by
        by_cases hji : j = i
        · subst hji
          rw [restrictDomain_same]
          intro z hz
          exact Finset.mem_erase.mpr ⟨fun hza ↦ ha' (hza ▸ hz), hsub j hz⟩
        · rw [restrictDomain_of_ne _ hji]
          exact hsub j
      exact (ih hsub' hne').of_fun_eq fun x ↦ rfl

/-- Soft nested canalization for a mixed-arity `Fin` function. -/
def IsSoftlyNestedCanalizingFun {n : ℕ} {k : Fin n → ℕ} {β : Type*}
    (f : ((i : Fin n) → Fin (k i)) → β) : Prop :=
  IsSoftlyNestedCanalizing (fun i ↦ intRange (k i)) (liftFun f)

/-- Definitional unfolding of `IsSoftlyNestedCanalizingFun`. -/
lemma isSoftlyNestedCanalizingFun_def {n : ℕ} {k : Fin n → ℕ} {β : Type*}
    (f : ((i : Fin n) → Fin (k i)) → β) :
    IsSoftlyNestedCanalizingFun f ↔
      IsSoftlyNestedCanalizing (fun i ↦ intRange (k i)) (liftFun f) := Iff.rfl

/-- Weak nested canalization for a mixed-arity `Fin` function. -/
def IsWeaklyNestedCanalizingFun {n : ℕ} {k : Fin n → ℕ} {β : Type*}
    (f : ((i : Fin n) → Fin (k i)) → β) : Prop :=
  IsWeaklyNestedCanalizing (fun i ↦ intRange (k i)) (liftFun f)

/-- Definitional unfolding of `IsWeaklyNestedCanalizingFun`. -/
lemma isWeaklyNestedCanalizingFun_def {n : ℕ} {k : Fin n → ℕ} {β : Type*}
    (f : ((i : Fin n) → Fin (k i)) → β) :
    IsWeaklyNestedCanalizingFun f ↔
      IsWeaklyNestedCanalizing (fun i ↦ intRange (k i)) (liftFun f) := Iff.rfl

/-- Every SNC mixed-arity function is WNC. -/
lemma IsSoftlyNestedCanalizingFun.isWeaklyNestedCanalizingFun {n : ℕ} {k : Fin n → ℕ} {β : Type*}
    {f : ((i : Fin n) → Fin (k i)) → β} (hf : IsSoftlyNestedCanalizingFun f) :
    IsWeaklyNestedCanalizingFun f :=
  hf.isWeaklyNestedCanalizing

/-- Soft nested canalization for a multivalued network. -/
def IsSoftlyNestedCanalizingNet {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) : Prop :=
  ∀ j : Fin n, IsSoftlyNestedCanalizingFun (fun x ↦ F x j)

/-- Definitional unfolding of `IsSoftlyNestedCanalizingNet`. -/
lemma isSoftlyNestedCanalizingNet_def {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    IsSoftlyNestedCanalizingNet F ↔
      ∀ j : Fin n, IsSoftlyNestedCanalizingFun (fun x ↦ F x j) := Iff.rfl

/-- Weak nested canalization for a multivalued network. -/
def IsWeaklyNestedCanalizingNet {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) : Prop :=
  ∀ j : Fin n, IsWeaklyNestedCanalizingFun (fun x ↦ F x j)

/-- Definitional unfolding of `IsWeaklyNestedCanalizingNet`. -/
lemma isWeaklyNestedCanalizingNet_def {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    IsWeaklyNestedCanalizingNet F ↔
      ∀ j : Fin n, IsWeaklyNestedCanalizingFun (fun x ↦ F x j) := Iff.rfl

/-- Every SNC multivalued network is WNC. -/
lemma IsSoftlyNestedCanalizingNet.isWeaklyNestedCanalizingNet {n : ℕ} {k : Fin n → ℕ}
    {F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))}
    (hF : IsSoftlyNestedCanalizingNet F) :
    IsWeaklyNestedCanalizingNet F :=
  fun j ↦ (hF j).isWeaklyNestedCanalizingFun

/-! ### Peeling Length, Peeled Sets, and Peeling Data -/

/-- Total peeling length `(∑ i, (Ω i).card) - n` of an integer box `Ω`. -/
def peelLen {n : ℕ} (Ω : Fin n → Finset ℤ) : ℕ :=
  (∑ i : Fin n, (Ω i).card) - n

/-- Definitional unfolding of `peelLen`. -/
lemma peelLen_def {n : ℕ} (Ω : Fin n → Finset ℤ) :
    peelLen Ω = (∑ i : Fin n, (Ω i).card) - n := rfl

/-- For nonempty boxes `Ω`, `peelLen Ω = ∑ i, ((Ω i).card - 1)`. -/
lemma peelLen_eq_sum_card_sub_one {n : ℕ} {Ω : Fin n → Finset ℤ}
    (hne : ∀ i, (Ω i).Nonempty) :
    peelLen Ω = ∑ i : Fin n, ((Ω i).card - 1) := by
  have hle : ∀ i : Fin n, 1 ≤ (Ω i).card := fun i ↦ (hne i).card_pos
  have hadd : (∑ i : Fin n, ((Ω i).card - 1)) + n = ∑ i : Fin n, (Ω i).card := by
    calc (∑ i : Fin n, ((Ω i).card - 1)) + n
        = ∑ i : Fin n, (((Ω i).card - 1) + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ i : Fin n, (Ω i).card := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
  rw [peelLen_def]
  omega

/-- Peeling a single element `a ∈ Ω i` reduces `peelLen` by `1`. -/
lemma peelLen_restrictDomain {n : ℕ} {Ω : Fin n → Finset ℤ}
    (hne : ∀ j, (Ω j).Nonempty) {i : Fin n} (hi : 2 ≤ (Ω i).card) {a : ℤ} (ha : a ∈ Ω i) :
    peelLen Ω = peelLen (restrictDomain Ω i a) + 1 := by
  rw [peelLen_eq_sum_card_sub_one (restrictDomain_nonempty hne hi a),
    peelLen_eq_sum_card_sub_one hne]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsum :
      ∑ j ∈ Finset.univ.erase i, ((restrictDomain Ω i a j).card - 1) =
        ∑ j ∈ Finset.univ.erase i, ((Ω j).card - 1) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [restrictDomain_of_ne _ (Finset.mem_erase.mp hj).1]
  rw [hsum, restrictDomain_same, Finset.card_erase_of_mem ha]
  omega

/-- Remaining candidate values in coordinate `v r` before peeling step `r`. -/
def peeledSet {n K : ℕ} (Ω : Fin n → Finset ℤ) (v : Fin K → Fin n) (a : Fin K → ℤ)
    (r : Fin K) : Finset ℤ :=
  Ω (v r) \ (Finset.univ.filter (fun j : Fin K ↦ j < r ∧ v j = v r)).image a

/-- Definitional unfolding of `peeledSet`. -/
lemma peeledSet_def {n K : ℕ} (Ω : Fin n → Finset ℤ) (v : Fin K → Fin n) (a : Fin K → ℤ)
    (r : Fin K) :
    peeledSet Ω v a r =
      Ω (v r) \ (Finset.univ.filter (fun j : Fin K ↦ j < r ∧ v j = v r)).image a := rfl

/-- At step `0`, no values have been peeled yet. -/
lemma peeledSet_zero {n K : ℕ} (Ω : Fin n → Finset ℤ) (v : Fin (K + 1) → Fin n)
    (a : Fin (K + 1) → ℤ) :
    peeledSet Ω v a 0 = Ω (v 0) := by
  rw [peeledSet_def]
  simp

/-- `peeledSet Ω v a r` is a subset of `Ω (v r)`. -/
lemma peeledSet_subset {n K : ℕ} (Ω : Fin n → Finset ℤ) (v : Fin K → Fin n) (a : Fin K → ℤ)
    (r : Fin K) :
    peeledSet Ω v a r ⊆ Ω (v r) :=
  Finset.sdiff_subset

/-- Shifting a peeling sequence by one step matches `restrictDomain`. -/
lemma peeledSet_restrictDomain_succ {n K : ℕ} (Ω : Fin n → Finset ℤ) (v : Fin (K + 1) → Fin n)
    (a : Fin (K + 1) → ℤ) (r : Fin K) :
    peeledSet (restrictDomain Ω (v 0) (a 0)) (fun t ↦ v t.succ) (fun t ↦ a t.succ) r =
      peeledSet Ω v a r.succ := by
  rw [peeledSet_def, peeledSet_def]
  ext z
  by_cases hv : v r.succ = v 0
  · simp only [hv, restrictDomain_same, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    constructor
    · rintro ⟨⟨hne0, hzΩ⟩, hnot⟩
      refine ⟨hzΩ, fun j ⟨hj, hvj⟩ hja ↦ ?_⟩
      refine Fin.cases ?_ (fun t ht hv_t hja_t ↦ ?_) j hj hvj hja
      · intro _ _ hja0
        exact hne0 hja0.symm
      · exact hnot t ⟨Fin.succ_lt_succ_iff.mp ht, hv_t⟩ hja_t
    · rintro ⟨hzΩ, hnot⟩
      refine ⟨⟨fun hza0 ↦ hnot 0 ⟨Fin.succ_pos r, rfl⟩ hza0.symm, hzΩ⟩, fun t ⟨ht, hvt⟩ hta ↦ ?_⟩
      exact hnot t.succ ⟨Fin.succ_lt_succ_iff.mpr ht, hvt⟩ hta
  · simp only [restrictDomain_of_ne _ hv, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    refine and_congr_right fun _ ↦ ⟨fun h j ⟨hj, hvj⟩ hja ↦ ?_, fun h t ⟨ht, hvt⟩ hta ↦ ?_⟩
    · refine Fin.cases ?_ (fun t ht hv_t hja_t ↦ ?_) j hj hvj hja
      · intro _ hv0 _
        exact False.elim (hv hv0.symm)
      · exact h t ⟨Fin.succ_lt_succ_iff.mp ht, hv_t⟩ hja_t
    · exact h t.succ ⟨Fin.succ_lt_succ_iff.mpr ht, hvt⟩ hta

/-- Valid peeling data `(v, a, b)` of length `peelLen Ω` for `f : Domain Ω → β`. -/
def IsPeelingData {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
    (v : Fin (peelLen Ω) → Fin n) (a : Fin (peelLen Ω) → ℤ)
    (b : Fin (peelLen Ω) → β) : Prop :=
  ∀ r : Fin (peelLen Ω),
    ∃ hne : (peeledSet Ω v a r).Nonempty,
      2 ≤ (peeledSet Ω v a r).card ∧
      (a r = (peeledSet Ω v a r).min' hne ∨ a r = (peeledSet Ω v a r).max' hne) ∧
      ∀ x : Domain Ω, (∀ j : Fin (peelLen Ω), j < r → (x (v j)).1 ≠ a j) →
        (x (v r)).1 = a r → f x = b r

/-- Definitional unfolding of `IsPeelingData`. -/
lemma isPeelingData_def {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
    (v : Fin (peelLen Ω) → Fin n) (a : Fin (peelLen Ω) → ℤ) (b : Fin (peelLen Ω) → β) :
    IsPeelingData Ω f v a b ↔
      ∀ r : Fin (peelLen Ω),
        ∃ hne : (peeledSet Ω v a r).Nonempty,
          2 ≤ (peeledSet Ω v a r).card ∧
          (a r = (peeledSet Ω v a r).min' hne ∨ a r = (peeledSet Ω v a r).max' hne) ∧
          ∀ x : Domain Ω, (∀ j : Fin (peelLen Ω), j < r → (x (v j)).1 ≠ a j) →
            (x (v r)).1 = a r → f x = b r := Iff.rfl

/-- At each step `r`, the peeled value `a r` belongs to `peeledSet Ω v a r`. -/
lemma IsPeelingData.mem_peeledSet {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b) (r : Fin (peelLen Ω)) :
    a r ∈ peeledSet Ω v a r := by
  obtain ⟨hne, _, hext, _⟩ := h r
  rcases hext with hmin | hmax
  · exact hmin ▸ Finset.min'_mem _ hne
  · exact hmax ▸ Finset.max'_mem _ hne

/-- At each step `r`, the peeled value `a r` belongs to `Ω (v r)`. -/
lemma IsPeelingData.mem_domain {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b) (r : Fin (peelLen Ω)) :
    a r ∈ Ω (v r) :=
  peeledSet_subset Ω v a r (h.mem_peeledSet r)

/-- At each step `r`, `peeledSet Ω v a r` has cardinality at least `2`. -/
lemma IsPeelingData.card_peeledSet_ge_two {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b) (r : Fin (peelLen Ω)) :
    2 ≤ (peeledSet Ω v a r).card :=
  (h r).choose_spec.1

/-- Evaluation rule at step `r` of valid peeling data. -/
lemma IsPeelingData.eval_eq {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b) (r : Fin (peelLen Ω))
    {x : Domain Ω} (hprev : ∀ j : Fin (peelLen Ω), j < r → (x (v j)).1 ≠ a j)
    (hcur : (x (v r)).1 = a r) :
    f x = b r :=
  (h r).choose_spec.2.2 x hprev hcur

end MultivaluedFunction
