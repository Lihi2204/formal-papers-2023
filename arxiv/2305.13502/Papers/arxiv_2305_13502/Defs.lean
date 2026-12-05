module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "(weakly) (s,n)-closed
   hyperideals", arXiv:2305.13502, https://arxiv.org/abs/2305.13502. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Defs
public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.FundamentalRing
public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Hyperideal
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for `(weakly) (s,n)-closed hyperideals`

This module defines the paper-specific notions of *"(weakly) $(s,n)$-closed hyperideals"*
(`arXiv:2305.13502`, Sections 1–3) on top of the canonical multiplicative hyperring API in
`PaperLib.Algebra.MultiplicativeHyperring.*`.

## Main declarations

- `hpow`, `hmulFin`, `hyperidealMul`, `hyperidealProd`, `hyperidealPow`: positive hyperpowers
  indexed by `ℕ+`, finite indexed hyperproducts, hyperideal products, and hyperideal powers.
- `IsStrongCHyperideal`, `IsNAbsorbing`: strong $\mathbf{C}$-hyperideals (via `gammaTermSet`)
  and $n$-absorbing hyperideals.
- `IsSNClosed`, `snClosedSet`, `omega`, `Omega`: $(s,n)$-closed hyperideals, their closedness set
  $\mathfrak{C}(Q)$, and the invariants $\omega_Q$ and $\Omega_Q$.
- `IsWeaklySNClosed`, `IsSNToughZero`, `nilpotents`, `IsWeakZeroDivisor`, `IsSNRegular`,
  `IsSNBigRegular`, `IsISet`, `HasISet`: weakly $(s,n)$-closed hyperideals, $(s,n)$-tough-zero
  elements, nilpotents $\Upsilon$, weak zero divisors $Z_w(G)$, $(s,n)$-regular / Regular
  elements, and $i$-sets.
- Strong-distributivity and binomial-sum helper lemmas.

## Source correspondence

- `main.tex`: Sections 1–3 definitions (L88–L113, L178, L204,
  L258–L264, L271, L287–L292, L311).

## Formalization Notes

None in this definitions module.
-/

public section

namespace PaperLib.Hyperring

open scoped Pointwise

/-! ### Section 1: Cartesian Product Multiplicative Hyperrings -/

section Prod

instance Prod.instHyperMul {R₁ R₂ : Type*} [HyperMul R₁] [HyperMul R₂] :
    HyperMul (R₁ × R₂) where
  hmul p q := HyperMul.hmul p.1 q.1 ×ˢ HyperMul.hmul p.2 q.2

@[simp, grind =]
lemma Prod.mem_hmul_iff {R₁ R₂ : Type*} [HyperMul R₁] [HyperMul R₂] (p q z : R₁ × R₂) :
    z ∈ HyperMul.hmul p q ↔ z.1 ∈ HyperMul.hmul p.1 q.1 ∧ z.2 ∈ HyperMul.hmul p.2 q.2 :=
  Iff.rfl

instance Prod.instMultiplicativeHyperring {R₁ R₂ : Type*}
    [AddCommGroup R₁] [MultiplicativeHyperring R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂] :
    MultiplicativeHyperring (R₁ × R₂) where
  hmul_nonempty p q := by
    obtain ⟨a, ha⟩ := MultiplicativeHyperring.hmul_nonempty p.1 q.1
    obtain ⟨b, hb⟩ := MultiplicativeHyperring.hmul_nonempty p.2 q.2
    exact ⟨(a, b), ha, hb⟩
  hmul_assoc p q r := by
    ext ⟨z₁, z₂⟩
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, Prod.mem_hmul_iff, Prod.exists]
    constructor
    · rintro ⟨a₁, a₂, ⟨ha₁, ha₂⟩, hza₁, hza₂⟩
      have h1 : z₁ ∈ Hyperop.hopRight HyperMul.hmul (HyperMul.hmul p.1 q.1) r.1 :=
        Hyperop.mem_hopRight_iff.mpr ⟨a₁, ha₁, hza₁⟩
      have h2 : z₂ ∈ Hyperop.hopRight HyperMul.hmul (HyperMul.hmul p.2 q.2) r.2 :=
        Hyperop.mem_hopRight_iff.mpr ⟨a₂, ha₂, hza₂⟩
      rw [MultiplicativeHyperring.hmul_assoc] at h1 h2
      rcases Hyperop.mem_hopLeft_iff.mp h1 with ⟨b₁, hb₁, hzb₁⟩
      rcases Hyperop.mem_hopLeft_iff.mp h2 with ⟨b₂, hb₂, hzb₂⟩
      exact ⟨b₁, b₂, ⟨hb₁, hb₂⟩, hzb₁, hzb₂⟩
    · rintro ⟨b₁, b₂, ⟨hb₁, hb₂⟩, hzb₁, hzb₂⟩
      have h1 : z₁ ∈ Hyperop.hopLeft HyperMul.hmul p.1 (HyperMul.hmul q.1 r.1) :=
        Hyperop.mem_hopLeft_iff.mpr ⟨b₁, hb₁, hzb₁⟩
      have h2 : z₂ ∈ Hyperop.hopLeft HyperMul.hmul p.2 (HyperMul.hmul q.2 r.2) :=
        Hyperop.mem_hopLeft_iff.mpr ⟨b₂, hb₂, hzb₂⟩
      rw [← MultiplicativeHyperring.hmul_assoc] at h1 h2
      rcases Hyperop.mem_hopRight_iff.mp h1 with ⟨a₁, ha₁, hza₁⟩
      rcases Hyperop.mem_hopRight_iff.mp h2 with ⟨a₂, ha₂, hza₂⟩
      exact ⟨a₁, a₂, ⟨ha₁, ha₂⟩, hza₁, hza₂⟩
  hmul_add_subset p q r z hz := by
    rcases MultiplicativeHyperring.hmul_add_subset p.1 q.1 r.1 hz.1 with ⟨u₁, hu₁, v₁, hv₁, h1⟩
    rcases MultiplicativeHyperring.hmul_add_subset p.2 q.2 r.2 hz.2 with ⟨u₂, hu₂, v₂, hv₂, h2⟩
    exact ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, (v₁, v₂), ⟨hv₁, hv₂⟩, Prod.ext h1 h2⟩
  add_hmul_subset p q r z hz := by
    rcases MultiplicativeHyperring.add_hmul_subset p.1 q.1 r.1 hz.1 with ⟨u₁, hu₁, v₁, hv₁, h1⟩
    rcases MultiplicativeHyperring.add_hmul_subset p.2 q.2 r.2 hz.2 with ⟨u₂, hu₂, v₂, hv₂, h2⟩
    exact ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, (v₁, v₂), ⟨hv₁, hv₂⟩, Prod.ext h1 h2⟩
  hmul_neg p q := by
    ext ⟨z₁, z₂⟩
    simp only [Prod.mem_hmul_iff, Set.mem_image, Prod.exists, Prod.neg_mk, Prod.mk.injEq,
      Prod.fst_neg, Prod.snd_neg]
    rw [MultiplicativeHyperring.hmul_neg, MultiplicativeHyperring.hmul_neg]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
      exact ⟨u₁, u₂, ⟨hu₁, hu₂⟩, h1, h2⟩
    · rintro ⟨u₁, u₂, ⟨hu₁, hu₂⟩, h1, h2⟩
      exact ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
  neg_hmul p q := by
    ext ⟨z₁, z₂⟩
    simp only [Prod.mem_hmul_iff, Set.mem_image, Prod.exists, Prod.neg_mk, Prod.mk.injEq,
      Prod.fst_neg, Prod.snd_neg]
    rw [MultiplicativeHyperring.neg_hmul, MultiplicativeHyperring.neg_hmul]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
      exact ⟨u₁, u₂, ⟨hu₁, hu₂⟩, h1, h2⟩
    · rintro ⟨u₁, u₂, ⟨hu₁, hu₂⟩, h1, h2⟩
      exact ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩

instance Prod.instCommMultiplicativeHyperring {R₁ R₂ : Type*}
    [AddCommGroup R₁] [CommMultiplicativeHyperring R₁]
    [AddCommGroup R₂] [CommMultiplicativeHyperring R₂] :
    CommMultiplicativeHyperring (R₁ × R₂) where
  hmul_comm p q := by
    ext z
    simp only [Prod.mem_hmul_iff, CommMultiplicativeHyperring.hmul_comm]

instance Prod.instHyperringZeroAbsorb {R₁ R₂ : Type*}
    [HyperMul R₁] [Zero R₁] [HyperringZeroAbsorb R₁]
    [HyperMul R₂] [Zero R₂] [HyperringZeroAbsorb R₂] :
    HyperringZeroAbsorb (R₁ × R₂) where
  zero_hmul p := by
    ext ⟨z₁, z₂⟩
    simp [Prod.mem_hmul_iff, Prod.ext_iff]
  hmul_zero p := by
    ext ⟨z₁, z₂⟩
    simp [Prod.mem_hmul_iff, Prod.ext_iff]

instance Prod.instIsHyperringIdentity {R₁ R₂ : Type*}
    [HyperMul R₁] [One R₁] [IsHyperringIdentity R₁]
    [HyperMul R₂] [One R₂] [IsHyperringIdentity R₂] :
    IsHyperringIdentity (R₁ × R₂) where
  one_mem_hmul p :=
    ⟨IsHyperringIdentity.one_mem_hmul p.1, IsHyperringIdentity.one_mem_hmul p.2⟩
  mem_hmul_one p :=
    ⟨IsHyperringIdentity.mem_hmul_one p.1, IsHyperringIdentity.mem_hmul_one p.2⟩

instance Prod.instIsScalarHyperringIdentity {R₁ R₂ : Type*}
    [HyperMul R₁] [One R₁] [IsScalarHyperringIdentity R₁]
    [HyperMul R₂] [One R₂] [IsScalarHyperringIdentity R₂] :
    IsScalarHyperringIdentity (R₁ × R₂) where
  one_hmul p := by
    ext ⟨z₁, z₂⟩
    simp [Prod.mem_hmul_iff, Prod.ext_iff]
  hmul_one p := by
    ext ⟨z₁, z₂⟩
    simp [Prod.mem_hmul_iff, Prod.ext_iff]

private lemma hmulList₁_prod {R₁ R₂ : Type*} [HyperMul R₁] [HyperMul R₂]
    (r : R₁ × R₂) (l : List (R₁ × R₂)) :
    hmulList₁ r l = hmulList₁ r.1 (l.map Prod.fst) ×ˢ hmulList₁ r.2 (l.map Prod.snd) := by
  induction l generalizing r with
  | nil =>
    ext ⟨z₁, z₂⟩
    simp [hmulList₁_nil, Prod.ext_iff]
  | cons a l ih =>
    simp only [hmulList₁_cons, List.map_cons, ih]
    ext ⟨z₁, z₂⟩
    simp only [mem_hmulLeft_iff, Set.mem_prod, Prod.mem_hmul_iff, Prod.exists]
    constructor
    · rintro ⟨w₁, w₂, ⟨hw₁, hw₂⟩, hz₁, hz₂⟩
      exact ⟨⟨w₁, hw₁, hz₁⟩, ⟨w₂, hw₂, hz₂⟩⟩
    · rintro ⟨⟨w₁, hw₁, hz₁⟩, ⟨w₂, hw₂, hz₂⟩⟩
      exact ⟨w₁, w₂, ⟨hw₁, hw₂⟩, hz₁, hz₂⟩

/-- Cartesian product of two hyperideals `I₁` and `I₂` in `R₁ × R₂`. -/
@[expose] def Hyperideal.prod {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁]
    [AddCommGroup R₂] [HyperMul R₂]
    (I₁ : Hyperideal R₁) (I₂ : Hyperideal R₂) : Hyperideal (R₁ × R₂) where
  carrier := (I₁ : Set R₁) ×ˢ (I₂ : Set R₂)
  zero_mem' := ⟨I₁.zero_mem, I₂.zero_mem⟩
  add_mem' ha hb := ⟨I₁.add_mem ha.1 hb.1, I₂.add_mem ha.2 hb.2⟩
  neg_mem' ha := ⟨I₁.neg_mem ha.1, I₂.neg_mem ha.2⟩
  hmul_mem_left' hx _ hz := ⟨I₁.hmul_subset_left _ hx.1 hz.1, I₂.hmul_subset_left _ hx.2 hz.2⟩
  hmul_mem_right' hx _ hz := ⟨I₁.hmul_subset_right hx.1 _ hz.1, I₂.hmul_subset_right hx.2 _ hz.2⟩

@[simp, grind =]
lemma Hyperideal.mem_prod {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁]
    [AddCommGroup R₂] [HyperMul R₂] {I₁ : Hyperideal R₁} {I₂ : Hyperideal R₂} {p : R₁ × R₂} :
    p ∈ I₁.prod I₂ ↔ p.1 ∈ I₁ ∧ p.2 ∈ I₂ :=
  Iff.rfl

lemma Hyperideal.isProper_prod_iff {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁]
    [AddCommGroup R₂] [HyperMul R₂] {I₁ : Hyperideal R₁} {I₂ : Hyperideal R₂} :
    (I₁.prod I₂).IsProper ↔ I₁.IsProper ∨ I₂.IsProper := by
  simp only [Hyperideal.isProper_iff_exists_not_mem, Hyperideal.mem_prod, not_and_or, Prod.exists]
  constructor
  · rintro ⟨a, b, ha | hb⟩
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨b, hb⟩
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨a, 0, Or.inl ha⟩
    · exact ⟨0, b, Or.inr hb⟩

lemma Hyperideal.IsCHyperideal.prod {R₁ R₂ : Type*}
    [AddCommGroup R₁] [MultiplicativeHyperring R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂]
    {I₁ : Hyperideal R₁} {I₂ : Hyperideal R₂}
    (h₁ : I₁.IsCHyperideal) (h₂ : I₂.IsCHyperideal) :
    (I₁.prod I₂).IsCHyperideal := by
  rintro r l ⟨z, hz, hzI⟩ w hw
  rw [hmulList₁_prod] at hz hw
  exact Hyperideal.mem_prod.mpr
    ⟨h₁ r.1 (l.map Prod.fst) ⟨z.1, hz.1, (Hyperideal.mem_prod.mp hzI).1⟩ hw.1,
     h₂ r.2 (l.map Prod.snd) ⟨z.2, hz.2, (Hyperideal.mem_prod.mp hzI).2⟩ hw.2⟩

end Prod

/-! ### Section 2: Quotient Multiplicative Hyperrings -/

section QuotHyperring

/-- Additive quotient `R ⧸ I` of a multiplicative hyperring `R` by a hyperideal `I`. -/
@[expose] def QuotHyperring {R : Type*} [AddCommGroup R] [HyperMul R] (I : Hyperideal R) : Type _ :=
  R ⧸ I.toAddSubgroup

namespace QuotHyperring

section Basic
variable {R : Type*} [AddCommGroup R] [HyperMul R]

instance instAddCommGroup (I : Hyperideal R) : AddCommGroup (QuotHyperring I) :=
  inferInstanceAs (AddCommGroup (R ⧸ I.toAddSubgroup))

/-- Canonical quotient map `R → R ⧸ I`. -/
@[expose] def of (I : Hyperideal R) (x : R) : QuotHyperring I :=
  QuotientAddGroup.mk x

@[simp] lemma of_zero {I : Hyperideal R} : of I (0 : R) = 0 := rfl

@[simp] lemma of_add {I : Hyperideal R} (x y : R) : of I (x + y) = of I x + of I y := rfl

@[simp] lemma of_neg {I : Hyperideal R} (x : R) : of I (-x) = -of I x := rfl

@[simp] lemma of_sub {I : Hyperideal R} (x y : R) : of I (x - y) = of I x - of I y := rfl

lemma of_eq_of_iff {I : Hyperideal R} {x y : R} : of I x = of I y ↔ -x + y ∈ I :=
  QuotientAddGroup.eq

lemma of_eq_zero_iff {I : Hyperideal R} {x : R} : of I x = 0 ↔ x ∈ I :=
  QuotientAddGroup.eq_zero_iff x

@[elab_as_elim]
lemma induction_on {I : Hyperideal R} {motive : QuotHyperring I → Prop}
    (q : QuotHyperring I) (h : ∀ x : R, motive (of I x)) : motive q :=
  Quotient.inductionOn' q h

end Basic

section Hyperring
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

private lemma image_hmul_subset_of_rel {I : Hyperideal R} {a₁ a₂ b₁ b₂ : R}
    (ha : -a₁ + a₂ ∈ I) (hb : -b₁ + b₂ ∈ I) :
    of I '' HyperMul.hmul a₁ b₁ ⊆ of I '' HyperMul.hmul a₂ b₂ := by
  rintro _ ⟨z, hz, rfl⟩
  have h1 : a₁ = a₂ + (-(-a₁ + a₂)) := by abel
  have h2 : b₁ = b₂ + (-(-b₁ + b₂)) := by abel
  rw [h1, h2] at hz
  rcases MultiplicativeHyperring.hmul_add_subset _ b₂ (-(-b₁ + b₂)) hz with
    ⟨u, hu, v, hv, huv⟩
  rcases MultiplicativeHyperring.add_hmul_subset b₂ a₂ (-(-a₁ + a₂)) hu with
    ⟨w, hw, t, ht, hwt⟩
  have htI : t ∈ I := I.hmul_subset_right (I.neg_mem ha) b₂ ht
  have hvI : v ∈ I := I.hmul_subset_left _ (I.neg_mem hb) hv
  refine ⟨w, hw, ?_⟩
  apply of_eq_of_iff.mpr
  have hdiff : -w + z = t + v := by
    change u + v = z at huv
    change w + t = u at hwt
    rw [← huv, ← hwt, ← add_assoc, ← add_assoc, neg_add_cancel, zero_add]
  rw [hdiff]
  exact I.add_mem htI hvI

lemma image_hmul_eq_of_rel {I : Hyperideal R} {a₁ a₂ b₁ b₂ : R}
    (ha : -a₁ + a₂ ∈ I) (hb : -b₁ + b₂ ∈ I) :
    of I '' HyperMul.hmul a₁ b₁ = of I '' HyperMul.hmul a₂ b₂ := by
  refine Set.Subset.antisymm (image_hmul_subset_of_rel ha hb) ?_
  have ha' : -a₂ + a₁ ∈ I := by
    have : -a₂ + a₁ = -(-a₁ + a₂) := by abel
    rw [this]; exact I.neg_mem ha
  have hb' : -b₂ + b₁ ∈ I := by
    have : -b₂ + b₁ = -(-b₁ + b₂) := by abel
    rw [this]; exact I.neg_mem hb
  exact image_hmul_subset_of_rel ha' hb'

instance instHyperMul (I : Hyperideal R) : HyperMul (QuotHyperring I) where
  hmul := Quotient.lift₂ (fun a b ↦ of I '' HyperMul.hmul a b) fun _ _ _ _ ha hb ↦
    image_hmul_eq_of_rel (QuotientAddGroup.leftRel_apply.mp ha)
      (QuotientAddGroup.leftRel_apply.mp hb)

@[simp, grind =]
lemma hmul_of {I : Hyperideal R} (x y : R) :
    HyperMul.hmul (of I x) (of I y) = of I '' HyperMul.hmul x y :=
  rfl

instance instMultiplicativeHyperring (I : Hyperideal R) :
    MultiplicativeHyperring (QuotHyperring I) where
  hmul_nonempty a' b' := by
    induction a' using induction_on with | h a =>
    induction b' using induction_on with | h b =>
    rw [hmul_of]
    exact (MultiplicativeHyperring.hmul_nonempty a b).image (of I)
  hmul_assoc a' b' c' := by
    induction a' using induction_on with | h a =>
    induction b' using induction_on with | h b =>
    induction c' using induction_on with | h c =>
    ext z
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, hmul_of, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩
      have hv' : v ∈ Hyperop.hopRight HyperMul.hmul (HyperMul.hmul a b) c :=
        Hyperop.mem_hopRight_iff.mpr ⟨u, hu, hv⟩
      rw [MultiplicativeHyperring.hmul_assoc] at hv'
      rcases Hyperop.mem_hopLeft_iff.mp hv' with ⟨w, hw, hvw⟩
      exact ⟨of I w, ⟨w, hw, rfl⟩, v, hvw, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, v, hv, rfl⟩
      have hv' : v ∈ Hyperop.hopLeft HyperMul.hmul a (HyperMul.hmul b c) :=
        Hyperop.mem_hopLeft_iff.mpr ⟨w, hw, hv⟩
      rw [← MultiplicativeHyperring.hmul_assoc] at hv'
      rcases Hyperop.mem_hopRight_iff.mp hv' with ⟨u, hu, hvu⟩
      exact ⟨of I u, ⟨u, hu, rfl⟩, v, hvu, rfl⟩
  hmul_add_subset a' b' c' := by
    induction a' using induction_on with | h a =>
    induction b' using induction_on with | h b =>
    induction c' using induction_on with | h c =>
    rintro _ ⟨z, hz, rfl⟩
    rcases MultiplicativeHyperring.hmul_add_subset a b c hz with ⟨u, hu, v, hv, rfl⟩
    exact ⟨of I u, ⟨u, hu, rfl⟩, of I v, ⟨v, hv, rfl⟩, rfl⟩
  add_hmul_subset a' b' c' := by
    induction a' using induction_on with | h a =>
    induction b' using induction_on with | h b =>
    induction c' using induction_on with | h c =>
    rintro _ ⟨z, hz, rfl⟩
    rcases MultiplicativeHyperring.add_hmul_subset a b c hz with ⟨u, hu, v, hv, rfl⟩
    exact ⟨of I u, ⟨u, hu, rfl⟩, of I v, ⟨v, hv, rfl⟩, rfl⟩
  hmul_neg a' b' := by
    induction a' using induction_on with | h a =>
    induction b' using induction_on with | h b =>
    rw [← of_neg, hmul_of, hmul_of, MultiplicativeHyperring.hmul_neg, Set.image_image,
      Set.image_image]
    rfl
  neg_hmul a' b' := by
    induction a' using induction_on with | h a =>
    induction b' using induction_on with | h b =>
    rw [← of_neg, hmul_of, hmul_of, MultiplicativeHyperring.neg_hmul, Set.image_image,
      Set.image_image]
    rfl

instance instCommMultiplicativeHyperring {R : Type*}
    [AddCommGroup R] [CommMultiplicativeHyperring R] (I : Hyperideal R) :
    CommMultiplicativeHyperring (QuotHyperring I) where
  hmul_comm a' b' := by
    induction a' using induction_on with | h a =>
    induction b' using induction_on with | h b =>
    rw [hmul_of, hmul_of, CommMultiplicativeHyperring.hmul_comm]

/-- Canonical quotient good homomorphism `R → R ⧸ I`. -/
@[expose] def mkHom (I : Hyperideal R) : HyperringGoodHom R (QuotHyperring I) where
  toAddMonoidHom := QuotientAddGroup.mk' I.toAddSubgroup
  image_hmul' _ _ := rfl

lemma mkHom_surjective (I : Hyperideal R) : Function.Surjective (mkHom I) :=
  QuotientAddGroup.mk'_surjective I.toAddSubgroup

@[simp] lemma coe_mkHom (I : Hyperideal R) : ⇑(mkHom I) = of I := rfl

end Hyperring

end QuotHyperring

end QuotHyperring

end PaperLib.Hyperring

namespace Papers.arxiv_2305_13502

open PaperLib.Hyperring
open scoped Pointwise

/-! ### Section 1: Positive Hyperpowers and Finite Hyperproducts -/

section Hyperpowers
variable {G : Type*} [HyperMul G]

/-- Positive hyperpower `x^s` (`s : ℕ+`) in a hypermultiplication `G`, defined as
`hmulPowSucc x s.natPred`. -/
def hpow (x : G) (s : ℕ+) : Set G := hmulPowSucc x s.natPred

/-- Definitional unfolding of `hpow`. -/
lemma hpow_def (x : G) (s : ℕ+) : hpow x s = hmulPowSucc x s.natPred := by rfl

/-- `hpow x 1 = {x}`. -/
@[simp, grind =] lemma hpow_one (x : G) : hpow x 1 = {x} := by rfl

/-- `hpow x 2 = HyperMul.hmul x x`. -/
@[simp, grind =] lemma hpow_two (x : G) : hpow x 2 = HyperMul.hmul x x :=
  hmulPowSucc_one x

/-- Step identity `hpow x (n + 1) = hmulRight (hpow x n) x`. -/
lemma hpow_add_one (x : G) (n : ℕ+) : hpow x (n + 1) = hmulRight (hpow x n) x := by
  have hpred : (n + 1).natPred = n.natPred + 1 := by
    rw [PNat.natPred, PNat.natPred, PNat.add_coe, PNat.one_coe]
    have hn := n.pos
    omega
  rw [hpow_def, hpred, hmulPowSucc_succ, ← hpow_def]

/-- `hpow x s` coincides with `hmulList₁ x (List.replicate s.natPred x)`. -/
lemma hpow_eq_hmulList₁ {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] (x : G) (s : ℕ+) :
    hpow x s = hmulList₁ x (List.replicate s.natPred x) :=
  hmulPowSucc_eq_hmulList₁ x s.natPred

/-- Every positive hyperpower `hpow x s` is nonempty in a multiplicative hyperring. -/
lemma hpow_nonempty {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] (x : G) (s : ℕ+) :
    (hpow x s).Nonempty :=
  MultiplicativeHyperring.hmulPowSucc_nonempty x s.natPred

/-- Exponents add under setwise hypermultiplication:
`hmulSet (hpow x s) (hpow x t) = hpow x (s + t)`. -/
@[simp] lemma hmulSet_hpow {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] (x : G)
    (s t : ℕ+) :
    hmulSet (hpow x s) (hpow x t) = hpow x (s + t) := by
  rw [hpow_def, hpow_def, MultiplicativeHyperring.hmulPowSucc_add, hpow_def]
  congr 1
  change s.natPred + t.natPred + 1 = (s + t : ℕ+) - 1
  have hs := s.pos
  have ht := t.pos
  rw [PNat.natPred, PNat.natPred, PNat.add_coe]
  omega

/-- Hyperpowers of an element in `hpow x s`: if `y ∈ hpow x s`, then `hpow y t ⊆ hpow x (s * t)`. -/
lemma hpow_subset_hpow_mul {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] {x y : G}
    {s : ℕ+}
    (hy : y ∈ hpow x s) (t : ℕ+) : hpow y t ⊆ hpow x (s * t) := by
  induction t using PNat.recOn with
  | one =>
    rw [hpow_one, mul_one, Set.singleton_subset_iff]
    exact hy
  | succ t ih =>
    rw [hpow_add_one, ← hmulSet_singleton_right]
    have hmul : s * (t + 1) = s * t + s := mul_add s t 1 |>.trans (by rw [mul_one])
    rw [hmul, ← hmulSet_hpow]
    exact hmulSet_mono ih (Set.singleton_subset_iff.mpr hy)

/-- Splitting a positive hyperpower at `m < s`: `hpow x s = hmulSet (hpow x m) (hpow x k)`. -/
lemma hpow_eq_hmulSet_of_lt {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] (x : G)
    {m s : ℕ+}
    (hm : m < s) : ∃ k : ℕ+, m + k = s ∧ hpow x s = hmulSet (hpow x m) (hpow x k) := by
  have hkpos : 0 < (s : ℕ) - (m : ℕ) := Nat.sub_pos_of_lt hm
  let k : ℕ+ := ⟨(s : ℕ) - m, hkpos⟩
  refine ⟨k, ?_, ?_⟩
  · apply PNat.eq
    rw [PNat.add_coe]
    exact Nat.add_sub_of_le hm.le
  · rw [hmulSet_hpow]
    congr 1
    apply PNat.eq
    rw [PNat.add_coe]
    exact (Nat.add_sub_of_le hm.le).symm

/-- Splitting a positive hyperpower at `m ≤ s` into `hpow x s` containing `hmulRight (hpow x m) b`
or equal when `m = s`. -/
lemma hpow_subset_hyperideal_of_le {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    {I : Hyperideal G}
    {x : G} {m n : ℕ+} (hmn : m ≤ n) (hm : hpow x m ⊆ (I : Set G)) :
    hpow x n ⊆ (I : Set G) := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact hm
  · obtain ⟨k, _, hsplit⟩ := hpow_eq_hmulSet_of_lt x hlt
    rw [hsplit]
    exact fun z hz ↦ by
      rcases mem_hmulSet_iff.mp hz with ⟨u, hu, v, _, huv⟩
      exact I.hmul_subset_right (hm hu) v huv

/-- `hpow 0 s = {0}` under `HyperringZeroAbsorb`. -/
@[simp] lemma hpow_zero [Zero G] [HyperringZeroAbsorb G] (s : ℕ+) :
    hpow (0 : G) s = ({0} : Set G) := by
  induction s using PNat.recOn with
  | one => simp
  | succ s ih =>
    rw [hpow_add_one, ih, hmulRight_singleton, HyperringZeroAbsorb.zero_hmul]

/-- `hpow 1 s = {1}` under `IsScalarHyperringIdentity`. -/
@[simp] lemma hpow_one_scalar [One G] [IsScalarHyperringIdentity G] (s : ℕ+) :
    hpow (1 : G) s = ({1} : Set G) := by
  induction s using PNat.recOn with
  | one => simp
  | succ s ih =>
    rw [hpow_add_one, ih, hmulRight_singleton, IsScalarHyperringIdentity.one_hmul]

/-- `1 ∈ hpow 1 s` under `IsHyperringIdentity`. -/
lemma one_mem_hpow_one [One G] [IsHyperringIdentity G] (s : ℕ+) :
    (1 : G) ∈ hpow (1 : G) s := by
  induction s using PNat.recOn with
  | one => simp
  | succ s ih =>
    rw [hpow_add_one, mem_hmulRight_iff]
    exact ⟨1, ih, IsHyperringIdentity.one_mem_hmul 1⟩

/-- Good homomorphisms preserve `hpow`. -/
@[simp] lemma image_hpow {H : Type*} [AddCommGroup G] [AddCommGroup H] [HyperMul H]
    (f : HyperringGoodHom G H) (x : G) (s : ℕ+) : f '' hpow x s = hpow (f x) s :=
  f.image_hmulPowSucc x s.natPred

/-- Product hyperpower equals the Cartesian product of coordinate hyperpowers. -/
@[simp] lemma hpow_prod {G₁ G₂ : Type*} [HyperMul G₁] [HyperMul G₂] (x : G₁ × G₂) (s : ℕ+) :
    hpow x s = hpow x.1 s ×ˢ hpow x.2 s := by
  induction s using PNat.recOn with
  | one =>
    ext ⟨a, b⟩
    simp [Prod.ext_iff]
  | succ s ih =>
    ext ⟨a, b⟩
    rw [hpow_add_one, hpow_add_one, hpow_add_one, ih]
    simp only [mem_hmulRight_iff, Set.mem_prod, Prod.mem_hmul_iff, Prod.exists]
    constructor
    · rintro ⟨u₁, u₂, ⟨hu₁, hu₂⟩, ha, hb⟩
      exact ⟨⟨u₁, hu₁, ha⟩, ⟨u₂, hu₂, hb⟩⟩
    · rintro ⟨⟨u₁, hu₁, ha⟩, ⟨u₂, hu₂, hb⟩⟩
      exact ⟨u₁, u₂, ⟨hu₁, hu₂⟩, ha, hb⟩

/-- Positive hyperpower in `DiscreteMulHyper R` equals `{⟨x ^ (s : ℕ)⟩}`. -/
@[simp] lemma discrete_hpow_mk {R : Type*} [Monoid R] (x : R) (s : ℕ+) :
    hpow (⟨x⟩ : DiscreteMulHyper R) s = ({⟨x ^ (s : ℕ)⟩} : Set (DiscreteMulHyper R)) := by
  rw [hpow_def, DiscreteMulHyper.hmulPowSucc_mk, PNat.natPred_add_one]

end Hyperpowers

section FinHyperproduct
variable {G : Type*} [HyperMul G]

/-- Nonempty finite indexed hyperproduct `f 0 ∘ f 1 ∘ ... ∘ f k` over `Fin (k + 1)`. -/
def hmulFin {k : ℕ} (f : Fin (k + 1) → G) : Set G :=
  hmulList₁ (f 0) (List.ofFn fun i : Fin k ↦ f i.succ)

/-- Definitional unfolding of `hmulFin`. -/
lemma hmulFin_def {k : ℕ} (f : Fin (k + 1) → G) :
    hmulFin f = hmulList₁ (f 0) (List.ofFn fun i : Fin k ↦ f i.succ) := by rfl

/-- `hmulFin` on a constant tuple `fun _ ↦ a` equals `hmulPowSucc a k`. -/
lemma hmulFin_const {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] (a : G) (k : ℕ) :
    hmulFin (fun _ : Fin (k + 1) ↦ a) = hmulPowSucc a k := by
  rw [hmulFin_def, List.ofFn_const, hmulPowSucc_eq_hmulList₁]

/-- `hmulFin` with last element appended equals `hmulRight` of the prefix `hmulFin`. -/
lemma hmulFin_snoc {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] {k : ℕ} (f : Fin
    (k + 1) → G)
    (b : G) : hmulFin (Fin.snoc (α := fun _ ↦ G) f b) = hmulRight (hmulFin f) b := by
  rw [hmulFin_def, hmulFin_def, ← hmulSet_singleton_right]
  have h0 : Fin.snoc (α := fun _ ↦ G) f b 0 = f 0 := by
    rw [← Fin.castSucc_zero]
    simp
  have htail : (List.ofFn fun i : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ G) f b i.succ) =
      (List.ofFn fun i : Fin k ↦ f i.succ) ++ [b] := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_ofFn, List.getElem_ofFn, List.getElem_append, List.getElem_singleton]
      split_ifs with hlt
      · simp [Fin.snoc, show j + 1 < k + 1 by omega]
      · have hj' : j < k + 1 := by simpa using hj1
        have hjk : j = k := by simp only [List.length_ofFn] at hj1 hlt; omega
        have hlast : ((⟨j, hj'⟩ : Fin (k + 1)).succ) = Fin.last (k + 1) := by
          ext; simp [hjk]
        rw [hlast]
        simp
  rw [h0, htail]
  simpa [hmulList₁_nil] using
    (hmulSet_hmulList₁ (f 0) b (List.ofFn fun i : Fin k ↦ f i.succ) []).symm

/-- `hmulFin` on `Fin (k + 1)` belongs to the `C`-class `hmulList₁`. -/
lemma hmulFin_isCHyperideal_subset {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    {I : Hyperideal G}
    (hI : I.IsCHyperideal) {k : ℕ} (f : Fin (k + 1) → G)
    (hinter : (hmulFin f ∩ (I : Set G)).Nonempty) : hmulFin f ⊆ (I : Set G) :=
  hI (f 0) (List.ofFn fun i : Fin k ↦ f i.succ) hinter

end FinHyperproduct

/-! ### Section 2: Hyperideal Multiplication, Products, and Powers -/

section HyperidealOps
variable {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]

/-- Product `I * J` of two hyperideals, defined as `Hyperideal.span (hmulSet I J)`. -/
def hyperidealMul (I J : Hyperideal G) : Hyperideal G :=
  Hyperideal.span (hmulSet (I : Set G) (J : Set G))

/-- Definitional unfolding of `hyperidealMul`. -/
lemma hyperidealMul_def (I J : Hyperideal G) :
    hyperidealMul I J = Hyperideal.span (hmulSet (I : Set G) (J : Set G)) := by rfl

/-- Universal property of `hyperidealMul`. -/
@[simp, grind =] lemma hyperidealMul_le_iff {I J K : Hyperideal G} :
    hyperidealMul I J ≤ K ↔ hmulSet (I : Set G) (J : Set G) ⊆ (K : Set G) :=
  Hyperideal.span_le

/-- `hmulSet (I : Set G) (J : Set G) ⊆ hyperidealMul I J`. -/
lemma hmulSet_subset_hyperidealMul (I J : Hyperideal G) :
    hmulSet (I : Set G) (J : Set G) ⊆ (hyperidealMul I J : Set G) :=
  Hyperideal.subset_span

/-- `hyperidealMul I J ≤ I`. -/
lemma hyperidealMul_le_left (I J : Hyperideal G) : hyperidealMul I J ≤ I :=
  hyperidealMul_le_iff.mpr (I.hmulSet_subset_right _)

/-- `hyperidealMul I J ≤ J`. -/
lemma hyperidealMul_le_right (I J : Hyperideal G) : hyperidealMul I J ≤ J :=
  hyperidealMul_le_iff.mpr (J.hmulSet_subset_left _)

/-- Monotonicity of `hyperidealMul`. -/
lemma hyperidealMul_mono {I₁ I₂ J₁ J₂ : Hyperideal G} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    hyperidealMul I₁ J₁ ≤ hyperidealMul I₂ J₂ :=
  hyperidealMul_le_iff.mpr
    ((hmulSet_mono hI hJ).trans (hmulSet_subset_hyperidealMul I₂ J₂))

/-- Nonempty list product `Q₀ ∘ Q₁ ∘ ... ∘ Q_k` of hyperideals (`Hyperideal` multiplication). -/
def hyperidealProd (Q : Hyperideal G) : List (Hyperideal G) → Hyperideal G
  | [] => Q
  | Q' :: Qs => hyperidealMul Q (hyperidealProd Q' Qs)

/-- Base case `hyperidealProd Q [] = Q`. -/
@[simp, grind =] lemma hyperidealProd_nil (Q : Hyperideal G) : hyperidealProd Q [] = Q := by rfl

/-- Recursive step `hyperidealProd Q (Q' :: Qs) = hyperidealMul Q (hyperidealProd Q' Qs)`. -/
@[simp, grind =] lemma hyperidealProd_cons (Q Q' : Hyperideal G) (Qs : List (Hyperideal G)) :
    hyperidealProd Q (Q' :: Qs) = hyperidealMul Q (hyperidealProd Q' Qs) := by rfl

/-- `hyperidealProd Q Qs ≤ Q`. -/
lemma hyperidealProd_le_head (Q : Hyperideal G) : ∀ Qs : List (Hyperideal G),
    hyperidealProd Q Qs ≤ Q
  | [] => le_rfl
  | _ :: _ => hyperidealMul_le_left _ _

/-- `hyperidealProd Q Qs ≤ Q'` for every `Q' ∈ Qs`. -/
lemma hyperidealProd_le_mem {Q : Hyperideal G} {Qs : List (Hyperideal G)} :
    ∀ {Q' : Hyperideal G}, Q' ∈ Qs → hyperidealProd Q Qs ≤ Q' := by
  induction Qs generalizing Q with
  | nil => intro _ h; simp at h
  | cons R Rs ih =>
    intro Q' hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hRs
    · exact (hyperidealMul_le_right _ _).trans (hyperidealProd_le_head Q' Rs)
    · exact (hyperidealMul_le_right _ _).trans (ih hRs)

/-- If `a` lies in `Q` and every factor of `Qs`, then
`hpow a (Qs.length + 1) ⊆ hyperidealProd Q Qs`. -/
lemma hpow_subset_hyperidealProd {a : G} {Q : Hyperideal G} :
    ∀ (Qs : List (Hyperideal G)), a ∈ Q → (∀ Q' ∈ Qs, a ∈ Q') →
      hpow a ⟨Qs.length + 1, Nat.succ_pos _⟩ ⊆ (hyperidealProd Q Qs : Set G)
  | [], haQ, _ => by
    simpa [Set.singleton_subset_iff] using haQ
  | R :: Rs, haQ, hQs => by
    have haR : a ∈ R := hQs R (by simp)
    have haRs : ∀ Q' ∈ Rs, a ∈ Q' := fun Q' hQ' ↦ hQs Q' (by simp [hQ'])
    have ih := hpow_subset_hyperidealProd Rs haR haRs
    let k : ℕ+ := ⟨Rs.length + 1, Nat.succ_pos _⟩
    have hsplit : (⟨(R :: Rs).length + 1, Nat.succ_pos _⟩ : ℕ+) = (1 : ℕ+) + k := by
      apply PNat.eq
      rw [PNat.add_coe, PNat.one_coe]
      simp [k, Nat.add_comm]
    rw [hsplit, ← hmulSet_hpow, hpow_one]
    exact (hmulSet_mono (Set.singleton_subset_iff.mpr haQ) ih).trans
      (hmulSet_subset_hyperidealMul _ _)

/-- Positive hyperideal power `P^s` (`s : ℕ+`), defined recursively via `hyperidealMul`. -/
def hyperidealPow (P : Hyperideal G) (s : ℕ+) : Hyperideal G :=
  Nat.rec P (fun _ acc ↦ hyperidealMul acc P) s.natPred

/-- `hyperidealPow P 1 = P`. -/
@[simp, grind =] lemma hyperidealPow_one (P : Hyperideal G) : hyperidealPow P 1 = P := by rfl

/-- Step identity `hyperidealPow P (s + 1) = hyperidealMul (hyperidealPow P s) P`. -/
lemma hyperidealPow_add_one (P : Hyperideal G) (s : ℕ+) :
    hyperidealPow P (s + 1) = hyperidealMul (hyperidealPow P s) P := by
  have hpred : (s + 1).natPred = s.natPred + 1 := by
    rw [PNat.natPred, PNat.natPred, PNat.add_coe, PNat.one_coe]
    have hs := s.pos
    omega
  rw [hyperidealPow, hpred]
  rfl

/-- If `a ∈ P`, then `hpow a s ⊆ hyperidealPow P s`. -/
lemma hpow_subset_hyperidealPow {P : Hyperideal G} {a : G} (ha : a ∈ P) (s : ℕ+) :
    hpow a s ⊆ (hyperidealPow P s : Set G) := by
  induction s using PNat.recOn with
  | one => simpa [Set.singleton_subset_iff] using ha
  | succ s ih =>
    rw [hpow_add_one, hyperidealPow_add_one, ← hmulSet_singleton_right]
    exact (hmulSet_mono ih (Set.singleton_subset_iff.mpr ha)).trans
      (hmulSet_subset_hyperidealMul _ _)

/-- `hyperidealPow P s ≤ P`. -/
lemma hyperidealPow_le (P : Hyperideal G) (s : ℕ+) : hyperidealPow P s ≤ P := by
  induction s using PNat.recOn with
  | one => exact le_rfl
  | succ s ih =>
    rw [hyperidealPow_add_one]
    exact (hyperidealMul_le_left _ _).trans ih

end HyperidealOps

/-! ### Section 3: Strong `C`-Hyperideals and `n`-Absorbing Hyperideals -/

section StrongCAndAbsorbing
variable {G : Type*} [AddCommGroup G] [HyperMul G]

/-- A hyperideal `I` is a strong `C`-hyperideal if any `E ∈ 𝔘` (`gammaTermSet t ts`) meeting `I`
is contained in `I`. -/
def IsStrongCHyperideal (I : Hyperideal G) : Prop :=
  ∀ (t : G × List G) (ts : List (G × List G)),
    (gammaTermSet t ts ∩ (I : Set G)).Nonempty → gammaTermSet t ts ⊆ (I : Set G)

/-- Definitional unfolding of `IsStrongCHyperideal`. -/
lemma isStrongCHyperideal_def (I : Hyperideal G) :
    IsStrongCHyperideal I =
      ∀ (t : G × List G) (ts : List (G × List G)),
        (gammaTermSet t ts ∩ (I : Set G)).Nonempty → gammaTermSet t ts ⊆ (I : Set G) := by rfl

/-- Every strong `C`-hyperideal is a `C`-hyperideal (taking `ts = []`). -/
lemma IsStrongCHyperideal.isCHyperideal {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    {I : Hyperideal G} (hI : IsStrongCHyperideal I) : I.IsCHyperideal :=
  fun r l hinter ↦ hI (r, l) [] hinter

/-- A strong `C`-hyperideal is saturated under `gammaRel`. -/
lemma IsStrongCHyperideal.gammaRel_mem {I : Hyperideal G} (hI : IsStrongCHyperideal I)
    {a b : G} (hab : gammaRel a b) (ha : a ∈ I) : b ∈ I := by
  rcases hab with ⟨t, ts, hat, hbt⟩
  exact hI t ts ⟨a, hat, ha⟩ hbt

/-- A strong `C`-hyperideal is saturated under `gammaStar` (`γ*`). -/
lemma IsStrongCHyperideal.gammaStar_mem {I : Hyperideal G} (hI : IsStrongCHyperideal I)
    {a b : G} (hab : gammaStar a b) (ha : a ∈ I) : b ∈ I := by
  have hiff : ∀ {u v : G}, gammaStar u v → (u ∈ I ↔ v ∈ I) := by
    intro u v huv
    induction huv with
    | rel _ _ h =>
      exact ⟨fun hu ↦ hI.gammaRel_mem h hu, fun hv ↦ hI.gammaRel_mem (gammaRel_symm h) hv⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hiff hab).mp ha

/-- Every hyperideal of `DiscreteMulHyper R` is a strong `C`-hyperideal. -/
lemma isStrongCHyperideal_discrete {R : Type*} [NonUnitalRing R]
    (I : Hyperideal (DiscreteMulHyper R)) : IsStrongCHyperideal I := by
  have hsing_list : ∀ (r : DiscreteMulHyper R) (l : List (DiscreteMulHyper R)),
      ∃ z, hmulList₁ r l = {z} := by
    intro r l
    induction l generalizing r with
    | nil => exact ⟨r, rfl⟩
    | cons x xs ih =>
      rcases ih x with ⟨z, hz⟩
      refine ⟨⟨r.val * z.val⟩, ?_⟩
      rw [hmulList₁_cons, hz, hmulLeft_singleton, DiscreteMulHyper.hmul_mk]
  have hsing_term : ∀ (t : DiscreteMulHyper R × List (DiscreteMulHyper R))
      (ts : List (DiscreteMulHyper R × List (DiscreteMulHyper R))),
      ∃ z, gammaTermSet t ts = {z} := by
    intro t ts
    induction ts generalizing t with
    | nil => rcases t with ⟨r, l⟩; exact hsing_list r l
    | cons u us ih =>
      rcases t with ⟨r, l⟩
      rcases hsing_list r l with ⟨z₁, hz₁⟩
      rcases ih u with ⟨z₂, hz₂⟩
      refine ⟨z₁ + z₂, ?_⟩
      rw [gammaTermSet_cons, hz₁, hz₂, Set.singleton_add_singleton]
  rintro t ts ⟨z, hzE, hzI⟩ w hw
  rcases hsing_term t ts with ⟨u, hu⟩
  rw [hu, Set.mem_singleton_iff] at hzE hw
  rwa [hw, ← hzE]

/-- An `n`-absorbing hyperideal (`n : ℕ+`): `Q` is proper and whenever the `(n + 1)`-fold
hyperproduct of `f : Fin (n + 1) → G` lies in `Q`, omitting one factor gives a subset of `Q`. -/
def IsNAbsorbing (Q : Hyperideal G) (n : ℕ+) : Prop :=
  Q.IsProper ∧ ∀ f : Fin (n + 1) → G,
    hmulFin f ⊆ (Q : Set G) →
      ∃ i : Fin (n + 1),
        hmulFin (k := n.natPred) (fun j ↦ f (i.succAbove (j.cast (PNat.natPred_add_one n)))) ⊆
          (Q : Set G)

/-- Definitional unfolding of `IsNAbsorbing`. -/
lemma isNAbsorbing_def (Q : Hyperideal G) (n : ℕ+) :
    IsNAbsorbing Q n =
      (Q.IsProper ∧ ∀ f : Fin (n + 1) → G,
        hmulFin f ⊆ (Q : Set G) →
          ∃ i : Fin (n + 1),
            hmulFin (k := n.natPred)
              (fun j ↦ f (i.succAbove (j.cast (PNat.natPred_add_one n)))) ⊆
              (Q : Set G)) := by rfl

/-- Characterization of `IsNAbsorbing`. -/
@[simp, grind =] lemma isNAbsorbing_iff {Q : Hyperideal G} {n : ℕ+} :
    IsNAbsorbing Q n ↔
      Q.IsProper ∧ ∀ f : Fin (n + 1) → G,
        hmulFin f ⊆ (Q : Set G) →
          ∃ i : Fin (n + 1),
            hmulFin (k := n.natPred)
              (fun j ↦ f (i.succAbove (j.cast (PNat.natPred_add_one n)))) ⊆
              (Q : Set G) :=
  Iff.rfl

end StrongCAndAbsorbing

/-! ### Section 4: `(s,n)`-Closed, Weakly `(s,n)`-Closed, `ω_Q`, and `Ω_Q` -/

section ClosedDefs
variable {G : Type*} [AddCommGroup G] [HyperMul G]

/-- A hyperideal `Q` is `(s, n)`-closed (`s, n : ℕ+`) if it is proper and `a^s ⊆ Q → a^n ⊆ Q` for
all `a : G`. -/
def IsSNClosed (Q : Hyperideal G) (s n : ℕ+) : Prop :=
  Q.IsProper ∧ ∀ a : G, hpow a s ⊆ (Q : Set G) → hpow a n ⊆ (Q : Set G)

/-- Definitional unfolding of `IsSNClosed`. -/
lemma isSNClosed_def (Q : Hyperideal G) (s n : ℕ+) :
    IsSNClosed Q s n =
      (Q.IsProper ∧ ∀ a : G, hpow a s ⊆ (Q : Set G) → hpow a n ⊆ (Q : Set G)) := by rfl

/-- Characterization of `IsSNClosed`. -/
@[simp, grind =] lemma isSNClosed_iff {Q : Hyperideal G} {s n : ℕ+} :
    IsSNClosed Q s n ↔ Q.IsProper ∧ ∀ a : G, hpow a s ⊆ (Q : Set G) → hpow a n ⊆ (Q : Set G) :=
  Iff.rfl

/-- Any proper hyperideal is `(s, s)`-closed. -/
lemma IsProper.isSNClosed_self {Q : Hyperideal G} (hQ : Q.IsProper) (s : ℕ+) :
    IsSNClosed Q s s :=
  ⟨hQ, fun _ ha ↦ ha⟩

/-- The set `C(Q) ⊆ ℕ+ × ℕ+` of pairs `(s, n)` such that `Q` is `(s, n)`-closed. -/
def snClosedSet (Q : Hyperideal G) : Set (ℕ+ × ℕ+) :=
  {p : ℕ+ × ℕ+ | IsSNClosed Q p.1 p.2}

/-- Membership characterization for `snClosedSet`. -/
@[simp, grind =] lemma mem_snClosedSet_iff {Q : Hyperideal G} {p : ℕ+ × ℕ+} :
    p ∈ snClosedSet Q ↔ IsSNClosed Q p.1 p.2 := Iff.rfl

/-- Helper set `{k : ℕ | (∃ hk : 0 < k, IsSNClosed Q s ⟨k, hk⟩) ∨ k = s}` for defining `ω_Q`. -/
private def omegaNatSet (Q : Hyperideal G) (s : ℕ+) : Set ℕ :=
  {k : ℕ | (∃ hk : 0 < k, IsSNClosed Q s ⟨k, hk⟩) ∨ k = s}

private lemma omegaNatSet_nonempty (Q : Hyperideal G) (s : ℕ+) :
    (omegaNatSet Q s).Nonempty :=
  ⟨s, Or.inr rfl⟩

private lemma pos_sInf_omegaNatSet (Q : Hyperideal G) (s : ℕ+) :
    0 < sInf (omegaNatSet Q s) := by
  rcases Nat.sInf_mem (omegaNatSet_nonempty Q s) with ⟨hk, _⟩ | heq
  · exact hk
  · exact heq ▸ s.pos

/-- The minimal exponent `ω_Q(s) = min {n | Q is (s, n)-closed}` (falling back to `s` if `Q` is not
proper so `1 ≤ ω_Q(s) ≤ s` always holds). -/
noncomputable def omega (Q : Hyperideal G) (s : ℕ+) : ℕ+ :=
  ⟨sInf (omegaNatSet Q s), pos_sInf_omegaNatSet Q s⟩

/-- `ω_Q(s) ≤ s` always holds. -/
lemma omega_le_self (Q : Hyperideal G) (s : ℕ+) : omega Q s ≤ s :=
  Nat.sInf_le (Or.inr rfl)

/-- For a proper hyperideal `Q`, `Q` is `(s, ω_Q(s))`-closed. -/
lemma isSNClosed_omega {Q : Hyperideal G} (hQ : Q.IsProper) (s : ℕ+) :
    IsSNClosed Q s (omega Q s) := by
  rcases Nat.sInf_mem (omegaNatSet_nonempty Q s) with ⟨hk, hsn⟩ | heq
  · exact hsn
  · have hEq : omega Q s = s := PNat.eq heq
    rw [hEq]
    exact IsProper.isSNClosed_self hQ s

/-- For a proper hyperideal `Q`, `ω_Q(s) ≤ n` if and only if `IsSNClosed Q s n` (given
monotonicity in `n` via `hmono` or proved in general). -/
lemma omega_le_of_isSNClosed {Q : Hyperideal G} {s n : ℕ+} (h : IsSNClosed Q s n) :
    omega Q s ≤ n :=
  Nat.sInf_le (Or.inl ⟨n.pos, h⟩)

/-- If `n < ω_Q(s)`, then `Q` is not `(s, n)`-closed. -/
lemma not_isSNClosed_of_lt_omega {Q : Hyperideal G} {s n : ℕ+} (hn : n < omega Q s) :
    ¬ IsSNClosed Q s n :=
  fun h ↦ hn.not_ge (omega_le_of_isSNClosed h)

/-- The supremum exponent `Ω_Q(n) = sup {s | Q is (s, n)-closed}` in `ℕ∞`. -/
noncomputable def Omega (Q : Hyperideal G) (n : ℕ+) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ s : ℕ+, m = (s : ℕ∞) ∧ IsSNClosed Q s n}

/-- Definitional unfolding of `Omega`. -/
lemma Omega_def (Q : Hyperideal G) (n : ℕ+) :
    Omega Q n = sSup {m : ℕ∞ | ∃ s : ℕ+, m = (s : ℕ∞) ∧ IsSNClosed Q s n} := by rfl

/-- If `Q` is `(s, n)`-closed, then `(s : ℕ∞) ≤ Ω_Q(n)`. -/
lemma coe_le_Omega_of_isSNClosed {Q : Hyperideal G} {s n : ℕ+} (h : IsSNClosed Q s n) :
    (s : ℕ∞) ≤ Omega Q n :=
  le_sSup ⟨s, rfl, h⟩

/-- For a proper hyperideal `Q`, `(n : ℕ∞) ≤ Ω_Q(n)`. -/
lemma le_Omega_self {Q : Hyperideal G} (hQ : Q.IsProper) (n : ℕ+) : (n : ℕ∞) ≤ Omega Q n :=
  coe_le_Omega_of_isSNClosed (IsProper.isSNClosed_self hQ n)

/-- If `Ω_Q(n) = ⊤` for a proper hyperideal `Q`, then there are arbitrarily large `s : ℕ+` with
`IsSNClosed Q s n`. -/
lemma exists_ge_isSNClosed_of_Omega_eq_top {Q : Hyperideal G} {n : ℕ+} (h : Omega Q n = ⊤)
    (s : ℕ+) : ∃ t : ℕ+, s ≤ t ∧ IsSNClosed Q t n := by
  by_contra hnone
  push Not at hnone
  have hle : Omega Q n ≤ (s : ℕ∞) := by
    rw [Omega_def]
    refine sSup_le ?_
    rintro _ ⟨t, rfl, ht⟩
    by_contra hgt
    push Not at hgt
    have hsle : s ≤ t := Subtype.mk_le_mk.mpr (ENat.natCast_lt_natCast.mp hgt).le
    exact hnone t hsle ht
  rw [h] at hle
  simp at hle

/-- If `Ω_Q(n) < ⊤` and `Q` is proper, then `Ω_Q(n)` is attained by some `t : ℕ+` with
`IsSNClosed Q t n`. -/
lemma exists_eq_Omega_of_lt_top {Q : Hyperideal G} (hQ : Q.IsProper) {n : ℕ+}
    (hlt : Omega Q n < ⊤) : ∃ t : ℕ+, (t : ℕ∞) = Omega Q n ∧ IsSNClosed Q t n := by
  let S : Set ℕ∞ := {m : ℕ∞ | ∃ s : ℕ+, m = (s : ℕ∞) ∧ IsSNClosed Q s n}
  have hne : S.Nonempty := ⟨(n : ℕ∞), n, rfl, IsProper.isSNClosed_self hQ n⟩
  have : Nonempty S := hne.to_subtype
  have hmem : sSup S ∈ S := ENat.sSup_mem_of_nonempty_of_lt_top hlt
  rcases hmem with ⟨t, ht, hcl⟩
  exact ⟨t, ht.symm, hcl⟩

/-- A hyperideal `Q` is weakly `(s, n)`-closed (`s, n : ℕ+`) if it is proper and for all `x : G`,
`0 ∉ x^s` and `x^s ⊆ Q` implies `x^n ⊆ Q`. -/
def IsWeaklySNClosed (Q : Hyperideal G) (s n : ℕ+) : Prop :=
  Q.IsProper ∧ ∀ x : G, (0 : G) ∉ hpow x s → hpow x s ⊆ (Q : Set G) → hpow x n ⊆ (Q : Set G)

/-- Definitional unfolding of `IsWeaklySNClosed`. -/
lemma isWeaklySNClosed_def (Q : Hyperideal G) (s n : ℕ+) :
    IsWeaklySNClosed Q s n =
      (Q.IsProper ∧
        ∀ x : G, (0 : G) ∉ hpow x s → hpow x s ⊆ (Q : Set G) → hpow x n ⊆ (Q : Set G)) := by rfl

/-- Characterization of `IsWeaklySNClosed`. -/
@[simp, grind =] lemma isWeaklySNClosed_iff {Q : Hyperideal G} {s n : ℕ+} :
    IsWeaklySNClosed Q s n ↔
      Q.IsProper ∧ ∀ x : G, (0 : G) ∉ hpow x s → hpow x s ⊆ (Q : Set G) → hpow x n ⊆ (Q : Set G) :=
  Iff.rfl

/-- Every `(s, n)`-closed hyperideal is weakly `(s, n)`-closed. -/
lemma IsSNClosed.isWeaklySNClosed {Q : Hyperideal G} {s n : ℕ+} (h : IsSNClosed Q s n) :
    IsWeaklySNClosed Q s n :=
  ⟨h.1, fun x _ hx ↦ h.2 x hx⟩

/-- An element `x : G` is an `(s, n)`-tough-zero element of `Q` if `0 ∈ x^s` and `x^n ⊈ Q`. -/
def IsSNToughZero (Q : Hyperideal G) (s n : ℕ+) (x : G) : Prop :=
  (0 : G) ∈ hpow x s ∧ ¬ (hpow x n ⊆ (Q : Set G))

/-- Definitional unfolding of `IsSNToughZero`. -/
lemma isSNToughZero_def (Q : Hyperideal G) (s n : ℕ+) (x : G) :
    IsSNToughZero Q s n x = ((0 : G) ∈ hpow x s ∧ ¬ (hpow x n ⊆ (Q : Set G))) := by rfl

/-- Characterization of `IsSNToughZero`. -/
@[simp, grind =] lemma isSNToughZero_iff {Q : Hyperideal G} {s n : ℕ+} {x : G} :
    IsSNToughZero Q s n x ↔ (0 : G) ∈ hpow x s ∧ ¬ (hpow x n ⊆ (Q : Set G)) := Iff.rfl

end ClosedDefs

/-! ### Section 5: Nilpotents, Weak Zero Divisors, Regular Elements, and `i`-Sets -/

section ElementsDefs

/-- The set `Υ` of nilpotent elements of `G`: `{x : G | ∃ t : ℕ+, 0 ∈ x^t}`. -/
def nilpotents (G : Type*) [AddCommGroup G] [HyperMul G] : Set G :=
  {x : G | ∃ t : ℕ+, (0 : G) ∈ hpow x t}

/-- Membership characterization for `nilpotents`. -/
@[simp, grind =] lemma mem_nilpotents_iff {G : Type*} [AddCommGroup G] [HyperMul G] {x : G} :
    x ∈ nilpotents G ↔ ∃ t : ℕ+, (0 : G) ∈ hpow x t := Iff.rfl

/-- An element `a : G` is a weak zero divisor (`a ∈ Z_w(G)`) if `∃ b ≠ 0, 0 ∈ a ∘ b`. -/
def IsWeakZeroDivisor {G : Type*} [Zero G] [HyperMul G] (a : G) : Prop :=
  ∃ b : G, b ≠ 0 ∧ (0 : G) ∈ HyperMul.hmul a b

/-- Characterization of `IsWeakZeroDivisor`. -/
@[simp, grind =] lemma isWeakZeroDivisor_iff {G : Type*} [Zero G] [HyperMul G] {a : G} :
    IsWeakZeroDivisor a ↔ ∃ b : G, b ≠ 0 ∧ (0 : G) ∈ HyperMul.hmul a b := Iff.rfl

/-- The set `Z_w(G)` of all weak zero divisors of `G`. -/
def weakZeroDivisors {G : Type*} [Zero G] [HyperMul G] : Set G :=
  {a : G | IsWeakZeroDivisor a}

/-- Membership characterization for `weakZeroDivisors`. -/
@[simp, grind =] lemma mem_weakZeroDivisors_iff {G : Type*} [Zero G] [HyperMul G] {a : G} :
    a ∈ weakZeroDivisors (G := G) ↔ IsWeakZeroDivisor a := Iff.rfl

/-- An element `a : G` is `(s, n)`-regular if `∃ b : G, a^n ⊆ a^s ∘ b`. -/
def IsSNRegular {G : Type*} [HyperMul G] (a : G) (s n : ℕ+) : Prop :=
  ∃ b : G, hpow a n ⊆ hmulRight (hpow a s) b

/-- Characterization of `IsSNRegular`. -/
@[simp, grind =] lemma isSNRegular_iff {G : Type*} [HyperMul G] {a : G} {s n : ℕ+} :
    IsSNRegular a s n ↔ ∃ b : G, hpow a n ⊆ hmulRight (hpow a s) b := Iff.rfl

/-- An element `a : G` is `(s, n)`-Regular (capital R) if `∃ B : Set G, a^n ⊆ a^s ∘ B`. -/
def IsSNBigRegular {G : Type*} [HyperMul G] (a : G) (s n : ℕ+) : Prop :=
  ∃ B : Set G, hpow a n ⊆ hmulSet (hpow a s) B

/-- Characterization of `IsSNBigRegular`. -/
@[simp, grind =] lemma isSNBigRegular_iff {G : Type*} [HyperMul G] {a : G} {s n : ℕ+} :
    IsSNBigRegular a s n ↔ ∃ B : Set G, hpow a n ⊆ hmulSet (hpow a s) B := Iff.rfl

/-- Every `(s, n)`-regular element is `(s, n)`-Regular (taking `B = {b}`). -/
lemma IsSNRegular.isSNBigRegular {G : Type*} [HyperMul G] {a : G} {s n : ℕ+}
    (h : IsSNRegular a s n) : IsSNBigRegular a s n := by
  rcases h with ⟨b, hb⟩
  exact ⟨{b}, by simpa [hmulSet_singleton_right] using hb⟩

/-- A nonempty finite subset `ξ : Finset G` is an `i`-set if it contains at least one nonzero
element and `∀ x : G, x ∈ ∑ e ∈ ξ, x ∘ e`. -/
def IsISet {G : Type*} [AddCommMonoid G] [HyperMul G] (ξ : Finset G) : Prop :=
  ξ.Nonempty ∧ (∃ e ∈ ξ, e ≠ 0) ∧ ∀ x : G, x ∈ ∑ e ∈ ξ, HyperMul.hmul x e

/-- Characterization of `IsISet`. -/
@[simp, grind =] lemma isISet_iff {G : Type*} [AddCommMonoid G] [HyperMul G] {ξ : Finset G} :
    IsISet ξ ↔ ξ.Nonempty ∧ (∃ e ∈ ξ, e ≠ 0) ∧ ∀ x : G, x ∈ ∑ e ∈ ξ, HyperMul.hmul x e :=
  Iff.rfl

/-- `G` has an `i`-set (`HasISet G`). -/
def HasISet (G : Type*) [AddCommGroup G] [HyperMul G] : Prop := ∃ ξ : Finset G, IsISet ξ

/-- Definitional unfolding of `HasISet`. -/
lemma hasISet_def (G : Type*) [AddCommGroup G] [HyperMul G] :
    HasISet G = (∃ ξ : Finset G, IsISet ξ) := by rfl

/-- Characterization of `HasISet`. -/
@[simp, grind =] lemma hasISet_iff {G : Type*} [AddCommGroup G] [HyperMul G] :
    HasISet G ↔ ∃ ξ : Finset G, IsISet ξ := Iff.rfl

/-- Any hyperring possessing an `i`-set is nontrivial. -/
lemma HasISet.nontrivial {G : Type*} [AddCommGroup G] [HyperMul G] (h : HasISet G) :
    Nontrivial G := by
  rcases h with ⟨_, _, ⟨e, _, he0⟩, _⟩
  exact ⟨⟨e, 0, he0⟩⟩

/-- In a commutative hyperring with weak identity `1`, if `1 ≠ 0` then `{1}` is an `i`-set. -/
lemma isISet_singleton_one {G : Type*} [AddCommMonoid G] [HyperMul G] [One G]
    [IsHyperringIdentity G] (h1 : (1 : G) ≠ 0) : IsISet ({1} : Finset G) :=
  ⟨Finset.singleton_nonempty 1, ⟨1, Finset.mem_singleton_self 1, h1⟩, fun x ↦ by
    simpa using IsHyperringIdentity.mem_hmul_one x⟩

end ElementsDefs

/-! ### Section 6: Binomial `gammaTermSet` Expansion and Strong-Distributivity Helpers -/

section Helpers
variable {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]

private lemma gammaTermSet_nonempty (t : G × List G) (ts : List (G × List G)) :
    (gammaTermSet t ts).Nonempty := by
  induction ts generalizing t with
  | nil => rcases t with ⟨r, l⟩; exact hmulList₁_nonempty r l
  | cons u us ih =>
    rcases t with ⟨r, l⟩
    obtain ⟨a, ha⟩ := hmulList₁_nonempty r l
    obtain ⟨b, hb⟩ := ih u
    exact ⟨a + b, Set.add_mem_add ha hb⟩

private lemma hmulRight_gammaTermSet_subset (t : G × List G) (ts : List (G × List G)) (c : G) :
    hmulRight (gammaTermSet t ts) c ⊆
      gammaTermSet (t.1, t.2 ++ [c]) (ts.map fun p ↦ (p.1, p.2 ++ [c])) := by
  induction ts generalizing t with
  | nil =>
    intro y hy
    rcases t with ⟨r, l⟩
    rw [gammaTermSet_nil] at hy
    have heq : hmulList₁ r (l ++ [c]) = hmulRight (hmulList₁ r l) c := by
      simpa [hmulList₁_nil, hmulSet_singleton_right] using (hmulSet_hmulList₁ r c l []).symm
    rw [List.map_nil, gammaTermSet_nil, heq]
    exact hy
  | cons q qs ihq =>
    intro y hy
    rcases t with ⟨r, l⟩
    rw [gammaTermSet_cons] at hy
    rcases MultiplicativeHyperring.hmulRight_add_subset _ _ c hy with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    have ha₁' : a₁ ∈ hmulList₁ r (l ++ [c]) := by
      have heq : hmulList₁ r (l ++ [c]) = hmulRight (hmulList₁ r l) c := by
        simpa [hmulList₁_nil, hmulSet_singleton_right] using (hmulSet_hmulList₁ r c l []).symm
      rw [heq]
      exact ha₁
    rw [List.map_cons, gammaTermSet_cons]
    exact Set.add_mem_add ha₁' (ihq q ha₂)

private lemma hpow_add_subset_add_list {Q : Hyperideal G} {a : G} (ha : a ∈ Q) (x : G) (n : ℕ+) :
    ∃ (t : G × List G) (ts : List (G × List G)),
      (hmulList₁ t.1 t.2 ⊆ (Q : Set G)) ∧
      (∀ p ∈ ts, hmulList₁ p.1 p.2 ⊆ (Q : Set G)) ∧
      hpow (x + a) n ⊆ hpow x n + gammaTermSet t ts := by
  induction n using PNat.recOn with
  | one =>
    refine ⟨(a, []), [], ?_, fun _ h ↦ absurd h (by simp), ?_⟩
    · simpa [Set.singleton_subset_iff] using ha
    · simp
  | succ n ih =>
    rcases ih with ⟨t, ts, htQ, htsQ, hsub⟩
    let p1 : G × List G := (x, List.replicate n.natPred x ++ [a])
    let p2 : G × List G := (t.1, t.2 ++ [x])
    let ps2 : List (G × List G) := ts.map fun p ↦ (p.1, p.2 ++ [x])
    let p3 : G × List G := (t.1, t.2 ++ [a])
    let ps3 : List (G × List G) := ts.map fun p ↦ (p.1, p.2 ++ [a])
    have hp1Q : hmulList₁ p1.1 p1.2 ⊆ (Q : Set G) := by
      have heq : hmulList₁ p1.1 p1.2 = hmulRight (hpow x n) a := by
        dsimp only [p1]
        have hl : hmulList₁ x (List.replicate n.natPred x ++ [a]) =
            hmulSet (hmulList₁ x (List.replicate n.natPred x)) (hmulList₁ a []) := by
          simpa [hmulList₁_nil] using (hmulSet_hmulList₁ x a (List.replicate n.natPred x) []).symm
        rw [hl, ← hmulPowSucc_eq_hmulList₁, ← hpow_def, hmulList₁_nil, hmulSet_singleton_right]
      rw [heq]
      rintro z hz
      rcases mem_hmulRight_iff.mp hz with ⟨u, _, hza⟩
      exact Q.hmul_subset_left u ha hza
    have hmul_tail : ∀ {r : G} {l : List G} (c : G),
        hmulList₁ r l ⊆ (Q : Set G) → hmulList₁ r (l ++ [c]) ⊆ (Q : Set G) := by
      intro r l c hsub_rl z hz
      have heq : hmulList₁ r (l ++ [c]) = hmulRight (hmulList₁ r l) c := by
        simpa [hmulList₁_nil, hmulSet_singleton_right] using (hmulSet_hmulList₁ r c l []).symm
      rw [heq, mem_hmulRight_iff] at hz
      rcases hz with ⟨u, hu, hzc⟩
      exact Q.hmul_subset_right (hsub_rl hu) c hzc
    have hp2Q : hmulList₁ p2.1 p2.2 ⊆ (Q : Set G) := hmul_tail x htQ
    have hps2Q : ∀ q ∈ ps2, hmulList₁ q.1 q.2 ⊆ (Q : Set G) := by
      rintro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hmul_tail x (htsQ p hp)
    have hp3Q : hmulList₁ p3.1 p3.2 ⊆ (Q : Set G) := hmul_tail a htQ
    have hps3Q : ∀ q ∈ ps3, hmulList₁ q.1 q.2 ⊆ (Q : Set G) := by
      rintro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hmul_tail a (htsQ p hp)
    refine ⟨p1, p2 :: (ps2 ++ p3 :: ps3), hp1Q, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | hmem
      · exact hp2Q
      · rcases hmem with h2 | rfl | h3
        · exact hps2Q q h2
        · exact hp3Q
        · exact hps3Q q h3
    · have hterm_eq : gammaTermSet p1 (p2 :: (ps2 ++ p3 :: ps3)) =
          hmulList₁ p1.1 p1.2 + (gammaTermSet p2 ps2 + gammaTermSet p3 ps3) := by
        have hA : gammaTermSet p2 ps2 + gammaTermSet p3 ps3 =
            gammaTermSet p2 (ps2 ++ p3 :: ps3) := gammaTermSet_add p2 p3 ps2 ps3
        rw [hA]
        rfl
      rw [hterm_eq]
      intro z hz
      rw [hpow_add_one, mem_hmulRight_iff] at hz
      rcases hz with ⟨w, hw, hzw⟩
      rcases Set.mem_add.mp (hsub hw) with ⟨u, hu, v, hv, rfl⟩
      rcases MultiplicativeHyperring.add_hmul_subset (x + a) u v hzw with
        ⟨s₁, hs₁, s₂, hs₂, rfl⟩
      rcases MultiplicativeHyperring.hmul_add_subset u x a hs₁ with
        ⟨s₁₁, hs₁₁, s₁₂, hs₁₂, rfl⟩
      rcases MultiplicativeHyperring.hmul_add_subset v x a hs₂ with
        ⟨s₂₁, hs₂₁, s₂₂, hs₂₂, rfl⟩
      have hu1 : s₁₁ ∈ hpow x (n + 1) := by
        rw [hpow_add_one]
        exact mem_hmulRight_iff.mpr ⟨u, hu, hs₁₁⟩
      have hs12_E1 : s₁₂ ∈ hmulList₁ p1.1 p1.2 := by
        have heq : hmulList₁ p1.1 p1.2 = hmulRight (hpow x n) a := by
          dsimp only [p1]
          have hl : hmulList₁ x (List.replicate n.natPred x ++ [a]) =
              hmulSet (hmulList₁ x (List.replicate n.natPred x)) (hmulList₁ a []) := by
            simpa [hmulList₁_nil] using
              (hmulSet_hmulList₁ x a (List.replicate n.natPred x) []).symm
          rw [hl, ← hmulPowSucc_eq_hmulList₁, ← hpow_def, hmulList₁_nil, hmulSet_singleton_right]
        rw [heq]
        exact mem_hmulRight_iff.mpr ⟨u, hu, hs₁₂⟩
      have hs21_E2 : s₂₁ ∈ gammaTermSet p2 ps2 :=
        hmulRight_gammaTermSet_subset t ts x (mem_hmulRight_iff.mpr ⟨v, hv, hs₂₁⟩)
      have hs22_E3 : s₂₂ ∈ gammaTermSet p3 ps3 :=
        hmulRight_gammaTermSet_subset t ts a (mem_hmulRight_iff.mpr ⟨v, hv, hs₂₂⟩)
      refine ⟨s₁₁, hu1, s₁₂ + (s₂₁ + s₂₂), ?_, ?_⟩
      · exact Set.add_mem_add hs12_E1 (Set.add_mem_add hs21_E2 hs22_E3)
      · exact (add_assoc s₁₁ s₁₂ _).symm

private lemma gammaTermSet_subset_hyperideal {Q : Hyperideal G} {t : G × List G}
    {ts : List (G × List G)} (ht : hmulList₁ t.1 t.2 ⊆ (Q : Set G))
    (hts : ∀ p ∈ ts, hmulList₁ p.1 p.2 ⊆ (Q : Set G)) :
    gammaTermSet t ts ⊆ (Q : Set G) := by
  induction ts generalizing t with
  | nil => exact ht
  | cons u us ih =>
    rw [gammaTermSet_cons]
    rintro z ⟨a, ha, b, hb, rfl⟩
    exact Q.add_mem (ht ha) (ih (hts u (by simp)) (fun p hp ↦ hts p (by simp [hp])) hb)

/-- Binomial-style containment for `(x + a)^n`: there exists a sum-of-products set `E ∈ 𝔘`
(`gammaTermSet t ts`) contained in any hyperideal `Q` containing `a` such that
`(x + a)^n ⊆ x^n + E`, and `E` is nonempty. -/
theorem hpow_add_subset_add_gammaTermSet {Q : Hyperideal G} {a : G} (ha : a ∈ Q) (x : G) (n : ℕ+) :
    ∃ (t : G × List G) (ts : List (G × List G)),
      (gammaTermSet t ts).Nonempty ∧
      gammaTermSet t ts ⊆ (Q : Set G) ∧
      hpow (x + a) n ⊆ hpow x n + gammaTermSet t ts := by
  obtain ⟨t, ts, ht, hts, hsub⟩ := hpow_add_subset_add_list ha x n
  exact ⟨t, ts, gammaTermSet_nonempty t ts, gammaTermSet_subset_hyperideal ht hts, hsub⟩

/-- Combining `hpow x n` with `gammaTermSet t ts` as a single `gammaTermSet`. -/
lemma hpow_add_gammaTermSet_eq (x : G) (n : ℕ+) (t : G × List G) (ts : List (G × List G)) :
    hpow x n + gammaTermSet t ts =
      gammaTermSet (x, List.replicate n.natPred x) (t :: ts) := by
  rw [hpow_eq_hmulList₁, ← gammaTermSet_nil x (List.replicate n.natPred x), gammaTermSet_add,
    List.nil_append]

/-- Under strong distributivity and zero absorption, every binary hyperproduct `a ∘ b` is a
subsingleton (hence a singleton). -/
lemma hmul_subsingleton_of_isStrongDistributive [IsStrongDistributive G] [HyperringZeroAbsorb G]
    (a b : G) : (HyperMul.hmul a b).Subsingleton := by
  intro u hu v hv
  have huv : u - v ∈ HyperMul.hmul a (b + (-b)) := by
    rw [IsStrongDistributive.hmul_add a b (-b)]
    refine ⟨u, hu, -v, ?_, (sub_eq_add_neg u v).symm⟩
    rw [MultiplicativeHyperring.hmul_neg]
    exact ⟨v, hv, rfl⟩
  rw [add_neg_cancel, HyperringZeroAbsorb.hmul_zero, Set.mem_singleton_iff] at huv
  exact sub_eq_zero.mp huv

/-- Under strong distributivity and zero absorption, every positive hyperpower `hpow a s` is a
subsingleton (hence a singleton). -/
lemma hpow_subsingleton_of_isStrongDistributive [IsStrongDistributive G] [HyperringZeroAbsorb G]
    (a : G) (s : ℕ+) : (hpow a s).Subsingleton := by
  induction s using PNat.recOn with
  | one =>
    rw [hpow_one]
    exact Set.subsingleton_singleton
  | succ s ih =>
    rw [hpow_add_one]
    intro u hu v hv
    rcases mem_hmulRight_iff.mp hu with ⟨u', hu', huu'⟩
    rcases mem_hmulRight_iff.mp hv with ⟨v', hv', hvv'⟩
    rcases ih hu' hv' with rfl
    exact hmul_subsingleton_of_isStrongDistributive u' a huu' hvv'

/-- In any strongly distributive commutative multiplicative hyperring, `a ∘ 0 = 0 ∘ 0` for all
`a : G`. -/
lemma hmul_zero_eq_zero_hmul_zero [IsStrongDistributive G] (a : G) :
    HyperMul.hmul a (0 : G) = HyperMul.hmul (0 : G) (0 : G) := by
  have hcoset : ∀ x y u : G, u ∈ HyperMul.hmul x y →
      HyperMul.hmul x y = {z : G | z - u ∈ HyperMul.hmul x (0 : G)} := by
    intro x y u hu
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      rw [← add_neg_cancel y, IsStrongDistributive.hmul_add x y (-y),
        MultiplicativeHyperring.hmul_neg]
      exact ⟨z, hz, -u, ⟨u, hu, rfl⟩, (sub_eq_add_neg z u).symm⟩
    · intro hadd_mem
      have hadd :
          u + (z - u) ∈ Set.image2 (· + ·) (HyperMul.hmul x y) (HyperMul.hmul x (0 : G)) :=
        Set.add_mem_add hu hadd_mem
      rw [← IsStrongDistributive.hmul_add x y 0, add_zero] at hadd
      simpa [add_sub_cancel] using hadd
  obtain ⟨u, hu⟩ := MultiplicativeHyperring.hmul_nonempty a (0 : G)
  have hu' : u ∈ HyperMul.hmul (0 : G) a := by rwa [CommMultiplicativeHyperring.hmul_comm]
  have h1 := hcoset a 0 u hu
  have h2 := hcoset 0 a u hu'
  rw [CommMultiplicativeHyperring.hmul_comm 0 a] at h2
  have heq : {z : G | z - u ∈ HyperMul.hmul a 0} = {z : G | z - u ∈ HyperMul.hmul 0 0} := by
    rw [← h1, h2]
  ext w
  have hw := Set.ext_iff.mp heq (w + u)
  simpa [add_sub_cancel_right] using hw

end Helpers

section ZeroMulIdeal

/-- In a strongly distributive commutative multiplicative hyperring, `0 ∘ 0` is a
hyperideal `I₀`. -/
def zeroMulIdeal (G : Type*) [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] :
    Hyperideal G where
  carrier := HyperMul.hmul (0 : G) (0 : G)
  zero_mem' := by
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty (0 : G) (0 : G)
    have hneg : -z ∈ HyperMul.hmul (0 : G) (-0) := by
      rw [MultiplicativeHyperring.hmul_neg]
      exact ⟨z, hz, rfl⟩
    rw [neg_zero] at hneg
    have h0 :
        z + (-z) ∈ Set.image2 (· + ·) (HyperMul.hmul (0 : G) 0) (HyperMul.hmul (0 : G) 0) :=
      Set.add_mem_add hz hneg
    rw [← IsStrongDistributive.hmul_add 0 0 0, add_zero] at h0
    simpa using h0
  add_mem' := by
    intro a b ha hb
    have h0 :
        a + b ∈ Set.image2 (· + ·) (HyperMul.hmul (0 : G) 0) (HyperMul.hmul (0 : G) 0) :=
      Set.add_mem_add ha hb
    rw [← IsStrongDistributive.hmul_add 0 0 0, add_zero] at h0
    exact h0
  neg_mem' := by
    intro a ha
    have hneg : -a ∈ Neg.neg '' HyperMul.hmul (0 : G) 0 := ⟨a, ha, rfl⟩
    rwa [← MultiplicativeHyperring.hmul_neg, neg_zero] at hneg
  hmul_mem_left' := by
    intro r x hx z hzr
    have hz' : z ∈ hmulLeft r (HyperMul.hmul (0 : G) 0) := mem_hmulLeft_iff.mpr ⟨x, hx, hzr⟩
    rw [hmulLeft_def, ← MultiplicativeHyperring.hmul_assoc, ← hmulRight_def,
      mem_hmulRight_iff] at hz'
    rcases hz' with ⟨u, _, hzu⟩
    rwa [hmul_zero_eq_zero_hmul_zero u] at hzu
  hmul_mem_right' := by
    intro r x hx z hzr
    rw [CommMultiplicativeHyperring.hmul_comm] at hzr
    have hz' : z ∈ hmulLeft r (HyperMul.hmul (0 : G) 0) := mem_hmulLeft_iff.mpr ⟨x, hx, hzr⟩
    rw [hmulLeft_def, ← MultiplicativeHyperring.hmul_assoc, ← hmulRight_def,
      mem_hmulRight_iff] at hz'
    rcases hz' with ⟨u, _, hzu⟩
    rwa [hmul_zero_eq_zero_hmul_zero u] at hzu

variable {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]

/-- Membership characterization for `zeroMulIdeal`. -/
@[simp, grind =] lemma mem_zeroMulIdeal_iff [IsStrongDistributive G] {x : G} :
    x ∈ zeroMulIdeal G ↔ x ∈ HyperMul.hmul (0 : G) 0 := by rfl

/-- Every hyperideal `Q` of a strongly distributive commutative multiplicative hyperring contains
`zeroMulIdeal G`. -/
lemma zeroMulIdeal_le [IsStrongDistributive G] (Q : Hyperideal G) : zeroMulIdeal G ≤ Q :=
  fun _ hz ↦ Q.hmul_subset_left 0 Q.zero_mem hz

/-- In a strongly distributive commutative multiplicative hyperring, any two elements of `a ∘ b`
differ by an element of `zeroMulIdeal G`. -/
lemma sub_mem_zeroMulIdeal_of_mem_hmul [IsStrongDistributive G] {a b u v : G}
    (hu : u ∈ HyperMul.hmul a b) (hv : v ∈ HyperMul.hmul a b) : u - v ∈ zeroMulIdeal G := by
  rw [mem_zeroMulIdeal_iff, ← hmul_zero_eq_zero_hmul_zero a, ← add_neg_cancel b,
    IsStrongDistributive.hmul_add a b (-b), MultiplicativeHyperring.hmul_neg]
  exact ⟨u, hu, -v, ⟨v, hv, rfl⟩, (sub_eq_add_neg u v).symm⟩

/-- In a strongly distributive commutative multiplicative hyperring, any two elements of `hpow a s`
differ by an element of `zeroMulIdeal G`. -/
lemma sub_mem_zeroMulIdeal_of_mem_hpow [IsStrongDistributive G] {a u v : G} {s : ℕ+}
    (hu : u ∈ hpow a s) (hv : v ∈ hpow a s) : u - v ∈ zeroMulIdeal G := by
  induction s using PNat.recOn generalizing u v with
  | one =>
    rw [hpow_one, Set.mem_singleton_iff] at hu hv
    rw [hu, hv, sub_self]
    exact (zeroMulIdeal G).zero_mem
  | succ s ih =>
    rw [hpow_add_one, mem_hmulRight_iff] at hu hv
    rcases hu with ⟨u', hu', huu'⟩
    rcases hv with ⟨v', hv', hvv'⟩
    have hdiff : u' - v' ∈ zeroMulIdeal G := ih hu' hv'
    obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty v' a
    have huv_w : u - w ∈ zeroMulIdeal G := by
      have hu_add : u ∈ HyperMul.hmul (v' + (u' - v')) a := by
        simpa [add_sub_cancel] using huu'
      rcases MultiplicativeHyperring.add_hmul_subset a v' (u' - v') hu_add with
        ⟨s₁, hs₁, s₂, hs₂, rfl⟩
      have h1 : s₁ - w ∈ zeroMulIdeal G := sub_mem_zeroMulIdeal_of_mem_hmul hs₁ hw
      have h2 : s₂ ∈ zeroMulIdeal G := (zeroMulIdeal G).hmul_subset_right hdiff a hs₂
      simpa [add_sub_right_comm] using (zeroMulIdeal G).add_mem h1 h2
    have hwv : w - v ∈ zeroMulIdeal G := sub_mem_zeroMulIdeal_of_mem_hmul hw hvv'
    simpa using (zeroMulIdeal G).add_mem huv_w hwv

end ZeroMulIdeal

end Papers.arxiv_2305_13502

end
