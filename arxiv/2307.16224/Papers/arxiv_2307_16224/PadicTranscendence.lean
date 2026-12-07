module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev, "On
   Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups", arXiv:2307.16224v1,
   https://arxiv.org/abs/2307.16224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.BurnsideRing.MappingTelescope
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Papers.arxiv_2307_16224.BaerType

import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Rank-One Rational Subgroups of Prescribed Baer Type and $p$-Adic Transcendence

This module constructs the canonical rank-$1$ torsion-free abelian group `ratTypeSubgroup χ`
for any Baer characteristic sequence $\chi$ and proves the existence of countable algebraically
independent sequences of $p$-adic integers over $\mathbb{Q}$:

1. **Rank-one groups of arbitrary Baer type**: `ratTypeSubgroup χ ≤ ℚ` has $p$-height $\chi(p)$
   at $1$, is homogeneous of type $[\chi]$, has rational rank $1$, and is si-simple (yielding
   Subsection 2.2 (2) of Chekhlov and Danchev, `arXiv:2307.16224v1`, via Baer's rank-$1$
   classification). In fact, every nontrivial additive subgroup of $\mathbb{Q}$ is si-simple.
2. **Countable algebraically independent sequences in $\mathbb{Z}_p$**: combining the
   uncountability of $\mathbb{Q}_p$ (from `PadicInt.not_countable`) with countability of
   algebraic closures of countable subfields over $\mathbb{Q}$, any transcendence basis of
   $\mathbb{Q}_p / \mathbb{Q}$ is uncountable, yielding an algebraically independent sequence
   $\pi : \mathbb{N} \to \mathbb{Z}_p$ over $\mathbb{Q}$.

## Main declarations

- `ratTypeSubgroup`, `one_mem_ratTypeSubgroup`, `pHeight_one_ratTypeSubgroup`: canonical
  rank-$1$ subgroup of $\mathbb{Q}$ realizing any characteristic sequence $\chi$.
- `isHomogeneous_ratTypeSubgroup`, `baerType_ratTypeSubgroup_eq`,
  `isSISimple_ratTypeSubgroup`, `exists_isSISimple_isHomogeneous_of_type`,
  `ratRank_ratTypeSubgroup`: homogeneity, si-simplicity, and rank-$1$ realization of Subsection
  2.2 (2).
- `not_countable_padic`, `countable_padic_of_isAlgebraic_adjoin`,
  `exists_seq_padicInt_algebraicIndependent`: uncountability of $\mathbb{Q}_p$ and existence of
  an algebraically independent sequence in $\mathbb{Z}_p$ over $\mathbb{Q}$.

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Subsection 2.2 (2) (`main.tex:657`): `exists_isSISimple_isHomogeneous_of_type`,
    `ratTypeSubgroup`, `isHomogeneous_ratTypeSubgroup`, `isSISimple_ratTypeSubgroup`
  - Subsection 2.1, Examples (`main.tex:453`, `\cite[Example~5 from \S88]{F1}`):
    `exists_seq_padicInt_algebraicIndependent` (used in `FuchsMatrixGroups.lean`)

## Formalization Notes

None.
-/

open scoped TensorProduct

public section

namespace Papers.arxiv_2307_16224

section RankOneRatSubgroups

/-- Helper lemma: if `p^k ∣ lcm a b` for prime `p` and nonzero `a, b`, then `p^k ∣ a` or
`p^k ∣ b`. -/
private lemma prime_pow_dvd_or_of_dvd_lcm {p k a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : p ^ k ∣ Nat.lcm a b) : p ^ k ∣ a ∨ p ^ k ∣ b := by
  have hk : k ≤ (Nat.lcm a b).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb)).mp h
  rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply] at hk
  rcases le_sup_iff.mp hk with hka | hkb
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization ha).mpr hka)
  · exact Or.inr ((hp.pow_dvd_iff_le_factorization hb).mpr hkb)

private lemma rat_mul_den (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  conv_lhs => arg 1; rw [← Rat.num_div_den q]
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]

/-- The canonical rank-$1$ additive subgroup of $\mathbb{Q}$ with $p$-height sequence $\chi$ at
$1$, consisting of all rationals $q \in \mathbb{Q}$ whose reduced denominator is not divisible by
$p^{\chi(p) + 1}$ whenever $\chi(p) < \infty$. -/
def ratTypeSubgroup (χ : CharacteristicSeq) : AddSubgroup ℚ where
  carrier := {q : ℚ | ∀ p : Nat.Primes, χ p ≠ ⊤ → ¬ (p.1 ^ ((χ p).toNat + 1) ∣ q.den)}
  zero_mem' p _ hd := by
    rw [Rat.zero_den, Nat.dvd_one, Nat.pow_eq_one] at hd
    rcases hd with h1 | h0
    · exact p.2.ne_one h1
    · exact Nat.succ_ne_zero _ h0
  add_mem' {q₁ q₂} h₁ h₂ p hp hd := by
    have hden_dvd : (q₁ + q₂).den ∣ Nat.lcm q₁.den q₂.den := Rat.add_den_dvd_lcm q₁ q₂
    rcases prime_pow_dvd_or_of_dvd_lcm p.2 q₁.den_nz q₂.den_nz (hd.trans hden_dvd) with
      h1d | h2d
    · exact h₁ p hp h1d
    · exact h₂ p hp h2d
  neg_mem' {q} hq p hp hd := by
    rw [Rat.neg_den] at hd
    exact hq p hp hd

/-- Definitional formula for the underlying set of `ratTypeSubgroup χ`. -/
theorem ratTypeSubgroup_def (χ : CharacteristicSeq) :
    (ratTypeSubgroup χ : Set ℚ) =
      {q : ℚ | ∀ p : Nat.Primes, χ p ≠ ⊤ → ¬ (p.1 ^ ((χ p).toNat + 1) ∣ q.den)} := by
  rfl

/-- Membership characterization for `ratTypeSubgroup χ`. -/
@[simp, grind =]
theorem mem_ratTypeSubgroup_iff (χ : CharacteristicSeq) (q : ℚ) :
    q ∈ ratTypeSubgroup χ ↔
      ∀ p : Nat.Primes, χ p ≠ ⊤ → ¬ (p.1 ^ ((χ p).toNat + 1) ∣ q.den) := by
  rfl

/-- The rational number `1` always belongs to `ratTypeSubgroup χ`. -/
theorem one_mem_ratTypeSubgroup (χ : CharacteristicSeq) : (1 : ℚ) ∈ ratTypeSubgroup χ := by
  rw [mem_ratTypeSubgroup_iff]
  intro p _ hd
  rw [Rat.den_one, Nat.dvd_one, Nat.pow_eq_one] at hd
  rcases hd with h1 | h0
  · exact p.2.ne_one h1
  · exact Nat.succ_ne_zero _ h0

/-- Every integer belongs to `ratTypeSubgroup χ`. -/
theorem intCast_mem_ratTypeSubgroup (χ : CharacteristicSeq) (z : ℤ) :
    (z : ℚ) ∈ ratTypeSubgroup χ := by
  simpa only [zsmul_one] using (ratTypeSubgroup χ).zsmul_mem (one_mem_ratTypeSubgroup χ) z

/-- `ratTypeSubgroup χ` is a nontrivial additive group. -/
instance instNontrivialRatTypeSubgroup (χ : CharacteristicSeq) :
    Nontrivial (ratTypeSubgroup χ) :=
  ⟨⟨⟨1, one_mem_ratTypeSubgroup χ⟩, 0, by simp [Subtype.ext_iff]⟩⟩

private lemma inv_prime_pow_den {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p : ℚ) ^ k)⁻¹.den = p ^ k := by
  have h1 : ((p : ℚ) ^ k)⁻¹ = ((1 : ℤ) : ℚ) / (((p ^ k : ℕ) : ℤ) : ℚ) := by
    simp [one_div]
  rw [h1]
  have hb0 : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hcop : Nat.Coprime (1 : ℤ).natAbs ((p ^ k : ℕ) : ℤ).natAbs := by simp
  have hd : (((((1 : ℤ) : ℚ) / (((p ^ k : ℕ) : ℤ) : ℚ)).den : ℤ)) =
      (((p ^ k : ℕ) : ℤ).natAbs : ℤ) := by
    exact_mod_cast Rat.den_div_eq_of_coprime hb0 hcop
  exact_mod_cast hd

private lemma inv_prime_pow_mem_ratTypeSubgroup_iff (χ : CharacteristicSeq) (p : Nat.Primes)
    (k : ℕ) :
    ((p.1 : ℚ) ^ k)⁻¹ ∈ ratTypeSubgroup χ ↔ (k : ℕ∞) ≤ χ p := by
  rw [mem_ratTypeSubgroup_iff]
  have hden : ((p.1 : ℚ) ^ k)⁻¹.den = p.1 ^ k := inv_prime_pow_den p.2 k
  constructor
  · intro h
    by_cases htop : χ p = ⊤
    · rw [htop]; exact le_top
    · have hnd := h p htop
      rw [hden, Nat.pow_dvd_pow_iff_le_right p.2.one_lt, not_le] at hnd
      have hle : k ≤ (χ p).toNat := Nat.lt_succ_iff.mp hnd
      rw [← ENat.natCast_toNat htop]
      exact Nat.cast_le.mpr hle
  · intro hk q hq hd
    rw [hden] at hd
    have hqp : q = p := by
      have hd1 : q.1 ∣ p.1 ^ k := (dvd_pow_self q.1 (Nat.succ_ne_zero _)).trans hd
      have hd2 : q.1 ∣ p.1 := q.2.dvd_of_dvd_pow hd1
      exact Subtype.ext ((Nat.dvd_prime p.2).mp hd2 |>.resolve_left q.2.ne_one)
    subst hqp
    rw [Nat.pow_dvd_pow_iff_le_right q.2.one_lt] at hd
    rw [← ENat.natCast_toNat hq, Nat.cast_le] at hk
    omega

/-- In `ratTypeSubgroup χ`, the $p$-height of `1` equals `χ p` for every prime `p`. -/
theorem pHeight_one_ratTypeSubgroup (χ : CharacteristicSeq) (p : Nat.Primes) :
    pHeight (ratTypeSubgroup χ) p.1 ⟨1, one_mem_ratTypeSubgroup χ⟩ = χ p := by
  refine le_antisymm ?_ ?_
  · refine sSup_le fun n hn ↦ ?_
    rcases n with _ | n
    · by_contra hno
      have htop : χ p ≠ ⊤ := fun h ↦ hno (h ▸ le_rfl)
      let k := (χ p).toNat + 1
      rcases hn k le_top with ⟨g, hg⟩
      have hval : (g : ℚ) = ((p.1 : ℚ) ^ k)⁻¹ := by
        have hg' : ((p.1 : ℚ) ^ k) * (g : ℚ) = 1 := by
          simpa [nsmul_eq_mul] using congrArg Subtype.val hg
        exact eq_inv_of_mul_eq_one_right hg'
      have hmem : ((p.1 : ℚ) ^ k)⁻¹ ∈ ratTypeSubgroup χ := hval ▸ g.2
      have hle := (inv_prime_pow_mem_ratTypeSubgroup_iff χ p k).mp hmem
      rw [← ENat.natCast_toNat htop, Nat.cast_le] at hle
      omega
    · rcases hn n le_rfl with ⟨g, hg⟩
      have hval : (g : ℚ) = ((p.1 : ℚ) ^ n)⁻¹ := by
        have hg' : ((p.1 : ℚ) ^ n) * (g : ℚ) = 1 := by
          simpa [nsmul_eq_mul] using congrArg Subtype.val hg
        exact eq_inv_of_mul_eq_one_right hg'
      exact (inv_prime_pow_mem_ratTypeSubgroup_iff χ p n).mp (hval ▸ g.2)
  · rcases eq_or_ne (χ p) ⊤ with htop | hfin
    · rw [htop, top_le_iff, pHeight_eq_top_iff]
      intro k
      have hk : ((p.1 : ℚ) ^ k)⁻¹ ∈ ratTypeSubgroup χ :=
        (inv_prime_pow_mem_ratTypeSubgroup_iff χ p k).mpr (htop ▸ le_top)
      refine ⟨⟨((p.1 : ℚ) ^ k)⁻¹, hk⟩, Subtype.ext ?_⟩
      have hpk0 : (p.1 : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr p.2.ne_zero)
      simp [nsmul_eq_mul, mul_inv_cancel₀ hpk0]
    · rw [← ENat.natCast_toNat hfin, coe_le_pHeight_iff]
      have hk : ((p.1 : ℚ) ^ (χ p).toNat)⁻¹ ∈ ratTypeSubgroup χ :=
        (inv_prime_pow_mem_ratTypeSubgroup_iff χ p (χ p).toNat).mpr
          (by rw [ENat.natCast_toNat hfin])
      refine ⟨⟨((p.1 : ℚ) ^ (χ p).toNat)⁻¹, hk⟩, Subtype.ext ?_⟩
      have hpk0 : (p.1 : ℚ) ^ (χ p).toNat ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)
      simp [nsmul_eq_mul, mul_inv_cancel₀ hpk0]

/-- In any additive subgroup $G \le \mathbb{Q}$ containing $1$, every non-zero element has the
same Baer type as $1$. -/
theorem baerType_eq_baerType_one_of_addSubgroup_rat {G : AddSubgroup ℚ} (h1 : (1 : ℚ) ∈ G)
    {x : G} (hx : x ≠ 0) :
    baerType G x = baerType G ⟨1, h1⟩ := by
  have hx0 : (x : ℚ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hnum0 : (x : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr hx0
  have hnat0 : (x : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum0
  have hden0 : (x : ℚ).den ≠ 0 := (x : ℚ).den_nz
  have hmul : ((x : ℚ).den : ℕ) • x = ((x : ℚ).num) • (⟨1, h1⟩ : G) := by
    ext
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, nsmul_eq_mul, zsmul_eq_mul,
      mul_one]
    rw [mul_comm, rat_mul_den]
  have h1' : baerType G (((x : ℚ).den : ℕ) • x) = baerType G x := baerType_nsmul hden0 x
  have h2' : baerType G (((x : ℚ).num) • (⟨1, h1⟩ : G)) = baerType G (⟨1, h1⟩ : G) := by
    rcases Int.natAbs_eq (x : ℚ).num with hpos | hneg
    · rw [hpos, natCast_zsmul]
      exact baerType_nsmul hnat0 (⟨1, h1⟩ : G)
    · rw [hneg, neg_zsmul, baerType_neg, natCast_zsmul]
      exact baerType_nsmul hnat0 (⟨1, h1⟩ : G)
  rw [← h1', hmul, h2']

/-- `ratTypeSubgroup χ` is a homogeneous torsion-free additive group. -/
theorem isHomogeneous_ratTypeSubgroup (χ : CharacteristicSeq) :
    IsHomogeneous (ratTypeSubgroup χ) := by
  refine ⟨inferInstance, inferInstance, fun a b ha hb ↦ ?_⟩
  rw [baerType_eq_baerType_one_of_addSubgroup_rat (one_mem_ratTypeSubgroup χ) ha,
    baerType_eq_baerType_one_of_addSubgroup_rat (one_mem_ratTypeSubgroup χ) hb]

/-- Every non-zero element of `ratTypeSubgroup χ` has Baer type `[χ]`. -/
theorem baerType_ratTypeSubgroup_eq (χ : CharacteristicSeq) {x : ratTypeSubgroup χ}
    (hx : x ≠ 0) :
    baerType (ratTypeSubgroup χ) x = Quotient.mk characteristicSetoid χ := by
  rw [baerType_eq_baerType_one_of_addSubgroup_rat (one_mem_ratTypeSubgroup χ) hx]
  change Quotient.mk characteristicSetoid
    (characteristicSeq (ratTypeSubgroup χ) ⟨1, one_mem_ratTypeSubgroup χ⟩) =
    Quotient.mk characteristicSetoid χ
  congr 1
  funext p
  exact pHeight_one_ratTypeSubgroup χ p

/-- Any nontrivial additive subgroup $G \le \mathbb{Q}$ is si-simple. -/
theorem isSISimple_of_addSubgroup_rat {G : AddSubgroup ℚ} (hG : Nontrivial G) :
    IsSISimple G := by
  refine ⟨hG, fun S hS ↦ ?_⟩
  by_cases hSb : S = ⊥
  · exact Or.inl hSb
  · right
    by_contra hSt
    have hnot_pure : ¬ IsPureSubgroup S := by
      intro hpure
      apply hSt
      rw [eq_top_iff]
      intro g _
      obtain ⟨s, hsS, hs0⟩ : ∃ s ∈ S, s ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hSb (eq_bot_iff.mpr fun z hz ↦ hno z hz)
      have hs_rat0 : (s : ℚ) ≠ 0 := fun h ↦ hs0 (Subtype.ext h)
      let q : ℚ := (g : ℚ) / (s : ℚ)
      have hmul : q.den • g = q.num • s := by
        ext
        simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, nsmul_eq_mul, zsmul_eq_mul]
        calc (q.den : ℚ) * (g : ℚ) = (q.den : ℚ) * (q * (s : ℚ)) := by
              rw [div_mul_cancel₀ _ hs_rat0]
          _ = (q * (q.den : ℚ)) * (s : ℚ) := by ring
          _ = (q.num : ℚ) * (s : ℚ) := by rw [rat_mul_den]
      have hmem_mul : q.den • g ∈ S := hmul ▸ S.zsmul_mem hsS q.num
      rcases hpure q.den q.den_pos g hmem_mul with ⟨h, hhS, hnh⟩
      have hEq : h = g :=
        (inferInstance : IsAddTorsionFree G).eq_of_nsmul_eq_nsmul_of_addCommute
          q.den_nz (AddCommute.all h g) hnh
      exact hEq ▸ hhS
    have hex_prime : ∃ p : ℕ, p.Prime ∧ ¬ IsPrimePure p S := by
      by_contra hno
      push Not at hno
      exact hnot_pure (isPureSubgroup_of_forall_isPrimePure hno)
    rcases hex_prime with ⟨p, hp, hnp⟩
    have hex_witness : ∃ g : G, p • g ∈ S ∧ g ∉ S := by
      by_contra hno
      push Not at hno
      exact hnp fun g hpg ↦ ⟨g, hno g hpg, rfl⟩
    rcases hex_witness with ⟨g, hpgS, hgS⟩
    have hg0 : (g : ℚ) ≠ 0 := fun h ↦ hgS (by
      have hg_zero : g = 0 := Subtype.ext h
      exact hg_zero ▸ S.zero_mem)
    have hdiv_S : ∀ x : S, ((x : ℚ) / (p : ℚ)) ∈ G := by
      intro x
      by_cases hx0 : (x : ℚ) = 0
      · simp [hx0, G.zero_mem]
      · let r : ℚ := (x : ℚ) / (g : ℚ)
        have hr_eq : (r.den : ℚ) * (x : ℚ) = (r.num : ℚ) * (g : ℚ) := by
          calc (r.den : ℚ) * (x : ℚ) = (r.den : ℚ) * (r * (g : ℚ)) := by
                rw [div_mul_cancel₀ _ hg0]
            _ = (r * (r.den : ℚ)) * (g : ℚ) := by ring
            _ = (r.num : ℚ) * (g : ℚ) := by rw [rat_mul_den]
        by_cases hpdvd : (p : ℤ) ∣ r.num
        · rcases hpdvd with ⟨u', hu'⟩
          have hnot_pv : ¬ p ∣ r.den := by
            intro hdv
            have hpu : p ∣ r.num.natAbs := ⟨u'.natAbs, by
              have := congrArg Int.natAbs hu'
              simpa [Int.natAbs_mul] using this⟩
            exact hp.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpu hdv)
          obtain ⟨α, β, hab⟩ := (hp.coprime_iff_not_dvd.mpr hnot_pv).isCoprime
          have hab_int : α * (p : ℤ) + β * (r.den : ℤ) = 1 := hab
          let y : G := α • (x : G) + (β * u') • g
          have hy_eq : (y : ℚ) = (x : ℚ) / (p : ℚ) := by
            have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            rw [eq_div_iff hp0]
            calc (y : ℚ) * (p : ℚ)
                = ((α : ℚ) * (x : ℚ) + (β : ℚ) * (u' : ℚ) * (g : ℚ)) * (p : ℚ) := by
                    simp [y, zsmul_eq_mul, mul_assoc]
              _ = (α : ℚ) * (p : ℚ) * (x : ℚ) +
                    (β : ℚ) * (((p : ℤ) * u' : ℤ) : ℚ) * (g : ℚ) := by
                    push_cast; ring
              _ = (α : ℚ) * (p : ℚ) * (x : ℚ) +
                    (β : ℚ) * ((r.num : ℚ) * (g : ℚ)) := by
                    rw [← hu']; ring
              _ = (α : ℚ) * (p : ℚ) * (x : ℚ) +
                    (β : ℚ) * ((r.den : ℚ) * (x : ℚ)) := by
                    rw [hr_eq]
              _ = (((α * (p : ℤ) + β * (r.den : ℤ) : ℤ) : ℚ)) * (x : ℚ) := by
                    push_cast; ring
              _ = (x : ℚ) := by rw [hab_int, Int.cast_one, one_mul]
          exact hy_eq ▸ y.2
        · have hcop : IsCoprime r.num (p : ℤ) := by
            have hcop0 : Nat.Coprime r.num.natAbs p :=
              (hp.coprime_iff_not_dvd.mpr fun hd ↦
                hpdvd (Int.natCast_dvd.mpr hd)).symm
            rcases Int.natAbs_eq r.num with hpos | hneg
            · rw [hpos]; exact hcop0.isCoprime
            · rw [hneg]; exact hcop0.isCoprime.neg_left
          rcases hcop with ⟨α, β, hab⟩
          have hg_in_S : g ∈ S := by
            have hEq : g = (α * (r.den : ℤ)) • (x : G) + β • (p • g) := by
              ext
              simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, AddSubgroup.coe_nsmul,
                zsmul_eq_mul, nsmul_eq_mul]
              calc (g : ℚ) = ((α * r.num + β * (p : ℤ) : ℤ) : ℚ) * (g : ℚ) := by
                      rw [hab, Int.cast_one, one_mul]
                _ = (α : ℚ) * ((r.num : ℚ) * (g : ℚ)) + (β : ℚ) * ((p : ℚ) * (g : ℚ)) := by
                      push_cast; ring
                _ = (α : ℚ) * ((r.den : ℚ) * (x : ℚ)) + (β : ℚ) * ((p : ℚ) * (g : ℚ)) := by
                      rw [hr_eq]
                _ = ((α * (r.den : ℤ) : ℤ) : ℚ) * (x : ℚ) +
                      (β : ℚ) * ((p : ℚ) * (g : ℚ)) := by
                      push_cast; ring
            rw [hEq]
            exact S.add_mem (S.zsmul_mem x.2 _) (S.zsmul_mem hpgS _)
          exact absurd hg_in_S hgS
    let ψ : S →+ G :=
      { toFun := fun x ↦ ⟨(x : ℚ) / (p : ℚ), hdiv_S x⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y ↦ Subtype.ext (by simp [add_div]) }
    have hψ_val : ψ ⟨p • g, hpgS⟩ = g := Subtype.ext (by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      simp [ψ, nsmul_eq_mul, mul_div_cancel_left₀ _ hp0])
    have hmem : ψ ⟨p • g, hpgS⟩ ∈ S := (isStronglyInvariant_iff S).mp hS ψ ⟨p • g, hpgS⟩
    exact hgS (hψ_val ▸ hmem)

/-- `ratTypeSubgroup χ` is si-simple for every characteristic sequence `χ`. -/
theorem isSISimple_ratTypeSubgroup (χ : CharacteristicSeq) :
    IsSISimple (ratTypeSubgroup χ) :=
  isSISimple_of_addSubgroup_rat inferInstance

/-- Subsection 2.2 (2): For every Baer type $\tau$, there exists a torsion-free, si-simple,
homogeneous abelian group $G$ all of whose non-zero elements have type $\tau$. -/
theorem exists_isSISimple_isHomogeneous_of_type (τ : BaerType) :
    ∃ (G : Type) (_ : AddCommGroup G),
      IsAddTorsionFree G ∧ IsSISimple G ∧ IsHomogeneous G ∧
      ∀ x : G, x ≠ 0 → baerType G x = τ := by
  induction τ using Quotient.inductionOn with
  | h χ =>
    exact ⟨ratTypeSubgroup χ, inferInstance, inferInstance,
      isSISimple_ratTypeSubgroup χ, isHomogeneous_ratTypeSubgroup χ,
      fun _ hx ↦ baerType_ratTypeSubgroup_eq χ hx⟩

/-- Every additive subgroup $G \le \mathbb{Q}$ containing $1$ has rational rank $1$. -/
theorem ratRank_of_one_mem_addSubgroup_rat {G : AddSubgroup ℚ} (h1 : (1 : ℚ) ∈ G) :
    AddCommGroup.ratRank G = 1 := by
  let g1 : G := ⟨1, h1⟩
  let φ : (ℚ ⊗[ℤ] G) →ₗ[ℚ] ℚ := LinearMap.liftBaseChange ℚ G.subtype.toIntLinearMap
  have hrep : ∀ z : ℚ ⊗[ℤ] G, z = φ z ⊗ₜ[ℤ] g1 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      have hden0 : ((x : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x : ℚ).den_nz
      have hmul : ((x : ℚ).den : ℤ) • x = ((x : ℚ).num) • g1 := by
        ext
        simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul, Int.cast_natCast, g1, mul_one]
        rw [mul_comm, rat_mul_den]
      have hφ : φ (q ⊗ₜ[ℤ] x) = q * (x : ℚ) := by
        simp [φ, LinearMap.liftBaseChange_tmul]
      rw [hφ]
      calc q ⊗ₜ[ℤ] x = (((x : ℚ).den : ℤ) • (q / ((x : ℚ).den : ℚ))) ⊗ₜ[ℤ] x := by
            rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hden0]
        _ = (q / ((x : ℚ).den : ℚ)) ⊗ₜ[ℤ] (((x : ℚ).den : ℤ) • x) := by
            rw [TensorProduct.smul_tmul]
        _ = (q / ((x : ℚ).den : ℚ)) ⊗ₜ[ℤ] (((x : ℚ).num) • g1) := by rw [hmul]
        _ = (((x : ℚ).num) • (q / ((x : ℚ).den : ℚ))) ⊗ₜ[ℤ] g1 := by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        _ = (q * (x : ℚ)) ⊗ₜ[ℤ] g1 := by
            congr 1
            rw [zsmul_eq_mul, mul_comm _ (q / _), div_mul_eq_mul_div, mul_div_assoc,
              Rat.num_div_den]
    | add a b ha hb =>
      rw [map_add, TensorProduct.add_tmul]
      conv_lhs => rw [ha, hb]
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ ?_, fun q ↦ ⟨q ⊗ₜ[ℤ] g1, by simp [φ, g1]⟩⟩
    rw [hrep a, hrep b, hab]
  let e : (ℚ ⊗[ℤ] G) ≃ₗ[ℚ] ℚ := LinearEquiv.ofBijective φ hbij
  rw [AddCommGroup.ratRank_def, e.finrank_eq, Module.finrank_self]

/-- `ratTypeSubgroup χ` has rational rank $1$. -/
theorem ratRank_ratTypeSubgroup (χ : CharacteristicSeq) :
    AddCommGroup.ratRank (ratTypeSubgroup χ) = 1 :=
  ratRank_of_one_mem_addSubgroup_rat (one_mem_ratTypeSubgroup χ)

end RankOneRatSubgroups

section PadicTranscendence

/-- For any prime $p$, the field $\mathbb{Q}_p$ of $p$-adic numbers is uncountable. -/
theorem not_countable_padic (p : ℕ) [Fact p.Prime] : ¬ Countable ℚ_[p] :=
  fun hc ↦ PadicInt.not_countable p
    (@Function.Injective.countable _ _ hc _ (Subtype.coe_injective : Function.Injective
      (fun x : ℤ_[p] ↦ (x : ℚ_[p]))))

/-- If $s \subseteq \mathbb{Q}_p$ is countable and $\mathbb{Q}_p$ is algebraic over
$\mathbb{Q}(s)$, then $\mathbb{Q}_p$ would be countable. -/
theorem countable_padic_of_isAlgebraic_adjoin (p : ℕ) [Fact p.Prime] {s : Set ℚ_[p]}
    (hs : s.Countable)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ s) ℚ_[p]) :
    Countable ℚ_[p] := by
  classical
  let K := IntermediateField.adjoin ℚ s
  have hsc : Countable s := hs.to_subtype
  have hmv : Countable (MvPolynomial s ℚ) :=
    Function.Injective.countable (f := fun P : MvPolynomial s ℚ ↦
      (P : AddMonoidAlgebra ℚ (s →₀ ℕ)).coeff)
      fun P Q h ↦ MvPolynomial.ext P Q fun m ↦ by simpa using congrArg (· m) h
  let f : MvPolynomial s ℚ × MvPolynomial s ℚ → ℚ_[p] := fun pq ↦
    MvPolynomial.aeval (Subtype.val : s → ℚ_[p]) pq.1 /
      MvPolynomial.aeval (Subtype.val : s → ℚ_[p]) pq.2
  have hK_sub : (K : Set ℚ_[p]) ⊆ Set.range f := by
    intro x hx
    obtain ⟨r, t, hrt⟩ := (IntermediateField.mem_adjoin_iff ℚ x).mp hx
    exact ⟨(r, t), hrt.symm⟩
  have hK_count : Countable K := (Set.countable_range f).mono hK_sub |>.to_subtype
  have hpoly_count : Countable (Polynomial K) :=
    Function.Injective.countable (f := fun P : Polynomial K ↦ (P : AddMonoidAlgebra K ℕ).coeff)
      fun _ _ h ↦ AddMonoidAlgebra.ext h
  have hsub_union : (Set.univ : Set ℚ_[p]) ⊆
      ⋃ P : {P : Polynomial K // P ≠ 0},
        ((P.1.map (algebraMap K ℚ_[p])).roots.toFinset : Set ℚ_[p]) := by
    intro x _
    obtain ⟨P, hP0, hPx⟩ := halg.1 x
    refine Set.mem_iUnion.mpr ⟨⟨P, hP0⟩, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.map_ne_zero hP0), Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hPx
  have huniv_count : (Set.univ : Set ℚ_[p]).Countable :=
    (Set.countable_iUnion fun P : {P : Polynomial K // P ≠ 0} ↦
      (P.1.map (algebraMap K ℚ_[p])).roots.toFinset.countable_toSet).mono hsub_union
  exact (Set.countable_univ_iff.mp huniv_count)

/-- Helper: scaling an algebraically independent family by non-zero base-field scalars preserves
algebraic independence. -/
private lemma algebraicIndependent_scale {R A ι : Type*} [Field R] [CommRing A] [Algebra R A]
    {g : ι → A} (hg : AlgebraicIndependent R g) {c : ι → R} (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent R (fun i ↦ algebraMap R A (c i) * g i) := by
  rw [algebraicIndependent_iff_injective_aeval] at hg ⊢
  let Φ : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.C (c i) * MvPolynomial.X i)
  let Ψ : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i)
  have hcomp : Ψ.comp Φ = AlgHom.id R (MvPolynomial ι R) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ, Ψ, MvPolynomial.aeval_X, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ (hc i), map_one, one_mul]
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    have := congrArg Ψ hab
    simpa only [← AlgHom.comp_apply, hcomp, AlgHom.id_apply] using this
  have haeval_comp : (MvPolynomial.aeval g).comp Φ =
      MvPolynomial.aeval (fun i ↦ algebraMap R A (c i) * g i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Φ]
  rw [← haeval_comp]
  exact hg.comp hΦ_inj

/-- For every prime $p$, there exists a countably infinite sequence $\pi : \mathbb{N} \to
\mathbb{Z}_p$ whose values are algebraically independent over $\mathbb{Q}$ inside
$\mathbb{Q}_p$. -/
theorem exists_seq_padicInt_algebraicIndependent (p : ℕ) [hp : Fact p.Prime] :
    ∃ π : ℕ → ℤ_[p], AlgebraicIndependent ℚ (fun n ↦ (π n : ℚ_[p])) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℚ_[p]
  have hs_inf : s.Infinite := by
    intro hfin
    have halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ s) ℚ_[p] := by
      have h0 := hs.isAlgebraic_field
      rwa [Subtype.range_val] at h0
    exact not_countable_padic p (countable_padic_of_isAlgebraic_adjoin p hfin.countable halg)
  have : Infinite s := hs_inf.to_subtype
  let f : ℕ ↪ s := Infinite.natEmbedding s
  let g : ℕ → ℚ_[p] := fun n ↦ (f n : ℚ_[p])
  have hg_ind : AlgebraicIndependent ℚ g := hs.1.comp f f.injective
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.one_lt
  choose k hk using fun n : ℕ ↦ pow_unbounded_of_one_lt ‖g n‖ hp_gt
  have hnorm : ∀ n : ℕ, ‖((p : ℚ_[p]) ^ (k n) : ℚ_[p]) * g n‖ ≤ 1 := by
    intro n
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_inv_mul, div_le_one
      (pow_pos (by exact_mod_cast hp.1.pos) _)]
    exact (hk n).le
  let π : ℕ → ℤ_[p] := fun n ↦ Padic.lift ((p : ℚ_[p]) ^ (k n) * g n) (hnorm n)
  refine ⟨π, ?_⟩
  have hπ_eq : (fun n ↦ (π n : ℚ_[p])) =
      (fun n ↦ algebraMap ℚ ℚ_[p] ((p : ℚ) ^ (k n)) * g n) := by
    ext n
    simp [π]
  rw [hπ_eq]
  exact algebraicIndependent_scale hg_ind fun n ↦
    pow_ne_zero (k n) (Nat.cast_ne_zero.mpr hp.1.ne_zero)

end PadicTranscendence

end Papers.arxiv_2307_16224
