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

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Factors
public import Papers.arxiv_2307_16224.Defs

/-!
# Baer $p$-Heights, Characteristics, Types, and Type Subgroups

This module formalizes Baer's height sequences, characteristics $\chi_G(a)$, types $\tau_G(a)$,
type sets $\tau(G)$, type subgroups $G(\tau)$, homogeneity, and idempotent types for torsion-free
additive commutative groups as used in Sections 1 and 2 of Chekhlov and Danchev
(`arXiv:2307.16224v1`).

## Main declarations

- `pHeight`: the $p$-height $h_p^G(a) \in \mathbb{N}_\infty$ of an element $a \in G$.
- `CharacteristicSeq`, `characteristicSeq`: the characteristic sequence
  $\chi_G(a) = (h_p^G(a))_{p \in \mathbb{P}}$ indexed by `Nat.Primes`.
- `CharacteristicRel`, `characteristicSetoid`, `BaerType`, `baerType`: Baer equivalence of
  characteristics, the partially ordered quotient set of types, and the type $\tau_G(a)$ of $a$.
- `typeSet`, `typeSubgroup`: the type set $\tau(G) = \{\tau_G(a) \mid a \ne 0\}$ and the pure
  fully invariant type subgroup $G(\tau) = \{g \in G \mid \tau \le \tau_G(g)\}$.
- `IsHomogeneous`, `IsIdempotentType`: homogeneous torsion-free groups and idempotent types.
- `isPureSubgroup_typeSubgroup`, `isFullyInvariant_typeSubgroup`, `IsSISimple.isHomogeneous`:
  purity and full invariance of $G(\tau)$, and homogeneity of si-simple torsion-free groups.

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Section 1 (`main.tex:188`): `pHeight`, `CharacteristicSeq`, `characteristicSeq`, `BaerType`,
    `baerType`, `typeSet`, `typeSubgroup`, `IsHomogeneous`, `isPureSubgroup_typeSubgroup`,
    `isFullyInvariant_typeSubgroup`
  - Section 2 (Theorem 2.5 / Proposition 2.31): `IsIdempotentType`
  - Subsection 2.2 (`main.tex:647`): `IsSISimple.isHomogeneous`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16224

section PHeight

variable (G : Type*) [AddCommGroup G]

/-- The $p$-height $h_p^G(a) \in \mathbb{N}_\infty$ of $a \in G$, defined as the supremum of all
$n \in \mathbb{N}_\infty$ such that $a \in p^k G$ for every finite $k \le n$. -/
@[expose] noncomputable def pHeight (p : ℕ) (a : G) : ℕ∞ :=
  sSup {n : ℕ∞ | ∀ k : ℕ, (k : ℕ∞) ≤ n → ∃ g : G, (p ^ k) • g = a}

variable {G}

/-- Finite characterization of `pHeight`: `(n : ℕ∞) ≤ pHeight G p a` if and only if
$a \in p^n G$. -/
theorem coe_le_pHeight_iff (p : ℕ) (a : G) (n : ℕ) :
    (n : ℕ∞) ≤ pHeight G p a ↔ ∃ g : G, (p ^ n) • g = a := by
  constructor
  · intro hn
    by_contra hno
    have hub : ∀ m ∈ {m : ℕ∞ | ∀ k : ℕ, (k : ℕ∞) ≤ m → ∃ g : G, (p ^ k) • g = a},
        m < (n : ℕ∞) := by
      intro m hm
      by_contra hge
      rw [not_lt] at hge
      exact hno (hm n hge)
    have hle : pHeight G p a ≤ ((n - 1 : ℕ) : ℕ∞) := by
      refine sSup_le fun m hm ↦ ?_
      have hlt : m < (n : ℕ∞) := hub m hm
      rcases m with _ | m
      · exact (not_lt_of_ge le_top hlt).elim
      · have hmn : m < n := Nat.cast_lt.mp hlt
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hmn)
    have hn_pos : 0 < n := by
      by_contra h0
      simp only [not_lt, nonpos_iff_eq_zero] at h0
      subst h0
      exact hno ⟨a, by simp⟩
    have hlt_n : ((n - 1 : ℕ) : ℕ∞) < (n : ℕ∞) :=
      Nat.cast_lt.mpr (Nat.sub_lt hn_pos Nat.one_pos)
    exact not_lt_of_ge hn (lt_of_le_of_lt hle hlt_n)
  · rintro ⟨g, rfl⟩
    refine le_sSup fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.cast_le.mp hk
    refine ⟨(p ^ (n - k)) • g, ?_⟩
    rw [← mul_nsmul', ← pow_add, Nat.add_sub_of_le hkn]

/-- Infinite $p$-height characterization: `pHeight G p a = ⊤` if and only if $a \in p^k G$ for
all $k \in \mathbb{N}$. -/
theorem pHeight_eq_top_iff (p : ℕ) (a : G) :
    pHeight G p a = ⊤ ↔ ∀ k : ℕ, ∃ g : G, (p ^ k) • g = a := by
  rw [eq_top_iff]
  refine ⟨fun h k ↦ (coe_le_pHeight_iff p a k).mp (le_trans le_top h), fun h ↦ ?_⟩
  exact le_sSup fun k _ ↦ h k

/-- The zero element has infinite $p$-height for every $p$. -/
@[simp]
theorem pHeight_zero (p : ℕ) : pHeight G p 0 = ⊤ :=
  (pHeight_eq_top_iff p 0).mpr fun _ ↦ ⟨0, smul_zero _⟩

/-- Negation preserves $p$-height. -/
@[simp]
theorem pHeight_neg (p : ℕ) (a : G) : pHeight G p (-a) = pHeight G p a := by
  have hset : {n : ℕ∞ | ∀ k : ℕ, (k : ℕ∞) ≤ n → ∃ g : G, (p ^ k) • g = -a} =
      {n : ℕ∞ | ∀ k : ℕ, (k : ℕ∞) ≤ n → ∃ g : G, (p ^ k) • g = a} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
    · rcases h k hk with ⟨g, hg⟩
      exact ⟨-g, by rw [smul_neg, hg, neg_neg]⟩
    · rcases h k hk with ⟨g, hg⟩
      exact ⟨-g, by rw [smul_neg, hg]⟩
  simp [pHeight, hset]

/-- Minimum bound for the $p$-height of a sum $a + b$. -/
theorem min_le_pHeight_add (p : ℕ) (a b : G) :
    min (pHeight G p a) (pHeight G p b) ≤ pHeight G p (a + b) := by
  refine le_sSup fun k hk ↦ ?_
  have hka : (k : ℕ∞) ≤ pHeight G p a := le_trans hk (min_le_left _ _)
  have hkb : (k : ℕ∞) ≤ pHeight G p b := le_trans hk (min_le_right _ _)
  rcases (coe_le_pHeight_iff p a k).mp hka with ⟨ga, hga⟩
  rcases (coe_le_pHeight_iff p b k).mp hkb with ⟨gb, hgb⟩
  exact ⟨ga + gb, by rw [smul_add, hga, hgb]⟩

/-- Homomorphisms do not decrease $p$-height. -/
theorem pHeight_le_map {H : Type*} [AddCommGroup H] (φ : G →+ H) (p : ℕ) (a : G) :
    pHeight G p a ≤ pHeight H p (φ a) := by
  refine sSup_le_sSup fun n hn k hk ↦ ?_
  rcases hn k hk with ⟨g, hg⟩
  exact ⟨φ g, by rw [← map_nsmul, hg]⟩

/-- Additive equivalences preserve $p$-height. -/
theorem pHeight_map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H) (p : ℕ) (a : G) :
    pHeight H p (e a) = pHeight G p a :=
  le_antisymm (by simpa using pHeight_le_map e.symm.toAddMonoidHom p (e a))
    (pHeight_le_map e.toAddMonoidHom p a)

/-- Multiplying by $m$ preserves $p$-height for every prime $p \nmid m$. -/
theorem pHeight_nsmul_of_not_dvd {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (a : G) :
    pHeight G p (m • a) = pHeight G p a := by
  refine le_antisymm ?_ (pHeight_le_map (nsmulAddMonoidHom m) p a)
  refine sSup_le_sSup fun n hn k hk ↦ ?_
  rcases hn k hk with ⟨g, hg⟩
  have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hm).pow_left k
  have hbez : (1 : ℤ) = (p ^ k : ℕ) * Nat.gcdA (p ^ k) m + (m : ℕ) * Nat.gcdB (p ^ k) m := by
    have h0 := Nat.gcd_eq_gcd_ab (p ^ k) m
    rw [hcop.gcd_eq_one] at h0
    exact_mod_cast h0
  let u : ℤ := Nat.gcdA (p ^ k) m
  let v : ℤ := Nat.gcdB (p ^ k) m
  refine ⟨u • a + v • g, ?_⟩
  have h1 : ((p ^ k : ℕ) : ℤ) • (u • a + v • g) =
      (((p ^ k : ℕ) : ℤ) * u) • a + v • (((p ^ k : ℕ) : ℤ) • g) := by
    rw [smul_add, ← mul_smul, ← mul_smul, mul_comm ((p ^ k : ℕ) : ℤ) v, mul_smul v]
  have hpk_g : ((p ^ k : ℕ) : ℤ) • g = m • a := by
    rw [natCast_zsmul]
    exact hg
  have hlin : ((p ^ k : ℕ) : ℤ) * u + (m : ℤ) * v = 1 := hbez.symm
  calc (p ^ k) • (u • a + v • g) = ((p ^ k : ℕ) : ℤ) • (u • a + v • g) :=
        (natCast_zsmul _ _).symm
    _ = (((p ^ k : ℕ) : ℤ) * u) • a + v • (((p ^ k : ℕ) : ℤ) • g) := h1
    _ = (((p ^ k : ℕ) : ℤ) * u) • a + v • (m • a) := by rw [hpk_g]
    _ = (((p ^ k : ℕ) : ℤ) * u) • a + ((m : ℤ) * v) • a := by
        rw [← natCast_zsmul a m, ← mul_smul, mul_comm v (m : ℤ)]
    _ = (((p ^ k : ℕ) : ℤ) * u + (m : ℤ) * v) • a := (add_smul _ _ a).symm
    _ = (1 : ℤ) • a := by rw [hlin]
    _ = a := one_zsmul a

/-- In a torsion-free group $G$, `pHeight G p (m • a) = ⊤` if and only if `pHeight G p a = ⊤`
for every prime $p$ and $m \ne 0$. -/
theorem pHeight_nsmul_eq_top_iff [hG : IsAddTorsionFree G] {p m : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (a : G) :
    pHeight G p (m • a) = ⊤ ↔ pHeight G p a = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction m using Nat.strong_induction_on generalizing a with
    | ind m ih =>
      by_cases hpm : p ∣ m
      · rcases hpm with ⟨m', rfl⟩
        have hm'_ne : m' ≠ 0 := right_ne_zero_of_mul hm
        have hm'_lt : m' < p * m' := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm'_ne) hp.one_lt
        have h' : pHeight G p (m' • a) = ⊤ := by
          rw [pHeight_eq_top_iff] at h ⊢
          intro k
          rcases h (k + 1) with ⟨g, hg⟩
          refine ⟨g, ?_⟩
          have h1 : p • ((p ^ k) • g) = p • (m' • a) := by
            calc p • ((p ^ k) • g) = (p * p ^ k) • g := (mul_nsmul' g p (p ^ k)).symm
              _ = (p ^ (k + 1)) • g := by rw [pow_succ']
              _ = (p * m') • a := hg
              _ = p • (m' • a) := mul_nsmul' a p m'
          exact hG.eq_of_nsmul_eq_nsmul_of_addCommute hp.ne_zero (AddCommute.all _ _) h1
        exact ih m' hm'_lt hm'_ne a h'
      · rwa [pHeight_nsmul_of_not_dvd hp hpm] at h
  · rw [pHeight_eq_top_iff] at h ⊢
    intro k
    rcases h k with ⟨g, hg⟩
    exact ⟨m • g, by
      calc (p ^ k) • (m • g) = ((p ^ k) * m) • g := (mul_nsmul' g _ _).symm
        _ = (m * (p ^ k)) • g := by rw [mul_comm]
        _ = m • ((p ^ k) • g) := mul_nsmul' g _ _
        _ = m • a := by rw [hg]⟩

end PHeight

section CharacteristicsAndTypes

/-- A characteristic sequence assigning an extended natural height in $\mathbb{N}_\infty$ to each
prime $p \in \mathbb{P}$. -/
abbrev CharacteristicSeq := Nat.Primes → ℕ∞

/-- Baer equivalence of characteristic sequences: $\chi_1 \sim \chi_2$ iff they differ at only
finitely many primes and are infinite at the exact same primes. -/
@[expose] def CharacteristicRel (χ₁ χ₂ : CharacteristicSeq) : Prop :=
  {p : Nat.Primes | χ₁ p ≠ χ₂ p}.Finite ∧ ∀ p : Nat.Primes, χ₁ p = ⊤ ↔ χ₂ p = ⊤

/-- Baer equivalence of characteristics is an equivalence relation. -/
theorem equivalence_characteristicRel : Equivalence CharacteristicRel where
  refl χ := ⟨by simp, fun _ ↦ Iff.rfl⟩
  symm {χ₁ χ₂} h := ⟨by
    convert h.1 using 1
    ext p
    exact ne_comm, fun p ↦ (h.2 p).symm⟩
  trans {χ₁ χ₂ χ₃} h12 h23 := by
    refine ⟨(h12.1.union h23.1).subset fun p hp ↦ ?_, fun p ↦ (h12.2 p).trans (h23.2 p)⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
    by_contra hno
    push Not at hno
    exact hp (hno.1.trans hno.2)

/-- Setoid of characteristic sequences modulo Baer equivalence. -/
@[expose] def characteristicSetoid : Setoid CharacteristicSeq where
  r := CharacteristicRel
  iseqv := equivalence_characteristicRel

/-- A Baer *type*, i.e., an equivalence class of characteristic sequences. -/
abbrev BaerType := Quotient characteristicSetoid

/-- Representative-level preorder on characteristic sequences: $\chi_1 \preceq \chi_2$ iff
$\chi_1(p) \le \chi_2(p)$ for all but finitely many primes and $\chi_1(p) = \infty \implies
\chi_2(p) = \infty$ for all primes. -/
@[expose] def CharacteristicLe (χ₁ χ₂ : CharacteristicSeq) : Prop :=
  {p : Nat.Primes | ¬ (χ₁ p ≤ χ₂ p)}.Finite ∧ ∀ p : Nat.Primes, χ₁ p = ⊤ → χ₂ p = ⊤

/-- Compatibility of `CharacteristicLe` with `CharacteristicRel`. -/
lemma characteristicLe_congr {χ₁ χ₁' χ₂ χ₂' : CharacteristicSeq}
    (h1 : CharacteristicRel χ₁ χ₁') (h2 : CharacteristicRel χ₂ χ₂') :
    CharacteristicLe χ₁ χ₂ ↔ CharacteristicLe χ₁' χ₂' := by
  suffices imp : ∀ {a a' b b' : CharacteristicSeq},
      CharacteristicRel a a' → CharacteristicRel b b' →
      CharacteristicLe a b → CharacteristicLe a' b' from
    ⟨imp h1 h2, imp (equivalence_characteristicRel.symm h1) (equivalence_characteristicRel.symm h2)⟩
  intro a a' b b' ha hb hab
  refine ⟨(hab.1.union (ha.1.union hb.1)).subset fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
    by_contra hno
    push Not at hno
    have hle : a p ≤ b p := hno.1
    rw [hno.2.1, hno.2.2] at hle
    exact hp hle
  · exact (hb.2 p).mp (hab.2 p ((ha.2 p).mpr hp))

instance : PartialOrder BaerType where
  le := Quotient.lift₂ CharacteristicLe fun _ _ _ _ h1 h2 ↦
    propext (characteristicLe_congr h1 h2)
  le_refl τ := Quotient.inductionOn τ fun χ ↦ ⟨by simp, fun _ h ↦ h⟩
  le_trans τ₁ τ₂ τ₃ := Quotient.inductionOn₃ τ₁ τ₂ τ₃ fun χ₁ χ₂ χ₃ h12 h23 ↦ by
    refine ⟨(h12.1.union h23.1).subset fun p hp ↦ ?_, fun p hp ↦ h23.2 p (h12.2 p hp)⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
    by_contra hno
    push Not at hno
    exact hp (le_trans hno.1 hno.2)
  le_antisymm τ₁ τ₂ := Quotient.inductionOn₂ τ₁ τ₂ fun χ₁ χ₂ h12 h21 ↦ by
    apply Quotient.sound
    refine ⟨(h12.1.union h21.1).subset fun p hp ↦ ?_, fun p ↦ ⟨h12.2 p, h21.2 p⟩⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
    by_contra hno
    push Not at hno
    exact hp (le_antisymm hno.1 hno.2)

/-- The maximal Baer type $\tau_{\max} = [(\infty, \infty, \dots)]$. -/
@[expose] def maxBaerType : BaerType :=
  Quotient.mk characteristicSetoid (fun _ ↦ ⊤)

/-- Every Baer type is bounded above by `maxBaerType`. -/
theorem le_maxBaerType (τ : BaerType) : τ ≤ maxBaerType :=
  Quotient.inductionOn τ fun _ ↦ ⟨by simp, fun _ _ ↦ rfl⟩

/-- The characteristic sequence $\chi_G(a)$ of an element $a \in G$. -/
@[expose]
noncomputable def characteristicSeq (G : Type*) [AddCommGroup G] (a : G) : CharacteristicSeq :=
  fun p ↦ pHeight G p.1 a

/-- The Baer type $\tau_G(a) = [\chi_G(a)]$ of an element $a \in G$. -/
@[expose] noncomputable def baerType (G : Type*) [AddCommGroup G] (a : G) : BaerType :=
  Quotient.mk characteristicSetoid (characteristicSeq G a)

/-- The zero element has maximal type `maxBaerType`. -/
@[simp]
theorem baerType_zero (G : Type*) [AddCommGroup G] : baerType G 0 = maxBaerType := by
  apply Quotient.sound
  refine ⟨by simp [characteristicSeq], fun _ ↦ by simp [characteristicSeq]⟩

/-- Negation preserves Baer type. -/
@[simp]
theorem baerType_neg {G : Type*} [AddCommGroup G] (a : G) :
    baerType G (-a) = baerType G a := by
  apply Quotient.sound
  refine ⟨by simp [characteristicSeq], fun _ ↦ by simp [characteristicSeq]⟩

/-- Minimum bound for the type of a sum $a + b$. -/
theorem inf_le_baerType_add {G : Type*} [AddCommGroup G] (τ : BaerType) {a b : G}
    (ha : τ ≤ baerType G a) (hb : τ ≤ baerType G b) :
    τ ≤ baerType G (a + b) := by
  induction τ using Quotient.inductionOn with
  | h χ =>
    change CharacteristicLe χ (characteristicSeq G a) at ha
    change CharacteristicLe χ (characteristicSeq G b) at hb
    change CharacteristicLe χ (characteristicSeq G (a + b))
    refine ⟨(ha.1.union hb.1).subset fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
      by_contra hno
      push Not at hno
      have hmin : χ p ≤ min (pHeight G p.1 a) (pHeight G p.1 b) := le_min hno.1 hno.2
      exact hp (le_trans hmin (min_le_pHeight_add p.1 a b))
    · have hpa : pHeight G p.1 a = ⊤ := ha.2 p hp
      have hpb : pHeight G p.1 b = ⊤ := hb.2 p hp
      have hmin : (⊤ : ℕ∞) ≤ min (pHeight G p.1 a) (pHeight G p.1 b) := by simp [hpa, hpb]
      exact top_unique (le_trans hmin (min_le_pHeight_add p.1 a b))

/-- Homomorphisms do not decrease Baer type. -/
theorem baerType_le_map {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) (a : G) :
    baerType G a ≤ baerType H (φ a) := by
  change CharacteristicLe (characteristicSeq G a) (characteristicSeq H (φ a))
  refine ⟨?_, fun p hp ↦ top_unique (hp ▸ pHeight_le_map φ p.1 a)⟩
  have hemp : {p : Nat.Primes | ¬ (characteristicSeq G a p ≤ characteristicSeq H (φ a) p)} = ∅ := by
    ext p
    simp [characteristicSeq, pHeight_le_map φ p.1 a]
  rw [hemp]
  exact Set.finite_empty

/-- Additive equivalences preserve Baer type. -/
theorem baerType_map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (a : G) :
    baerType H (e a) = baerType G a :=
  le_antisymm (by simpa using baerType_le_map e.symm.toAddMonoidHom (e a))
    (baerType_le_map e.toAddMonoidHom a)

/-- In a torsion-free group $G$, multiplying by $m \ne 0$ preserves Baer type. -/
theorem baerType_nsmul {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {m : ℕ} (hm : m ≠ 0) (a : G) :
    baerType G (m • a) = baerType G a := by
  apply Quotient.sound
  refine ⟨?_, fun p ↦ pHeight_nsmul_eq_top_iff p.2 hm a⟩
  have hsub : {p : Nat.Primes | characteristicSeq G (m • a) p ≠ characteristicSeq G a p} ⊆
      {p : Nat.Primes | p.1 ∈ m.divisors} := by
    intro p hp
    simp only [Set.mem_ofPred_eq, characteristicSeq] at hp ⊢
    by_contra hndvd
    rw [Nat.mem_divisors] at hndvd
    push Not at hndvd
    exact hp (pHeight_nsmul_of_not_dvd p.2 (fun hd ↦ hm (hndvd hd)) a)
  exact (m.divisors.finite_toSet.preimage fun p _ q _ hpq ↦ Subtype.ext hpq).subset hsub

/-- The type set $\tau(G) = \{\tau_G(a) \mid 0 \ne a \in G\}$ of a group $G$. -/
@[expose] def typeSet (G : Type*) [AddCommGroup G] : Set BaerType :=
  {τ : BaerType | ∃ a : G, a ≠ 0 ∧ baerType G a = τ}

/-- The type subgroup $G(\tau) = \{g \in G \mid \tau \le \tau_G(g)\}$ associated to a Baer type
$\tau$. -/
@[expose]
noncomputable def typeSubgroup (G : Type*) [AddCommGroup G] (τ : BaerType) : AddSubgroup G where
  carrier := {g : G | τ ≤ baerType G g}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, baerType_zero]
    exact le_maxBaerType τ
  add_mem' {a b} ha hb := inf_le_baerType_add τ ha hb
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, baerType_neg] at ha ⊢
    exact ha

/-- Membership in `typeSubgroup G τ`. -/
@[simp, grind =]
theorem mem_typeSubgroup_iff (G : Type*) [AddCommGroup G] (τ : BaerType) (g : G) :
    g ∈ typeSubgroup G τ ↔ τ ≤ baerType G g :=
  Iff.rfl

/-- For every Baer type $\tau$, $G(\tau)$ is a fully invariant subgroup of $G$. -/
theorem isFullyInvariant_typeSubgroup (G : Type*) [AddCommGroup G] (τ : BaerType) :
    IsFullyInvariant (typeSubgroup G τ) := by
  rw [isFullyInvariant_iff]
  intro φ x hx
  exact le_trans hx (baerType_le_map φ x)

/-- In a torsion-free group $G$, $G(\tau)$ is a pure subgroup of $G$ for every type $\tau$. -/
theorem isPureSubgroup_typeSubgroup (G : Type*) [AddCommGroup G] [IsAddTorsionFree G]
    (τ : BaerType) :
    IsPureSubgroup (typeSubgroup G τ) := by
  intro n hn g hng
  refine ⟨g, ?_, rfl⟩
  rw [mem_typeSubgroup_iff, ← baerType_nsmul hn.ne' g]
  exact hng

/-- In a torsion-free group $G$, $G(\tau)$ is a strongly invariant subgroup of $G$ for every
type $\tau$. -/
theorem isStronglyInvariant_typeSubgroup (G : Type*) [AddCommGroup G] [IsAddTorsionFree G]
    (τ : BaerType) :
    IsStronglyInvariant (typeSubgroup G τ) := by
  rw [isStronglyInvariant_iff]
  intro ψ y
  have hpure := isPureSubgroup_typeSubgroup G τ
  have htype_eq : baerType (typeSubgroup G τ) y = baerType G (y : G) := by
    apply Quotient.sound
    refine ⟨?_, ?_⟩
    · have hemp : {p : Nat.Primes | characteristicSeq (typeSubgroup G τ) y p ≠
          characteristicSeq G (y : G) p} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not,
          characteristicSeq]
        refine le_antisymm (pHeight_le_map (typeSubgroup G τ).subtype p.1 y) ?_
        refine sSup_le_sSup fun n hn k hk ↦ ?_
        rcases hn k hk with ⟨g, hg⟩
        rcases hpure (p.1 ^ k) (pow_pos p.2.pos k) g (hg ▸ y.2) with ⟨h, hh, hph⟩
        refine ⟨⟨h, hh⟩, ?_⟩
        ext
        exact hph.trans hg
      rw [hemp]
      exact Set.finite_empty
    · intro p
      simp only [characteristicSeq, pHeight_eq_top_iff]
      refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · rcases h k with ⟨g, hg⟩
        exact ⟨(g : G), congrArg Subtype.val hg⟩
      · rcases h k with ⟨g, hg⟩
        rcases hpure (p.1 ^ k) (pow_pos p.2.pos k) g (hg ▸ y.2) with ⟨h', hh', hph⟩
        exact ⟨⟨h', hh'⟩, Subtype.ext (hph.trans hg)⟩
  rw [mem_typeSubgroup_iff]
  exact le_trans y.2 (htype_eq ▸ baerType_le_map ψ y)

/-- A non-zero torsion-free group $G$ is *homogeneous* if all its non-zero elements have the
same Baer type. -/
@[expose] def IsHomogeneous (G : Type*) [AddCommGroup G] : Prop :=
  Nontrivial G ∧ IsAddTorsionFree G ∧ ∀ a b : G, a ≠ 0 → b ≠ 0 → baerType G a = baerType G b

/-- Every si-simple torsion-free group is homogeneous (Subsection 2.2, p. 9). -/
theorem IsSISimple.isHomogeneous {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (hG : IsSISimple G) : IsHomogeneous G := by
  refine ⟨hG.1, ‹_›, fun a b ha hb ↦ ?_⟩
  have hsub : ∀ x : G, x ≠ 0 → typeSubgroup G (baerType G x) = ⊤ := by
    intro x hx
    have hsi : IsStronglyInvariant (typeSubgroup G (baerType G x)) :=
      isStronglyInvariant_typeSubgroup G (baerType G x)
    have hne : typeSubgroup G (baerType G x) ≠ ⊥ := by
      intro hbot
      have hxmem : x ∈ typeSubgroup G (baerType G x) := (mem_typeSubgroup_iff G _ x).mpr le_rfl
      rw [hbot, AddSubgroup.mem_bot] at hxmem
      exact hx hxmem
    rcases hG.2 (typeSubgroup G (baerType G x)) hsi with h | h
    · exact absurd h hne
    · exact h
  have hba : baerType G a ≤ baerType G b := by
    have hbmem : b ∈ typeSubgroup G (baerType G a) := by
      rw [hsub a ha]
      trivial
    exact hbmem
  have hab : baerType G b ≤ baerType G a := by
    have hamem : a ∈ typeSubgroup G (baerType G b) := by
      rw [hsub b hb]
      trivial
    exact hamem
  exact le_antisymm hba hab

/-- A Baer type $\tau$ is *idempotent* if it is represented by a characteristic sequence taking
values solely in $\{0, \infty\}$. -/
@[expose] def IsIdempotentType (τ : BaerType) : Prop :=
  ∃ χ : CharacteristicSeq, Quotient.mk characteristicSetoid χ = τ ∧
    ∀ p : Nat.Primes, χ p = 0 ∨ χ p = ⊤

/-- The maximal type `maxBaerType` is idempotent. -/
theorem isIdempotentType_maxBaerType : IsIdempotentType maxBaerType :=
  ⟨fun _ ↦ ⊤, rfl, fun _ ↦ Or.inr rfl⟩

/-- The zero type $[ (0, 0, \dots) ]$ is idempotent. -/
theorem isIdempotentType_zero :
    IsIdempotentType (Quotient.mk characteristicSetoid (fun _ ↦ 0)) :=
  ⟨fun _ ↦ 0, rfl, fun _ ↦ Or.inl rfl⟩

/-- Definitional formula for `characteristicSeq`. -/
theorem characteristicSeq_def (G : Type*) [AddCommGroup G] (a : G) :
    characteristicSeq G a = fun p ↦ pHeight G p.1 a :=
  rfl

/-- Evaluation of `characteristicSeq` at a prime `p`. -/
@[simp, grind =]
theorem characteristicSeq_apply (G : Type*) [AddCommGroup G] (a : G) (p : Nat.Primes) :
    characteristicSeq G a p = pHeight G p.1 a :=
  rfl

end CharacteristicsAndTypes

end Papers.arxiv_2307_16224
