module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová,
   "Dumont-Thomas complement numeration systems for $\mathbb{Z}$", arXiv:2302.14481,
   https://arxiv.org/abs/2302.14481, DOI: https://doi.org/10.5281/zenodo.14340125. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14481.AutomaticAndZd

/-!
# Total Order Characterization of Dumont–Thomas Complement Numeration Systems

Formalization of Section 8 ("A Total Order") of Labbé–Lepšová (`arXiv:2302.14481`):

* Radix order `radLT` (`List.Shortlex (· < ·)`) and reversed-radix order `revLT` on finite words,
  together with their strict total order properties.
* The complement order `complementLT` (`\prec`, Definition 8.1 `def:order`) on `{0, 1}D^*`
  (`SignWord d hd`), proved to be a strict total order.
* Strict monotonicity `repWithPeriod_strictMono` / `rep_strictMono` and injectivity of `rep_u`
  (Proposition 8.2 `prop:rep-u-is-increasing`).
* Exact image characterization `mem_range_repWithPeriod_iff` / `mem_range_rep_iff`
  (Lemma 8.3 `lem:repu-image`).
* Uniqueness characterization `eq_repWithPeriod_of_strictMono_range_zero` /
  `eq_rep_of_strictMono_range_zero` (Theorem 8.4 `thm:dumont-thomas-characterization-increasing`).

## Source correspondence

Corresponds to `main.tex` Section 8:
* Radix & reversed-radix orders (L1941–1977): `radLT`, `revLT`, `radLT_irrefl`, `radLT_trans`,
  `radLT_trichotomous`, `revLT_irrefl`, `revLT_trans`, `revLT_trichotomous`.
* Definition 8.1 (`def:order`, L1983–1991): `SignWord`, `complementLT`, `complementLT_irrefl`,
  `complementLT_trans`, `complementLT_trichotomous`.
* Proposition 8.2 (`prop:rep-u-is-increasing`, L2014–2089): `repWithPeriod_strictMono`,
  `rep_strictMono`, `repWithPeriod_injective`, `rep_injective`.
* Lemma 8.3 (`lem:repu-image`, L2097–2168): `mem_range_repWithPeriod_iff`, `mem_range_rep_iff`.
* Theorem 8.4 (`thm:dumont-thomas-characterization-increasing`, L2180–2207):
  `eq_repWithPeriod_of_strictMono_range_zero`, `eq_rep_of_strictMono_range_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

section OrdersOnWords

/-- The radix order `<_{rad}` on `List α`: `u <_{rad} v` iff `|u| < |v|` or `|u| = |v|` and
`u <_{lex} v`. -/
def radLT {α : Type*} [LT α] (u v : List α) : Prop :=
  List.Shortlex (· < ·) u v

/-- The reversed-radix order `<_{rev}` on `List α`: `u <_{rev} v` iff `|v| < |u|` or `|u| = |v|`
and `u <_{lex} v`. -/
def revLT {α : Type*} [LT α] (u v : List α) : Prop :=
  v.length < u.length ∨ u.length = v.length ∧ List.Lex (· < ·) u v

theorem radLT_def {α : Type*} [LT α] (u v : List α) :
    radLT u v = List.Shortlex (· < ·) u v := by
  rw [radLT]

theorem revLT_def {α : Type*} [LT α] (u v : List α) :
    revLT u v = (v.length < u.length ∨ u.length = v.length ∧ List.Lex (· < ·) u v) := by
  rw [revLT]

theorem radLT_iff {α : Type*} [LT α] {u v : List α} :
    radLT u v ↔ u.length < v.length ∨ u.length = v.length ∧ List.Lex (· < ·) u v := by
  rw [radLT_def, List.shortlex_def]

theorem revLT_iff {α : Type*} [LT α] {u v : List α} :
    revLT u v ↔ v.length < u.length ∨ u.length = v.length ∧ List.Lex (· < ·) u v := by
  rw [revLT_def]

private lemma lex_irrefl {α : Type*} [Preorder α] (u : List α) : ¬ List.Lex (· < ·) u u :=
  irrefl_of (List.Lex (· < ·)) u

private lemma lex_trans {α : Type*} [Preorder α] {u v w : List α}
    (h1 : List.Lex (· < ·) u v) (h2 : List.Lex (· < ·) v w) : List.Lex (· < ·) u w := by
  induction u generalizing v w with
  | nil =>
    cases h1
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | cons a u ih =>
    cases v with
    | nil => cases h1
    | cons b v =>
      cases w with
      | nil => cases h2
      | cons c w =>
        cases h1 with
        | rel hab =>
          cases h2 with
          | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
          | cons _ => exact List.Lex.rel hab
        | cons h1' =>
          cases h2 with
          | rel hbc => exact List.Lex.rel hbc
          | cons h2' => exact List.Lex.cons (ih h1' h2')

private lemma lex_trichotomous {α : Type*} [LinearOrder α] (u v : List α) :
    List.Lex (· < ·) u v ∨ u = v ∨ List.Lex (· < ·) v u :=
  trichotomous_of (List.Lex (· < ·)) u v

theorem radLT_irrefl {α : Type*} [Preorder α] (u : List α) : ¬ radLT u u := by
  rw [radLT_iff]
  rintro (h | ⟨_, h⟩)
  · omega
  · exact lex_irrefl u h

theorem radLT_trans {α : Type*} [Preorder α] {u v w : List α}
    (h1 : radLT u v) (h2 : radLT v w) : radLT u w := by
  rw [radLT_iff] at h1 h2 ⊢
  rcases h1 with hlen1 | ⟨hlen1, hlex1⟩ <;> rcases h2 with hlen2 | ⟨hlen2, hlex2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨hlen1.trans hlen2, lex_trans hlex1 hlex2⟩

theorem radLT_trichotomous {α : Type*} [LinearOrder α] (u v : List α) :
    radLT u v ∨ u = v ∨ radLT v u := by
  rcases lt_trichotomy u.length v.length with hlt | hlen | hgt
  · exact Or.inl (radLT_iff.mpr (Or.inl hlt))
  · rcases lex_trichotomous u v with h | rfl | h
    · exact Or.inl (radLT_iff.mpr (Or.inr ⟨hlen, h⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (radLT_iff.mpr (Or.inr ⟨hlen.symm, h⟩)))
  · exact Or.inr (Or.inr (radLT_iff.mpr (Or.inl hgt)))

theorem revLT_irrefl {α : Type*} [Preorder α] (u : List α) : ¬ revLT u u := by
  rw [revLT_iff]
  rintro (h | ⟨_, h⟩)
  · omega
  · exact lex_irrefl u h

theorem revLT_trans {α : Type*} [Preorder α] {u v w : List α}
    (h1 : revLT u v) (h2 : revLT v w) : revLT u w := by
  rw [revLT_iff] at h1 h2 ⊢
  rcases h1 with hlen1 | ⟨hlen1, hlex1⟩ <;> rcases h2 with hlen2 | ⟨hlen2, hlex2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨hlen1.trans hlen2, lex_trans hlex1 hlex2⟩

theorem revLT_trichotomous {α : Type*} [LinearOrder α] (u v : List α) :
    revLT u v ∨ u = v ∨ revLT v u := by
  rcases lt_trichotomy v.length u.length with hlt | hlen | hgt
  · exact Or.inl (revLT_iff.mpr (Or.inl hlt))
  · rcases lex_trichotomous u v with h | rfl | h
    · exact Or.inl (revLT_iff.mpr (Or.inr ⟨hlen.symm, h⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (revLT_iff.mpr (Or.inr ⟨hlen, h⟩)))
  · exact Or.inr (Or.inr (revLT_iff.mpr (Or.inl hgt)))

/-- Signed digit words `{0, 1}D*` over `Fin d` (`2 ≤ d`). -/
@[expose] def SignWord (d : ℕ) (hd : 2 ≤ d) : Type :=
  { w : List (Fin d) // ∃ v : List (Fin d), w = ⟨0, by omega⟩ :: v ∨ w = ⟨1, hd⟩ :: v }

/-- The complement total order `u ≺ v` on words over `Fin d` (`2 ≤ d`) starting with `0` or `1`:
`1v₁ ≺ 0v₂`, `0v₁ ≺ 0v₂ ↔ 0v₁ <_{rad} 0v₂`, and `1v₁ ≺ 1v₂ ↔ 1v₁ <_{rev} 1v₂`. -/
def complementLT {d : ℕ} (hd : 2 ≤ d) (u v : List (Fin d)) : Prop :=
  (∃ u' v' : List (Fin d), u = ⟨1, hd⟩ :: u' ∧ v = ⟨0, by omega⟩ :: v') ∨
  (∃ u' v' : List (Fin d), u = ⟨0, by omega⟩ :: u' ∧ v = ⟨0, by omega⟩ :: v' ∧ radLT u v) ∨
  (∃ u' v' : List (Fin d), u = ⟨1, hd⟩ :: u' ∧ v = ⟨1, hd⟩ :: v' ∧ revLT u v)

theorem complementLT_def {d : ℕ} (hd : 2 ≤ d) (u v : List (Fin d)) :
    complementLT hd u v =
      ((∃ u' v' : List (Fin d), u = ⟨1, hd⟩ :: u' ∧ v = ⟨0, by omega⟩ :: v') ∨
       (∃ u' v' : List (Fin d), u = ⟨0, by omega⟩ :: u' ∧ v = ⟨0, by omega⟩ :: v' ∧
         radLT u v) ∨
       (∃ u' v' : List (Fin d), u = ⟨1, hd⟩ :: u' ∧ v = ⟨1, hd⟩ :: v' ∧ revLT u v)) := by
  rw [complementLT]

theorem complementLT_one_zero {d : ℕ} (hd : 2 ≤ d) (u' v' : List (Fin d)) :
    complementLT hd (⟨1, hd⟩ :: u') (⟨0, by omega⟩ :: v') :=
  Or.inl ⟨u', v', rfl, rfl⟩

theorem complementLT_zero_zero_iff {d : ℕ} (hd : 2 ≤ d) (u' v' : List (Fin d)) :
    complementLT hd (⟨0, by omega⟩ :: u') (⟨0, by omega⟩ :: v') ↔
      radLT (⟨0, by omega⟩ :: u') (⟨0, by omega⟩ :: v') := by
  rw [complementLT_def]
  constructor
  · rintro (⟨_, _, hu, _⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, hu, _⟩)
    · have h0 := List.cons.inj hu
      have hval := congrArg Fin.val h0.1
      simp at hval
    · exact h
    · have h0 := List.cons.inj hu
      have hval := congrArg Fin.val h0.1
      simp at hval
  · intro h
    exact Or.inr (Or.inl ⟨u', v', rfl, rfl, h⟩)

theorem complementLT_one_one_iff {d : ℕ} (hd : 2 ≤ d) (u' v' : List (Fin d)) :
    complementLT hd (⟨1, hd⟩ :: u') (⟨1, hd⟩ :: v') ↔
      revLT (⟨1, hd⟩ :: u') (⟨1, hd⟩ :: v') := by
  rw [complementLT_def]
  constructor
  · rintro (⟨_, _, _, hv⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, _, h⟩)
    · have h0 := List.cons.inj hv
      have hval := congrArg Fin.val h0.1
      simp at hval
    · have h0 := List.cons.inj hu
      have hval := congrArg Fin.val h0.1
      simp at hval
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨u', v', rfl, rfl, h⟩)

theorem complementLT_irrefl {d : ℕ} (hd : 2 ≤ d) (u : List (Fin d)) :
    ¬ complementLT hd u u := by
  rw [complementLT_def]
  rintro (⟨u', v', hu, hv⟩ | ⟨u', v', _, _, hrad⟩ | ⟨u', v', _, _, hrev⟩)
  · have h0 := List.cons.inj (hu.symm.trans hv)
    have hval := congrArg Fin.val h0.1
    simp at hval
  · exact radLT_irrefl u hrad
  · exact revLT_irrefl u hrev

theorem complementLT_trans {d : ℕ} (hd : 2 ≤ d) {u v w : List (Fin d)}
    (h1 : complementLT hd u v) (h2 : complementLT hd v w) : complementLT hd u w := by
  rw [complementLT_def] at h1 h2 ⊢
  rcases h1 with ⟨u', v', rfl, rfl⟩ | ⟨u', v', rfl, rfl, hrad1⟩ | ⟨u', v', rfl, rfl, hrev1⟩
  · rcases h2 with ⟨_, _, hv, _⟩ | ⟨_, w', _, rfl, _⟩ | ⟨_, _, hv, _⟩
    · cases (List.cons.inj hv).1
    · exact Or.inl ⟨u', w', rfl, rfl⟩
    · cases (List.cons.inj hv).1
  · rcases h2 with ⟨_, _, hv, _⟩ | ⟨_, w', _, rfl, hrad2⟩ | ⟨_, _, hv, _⟩
    · cases (List.cons.inj hv).1
    · exact Or.inr (Or.inl ⟨u', w', rfl, rfl, radLT_trans hrad1 hrad2⟩)
    · cases (List.cons.inj hv).1
  · rcases h2 with ⟨_, w', _, rfl⟩ | ⟨_, _, hv, _⟩ | ⟨_, w', _, rfl, hrev2⟩
    · exact Or.inl ⟨u', w', rfl, rfl⟩
    · cases (List.cons.inj hv).1
    · exact Or.inr (Or.inr ⟨u', w', rfl, rfl, revLT_trans hrev1 hrev2⟩)

theorem complementLT_asymm {d : ℕ} (hd : 2 ≤ d) {u v : List (Fin d)}
    (h1 : complementLT hd u v) (h2 : complementLT hd v u) : False :=
  complementLT_irrefl hd u (complementLT_trans hd h1 h2)

theorem complementLT_trichotomous {d : ℕ} (hd : 2 ≤ d) (u v : SignWord d hd) :
    complementLT hd u.1 v.1 ∨ u = v ∨ complementLT hd v.1 u.1 := by
  rcases u with ⟨u, u', rfl | rfl⟩ <;> rcases v with ⟨v, v', rfl | rfl⟩
  · rcases radLT_trichotomous (⟨0, by omega⟩ :: u') (⟨0, by omega⟩ :: v') with h | h | h
    · exact Or.inl ((complementLT_zero_zero_iff hd u' v').mpr h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr ((complementLT_zero_zero_iff hd v' u').mpr h))
  · exact Or.inr (Or.inr (complementLT_one_zero hd v' u'))
  · exact Or.inl (complementLT_one_zero hd u' v')
  · rcases revLT_trichotomous (⟨1, hd⟩ :: u') (⟨1, hd⟩ :: v') with h | h | h
    · exact Or.inl ((complementLT_one_one_iff hd u' v').mpr h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr ((complementLT_one_one_iff hd v' u').mpr h))

instance instLTComplement {d : ℕ} (hd : 2 ≤ d) : LT (SignWord d hd) where
  lt u v := complementLT hd u.1 v.1

theorem signWord_lt_iff {d : ℕ} (hd : 2 ≤ d) (u v : SignWord d hd) :
    u < v ↔ complementLT hd u.1 v.1 := Iff.rfl

theorem signWord_isStrictTotalOrder {d : ℕ} (hd : 2 ≤ d) :
    IsStrictTotalOrder (SignWord d hd) (· < ·) where
  irrefl u h := complementLT_irrefl hd u.1 h
  trans _ _ _ h1 h2 := complementLT_trans hd h1 h2
  trichotomous u v h1 h2 := by
    rcases complementLT_trichotomous hd u v with h | rfl | h
    · exact absurd h h1
    · rfl
    · exact absurd h h2

end OrdersOnWords

section MonotonicityAndImage

variable {A : Type*} [Fintype A]

private lemma tail_cast {η : WordMorphism A} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x : A) (n : ℕ)
    (hn₁ : n < (η.iterWord x k₁).length) (hn₂ : n < (η.iterWord x k₂).length) :
    tail η k₁ hk₁ x n hn₁ = tail η k₂ hk₂ x n hn₂ := by
  subst hk
  rfl

private lemma repWithPeriod_strictMono_pos {η : WordMorphism A} (hη : η.IsSubstitution)
    {u : ℤ → A} (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u)
    {n n' : ℤ} (hn : 0 ≤ n) (hnn' : n < n') :
    complementLT hη.two_le_maxImageLen
      (repWithPeriod hη p hu hseed n) (repWithPeriod hη p hu hseed n') := by
  have hp : 0 < p := (isTwoSidedPeriod_def η u p).mp hu |>.1
  have hn'_pos : 1 ≤ n' := by omega
  obtain ⟨hd'_pos, hd'_hlt, hrep'⟩ :=
    repWithPeriod_eq_cons_tail_pos hη p hu hseed hn'_pos
  by_cases hn0 : n = 0
  · rw [hn0, repWithPeriod_zero, hrep']
    change complementLT hη.two_le_maxImageLen [digitZero hη] _
    rw [show digitZero hη = (⟨0, by have := hη.two_le_maxImageLen; omega⟩ : Fin η.maxImageLen)
      from Fin.ext (by simp)]
    refine (complementLT_zero_zero_iff hη.two_le_maxImageLen [] _).mpr ?_
    rw [radLT_iff]
    left
    simp [hd'_pos]
  · have hn_pos : 1 ≤ n := by omega
    obtain ⟨hd_pos, hd_hlt, hrep⟩ := repWithPeriod_eq_cons_tail_pos hη p hu hseed hn_pos
    let k₁ := (repDecompWithPeriod p hu hseed n (by omega) (by omega)).1
    let k₂ := (repDecompWithPeriod p hu hseed n' (by omega) (by omega)).1
    have hsp1 := repDecompWithPeriod_spec_pos hu hseed hn_pos
    have hsp2 := repDecompWithPeriod_spec_pos hu hseed hn'_pos
    have hbd1 := rightPeriod_block_bounds hu.right rfl hsp1.1 hsp1.2.1 hsp1.2.2.1
      hsp1.2.2.2.1 hsp1.2.2.2.2
    have hbd2 := rightPeriod_block_bounds hu.right rfl hsp2.1 hsp2.2.1 hsp2.2.2.1
      hsp2.2.2.2.1 hsp2.2.2.2.2
    simp only [Nat.cast_zero] at hbd1 hbd2
    change (η.iterWord (u 0) (k₁ - p)).length ≤ n.toNat ∧
      n.toNat < (η.iterWord (u 0) k₁).length at hbd1
    change (η.iterWord (u 0) (k₂ - p)).length ≤ n'.toNat ∧
      n'.toNat < (η.iterWord (u 0) k₂).length at hbd2
    have hle_k : k₁ ≤ k₂ := by
      by_contra! hgt
      rcases hsp1.1 with ⟨m₁, hm₁⟩
      rcases hsp2.1 with ⟨m₂, hm₂⟩
      change k₁ = p * m₁ at hm₁
      change k₂ = p * m₂ at hm₂
      have hm_lt : m₂ < m₁ := by nlinarith
      have hkm : k₂ ≤ k₁ - p := by
        rw [hm₁, hm₂]
        have hm1_pos : 0 < m₁ := by omega
        calc p * m₂ ≤ p * (m₁ - 1) := Nat.mul_le_mul_left p (by omega)
          _ = p * m₁ - p := by
            conv_rhs => rw [show m₁ = (m₁ - 1) + 1 by omega, Nat.mul_add, Nat.mul_one,
              Nat.add_sub_cancel]
      have hlen_le : (η.iterWord (u 0) k₂).length ≤ (η.iterWord (u 0) (k₁ - p)).length :=
        hη.nonErasing.length_iterWord_mono (u 0) hkm
      have hlt_nat : n'.toNat < n.toNat := hbd2.2.trans_le (hlen_le.trans hbd1.1)
      omega
    rw [hrep, hrep']
    rw [show digitZero hη = (⟨0, by have := hη.two_le_maxImageLen; omega⟩ : Fin η.maxImageLen)
      from Fin.ext (by simp)]
    refine (complementLT_zero_zero_iff hη.two_le_maxImageLen _ _).mpr ?_
    rw [radLT_iff]
    rcases lt_or_eq_of_le hle_k with hlt_k | heq_k
    · left
      simpa using hlt_k
    · right
      refine ⟨by simp only [List.length_cons, length_tail]; exact congrArg (· + 1) heq_k,
        List.Lex.cons ?_⟩
      change List.Lex (· < ·) (tail η k₁ hd_pos (u 0) n.toNat hd_hlt)
        (tail η k₂ hd'_pos (u 0) n'.toNat hd'_hlt)
      have hlen_eq : (η.iterWord (u 0) k₁).length = (η.iterWord (u 0) k₂).length :=
        congrArg (fun k ↦ (η.iterWord (u 0) k).length) heq_k
      have hn_lt' : n.toNat < (η.iterWord (u 0) k₂).length := hd_hlt.trans_eq hlen_eq
      rw [tail_cast heq_k hd_pos hd'_pos (u 0) n.toNat hd_hlt hn_lt', tail_lex_iff_lt]
      omega

private lemma repWithPeriod_strictMono_neg {η : WordMorphism A} (hη : η.IsSubstitution)
    {u : ℤ → A} (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u)
    {n n' : ℤ} (hnn' : n < n') (hn' : n' < 0) :
    complementLT hη.two_le_maxImageLen
      (repWithPeriod hη p hu hseed n) (repWithPeriod hη p hu hseed n') := by
  have hn_neg2 : n ≤ -2 := by omega
  obtain ⟨hd_pos, hd_hlt, hrep⟩ := repWithPeriod_eq_cons_tail_neg hη p hu hseed hn_neg2
  by_cases hn'1 : n' = -1
  · rw [hn'1, repWithPeriod_neg_one, hrep]
    change complementLT hη.two_le_maxImageLen _ [digitOne hη]
    rw [show digitOne hη = (⟨1, hη.two_le_maxImageLen⟩ : Fin η.maxImageLen) from Fin.ext (by simp)]
    refine (complementLT_one_one_iff hη.two_le_maxImageLen _ []).mpr ?_
    rw [revLT_iff]
    left
    simp [hd_pos]
  · have hn'_neg2 : n' ≤ -2 := by omega
    obtain ⟨hd'_pos, hd'_hlt, hrep'⟩ :=
      repWithPeriod_eq_cons_tail_neg hη p hu hseed hn'_neg2
    let k₁ := (repDecompWithPeriod p hu hseed n (by omega) (by omega)).1
    let k₂ := (repDecompWithPeriod p hu hseed n' (by omega) (by omega)).1
    have hsp1 := repDecompWithPeriod_spec_neg hu hseed hn_neg2
    have hsp2 := repDecompWithPeriod_spec_neg hu hseed hn'_neg2
    have hbd1 := leftPeriod_block_bounds hu.left rfl hsp1.2.2.1 hsp1.2.2.2.1.1
      hsp1.2.2.2.1.2 hsp1.2.2.2.2.1 hn_neg2 hsp1.2.2.2.2.2
    have hbd2 := leftPeriod_block_bounds hu.left rfl hsp2.2.2.1 hsp2.2.2.2.1.1
      hsp2.2.2.2.1.2 hsp2.2.2.2.2.1 hn'_neg2 hsp2.2.2.2.2.2
    change -((η.iterWord (u (-1)) k₁).length : ℤ) ≤ n ∧
      n < -((η.iterWord (u (-1)) (k₁ - p)).length : ℤ) at hbd1
    change -((η.iterWord (u (-1)) k₂).length : ℤ) ≤ n' ∧
      n' < -((η.iterWord (u (-1)) (k₂ - p)).length : ℤ) at hbd2
    have hle_k : k₂ ≤ k₁ := by
      by_contra! hgt
      rcases hsp1.1 with ⟨m₁, hm₁⟩
      rcases hsp2.1 with ⟨m₂, hm₂⟩
      change k₁ = p * m₁ at hm₁
      change k₂ = p * m₂ at hm₂
      have hm_lt : m₁ < m₂ := by nlinarith
      have hkm : k₁ ≤ k₂ - p := by
        rw [hm₁, hm₂]
        have hm2_pos : 0 < m₂ := by omega
        calc p * m₁ ≤ p * (m₂ - 1) := Nat.mul_le_mul_left p (by omega)
          _ = p * m₂ - p := by
            conv_rhs => rw [show m₂ = (m₂ - 1) + 1 by omega, Nat.mul_add, Nat.mul_one,
              Nat.add_sub_cancel]
      have hlen_le : (η.iterWord (u (-1)) k₁).length ≤ (η.iterWord (u (-1)) (k₂ - p)).length :=
        hη.nonErasing.length_iterWord_mono (u (-1)) hkm
      have hle_z : -((η.iterWord (u (-1)) (k₂ - p)).length : ℤ) ≤
          -((η.iterWord (u (-1)) k₁).length : ℤ) := by omega
      have hlt_z : n' < n := hbd2.2.trans_le (hle_z.trans hbd1.1)
      omega
    rw [hrep, hrep']
    rw [show digitOne hη = (⟨1, hη.two_le_maxImageLen⟩ : Fin η.maxImageLen) from Fin.ext (by simp)]
    refine (complementLT_one_one_iff hη.two_le_maxImageLen _ _).mpr ?_
    rw [revLT_iff]
    rcases lt_or_eq_of_le hle_k with hlt_k | heq_k
    · left
      simpa using hlt_k
    · right
      refine ⟨by simp only [List.length_cons, length_tail]; exact congrArg (· + 1) heq_k.symm,
        List.Lex.cons ?_⟩
      change List.Lex (· < ·)
        (tail η k₁ hd_pos (u (-1)) ((η.iterWord (u (-1)) k₁).length - (-n).toNat) hd_hlt)
        (tail η k₂ hd'_pos (u (-1)) ((η.iterWord (u (-1)) k₂).length - (-n').toNat) hd'_hlt)
      have hlen_eq : (η.iterWord (u (-1)) k₁).length = (η.iterWord (u (-1)) k₂).length :=
        congrArg (fun k ↦ (η.iterWord (u (-1)) k).length) heq_k.symm
      have hlt_cast : (η.iterWord (u (-1)) k₁).length - (-n).toNat <
          (η.iterWord (u (-1)) k₂).length := hd_hlt.trans_eq hlen_eq
      rw [tail_cast heq_k.symm hd_pos hd'_pos (u (-1)) _ hd_hlt hlt_cast,
        tail_lex_iff_lt]
      have h1 : -((η.iterWord (u (-1)) k₁).length : ℤ) ≤ n := hbd1.1
      have h2 : -((η.iterWord (u (-1)) k₂).length : ℤ) ≤ n' := hbd2.1
      have hsub : (η.iterWord (u (-1)) k₁).length - (-n).toNat <
          (η.iterWord (u (-1)) k₂).length - (-n').toNat := by omega
      exact hsub

/-- Strict monotonicity for arbitrary period `p`: `repWithPeriod` is strictly increasing with
respect to `complementLT` (`≺`). -/
theorem repWithPeriod_strictMono {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) :
    ∀ ⦃n n' : ℤ⦄, n < n' →
      complementLT hη.two_le_maxImageLen
        (repWithPeriod hη p hu hseed n) (repWithPeriod hη p hu hseed n') := by
  intro n n' hnn'
  rcases lt_or_ge n 0 with hn | hn
  · rcases lt_or_ge n' 0 with hn' | hn'
    · exact repWithPeriod_strictMono_neg hη p hu hseed hnn' hn'
    · obtain ⟨v₁, hv₁, _⟩ := (repWithPeriod_head_and_length hη p hu hseed n).2 hn
      obtain ⟨v₂, hv₂, _⟩ := (repWithPeriod_head_and_length hη p hu hseed n').1 hn'
      rw [hv₁, hv₂,
        show digitOne hη = (⟨1, hη.two_le_maxImageLen⟩ : Fin η.maxImageLen) from Fin.ext (by simp),
        show digitZero hη = (⟨0, by have := hη.two_le_maxImageLen; omega⟩ : Fin η.maxImageLen)
          from Fin.ext (by simp)]
      exact complementLT_one_zero hη.two_le_maxImageLen v₁ v₂
  · exact repWithPeriod_strictMono_pos hη p hu hseed hn hnn'

/-- Strict monotonicity at canonical period: `rep` is strictly increasing with respect to
`complementLT` (`≺`). -/
theorem rep_strictMono {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u) :
    ∀ ⦃n n' : ℤ⦄, n < n' →
      complementLT hη.two_le_maxImageLen (rep hη hu hseed n) (rep hη hu hseed n') := by
  have hrep : rep hη hu hseed =
      repWithPeriod hη (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu) hseed :=
    funext (rep_def hη hu hseed)
  rw [hrep]
  exact repWithPeriod_strictMono hη _ (isTwoSidedPeriod_twoSidedPeriod η hu) hseed

/-- Injectivity of `repWithPeriod`. -/
theorem repWithPeriod_injective {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) :
    Function.Injective (repWithPeriod hη p hu hseed) := by
  intro n n' heq
  rcases lt_trichotomy n n' with h | rfl | h
  · exfalso
    have hlt := repWithPeriod_strictMono hη p hu hseed h
    rw [heq] at hlt
    exact complementLT_irrefl hη.two_le_maxImageLen _ hlt
  · rfl
  · exfalso
    have hlt := repWithPeriod_strictMono hη p hu hseed h
    rw [heq] at hlt
    exact complementLT_irrefl hη.two_le_maxImageLen _ hlt

/-- Injectivity of `rep`. -/
theorem rep_injective {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u) :
    Function.Injective (rep hη hu hseed) := by
  have hrep : rep hη hu hseed =
      repWithPeriod hη (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu) hseed :=
    funext (rep_def hη hu hseed)
  rw [hrep]
  exact repWithPeriod_injective hη _ (isTwoSidedPeriod_twoSidedPeriod η hu) hseed

private lemma take_p_admissibleDigits_eq_top {η : WordMorphism A} {x : A} {k p : ℕ}
    (_hk_pos : 0 < k) (hpk : p ≤ k) (seq : Fin k → List A × A)
    (hseq : η.IsLetterAdmissibleSeq x seq)
    (htop : η.IsLetterAdmissibleSeq x (fun j : Fin p ↦ seq ⟨k - p + j.1, by omega⟩)) :
    (admissibleDigits seq hseq).take p =
      admissibleDigits (fun j : Fin p ↦ seq ⟨k - p + j.1, by omega⟩) htop := by
  refine List.ext_getElem (by simp [hpk]) fun j hj₁ hj₂ ↦ ?_
  have hj : j < p := by simpa using hj₂
  have hj_adm : j < (admissibleDigits seq hseq).length := by simp; omega
  rw [List.getElem_take]
  apply Fin.ext
  simp only [getElem_admissibleDigits]
  exact congrArg (fun idx ↦ (seq idx).1.length) (Fin.ext (by simp; omega))

private lemma repWithPeriod_not_prefix_wMin {η : WordMorphism A} (hη : η.IsSubstitution)
    {u : ℤ → A} {p : ℕ} (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) (n : ℤ) :
    let hp := (isTwoSidedPeriod_def η u p).mp hu |>.1
    ¬ (digitZero hη :: wMin η hη.nonErasing p hp (u 0) <+: repWithPeriod hη p hu hseed n) := by
  intro hp hpref
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨v, hv, _⟩ := (repWithPeriod_head_and_length hη p hu hseed n).2 hn
    rw [hv] at hpref
    rcases hpref with ⟨t, ht⟩
    have h01 := (List.cons.inj ht).1
    exact (digitZero_ne_digitOne hη) h01
  · by_cases hn0 : n = 0
    · rw [hn0, repWithPeriod_zero] at hpref
      have hlen := hpref.length_le
      simp at hlen
      omega
    · have hn1 : 1 ≤ n := by omega
      have hne1 : n ≠ -1 := by omega
      have hsp := repDecompWithPeriod_spec_pos hu hseed hn1
      simp only [repWithPeriod_def, hn0, hne1, hn1, ↓reduceDIte, List.cons_prefix_cons] at hpref
      have hpk : p ≤ (repDecompWithPeriod p hu hseed n hn0 hne1).1 :=
        Nat.le_of_dvd hsp.2.1 hsp.1
      let seqTop : Fin p → List A × A :=
        fun j ↦ (repDecompWithPeriod p hu hseed n hn0 hne1).2
          ⟨(repDecompWithPeriod p hu hseed n hn0 hne1).1 - p + j.1, by omega⟩
      have htop_adm : η.IsLetterAdmissibleSeq (u 0) seqTop :=
        isLetterAdmissibleSeq_slice_top hpk hsp.2.2.1
      have htake_top := take_p_admissibleDigits_eq_top hsp.2.1 hpk
        (repDecompWithPeriod p hu hseed n hn0 hne1).2 hsp.2.2.1 htop_adm
      have htake_pref : (admissibleDigits _ hsp.2.2.1).take p =
          wMin η hη.nonErasing p hp (u 0) := by
        rcases hpref.2 with ⟨t, ht⟩
        have h := congrArg (List.take (wMin η hη.nonErasing p hp (u 0)).length) ht.symm
        rw [List.take_append_of_le_length le_rfl, List.take_length] at h
        simpa [length_wMin] using h
      have heq_wMin : admissibleDigits seqTop htop_adm = wMin η hη.nonErasing p hp (u 0) :=
        htake_top.symm.trans htake_pref
      have hall_nil := (admissibleDigits_eq_wMin_iff hη.nonErasing hp htop_adm).mp heq_wMin
      obtain ⟨i, hi_ge, hi_ne⟩ := hsp.2.2.2.1
      have hi_lt : i.1 < (repDecompWithPeriod p hu hseed n hn0 hne1).1 := i.isLt
      have hj := hall_nil ⟨i.1 - ((repDecompWithPeriod p hu hseed n hn0 hne1).1 - p), by omega⟩
      have hid : (⟨(repDecompWithPeriod p hu hseed n hn0 hne1).1 - p +
          (i.1 - ((repDecompWithPeriod p hu hseed n hn0 hne1).1 - p)), by omega⟩ :
            Fin (repDecompWithPeriod p hu hseed n hn0 hne1).1) = i := by
        ext; dsimp only; omega
      change ((repDecompWithPeriod p hu hseed n hn0 hne1).2
        ⟨(repDecompWithPeriod p hu hseed n hn0 hne1).1 - p +
          (i.1 - ((repDecompWithPeriod p hu hseed n hn0 hne1).1 - p)), by omega⟩).1 = [] at hj
      rw [hid] at hj
      exact hi_ne hj

private lemma repWithPeriod_not_prefix_wMax {η : WordMorphism A} (hη : η.IsSubstitution)
    {u : ℤ → A} {p : ℕ} (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) (n : ℤ) :
    let hp := (isTwoSidedPeriod_def η u p).mp hu |>.1
    ¬ (digitOne hη :: wMax η hη.nonErasing p hp (u (-1)) <+:
        repWithPeriod hη p hu hseed n) := by
  intro hp hpref
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨v, hv, _⟩ := (repWithPeriod_head_and_length hη p hu hseed n).1 hn
    rw [hv] at hpref
    rcases hpref with ⟨t, ht⟩
    have h01 := (List.cons.inj ht).1
    exact (digitZero_ne_digitOne hη).symm h01
  · by_cases hn1 : n = -1
    · rw [hn1, repWithPeriod_neg_one] at hpref
      have hlen := hpref.length_le
      simp at hlen
      omega
    · have hn2 : n ≤ -2 := by omega
      have hn0 : n ≠ 0 := by omega
      have hnot : ¬ (1 : ℤ) ≤ n := by omega
      have hsp := repDecompWithPeriod_spec_neg hu hseed hn2
      simp only [repWithPeriod_def, hn0, hn1, hnot, ↓reduceDIte, List.cons_prefix_cons] at hpref
      have hpk : p ≤ (repDecompWithPeriod p hu hseed n hn0 hn1).1 :=
        Nat.le_of_dvd hsp.2.1 hsp.1
      let seqTop : Fin p → List A × A :=
        fun j ↦ (repDecompWithPeriod p hu hseed n hn0 hn1).2
          ⟨(repDecompWithPeriod p hu hseed n hn0 hn1).1 - p + j.1, by omega⟩
      have htop_adm : η.IsLetterAdmissibleSeq (u (-1)) seqTop :=
        isLetterAdmissibleSeq_slice_top hpk hsp.2.2.1
      have htake_top := take_p_admissibleDigits_eq_top hsp.2.1 hpk
        (repDecompWithPeriod p hu hseed n hn0 hn1).2 hsp.2.2.1 htop_adm
      have htake_pref : (admissibleDigits _ hsp.2.2.1).take p =
          wMax η hη.nonErasing p hp (u (-1)) := by
        rcases hpref.2 with ⟨t, ht⟩
        have h := congrArg (List.take (wMax η hη.nonErasing p hp (u (-1))).length) ht.symm
        rw [List.take_append_of_le_length le_rfl, List.take_length] at h
        simpa [length_wMax] using h
      have heq_wMax : admissibleDigits seqTop htop_adm = wMax η hη.nonErasing p hp (u (-1)) :=
        htake_top.symm.trans htake_pref
      have hcond_eq := (admissibleDigits_eq_wMax_iff hη.nonErasing hp htop_adm).mp heq_wMax
      exact hsp.2.2.2.1.2 (by simpa [seqTop, Nat.add_comm] using hcond_eq)

/-- Exact image characterization (arbitrary period `p`): the range of `repWithPeriod` consists
precisely of the words of length `ℓ * p + 1` accepted by `twoSidedAutomaton η (u (-1)) (u 0)` that
begin with neither `0 W_min` nor `1 W_max`. -/
theorem mem_range_repWithPeriod_iff {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u)
    {w : List (Fin η.maxImageLen)} :
    w ∈ Set.range (repWithPeriod hη p hu hseed) ↔
      let hp := (isTwoSidedPeriod_def η u p).mp hu |>.1
      (∃ ℓ : ℕ, w.length = ℓ * p + 1) ∧
      w ∈ (twoSidedAutomaton η (u (-1)) (u 0)).accepts ∧
      ¬ (digitZero hη :: wMin η hη.nonErasing p hp (u 0) <+: w) ∧
      ¬ (digitOne hη :: wMax η hη.nonErasing p hp (u (-1)) <+: w) := by
  have hp : 0 < p := (isTwoSidedPeriod_def η u p).mp hu |>.1
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨?_, repWithPeriod_mem_accepts_twoSidedAutomaton hη p hu hseed n,
      repWithPeriod_not_prefix_wMin hη hu hseed n, repWithPeriod_not_prefix_wMax hη hu hseed n⟩
    have hhl := repWithPeriod_head_and_length hη p hu hseed n
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨v, hv, ℓ, hℓ⟩ := hhl.1 hn
      exact ⟨ℓ, by rw [hv, List.length_cons, hℓ, mul_comm]⟩
    · obtain ⟨v, hv, ℓ, hℓ⟩ := hhl.2 hn
      exact ⟨ℓ, by rw [hv, List.length_cons, hℓ, mul_comm]⟩
  · rintro ⟨⟨ℓ, hlen⟩, hw_acc, hw_min, hw_max⟩
    rcases (mem_accepts_twoSidedAutomaton_iff η hη (u (-1)) (u 0)).mp hw_acc with
      ⟨v, ⟨rfl, hv⟩ | ⟨rfl, hv⟩⟩
    · have hv_len : v.length = ℓ * p := by simp at hlen; omega
      cases ℓ with
      | zero =>
        have hvnil : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv_len)
        subst hvnil
        exact ⟨0, repWithPeriod_zero hη p hu hseed⟩
      | succ m =>
        have hv_pos : 0 < v.length := by rw [hv_len]; exact Nat.mul_pos (Nat.succ_pos m) hp
        obtain ⟨seq, hseq_adm, hseq_eq⟩ := exists_isLetterAdmissibleSeq_of_mem_accepts hv_pos hv
        have hpk : p ≤ v.length := by rw [hv_len]; exact Nat.le_mul_of_pos_left p (Nat.succ_pos m)
        let seqTop : Fin p → List A × A := fun j ↦ seq ⟨v.length - p + j.1, by omega⟩
        have htop_adm : η.IsLetterAdmissibleSeq (u 0) seqTop :=
          isLetterAdmissibleSeq_slice_top hpk hseq_adm
        have htake_top := take_p_admissibleDigits_eq_top hv_pos hpk seq hseq_adm htop_adm
        have hne_wMin : admissibleDigits seqTop htop_adm ≠ wMin η hη.nonErasing p hp (u 0) := by
          intro heq
          apply hw_min
          rw [List.cons_prefix_cons]
          refine ⟨rfl, ?_⟩
          rw [← hseq_eq, ← heq, ← htake_top]
          exact List.take_prefix _ _
        have hall_not_nil : ∃ j : Fin p, (seqTop j).1 ≠ [] := by
          by_contra! hall
          exact hne_wMin ((admissibleDigits_eq_wMin_iff hη.nonErasing hp htop_adm).mpr hall)
        obtain ⟨j₀, hj₀⟩ := hall_not_nil
        have hne_i : ∃ i : Fin v.length, v.length - p ≤ i.1 ∧ (seq i).1 ≠ [] :=
          ⟨⟨v.length - p + j₀.1, by omega⟩, by dsimp only; omega, hj₀⟩
        let n : ℤ := (η.admissibleLengthSum seq : ℤ)
        have hn_pos : 1 ≤ n := by
          have hpos_sum : 0 < η.admissibleLengthSum seq := by
            obtain ⟨i, _, hi⟩ := hne_i
            have hterm : 0 < ((η.pow i.1).expand (seq i).1).length :=
              List.length_pos_of_ne_nil ((hη.nonErasing.pow i.1).expand_ne_nil_of_ne_nil hi)
            rw [admissibleLengthSum_def]
            exact Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) (Finset.mem_univ i) |>.trans_lt'
              hterm
          omega
        have hinf_eq : List.infPrefix (fun t : ℕ ↦ u t) n.toNat = η.admissibleWord seq := by
          have hpref := η.admissibleWord_prefix_iterWord hv_pos hseq_adm
          have hinf := hu.right.infPrefix_iterWord_mul (m + 1)
          simp only [Nat.cast_zero] at hinf
          rw [show p * (m + 1) = v.length by rw [hv_len, Nat.mul_comm]] at hinf
          rw [← hinf] at hpref
          rcases (List.prefix_append _ _).trans hpref with ⟨t, ht⟩
          have hlen_le : n.toNat ≤ (η.iterWord (u 0) v.length).length := by
            change (η.admissibleLengthSum seq : ℤ).toNat ≤ _
            rw [Int.toNat_natCast]
            exact (η.admissibleLengthSum_lt_iterWord hv_pos hseq_adm).le
          have htake := congrArg (List.take n.toNat) ht
          have hlen_w : (η.admissibleWord seq).length = n.toNat := by
            rw [length_admissibleWord]; change _ = (η.admissibleLengthSum seq : ℤ).toNat; omega
          rw [List.take_left' hlen_w, List.infPrefix_take, Nat.min_eq_left hlen_le] at htake
          exact htake.symm
        have huniq : repDecompWithPeriod p hu hseed n (by omega) (by omega) = ⟨v.length, seq⟩ := by
          have hsp := repDecompWithPeriod_spec_pos hu hseed hn_pos
          exact (existsUnique_dumontThomas_right_period (isGrowingSeed_iff.mp hseed).2 hu.right rfl
            (by omega : 1 ≤ n.toNat)).unique
            ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩
            ⟨⟨m + 1, show v.length = p * (m + 1) by rw [hv_len, Nat.mul_comm]⟩, hv_pos,
              hseq_adm, hne_i, hinf_eq⟩
        refine ⟨n, ?_⟩
        simp only [repWithPeriod_def, show n ≠ 0 by omega, show n ≠ -1 by omega, hn_pos,
          ↓reduceDIte]
        congr 1
        have hsp := repDecompWithPeriod_spec_pos hu hseed hn_pos
        exact (admissibleDigits_eq_of_decomp huniq (congrArg Sigma.fst huniq) hsp.2.2.1
          hseq_adm).trans hseq_eq
    · have hv_len : v.length = ℓ * p := by simp at hlen; omega
      cases ℓ with
      | zero =>
        have hvnil : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv_len)
        subst hvnil
        exact ⟨-1, repWithPeriod_neg_one hη p hu hseed⟩
      | succ m =>
        have hv_pos : 0 < v.length := by rw [hv_len]; exact Nat.mul_pos (Nat.succ_pos m) hp
        obtain ⟨seq, hseq_adm, hseq_eq⟩ := exists_isLetterAdmissibleSeq_of_mem_accepts hv_pos hv
        have hpk : p ≤ v.length := by rw [hv_len]; exact Nat.le_mul_of_pos_left p (Nat.succ_pos m)
        let seqTop : Fin p → List A × A := fun j ↦ seq ⟨v.length - p + j.1, by omega⟩
        have htop_adm : η.IsLetterAdmissibleSeq (u (-1)) seqTop :=
          isLetterAdmissibleSeq_slice_top hpk hseq_adm
        have htake_top := take_p_admissibleDigits_eq_top hv_pos hpk seq hseq_adm htop_adm
        have hne_wMax : admissibleDigits seqTop htop_adm ≠ wMax η hη.nonErasing p hp (u (-1)) := by
          intro heq
          apply hw_max
          rw [List.cons_prefix_cons]
          refine ⟨rfl, ?_⟩
          rw [← hseq_eq, ← heq, ← htake_top]
          exact List.take_prefix _ _
        have hcond : η.admissibleWord seqTop ++ [(seqTop ⟨0, hp⟩).2] ≠ η.iterWord (u (-1)) p := by
          intro heq
          exact hne_wMax ((admissibleDigits_eq_wMax_iff hη.nonErasing hp htop_adm).mpr heq)
        have hpref_p := η.admissibleWord_prefix_iterWord hp htop_adm
        rcases hpref_p with ⟨t_p, ht_p⟩
        have ht_ne : t_p ≠ [] := by
          intro hnil; rw [hnil, List.append_nil] at ht_p; exact hcond ht_p
        have hbsuf : [u (-1)] <:+ η.iterWord (u (-1)) p := by
          rw [iterWord_eq_mapLetter_pow]; exact hu.left.suffix_pow
        have hb_suf_t : [u (-1)] <:+ t_p := by
          rcases hbsuf with ⟨s, hs⟩
          have hlast : t_p.getLast ht_ne = u (-1) := by
            have hrev := congrArg List.reverse (ht_p.trans hs.symm)
            rw [List.reverse_append, List.reverse_append, List.reverse_singleton,
              ← List.dropLast_append_getLast ht_ne, List.reverse_append,
              List.reverse_singleton] at hrev
            exact (by simpa using hrev : t_p.getLast ht_ne = u (-1) ∧ _).1
          rw [← List.dropLast_append_getLast ht_ne, hlast]
          exact ⟨t_p.dropLast, rfl⟩
        have hlen_t : (η.iterWord (u (-1)) (v.length - p)).length ≤
            ((η.pow (v.length - p)).expand t_p).length := by
          rw [iterWord_def]
          rcases hb_suf_t with ⟨s, hs⟩
          rw [← hs, expand_append, List.length_append]
          exact Nat.le_add_left _ _
        have hlen_iter : (η.iterWord (u (-1)) v.length).length =
            ((η.pow (v.length - p)).expand
              (η.admissibleWord seqTop ++ [(seqTop ⟨0, hp⟩).2])).length +
              ((η.pow (v.length - p)).expand t_p).length := by
          have hk_eq : v.length = (v.length - p) + p := by omega
          conv_lhs => rw [iterWord_def, hk_eq, WordMorphism.pow_add, expand_comp, ← iterWord_def,
            ← ht_p, expand_append, List.length_append]
        have hbot_lt :
            (η.admissibleWord (fun j : Fin (v.length - p) ↦ seq ⟨j.1, by omega⟩)).length <
              (η.iterWord (seqTop ⟨0, hp⟩).2 (v.length - p)).length := by
          by_cases hkp0 : v.length - p = 0
          · have hzero : (η.admissibleWord (fun j : Fin (v.length - p) ↦
                seq ⟨j.1, by omega⟩)).length = 0 := by
              rw [length_admissibleWord, admissibleLengthSum_def]
              exact Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; omega
            rw [hzero, hkp0, iterWord_zero, List.length_singleton]
            exact Nat.zero_lt_one
          · have hkp_pos : 0 < v.length - p := Nat.pos_of_ne_zero hkp0
            have hkp_lt : v.length - p < v.length := by omega
            let seqBot : Fin (v.length - p) → List A × A := fun j ↦ seq ⟨j.1, by omega⟩
            have hbot_adm : η.IsLetterAdmissibleSeq (seqTop ⟨0, hp⟩).2 seqBot := by
              simpa [seqTop, seqBot] using isLetterAdmissibleSeq_slice_bot hkp_lt hseq_adm
            have hlt_b := η.admissibleLengthSum_lt_iterWord hkp_pos hbot_adm
            rwa [← length_admissibleWord] at hlt_b
        have hsum_lt : η.admissibleLengthSum seq <
            ((η.pow (v.length - p)).expand
              (η.admissibleWord seqTop ++ [(seqTop ⟨0, hp⟩).2])).length := by
          have hsplit : η.admissibleLengthSum seq =
              ((η.pow (v.length - p)).expand (η.admissibleWord seqTop)).length +
                (η.admissibleWord (fun j : Fin (v.length - p) ↦ seq ⟨j.1, by omega⟩)).length := by
            rw [← length_admissibleWord, admissibleWord_split_sub hpk seq, List.length_append]
          rw [hsplit, expand_append, expand_singleton, List.length_append,
            ← iterWord_eq_mapLetter_pow]
          exact Nat.add_lt_add_left hbot_lt _
        have hiter_vp_pos : 1 ≤ (η.iterWord (u (-1)) (v.length - p)).length :=
          hη.nonErasing.length_iterWord_pos (u (-1)) (v.length - p)
        let n : ℤ := (η.admissibleLengthSum seq : ℤ) -
          ((η.iterWord (u (-1)) v.length).length : ℤ)
        have hn_neg2 : n ≤ -2 := by dsimp only [n]; omega
        have hle_n : -((η.iterWord (u (-1)) v.length).length : ℤ) ≤ n := by
          dsimp only [n]; omega
        have hslice_eq : (leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
            (η.iterWord (u (-1)) v.length).length).take
            ((η.iterWord (u (-1)) v.length).length - (-n).toNat) = η.admissibleWord seq := by
          have hslice := hu.left.leftSlice_iterWord_mul (m + 1)
          change leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
              (η.iterWord (u (-1)) (p * (m + 1))).length =
            η.iterWord (u (-1)) (p * (m + 1)) at hslice
          rw [show p * (m + 1) = v.length by rw [hv_len, Nat.mul_comm]] at hslice
          have hsub_len : (η.iterWord (u (-1)) v.length).length - (-n).toNat =
              (η.admissibleWord seq).length := by
            rw [length_admissibleWord]
            dsimp only [n]
            omega
          rw [hslice, hsub_len]
          have hpref := η.admissibleWord_prefix_iterWord hv_pos hseq_adm
          rcases (List.prefix_append _ _).trans hpref with ⟨t, ht⟩
          have htake := congrArg (List.take (η.admissibleWord seq).length) ht
          rw [List.take_left' rfl] at htake
          exact htake.symm
        have hcond_orig : η.admissibleWord (fun j : Fin p ↦ seq ⟨v.length - p + j.1, by omega⟩) ++
            [(seq ⟨v.length - p, by omega⟩).2] ≠ η.iterWord (u (-1)) p := by
          simpa [seqTop, Nat.add_comm] using hcond
        have huniq : repDecompWithPeriod p hu hseed n (by omega) (by omega) = ⟨v.length, seq⟩ := by
          have hsp := repDecompWithPeriod_spec_neg hu hseed hn_neg2
          exact (existsUnique_dumontThomas_left_period (isGrowingSeed_iff.mp hseed).1 hu.left rfl
            hn_neg2).unique
            ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩
            ⟨⟨m + 1, show v.length = p * (m + 1) by rw [hv_len, Nat.mul_comm]⟩, hv_pos,
              hseq_adm, ⟨⟨hp, hpk⟩, hcond_orig⟩, ⟨hle_n, hslice_eq⟩⟩
        refine ⟨n, ?_⟩
        have hnot : ¬ (1 : ℤ) ≤ n := by omega
        simp only [repWithPeriod_def, show n ≠ 0 by omega, show n ≠ -1 by omega, hnot, ↓reduceDIte]
        congr 1
        have hsp := repDecompWithPeriod_spec_neg hu hseed hn_neg2
        exact (admissibleDigits_eq_of_decomp huniq (congrArg Sigma.fst huniq) hsp.2.2.1
          hseq_adm).trans hseq_eq
where
  admissibleDigits_eq_of_decomp {η : WordMorphism A} {x : A} {k₁ k₂ : ℕ}
      {seq₁ : Fin k₁ → List A × A} {seq₂ : Fin k₂ → List A × A}
      (heq : (⟨k₁, seq₁⟩ : Σ k : ℕ, Fin k → List A × A) = ⟨k₂, seq₂⟩)
      (hk : k₁ = k₂)
      (h₁ : η.IsLetterAdmissibleSeq x seq₁) (h₂ : η.IsLetterAdmissibleSeq x seq₂) :
      admissibleDigits seq₁ h₁ = admissibleDigits seq₂ h₂ := by
    subst hk
    cases heq
    rfl

/-- Exact image characterization of canonical `rep` at the minimal period of `u`. -/
theorem mem_range_rep_iff {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u)
    {w : List (Fin η.maxImageLen)} :
    w ∈ Set.range (rep hη hu hseed) ↔
      (∃ ℓ : ℕ, w.length = ℓ * twoSidedPeriod η hu + 1) ∧
      w ∈ (twoSidedAutomaton η (u (-1)) (u 0)).accepts ∧
      ¬ (digitZero hη :: wMin η hη.nonErasing (twoSidedPeriod η hu)
          (twoSidedPeriod_pos η hu) (u 0) <+: w) ∧
      ¬ (digitOne hη :: wMax η hη.nonErasing (twoSidedPeriod η hu)
          (twoSidedPeriod_pos η hu) (u (-1)) <+: w) := by
  have hrep : rep hη hu hseed =
      repWithPeriod hη (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu) hseed :=
    funext (rep_def hη hu hseed)
  rw [hrep]
  exact mem_range_repWithPeriod_iff hη (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu)
    hseed

/-- General order-uniqueness principle on `ℤ`: two strictly increasing maps `ℤ → α` into a
strict order with identical range and identical value at `0` must be equal everywhere. -/
theorem eq_of_strictMono_range_zero {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {f g : ℤ → α}
    (hf : ∀ ⦃m n : ℤ⦄, m < n → r (f m) (f n))
    (hg : ∀ ⦃m n : ℤ⦄, m < n → r (g m) (g n))
    (hrange : Set.range f = Set.range g) (h0 : f 0 = g 0) : f = g := by
  have hnonneg : ∀ k : ℕ, f k = g k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hfm : f (k + 1) ∈ Set.range g := hrange ▸ ⟨(k + 1 : ℤ), rfl⟩
      rcases hfm with ⟨m, hm⟩
      have hgm_lt : r (g k) (g m) := by
        rw [← ih, hm]
        exact hf (by omega)
      have hkm : (k : ℤ) < m := by
        by_contra! hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hirr _ hgm_lt
        · exact hirr _ (htrans hgm_lt (hg hlt))
      have hgk : g (k + 1) ∈ Set.range f := hrange.symm ▸ ⟨(k + 1 : ℤ), rfl⟩
      rcases hgk with ⟨j, hj⟩
      have hfj_lt : r (f k) (f j) := by
        rw [ih, hj]
        exact hg (by omega)
      have hkj : (k : ℤ) < j := by
        by_contra! hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hirr _ hfj_lt
        · exact hirr _ (htrans hfj_lt (hf hlt))
      have hm_eq : m = (k : ℤ) + 1 := by
        by_contra hne
        have hlt_m : (k : ℤ) + 1 < m := by omega
        have h1 : r (g (k + 1)) (f (k + 1)) := by
          rw [← hm]
          exact hg hlt_m
        have h2 : r (f (k + 1)) (g (k + 1)) ∨ f (k + 1) = g (k + 1) := by
          rcases eq_or_lt_of_le (by omega : (k : ℤ) + 1 ≤ j) with hj1 | hj1
          · exact Or.inr ((congrArg f hj1).trans hj)
          · exact Or.inl (by rw [← hj]; exact hf hj1)
        rcases h2 with h2 | h2
        · exact hirr _ (htrans h1 h2)
        · rw [h2] at h1
          exact hirr _ h1
      push_cast
      rw [← hm, hm_eq]
  have hneg : ∀ k : ℕ, f (-(k : ℤ)) = g (-(k : ℤ)) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hfm : f (-((k : ℤ) + 1)) ∈ Set.range g := hrange ▸ ⟨-((k : ℤ) + 1), rfl⟩
      rcases hfm with ⟨m, hm⟩
      have hgm_lt : r (g m) (g (-k)) := by
        rw [hm, ← ih]
        exact hf (by omega)
      have hmk : m < -(k : ℤ) := by
        by_contra! hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hirr _ hgm_lt
        · exact hirr _ (htrans hgm_lt (hg hlt))
      have hgk : g (-((k : ℤ) + 1)) ∈ Set.range f := hrange.symm ▸ ⟨-((k : ℤ) + 1), rfl⟩
      rcases hgk with ⟨j, hj⟩
      have hfj_lt : r (f j) (f (-k)) := by
        rw [hj, ih]
        exact hg (by omega)
      have hjk : j < -(k : ℤ) := by
        by_contra! hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hirr _ hfj_lt
        · exact hirr _ (htrans hfj_lt (hf hlt))
      have hm_eq : m = -((k : ℤ) + 1) := by
        by_contra hne
        have hlt_m : m < -((k : ℤ) + 1) := by omega
        have h1 : r (f (-((k : ℤ) + 1))) (g (-((k : ℤ) + 1))) := by
          rw [← hm]
          exact hg hlt_m
        have h2 : r (g (-((k : ℤ) + 1))) (f (-((k : ℤ) + 1))) ∨
            g (-((k : ℤ) + 1)) = f (-((k : ℤ) + 1)) := by
          rcases eq_or_lt_of_le (by omega : j ≤ -((k : ℤ) + 1)) with hj1 | hj1
          · exact Or.inr (hj.symm.trans (congrArg f hj1))
          · exact Or.inl (by rw [← hj]; exact hf hj1)
        rcases h2 with h2 | h2
        · exact hirr _ (htrans h1 h2)
        · rw [h2] at h1
          exact hirr _ h1
      push_cast
      rw [← hm, hm_eq]
  funext n
  rcases le_or_gt 0 n with hn | hn
  · have h := hnonneg n.toNat
    have hnn : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    rwa [hnn] at h
  · have h := hneg (-n).toNat
    have hnn : -((-n).toNat : ℤ) = n := by omega
    rwa [hnn] at h

/-- Order-theoretic uniqueness characterization (arbitrary period `p`): a map
`f : ℤ → List (Fin η.maxImageLen)` equals `repWithPeriod` if and only if `f` is strictly increasing
for `complementLT` (`≺`), has the exact accepted non-prolongable image, and maps `0 ↦ [0]`. -/
theorem eq_repWithPeriod_of_strictMono_range_zero {η : WordMorphism A} (hη : η.IsSubstitution)
    {u : ℤ → A} (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u)
    (f : ℤ → List (Fin η.maxImageLen)) :
    let hp := (isTwoSidedPeriod_def η u p).mp hu |>.1
    f = repWithPeriod hη p hu hseed ↔
      (∀ ⦃n n' : ℤ⦄, n < n' → complementLT hη.two_le_maxImageLen (f n) (f n')) ∧
      Set.range f = { w : List (Fin η.maxImageLen) |
        (∃ ℓ : ℕ, w.length = ℓ * p + 1) ∧
        w ∈ (twoSidedAutomaton η (u (-1)) (u 0)).accepts ∧
        ¬ (digitZero hη :: wMin η hη.nonErasing p hp (u 0) <+: w) ∧
        ¬ (digitOne hη :: wMax η hη.nonErasing p hp (u (-1)) <+: w) } ∧
      f 0 = [digitZero hη] := by
  intro hp
  have hrange_rep : Set.range (repWithPeriod hη p hu hseed) =
      { w : List (Fin η.maxImageLen) |
        (∃ ℓ : ℕ, w.length = ℓ * p + 1) ∧
        w ∈ (twoSidedAutomaton η (u (-1)) (u 0)).accepts ∧
        ¬ (digitZero hη :: wMin η hη.nonErasing p hp (u 0) <+: w) ∧
        ¬ (digitOne hη :: wMax η hη.nonErasing p hp (u (-1)) <+: w) } := by
    ext w
    exact mem_range_repWithPeriod_iff hη p hu hseed
  constructor
  · rintro rfl
    exact ⟨repWithPeriod_strictMono hη p hu hseed, hrange_rep,
      repWithPeriod_zero hη p hu hseed⟩
  · rintro ⟨hf_mono, hf_range, hf_zero⟩
    exact eq_of_strictMono_range_zero (complementLT_irrefl hη.two_le_maxImageLen)
      (complementLT_trans hη.two_le_maxImageLen) hf_mono (repWithPeriod_strictMono hη p hu hseed)
      (hf_range.trans hrange_rep.symm) (hf_zero.trans (repWithPeriod_zero hη p hu hseed).symm)

/-- Order-theoretic uniqueness characterization for canonical `rep`: a map
`f : ℤ → List (Fin η.maxImageLen)` equals `rep` iff `f` is strictly increasing for `complementLT`,
has the canonical accepted non-prolongable image, and maps `0 ↦ [0]`. -/
theorem eq_rep_of_strictMono_range_zero {η : WordMorphism A} (hη : η.IsSubstitution)
    {u : ℤ → A} (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u)
    (f : ℤ → List (Fin η.maxImageLen)) :
    f = rep hη hu hseed ↔
      (∀ ⦃n n' : ℤ⦄, n < n' → complementLT hη.two_le_maxImageLen (f n) (f n')) ∧
      Set.range f = { w : List (Fin η.maxImageLen) |
        (∃ ℓ : ℕ, w.length = ℓ * twoSidedPeriod η hu + 1) ∧
        w ∈ (twoSidedAutomaton η (u (-1)) (u 0)).accepts ∧
        ¬ (digitZero hη :: wMin η hη.nonErasing (twoSidedPeriod η hu)
            (twoSidedPeriod_pos η hu) (u 0) <+: w) ∧
        ¬ (digitOne hη :: wMax η hη.nonErasing (twoSidedPeriod η hu)
            (twoSidedPeriod_pos η hu) (u (-1)) <+: w) } ∧
      f 0 = [digitZero hη] := by
  have hrep : rep hη hu hseed =
      repWithPeriod hη (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu) hseed :=
    funext (rep_def hη hu hseed)
  rw [hrep]
  exact eq_repWithPeriod_of_strictMono_range_zero hη (twoSidedPeriod η hu)
    (isTwoSidedPeriod_twoSidedPeriod η hu) hseed f

end MonotonicityAndImage

end Papers.arxiv_2302_14481
