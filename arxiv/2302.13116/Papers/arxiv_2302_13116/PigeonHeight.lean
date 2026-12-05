module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.MatchingRel
public import Papers.arxiv_2302_13116.NestingQuasi
public import Papers.arxiv_2302_13116.Straubing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pigeonhole Decomposition, Bounded-Height Languages, and Nesting Monotonicity (Section 5.3)

This module formalizes three reusable combinatorial pillars for Section 5.3 of *"The
$\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* `claim_pigeon` (Claim `claim pigeon`, `longversion.tex:4552`): decomposing any finite sequence
  $e_0, \ldots, e_{h-1}$ in a finite set $O$ into at most $|O|$ repetitive intervals and gaps
  whose total size plus $q$ is at most $3 |O|$.
* `heightBoundLang_isFOPlus` (`longversion.tex:4850–4981`): the bounded-height language
  $L_{p, q}$ over $\Gamma_p = \{-p, \ldots, p\}$ is recognized by a finite aperiodic monoid
  $M_{p, q}$ and is therefore $\mathrm{FO}[+]$-definable via Straubing's theorem.
* `nestingDepth_le_of_wellMatched_infix`: monotonicity of nesting depth for well-matched infixes
  of well-matched words.

## Main definitions

* `deltaP`, `deltaPList`, `heightBoundLang`

## Main results

* `claim_pigeon`: Claim `claim pigeon` (`longversion.tex:4552`)
* `heightBoundLang_isFOPlus`: $\mathrm{FO}[+]$-definability of $L_{p, q}$
* `nestingDepth_le_of_wellMatched_infix`: nesting-depth monotonicity on well-matched infixes
-/

public section

namespace Papers.arxiv_2302_13116

open WordFOFormula

/-! ### Claim `claim pigeon` (`longversion.tex:4552`) -/

/-- **Claim `claim pigeon`** (`longversion.tex:4552`): for any nonempty finite sequence
`e : Fin h → O` in a finite type `O`, there exist `q ≤ |O|` and indices
`0 = t 0 ≤ s 0 < t 1 ≤ s 1 < ⋯ < t q ≤ s q = h - 1` such that `e (s p) = e (t (p + 1))`
for all `p < q` and `q + ∑ p, ((s p).val - (t p).val + 1) ≤ 3 * |O|`. -/
theorem claim_pigeon {O : Type*} [Fintype O] {h : ℕ} (hh : 0 < h) (e : Fin h → O) :
    ∃ (q : ℕ) (t s : Fin (q + 1) → Fin h),
      (t 0).val = 0 ∧
      (s (Fin.last q)).val = h - 1 ∧
      (∀ p : Fin (q + 1), (t p).val ≤ (s p).val) ∧
      (∀ p : Fin q, (s p.castSucc).val < (t p.succ).val ∧ e (s p.castSucc) = e (t p.succ)) ∧
      q ≤ Fintype.card O ∧
      q + ∑ p : Fin (q + 1), ((s p).val - (t p).val + 1) ≤ 3 * Fintype.card O := by
  classical
  -- `lam z` is the maximum index in `Fin h` sharing the value `e z`.
  let lam : Fin h → Fin h := fun z =>
    (Finset.univ.filter fun l : Fin h => e l = e z).max' ⟨z, by simp⟩
  have hlam_ge : ∀ z : Fin h, z.val ≤ (lam z).val := fun z =>
    Finset.le_max' _ z (by simp)
  have hlam_eq : ∀ z : Fin h, e (lam z) = e z := fun z =>
    (Finset.mem_filter.mp
      (Finset.max'_mem (Finset.univ.filter fun l : Fin h => e l = e z) ⟨z, by simp⟩)).2
  have hlam_max : ∀ z l : Fin h, e l = e z → l.val ≤ (lam z).val := fun z l hl =>
    Finset.le_max' _ l (by simp [hl])
  have hlam_idem : ∀ z : Fin h, lam (lam z) = lam z := fun z => by
    apply Fin.ext
    exact le_antisymm (hlam_max z (lam (lam z)) ((hlam_eq (lam z)).trans (hlam_eq z)))
      (hlam_ge (lam z))
  let lamImg : Finset (Fin h) := Finset.univ.image lam
  have hcard_lam : lamImg.card ≤ Fintype.card O := by
    have hinj : Set.InjOn e (lamImg : Set (Fin h)) := by
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      obtain ⟨a₀, _, rfl⟩ := ha
      obtain ⟨b₀, _, rfl⟩ := hb
      have heab : e a₀ = e b₀ := (hlam_eq a₀).symm.trans (heq.trans (hlam_eq b₀))
      exact Fin.ext (le_antisymm
        (hlam_max b₀ (lam a₀) ((hlam_eq a₀).trans heab))
        (hlam_max a₀ (lam b₀) ((hlam_eq b₀).trans heab.symm)))
    calc lamImg.card = (lamImg.image e).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card O := Finset.card_univ
  -- Build the decomposition greedily starting from any `cur : Fin h` by strong induction on
  -- `h - 1 - cur.val`.
  have hbuild : ∀ (n : ℕ) (cur : Fin h), h - 1 - cur.val ≤ n →
      ∃ (q : ℕ) (t s : Fin (q + 1) → Fin h),
        t 0 = cur ∧
        (s (Fin.last q)).val = h - 1 ∧
        (∀ p : Fin (q + 1), (t p).val ≤ (s p).val) ∧
        (∀ p : Fin q, (s p.castSucc).val < (t p.succ).val ∧
          e (s p.castSucc) = e (t p.succ) ∧ t p.succ ∈ lamImg) ∧
        (∀ p : Fin (q + 1), ∀ z : Fin h, (t p).val ≤ z.val → z.val ≤ (s p).val →
          z ≠ s p ∨ p = Fin.last q → z ∈ lamImg) := by
    intro n
    induction n with
    | zero =>
      intro cur hcur
      have hlast : cur.val = h - 1 := by have := cur.isLt; omega
      refine ⟨0, ![cur], ![cur], rfl, hlast, fun p => by fin_cases p; exact le_rfl,
        fun p => p.elim0, fun p z h1 h2 _ => ?_⟩
      fin_cases p
      change cur.val ≤ z.val at h1
      change z.val ≤ cur.val at h2
      have hz : z = cur := Fin.ext (by omega)
      rw [hz]
      have hlam_cur : lam cur = cur := Fin.ext (by
        have h1' := hlam_ge cur; have h2' := (lam cur).isLt; omega)
      exact Finset.mem_image.mpr ⟨cur, Finset.mem_univ _, hlam_cur⟩
    | succ n ih =>
      intro cur hcur
      let S : Finset (Fin h) := Finset.univ.filter fun z : Fin h => cur ≤ z ∧ z < lam z
      by_cases hSne : S.Nonempty
      · let s0 : Fin h := S.min' hSne
        have hs0_mem : s0 ∈ S := Finset.min'_mem S hSne
        have hcur_le : cur.val ≤ s0.val := (Finset.mem_filter.mp hs0_mem).2.1
        have hs0_lt : s0.val < (lam s0).val := (Finset.mem_filter.mp hs0_mem).2.2
        let t1 : Fin h := lam s0
        have ht1_rem : h - 1 - t1.val ≤ n := by have := t1.isLt; omega
        obtain ⟨q', t', s', ht'0, hs'last, hle', hrep', hlam'⟩ := ih t1 ht1_rem
        let t : Fin (q' + 2) → Fin h := Fin.cons cur t'
        let s : Fin (q' + 2) → Fin h := Fin.cons s0 s'
        refine ⟨q' + 1, t, s, rfl, ?_, ?_, ?_, ?_⟩
        · have hls : Fin.last (q' + 1) = (Fin.last q').succ := rfl
          rw [hls]; simpa [s] using hs'last
        · intro p
          refine Fin.cases ?_ ?_ p
          · exact hcur_le
          · intro p'; exact hle' p'
        · intro p
          refine Fin.cases ?_ ?_ p
          · refine ⟨by simpa [s, t, ht'0] using hs0_lt,
              by simpa [s, t, ht'0] using (hlam_eq s0).symm, ?_⟩
            have htp : t (0 : Fin (q' + 1)).succ = t1 := by simpa [t] using ht'0
            rw [htp]
            exact Finset.mem_image.mpr ⟨s0, Finset.mem_univ _, rfl⟩
          · intro p'
            simpa [s, t] using hrep' p'
        · intro p
          refine Fin.cases ?_ ?_ p
          · intro z hz1 hz2 hcond
            simp only [t, s, Fin.cons_zero] at hz1 hz2 hcond
            have hne : z ≠ s0 := by
              rcases hcond with h1 | h2
              · exact h1
              · exact absurd h2 (Fin.succ_ne_zero (Fin.last q')).symm
            have hzlt : z < s0 := lt_of_le_of_ne hz2 hne
            have hnotS : z ∉ S := fun hzS =>
              not_le_of_gt hzlt (Finset.min'_le S z hzS)
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnotS
            have hle_lam : lam z ≤ z := hnotS hz1
            have hlam_z : lam z = z := Fin.ext (le_antisymm hle_lam (hlam_ge z))
            exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hlam_z⟩
          · intro p' z hz1 hz2 hcond
            simp only [t, s, Fin.cons_succ] at hz1 hz2 hcond
            refine hlam' p' z hz1 hz2 ?_
            rcases hcond with h1 | h2
            · exact .inl h1
            · exact .inr (Fin.succ_inj.mp h2)
      · -- No `z ≥ cur` satisfies `z < lam z`: finish in one interval `[cur, h - 1]`.
        let lastFin : Fin h := ⟨h - 1, by omega⟩
        refine ⟨0, ![cur], ![lastFin], rfl, rfl,
          fun p => by
            fin_cases p
            change cur.val ≤ lastFin.val
            dsimp only [lastFin]
            have := cur.isLt; omega,
          fun p => p.elim0, fun p z hz1 _ _ => ?_⟩
        fin_cases p
        have hcz : cur ≤ z := hz1
        have hnotS : z ∉ S := fun hzS => hSne ⟨z, hzS⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnotS
        have hlam_z : lam z = z := Fin.ext (le_antisymm (hnotS hcz) (hlam_ge z))
        exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hlam_z⟩
  obtain ⟨q, t, s, ht0, hslast, hle, hrep, hlam⟩ := hbuild (h - 1) ⟨0, hh⟩ (by omega)
  -- Strictly increasing `p ↦ (t p, s p)`: `s p < t p'` whenever `p < p'`.
  have hmono : ∀ p₁ p₂ : Fin (q + 1), p₁ < p₂ → (s p₁).val < (t p₂).val := by
    intro p₁ p₂ hlt
    have hstep : ∀ k : ℕ, (hk : p₁.val + 1 + k < q + 1) →
        (s p₁).val < (t ⟨p₁.val + 1 + k, hk⟩).val := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 := (hrep ⟨p₁.val, by omega⟩).1
        have heq1 : (⟨p₁.val, by omega⟩ : Fin q).castSucc = p₁ := Fin.ext rfl
        have heq2 : (⟨p₁.val, by omega⟩ : Fin q).succ = ⟨p₁.val + 1 + 0, hk⟩ :=
          Fin.ext (by simp)
        rw [heq1, heq2] at h1
        exact h1
      | succ k ih =>
        intro hk
        have hk' : p₁.val + 1 + k < q + 1 := by omega
        have h1 := ih hk'
        have h2 := hle ⟨p₁.val + 1 + k, hk'⟩
        have h3 := (hrep ⟨p₁.val + 1 + k, by omega⟩).1
        have hcast : (⟨p₁.val + 1 + k, by omega⟩ : Fin q).castSucc = ⟨p₁.val + 1 + k, hk'⟩ :=
          Fin.ext rfl
        have h4 : (⟨p₁.val + 1 + (k + 1), hk⟩ : Fin (q + 1)) =
            (⟨p₁.val + 1 + k, by omega⟩ : Fin q).succ := by
          apply Fin.ext; dsimp only [Fin.succ]; omega
        rw [hcast] at h3
        rw [h4]
        omega
    have hk : p₁.val + 1 + (p₂.val - p₁.val - 1) < q + 1 := by have := p₂.isLt; omega
    have hp2 : p₂ = ⟨p₁.val + 1 + (p₂.val - p₁.val - 1), hk⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hp2]; exact hstep _ hk
  -- `q ≤ |O|` because `p : Fin q ↦ t p.succ` is injective into `lamImg`.
  have hq_le : q ≤ Fintype.card O := by
    let f : Fin q → Fin h := fun p => t p.succ
    have hfinj : Function.Injective f := by
      intro p₁ p₂ hfeq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hmono p₁.succ p₂.succ (Fin.succ_lt_succ_iff.mpr hlt)
        have h2 := hle p₁.succ
        rw [show f p₁ = t p₁.succ from rfl, show f p₂ = t p₂.succ from rfl] at hfeq
        rw [hfeq] at h2; omega
      · have h1 := hmono p₂.succ p₁.succ (Fin.succ_lt_succ_iff.mpr hgt)
        have h2 := hle p₂.succ
        rw [show f p₁ = t p₁.succ from rfl, show f p₂ = t p₂.succ from rfl] at hfeq
        rw [← hfeq] at h2; omega
    have hsub : Finset.univ.image f ⊆ lamImg := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hrep p).2.2
    calc q = (Finset.univ : Finset (Fin q)).card := (Fintype.card_fin q).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ lamImg.card := Finset.card_le_card hsub
      _ ≤ Fintype.card O := hcard_lam
  -- Pairwise disjointness of `D p = { z : Fin h | t p ≤ z ≤ s p }`.
  let D : Fin (q + 1) → Finset (Fin h) := fun p =>
    Finset.univ.filter fun z : Fin h => (t p).val ≤ z.val ∧ z.val ≤ (s p).val
  have hD_card : ∀ p : Fin (q + 1), (D p).card = (s p).val - (t p).val + 1 := by
    intro p
    have hbij : (D p).card = (Finset.Icc (t p).val (s p).val).card := by
      refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
      · intro z hz
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact Finset.mem_Icc.mpr hz
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨⟨k, by have := (s p).isLt; omega⟩, ?_, rfl⟩
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk
    rw [hbij, Nat.card_Icc]
    have := hle p; omega
  have hD_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (q + 1))) D := by
    intro p₁ _ p₂ _ hne
    change Disjoint (D p₁) (D p₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono p₁ p₂ hlt; omega
    · have := hmono p₂ p₁ hgt; omega
  let X : Finset (Fin h) := Finset.univ.image fun p : Fin q => s p.castSucc
  have hU_sub : Finset.univ.biUnion D ⊆ lamImg ∪ X := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨p, _, hzp⟩ := hz
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hzp
    by_cases hcond : z ≠ s p ∨ p = Fin.last q
    · exact Finset.mem_union_left _ (hlam p z hzp.1 hzp.2 hcond)
    · push Not at hcond
      obtain ⟨rfl, hp_ne⟩ := hcond
      have hp_lt : p.val < q := by
        have := p.isLt
        have : p.val ≠ q := fun he => hp_ne (Fin.ext he)
        omega
      refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨p.val, hp_lt⟩, Finset.mem_univ _, ?_⟩)
      congr 1
  have hsum_le : ∑ p : Fin (q + 1), ((s p).val - (t p).val + 1) ≤ Fintype.card O + q := by
    calc ∑ p : Fin (q + 1), ((s p).val - (t p).val + 1)
        = ∑ p : Fin (q + 1), (D p).card := Finset.sum_congr rfl fun p _ => (hD_card p).symm
      _ = (Finset.univ.biUnion D).card := (Finset.card_biUnion hD_disj).symm
      _ ≤ (lamImg ∪ X).card := Finset.card_le_card hU_sub
      _ ≤ lamImg.card + X.card := Finset.card_union_le _ _
      _ ≤ Fintype.card O + q := Nat.add_le_add hcard_lam
          (Finset.card_image_le.trans (by simp))
  exact ⟨q, t, s, by rw [ht0], hslast, hle, fun p => ⟨(hrep p).1, (hrep p).2.1⟩,
    hq_le, by omega⟩

/-! ### Bounded-height language $L_{p, q}$ and finite aperiodic monoid $M_{p, q}$
(`longversion.tex:4850–4981`) -/

/-- Height change `Δ_p(a) = a.val - p ∈ [-p, p]` for a letter `a : Fin (2 * p + 1)`. -/
@[expose] def deltaP (p : ℕ) (a : Fin (2 * p + 1)) : ℤ := (a.val : ℤ) - (p : ℤ)

theorem deltaP_eq (p : ℕ) (a : Fin (2 * p + 1)) : deltaP p a = (a.val : ℤ) - (p : ℤ) := rfl

/-- Total height change `Δ_p(w)` of a word over `Fin (2 * p + 1)`. -/
@[expose] def deltaPList (p : ℕ) (w : List (Fin (2 * p + 1))) : ℤ :=
  (w.map (deltaP p)).sum

theorem deltaPList_eq_sum (p : ℕ) (w : List (Fin (2 * p + 1))) :
    deltaPList p w = (w.map (deltaP p)).sum := rfl

theorem deltaPList_nil (p : ℕ) : deltaPList p [] = 0 := rfl

theorem deltaPList_cons (p : ℕ) (a : Fin (2 * p + 1)) (w : List (Fin (2 * p + 1))) :
    deltaPList p (a :: w) = deltaP p a + deltaPList p w := rfl

theorem deltaPList_append (p : ℕ) (u v : List (Fin (2 * p + 1))) :
    deltaPList p (u ++ v) = deltaPList p u + deltaPList p v := by
  simp [deltaPList, List.map_append, List.sum_append]

private theorem deltaPList_listPow (p : ℕ) (w : List (Fin (2 * p + 1))) (n : ℕ) :
    deltaPList p (listPow w n) = (n : ℤ) * deltaPList p w := by
  induction n with
  | zero => simp [listPow_zero, deltaPList_nil]
  | succ n ih =>
    rw [listPow_succ, deltaPList_append, ih]
    push_cast; ring

/-- The bounded-height language $L_{p, q}$ (`longversion.tex:4856`): words over
$\Gamma_p = \{-p, \ldots, p\}$ of total sum $0$ whose prefix sums stay within $[-q, q]$. -/
@[expose] def heightBoundLang (p q : ℕ) : Language (Fin (2 * p + 1)) :=
  { w | deltaPList p w = 0 ∧
      ∀ k ≤ w.length, -(q : ℤ) ≤ deltaPList p (w.take k) ∧ deltaPList p (w.take k) ≤ (q : ℤ) }

/-- Transformation monoid `(Q → Q)` with left-to-right composition. -/
private structure LTrans (Q : Type*) where
  fn : Q → Q

private instance {Q : Type*} : Monoid (LTrans Q) where
  mul f g := ⟨fun x => g.fn (f.fn x)⟩
  one := ⟨id⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

private instance {Q : Type*} [Finite Q] : Finite (LTrans Q) :=
  Finite.of_injective LTrans.fn fun a b h => by cases a; cases b; congr

/-- Single-letter transition `f_{a_h} : Q_q → Q_q` (`longversion.tex:4927`), where `some x` encodes
integer `(x.val : ℤ) - q ∈ [-q, q]` and `none` encodes `⊥`. -/
private def heightStepFn (p q : ℕ) (a : Fin (2 * p + 1)) : LTrans (Option (Fin (2 * q + 1))) :=
  ⟨fun s => match s with
    | none => none
    | some x =>
      let y : ℤ := (x.val : ℤ) + deltaP p a
      if h : 0 ≤ y ∧ y < (2 * q + 1 : ℤ) then some ⟨y.toNat, by omega⟩ else none⟩

private theorem heightStepFn_lift_none (p q : ℕ) (w : List (Fin (2 * p + 1))) :
    (FreeMonoid.lift (heightStepFn p q) (FreeMonoid.ofList w)).fn none = none := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    rw [FreeMonoid.ofList_cons, map_mul]
    change (FreeMonoid.lift (heightStepFn p q) (FreeMonoid.ofList rest)).fn
      ((heightStepFn p q a).fn none) = none
    exact ih

private theorem heightStepFn_lift_some (p q : ℕ) (w : List (Fin (2 * p + 1)))
    (x : Fin (2 * q + 1)) :
    (FreeMonoid.lift (heightStepFn p q) (FreeMonoid.ofList w)).fn (some x) =
      if h : ∀ k ≤ w.length,
          0 ≤ (x.val : ℤ) + deltaPList p (w.take k) ∧
          (x.val : ℤ) + deltaPList p (w.take k) < (2 * q + 1 : ℤ)
      then some ⟨((x.val : ℤ) + deltaPList p w).toNat, by
        have hfull := h w.length le_rfl
        rw [List.take_length] at hfull; omega⟩
      else none := by
  induction w generalizing x with
  | nil =>
    have hcond : ∀ k ≤ ([] : List (Fin (2 * p + 1))).length,
        0 ≤ (x.val : ℤ) + deltaPList p ([].take k) ∧
        (x.val : ℤ) + deltaPList p ([].take k) < (2 * q + 1 : ℤ) := by
      intro k hk; simp only [List.take_nil, deltaPList_nil, add_zero]; omega
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    change some x = some ⟨((x.val : ℤ) + 0).toNat, _⟩
    apply congrArg some; apply Fin.ext; simp
  | cons a rest ih =>
    rw [FreeMonoid.ofList_cons, map_mul]
    change (FreeMonoid.lift (heightStepFn p q) (FreeMonoid.ofList rest)).fn
      ((heightStepFn p q a).fn (some x)) = _
    dsimp only [heightStepFn]
    by_cases ha : 0 ≤ (x.val : ℤ) + deltaP p a ∧ (x.val : ℤ) + deltaP p a < (2 * q + 1 : ℤ)
    · rw [dite_eq_left_of_eq_true (eq_true ha)]
      let x' : Fin (2 * q + 1) := ⟨((x.val : ℤ) + deltaP p a).toNat, by omega⟩
      have hx'_val : (x'.val : ℤ) = (x.val : ℤ) + deltaP p a := by
        dsimp only [x']; omega
      rw [ih x']
      have hiff : (∀ k ≤ rest.length,
            0 ≤ (x'.val : ℤ) + deltaPList p (rest.take k) ∧
            (x'.val : ℤ) + deltaPList p (rest.take k) < (2 * q + 1 : ℤ)) ↔
          (∀ k ≤ (a :: rest).length,
            0 ≤ (x.val : ℤ) + deltaPList p ((a :: rest).take k) ∧
            (x.val : ℤ) + deltaPList p ((a :: rest).take k) < (2 * q + 1 : ℤ)) := by
        constructor
        · intro hr k hk
          cases k with
          | zero => simp only [List.take_zero, deltaPList_nil, add_zero]; omega
          | succ k =>
            simp only [List.take_succ_cons, deltaPList_cons]
            have h1 := hr k (by simp at hk; omega)
            rw [hx'_val] at h1
            constructor <;> omega
        · intro hall k hk
          have h1 := hall (k + 1) (by simp; omega)
          simp only [List.take_succ_cons, deltaPList_cons] at h1
          rw [hx'_val]
          constructor <;> omega
      by_cases hrest : ∀ k ≤ rest.length,
          0 ≤ (x'.val : ℤ) + deltaPList p (rest.take k) ∧
          (x'.val : ℤ) + deltaPList p (rest.take k) < (2 * q + 1 : ℤ)
      · rw [dite_eq_left_of_eq_true (eq_true hrest),
          dite_eq_left_of_eq_true (eq_true (hiff.mp hrest))]
        apply congrArg some; apply Fin.ext; dsimp only; rw [deltaPList_cons, hx'_val]; omega
      · rw [dite_eq_right_of_eq_false (eq_false hrest),
          dite_eq_right_of_eq_false (eq_false (mt hiff.mpr hrest))]
    · rw [dite_eq_right_of_eq_false (eq_false ha), heightStepFn_lift_none]
      have hnot : ¬ ∀ k ≤ (a :: rest).length,
          0 ≤ (x.val : ℤ) + deltaPList p ((a :: rest).take k) ∧
          (x.val : ℤ) + deltaPList p ((a :: rest).take k) < (2 * q + 1 : ℤ) := by
        intro hall
        have h1 := hall 1 (by simp)
        simp only [List.take_succ_cons, List.take_zero, deltaPList_cons, deltaPList_nil,
          add_zero] at h1
        exact ha h1
      rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- $L_{p, q}$ is recognized by the finite aperiodic monoid $M_{p, q}$ and therefore belongs to
`InFOPlus` (`longversion.tex:4862–4981`). -/
theorem heightBoundLang_isFOPlus (p q : ℕ) : InFOPlus (heightBoundLang p q) := by
  let φ0 : FreeMonoid (Fin (2 * p + 1)) →* LTrans (Option (Fin (2 * q + 1))) :=
    FreeMonoid.lift (heightStepFn p q)
  let M := MonoidHom.mrange φ0
  let φ : FreeMonoid (Fin (2 * p + 1)) →* M := φ0.mrangeRestrict
  -- Aperiodicity: `f ^ (2 * q + 1) = f ^ (2 * q + 2)` for every `f : M`.
  have haper : ∀ f : M, f ^ (2 * q + 1) = f ^ (2 * q + 2) := by
    rintro ⟨f0, w, rfl⟩
    apply Subtype.ext
    change φ0 w ^ (2 * q + 1) = φ0 w ^ (2 * q + 2)
    have hpow_eq : ∀ n : ℕ,
        φ0 w ^ n = φ0 (FreeMonoid.ofList (listPow (FreeMonoid.toList w) n)) := by
      intro n
      induction n with
      | zero => simp [listPow_zero]
      | succ n ih =>
        rw [listPow_succ, FreeMonoid.ofList_append, map_mul, ← ih, pow_succ',
          FreeMonoid.ofList_toList]
    rw [hpow_eq (2 * q + 1), hpow_eq (2 * q + 2)]
    let u := FreeMonoid.toList w
    have htake_pow : ∀ (n k : ℕ), 0 < n → k ≤ (listPow u n).length →
        ∃ m < n, ∃ r ≤ u.length,
          deltaPList p ((listPow u n).take k) =
            (m : ℤ) * deltaPList p u + deltaPList p (u.take r) := by
      intro n k hn hk
      induction n generalizing k with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero =>
          rw [listPow_one] at hk ⊢
          exact ⟨0, by omega, k, hk, by simp⟩
        | succ n' =>
          rw [listPow_succ'] at hk ⊢
          by_cases hle : k ≤ (listPow u (n' + 1)).length
          · rw [List.take_append_of_le_length hle]
            obtain ⟨m, hm, r, hr, hsum⟩ := ih k (Nat.succ_pos n') hle
            exact ⟨m, by omega, r, hr, hsum⟩
          · rw [List.take_append]
            have hfull : (listPow u (n' + 1)).take k = listPow u (n' + 1) :=
              List.take_of_length_le (by omega)
            rw [hfull, deltaPList_append, deltaPList_listPow]
            exact ⟨n' + 1, by omega, k - (listPow u (n' + 1)).length,
              by rw [List.length_append] at hk; omega, rfl⟩
    cases f1 : φ0 (FreeMonoid.ofList (listPow u (2 * q + 1))) with
    | mk fn1 =>
      cases f2 : φ0 (FreeMonoid.ofList (listPow u (2 * q + 2))) with
      | mk fn2 =>
        congr 1; funext s
        cases s with
        | none =>
          have h1 := heightStepFn_lift_none p q (listPow u (2 * q + 1))
          have h2 := heightStepFn_lift_none p q (listPow u (2 * q + 2))
          change (φ0 (FreeMonoid.ofList (listPow u (2 * q + 1)))).fn none = none at h1
          change (φ0 (FreeMonoid.ofList (listPow u (2 * q + 2)))).fn none = none at h2
          rw [f1] at h1; rw [f2] at h2; exact h1.trans h2.symm
        | some x =>
          have h1 := heightStepFn_lift_some p q (listPow u (2 * q + 1)) x
          have h2 := heightStepFn_lift_some p q (listPow u (2 * q + 2)) x
          change (φ0 (FreeMonoid.ofList (listPow u (2 * q + 1)))).fn (some x) = _ at h1
          change (φ0 (FreeMonoid.ofList (listPow u (2 * q + 2)))).fn (some x) = _ at h2
          rw [f1] at h1; rw [f2] at h2
          dsimp only at h1 h2
          rw [h1, h2]
          rcases lt_trichotomy (deltaPList p u) 0 with hneg | hzero | hpos
          · have hno1 : ¬ ∀ k ≤ (listPow u (2 * q + 1)).length,
                0 ≤ (x.val : ℤ) + deltaPList p ((listPow u (2 * q + 1)).take k) ∧
                (x.val : ℤ) + deltaPList p ((listPow u (2 * q + 1)).take k) < (2 * q + 1 : ℤ) := by
              intro hall
              have hf := hall _ le_rfl
              rw [List.take_length, deltaPList_listPow] at hf
              push_cast at hf
              have : (x.val : ℤ) < (2 * q + 1 : ℤ) := by exact_mod_cast x.isLt
              nlinarith
            have hno2 : ¬ ∀ k ≤ (listPow u (2 * q + 2)).length,
                0 ≤ (x.val : ℤ) + deltaPList p ((listPow u (2 * q + 2)).take k) ∧
                (x.val : ℤ) + deltaPList p ((listPow u (2 * q + 2)).take k) < (2 * q + 1 : ℤ) := by
              intro hall
              have hf := hall _ le_rfl
              rw [List.take_length, deltaPList_listPow] at hf
              push_cast at hf
              have : (x.val : ℤ) < (2 * q + 1 : ℤ) := by exact_mod_cast x.isLt
              nlinarith
            rw [dite_eq_right_of_eq_false (eq_false hno1),
              dite_eq_right_of_eq_false (eq_false hno2)]
          · have hiff : ∀ n : ℕ, 0 < n →
                ((∀ k ≤ (listPow u n).length,
                    0 ≤ (x.val : ℤ) + deltaPList p ((listPow u n).take k) ∧
                    (x.val : ℤ) + deltaPList p ((listPow u n).take k) < (2 * q + 1 : ℤ)) ↔
                  (∀ r ≤ u.length,
                    0 ≤ (x.val : ℤ) + deltaPList p (u.take r) ∧
                    (x.val : ℤ) + deltaPList p (u.take r) < (2 * q + 1 : ℤ))) := by
              intro n hn
              constructor
              · intro hall r hr
                have hrle : r ≤ (listPow u n).length := by
                  rw [listPow_length]; exact le_trans hr (Nat.le_mul_of_pos_left _ hn)
                have htake_u : (listPow u n).take r = u.take r := by
                  cases n with
                  | zero => omega
                  | succ n' =>
                    have hpre : ∃ tail, listPow u (n' + 1) = u ++ tail := by
                      clear hn hall hr hrle
                      induction n' with
                      | zero => exact ⟨[], by simp [listPow_one]⟩
                      | succ n'' ihn =>
                        obtain ⟨t, ht⟩ := ihn
                        exact ⟨t ++ u, by rw [listPow_succ', ht, List.append_assoc]⟩
                    obtain ⟨tail, htail⟩ := hpre
                    rw [htail, List.take_append_of_le_length hr]
                simpa [htake_u] using hall r hrle
              · intro hall k hk
                obtain ⟨m, _, r, hr, hsum⟩ := htake_pow n k hn hk
                rw [hsum, hzero, mul_zero, zero_add]
                exact hall r hr
            by_cases hu : ∀ r ≤ u.length,
                0 ≤ (x.val : ℤ) + deltaPList p (u.take r) ∧
                (x.val : ℤ) + deltaPList p (u.take r) < (2 * q + 1 : ℤ)
            · rw [dite_eq_left_of_eq_true (eq_true ((hiff (2 * q + 1) (by omega)).mpr hu)),
                dite_eq_left_of_eq_true (eq_true ((hiff (2 * q + 2) (by omega)).mpr hu))]
              apply congrArg some; apply Fin.ext; dsimp only
              rw [deltaPList_listPow, deltaPList_listPow, hzero, mul_zero, mul_zero]
            · rw [dite_eq_right_of_eq_false (eq_false (mt (hiff (2 * q + 1) (by omega)).mp hu)),
                dite_eq_right_of_eq_false (eq_false (mt (hiff (2 * q + 2) (by omega)).mp hu))]
          · have hno1 : ¬ ∀ k ≤ (listPow u (2 * q + 1)).length,
                0 ≤ (x.val : ℤ) + deltaPList p ((listPow u (2 * q + 1)).take k) ∧
                (x.val : ℤ) + deltaPList p ((listPow u (2 * q + 1)).take k) < (2 * q + 1 : ℤ) := by
              intro hall
              have hf := hall _ le_rfl
              rw [List.take_length, deltaPList_listPow] at hf
              push_cast at hf
              nlinarith
            have hno2 : ¬ ∀ k ≤ (listPow u (2 * q + 2)).length,
                0 ≤ (x.val : ℤ) + deltaPList p ((listPow u (2 * q + 2)).take k) ∧
                (x.val : ℤ) + deltaPList p ((listPow u (2 * q + 2)).take k) < (2 * q + 1 : ℤ) := by
              intro hall
              have hf := hall _ le_rfl
              rw [List.take_length, deltaPList_listPow] at hf
              push_cast at hf
              nlinarith
            rw [dite_eq_right_of_eq_false (eq_false hno1),
              dite_eq_right_of_eq_false (eq_false hno2)]
  have hqa : IsQuasiAperiodicMonoidHom φ := by
    intro _ S _ hS x₀ hx₀ y₀ hy₀
    have h1 : ∀ z : LocalGroup hS, z = 1 := fun z => by
      have hp : z ^ (2 * q + 1) = z ^ (2 * q + 2) := by
        have hpow_val : ∀ k : ℕ, 0 < k → (z ^ k).val = z.val ^ k := fun k hk => by
          induction k with
          | zero => omega
          | succ k ih =>
            cases k with
            | zero => simp
            | succ k => rw [pow_succ, pow_succ]; exact congrArg (· * z.val) (ih (Nat.succ_pos k))
        exact LocalGroup.ext ((hpow_val (2 * q + 1) (by omega)).trans
          ((haper z.val).trans (hpow_val (2 * q + 2) (by omega)).symm))
      rw [pow_succ] at hp
      exact (mul_left_cancel (hp.symm.trans (mul_one _).symm))
    exact congrArg LocalGroup.val ((h1 ⟨x₀, hx₀⟩).trans (h1 ⟨y₀, hy₀⟩).symm)
  let qFin : Fin (2 * q + 1) := ⟨q, by omega⟩
  let F : Set M := { f | f.val.fn (some qFin) = some qFin }
  have hlang : ({ w : List (Fin (2 * p + 1)) | φ (FreeMonoid.ofList w) ∈ F } :
      Language (Fin (2 * p + 1))) = heightBoundLang p q := by
    ext w
    change (φ0 (FreeMonoid.ofList w)).fn (some qFin) = some qFin ↔ _
    rw [heightStepFn_lift_some]
    dsimp only [qFin, heightBoundLang]
    constructor
    · intro h
      by_cases hcond : ∀ k ≤ w.length,
          0 ≤ (q : ℤ) + deltaPList p (w.take k) ∧
          (q : ℤ) + deltaPList p (w.take k) < (2 * q + 1 : ℤ)
      · rw [dite_eq_left_of_eq_true (eq_true hcond), Option.some.injEq, Fin.ext_iff] at h
        dsimp only at h
        have hfull := hcond w.length le_rfl
        rw [List.take_length] at hfull
        refine ⟨by omega, fun k hk => ?_⟩
        have := hcond k hk; omega
      · rw [dite_eq_right_of_eq_false (eq_false hcond)] at h; cases h
    · rintro ⟨h0, hpref⟩
      have hcond : ∀ k ≤ w.length,
          0 ≤ (q : ℤ) + deltaPList p (w.take k) ∧
          (q : ℤ) + deltaPList p (w.take k) < (2 * q + 1 : ℤ) := by
        intro k hk; have := hpref k hk; omega
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      apply congrArg some; apply Fin.ext; dsimp only; omega
  rw [← hlang]
  exact quasiAperiodic_monoid_isFOPlus φ hqa F

/-! ### Nesting-depth monotonicity on well-matched infixes -/

/-- Every well-matched infix of a well-matched word has nesting depth at most that of the
ambient well-matched word. -/
theorem nestingDepth_le_of_wellMatched_infix {α : Type*} {V : VPAlphabet α}
    {full : List α} (hfull : WellMatched V full) {p q : List α}
    (sub : WellMatchedWord V) (h : full = p ++ sub.val ++ q) :
    nestingDepth sub ≤ nestingDepth ⟨full, hfull⟩ := by
  induction hfull generalizing p q sub with
  | nil =>
    have hs0 : sub.val = [] := by
      have := congrArg List.length h; simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [show sub = 1 from WellMatchedWord.ext hs0, nestingDepth_one]
    exact Nat.zero_le _
  | @int c hc =>
    have hlen := congrArg List.length h; simp at hlen
    by_cases hs0 : sub.val.length = 0
    · rw [show sub = 1 from WellMatchedWord.ext (List.eq_nil_of_length_eq_zero hs0),
        nestingDepth_one]
      exact Nat.zero_le _
    · have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0; subst hq0; simp at h
      rw [show sub = ⟨[c], .int hc⟩ from WellMatchedWord.ext h.symm]
  | @wrap c₁ c₂ mid hc₁ hc₂ hmid ihmid =>
    have hlen := congrArg List.length h; simp at hlen
    by_cases hp0 : p.length = 0
    · have hp_nil : p = [] := List.eq_nil_of_length_eq_zero hp0
      subst hp_nil; simp only [List.nil_append] at h
      by_cases hq0 : q.length = 0
      · have hq_nil : q = [] := List.eq_nil_of_length_eq_zero hq0
        subst hq_nil; simp only [List.append_nil] at h
        rw [show sub = ⟨[c₁] ++ mid ++ [c₂], .wrap hc₁ hc₂ hmid⟩ from
          WellMatchedWord.ext h.symm]
      · by_cases hs0 : sub.val.length = 0
        · rw [show sub = 1 from WellMatchedWord.ext (List.eq_nil_of_length_eq_zero hs0),
            nestingDepth_one]
          exact Nat.zero_le _
        · exfalso
          cases hs : sub.val with
          | nil => simp [hs] at hs0
          | cons x xs =>
            rw [hs] at h; simp only [List.cons_append, List.nil_append] at h
            injection h with hx hrest; subst hx
            have hmid_sp : xs = mid.take xs.length := by
              have hlen_r := congrArg List.length hrest
              simp only [List.length_append, List.length_singleton] at hlen_r
              have := congrArg (List.take xs.length) hrest
              rw [List.take_left, List.take_append_of_le_length (by omega)] at this
              exact this.symm
            have hnn := (wellMatched_iff_heightDelta.mp hmid).2 (mid.take xs.length)
              (mid.drop xs.length) (List.take_append_drop _ _).symm
            have hsub_hd := sub.prop.heightDelta_eq_zero
            rw [hs, heightDelta_cons, V.letterDelta_call hc₁, hmid_sp] at hsub_hd
            omega
    · by_cases hq0 : q.length = 0
      · have hq_nil : q = [] := List.eq_nil_of_length_eq_zero hq0
        subst hq_nil; simp only [List.append_nil] at h
        by_cases hs0 : sub.val.length = 0
        · rw [show sub = 1 from WellMatchedWord.ext (List.eq_nil_of_length_eq_zero hs0),
            nestingDepth_one]
          exact Nat.zero_le _
        · exfalso
          cases hp : p with
          | nil => simp [hp] at hp0
          | cons x p' =>
            rw [hp] at h; simp only [List.cons_append, List.nil_append] at h
            injection h with _ hrest
            have hsub_ne : sub.val ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hlast := List.dropLast_append_getLast hsub_ne
            rw [← hlast, ← List.append_assoc] at hrest
            have hlen_r := congrArg List.length hrest
            simp only [List.length_append, List.length_singleton, List.length_dropLast] at hlen_r
            have ⟨heq_m, heq_c⟩ := List.append_inj hrest (by
              simp only [List.length_append, List.length_dropLast]; omega)
            have hc_eq : sub.val.getLast hsub_ne = c₂ := (List.cons.inj heq_c).1.symm
            have hnn := (wellMatched_iff_heightDelta.mp hmid).2 p' sub.val.dropLast heq_m
            have h0m := hmid.heightDelta_eq_zero
            rw [heq_m, heightDelta_append] at h0m
            have h0s := sub.prop.heightDelta_eq_zero
            rw [← hlast, hc_eq, heightDelta_append, heightDelta_singleton,
              V.letterDelta_ret hc₂] at h0s
            omega
      · have hmid_eq : mid = p.drop 1 ++ sub.val ++ q.dropLast := by
          cases hp : p with
          | nil => simp [hp] at hp0
          | cons x p' =>
            rw [hp] at h; simp only [List.cons_append, List.nil_append] at h
            injection h with _ hrest
            have hq_ne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
            rw [← List.dropLast_append_getLast hq_ne, ← List.append_assoc] at hrest
            have hlen_r := congrArg List.length hrest
            simp only [List.length_append, List.length_singleton, List.length_dropLast] at hlen_r
            have heq_m := (List.append_inj hrest (by
              simp only [List.length_append, List.length_dropLast]; omega)).1
            simpa [hp, List.append_assoc] using heq_m
        have hwrap : (⟨[c₁] ++ mid ++ [c₂], .wrap hc₁ hc₂ hmid⟩ : WellMatchedWord V) =
            (Context.ofCallRet hc₁ hc₂).apply ⟨mid, hmid⟩ :=
          WellMatchedWord.ext (by simp [Context.apply_val])
        rw [hwrap]
        exact le_trans (ihmid sub hmid_eq) (nestingDepth_wrap_ge hc₁ hc₂ ⟨mid, hmid⟩)
  | @append u₁ u₂ hu₁ hu₂ ih1 ih2 =>
    change nestingDepth sub ≤ nestingDepth (⟨u₁, hu₁⟩ * ⟨u₂, hu₂⟩)
    rw [nestingDepth_mul]
    by_cases h1 : p.length + sub.val.length ≤ u₁.length
    · have hu1_eq : u₁ = p ++ sub.val ++ (u₁.drop (p.length + sub.val.length)) := by
        have htk := congrArg (List.take (p.length + sub.val.length)) h
        rw [List.take_append_of_le_length h1, List.take_left' (by simp)] at htk
        conv_lhs => rw [← List.take_append_drop (p.length + sub.val.length) u₁, htk]
      exact le_trans (ih1 sub hu1_eq) (le_max_left _ _)
    · by_cases h2 : u₁.length ≤ p.length
      · have hu2_eq : u₂ = p.drop u₁.length ++ sub.val ++ q := by
          have hdr := congrArg (List.drop u₁.length) h
          rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length h2] at hdr
          exact hdr.trans (List.append_assoc _ _ _).symm
        exact le_trans (ih2 sub hu2_eq) (le_max_right _ _)
      · let k := u₁.length - p.length
        let s₁ := sub.val.take k
        let s₂ := sub.val.drop k
        have hs1_eq : u₁ = p ++ s₁ := by
          have htk := congrArg (List.take u₁.length) h
          rw [List.take_left, List.append_assoc, List.take_append,
            List.take_of_length_le (by omega),
            List.take_append_of_le_length (by omega)] at htk
          exact htk
        have hs2_eq : u₂ = s₂ ++ q := by
          have hdr := congrArg (List.drop u₁.length) h
          rw [List.drop_left, List.append_assoc, List.drop_append,
            List.drop_eq_nil_of_le (by omega), List.nil_append,
            List.drop_append_of_le_length (by omega)] at hdr
          exact hdr
        have hs1_hd0 : heightDelta V s₁ = 0 := by
          have hnn1 := (wellMatched_iff_heightDelta.mp sub.prop).2 s₁ s₂
            (List.take_append_drop k sub.val).symm
          have hnn2 := (wellMatched_iff_heightDelta.mp hu₁).2 p s₁ hs1_eq
          have h0u1 := hu₁.heightDelta_eq_zero
          rw [hs1_eq, heightDelta_append] at h0u1
          omega
        have hs1_wm : WellMatched V s₁ := by
          rw [wellMatched_iff_heightDelta]
          refine ⟨hs1_hd0, fun a' b' hab' => ?_⟩
          exact (wellMatched_iff_heightDelta.mp sub.prop).2 a' (b' ++ s₂)
            (by rw [← List.append_assoc, ← hab', List.take_append_drop])
        have hs2_wm : WellMatched V s₂ :=
          hs1_wm.of_append_left (by rw [List.take_append_drop]; exact sub.prop)
        rw [show sub = ⟨s₁, hs1_wm⟩ * ⟨s₂, hs2_wm⟩ from
          WellMatchedWord.ext (List.take_append_drop k sub.val).symm, nestingDepth_mul]
        exact max_le_max (ih1 ⟨s₁, hs1_wm⟩ (by rw [List.append_nil]; exact hs1_eq))
          (ih2 ⟨s₂, hs2_wm⟩ (by rw [List.nil_append]; exact hs2_eq))

end Papers.arxiv_2302_13116
