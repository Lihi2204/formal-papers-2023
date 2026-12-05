module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Cynthia Kop, "Higher-Order LCTRSs
   and Their Termination", arXiv:2307.13519, https://arxiv.org/abs/2307.13519. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13519.HorpoCalc

import Cslib.Foundations.Relation.Termination
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.DershowitzManna

/-!
# Termination of HORPO and Soundness for LCSTRSs

This module proves the remaining HORPO soundness property—well-foundedness of `≻_⊤`
(`main.tex:487`)—via Tait–Girard computability together with Mathlib's Dershowitz–Manna multiset
ordering theorem (`Multiset.wellFounded_isDershowitzMannaLT`), and assembles all four soundness
properties into the main termination theorem for LCSTRSs (`main.tex:475-493`).

## Main results

- `horpoStrict_top_terminating`: `≻_⊤` is well-founded (`Relation.Terminating`; `main.tex:487`).
- `terminating_of_horpo_orients`: if `≻_⊤` orients every rule in `R`, then `→_R` is terminating.
- `terminating_of_horpo`: if `ℓ ≻_φ r` for every rule `ℓ → r [φ]` in `R`, then `→_R` is
  terminating (`main.tex:475-489`).
-/

public section

namespace Papers.arxiv_2307_13519

universe u v

/-! ### Abstract Well-Foundedness Helpers on Lists and Multisets -/

section AbstractWF

variable {α : Type*} {eqv lt : α → α → Prop}

/-- Left compatibility with an equivalence relation preserves strong normalization. -/
private theorem sn_of_eqv (hcompat : ∀ ⦃a a' b⦄, eqv a a' → lt a' b → lt a b)
    {a b : α} (hab : eqv a b) (ha : Relation.SN lt a) : Relation.SN lt b :=
  Relation.SN.intro fun _ hbc ↦ ha.of_rel (hcompat hab hbc)

/-- Strong normalization implies irreflexivity. -/
private theorem not_lt_self_of_sn {a : α} (ha : Relation.SN lt a) : ¬ lt a a := by
  induction ha with
  | intro x _ ih =>
    intro hxx
    exact ih x hxx hxx

/-- Componentwise decrease on equal-length lists modulo `eqv` with at least one `lt` decrease. -/
private def CompStep (eqv lt : α → α → Prop) (l₁ l₂ : List α) : Prop :=
  ∃ hlen : l₁.length = l₂.length,
    (∀ j : Fin l₁.length,
      eqv l₁[j.1] (l₂[j.1]'(hlen ▸ j.2)) ∨ lt l₁[j.1] (l₂[j.1]'(hlen ▸ j.2))) ∧
    ∃ i : Fin l₁.length, lt l₁[i.1] (l₂[i.1]'(hlen ▸ i.2))

/-- Every list of `SN lt` elements is `SN (CompStep eqv lt)`. -/
private theorem sn_compStep_of_sn (heqv : Equivalence eqv)
    (hcompat : ∀ ⦃a a' b⦄, eqv a a' → lt a' b → lt a b) :
    ∀ (n : ℕ) (l : List α), l.length = n → (∀ x ∈ l, Relation.SN lt x) →
      Relation.SN (CompStep eqv lt) l := by
  intro n
  induction n with
  | zero =>
    intro l hlen _
    refine Relation.SN.intro fun l₂ ⟨_, _, i, _⟩ ↦ ?_
    have := i.2
    omega
  | succ n ih =>
    intro l hlen hsn
    cases l with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons a as =>
      have hlen_as : as.length = n := by simp only [List.length_cons] at hlen; omega
      have ha : Relation.SN lt a := hsn a (List.mem_cons_self ..)
      have has : ∀ x ∈ as, Relation.SN lt x := fun x hx ↦ hsn x (List.mem_cons_of_mem _ hx)
      have hmain : ∀ a₀ : α, Relation.SN lt a₀ →
          ∀ (bs : List α), bs.length = n → (∀ x ∈ bs, Relation.SN lt x) →
          ∀ a' : α, eqv a₀ a' → Relation.SN (CompStep eqv lt) (a' :: bs) := by
        intro a₀ ha₀
        induction ha₀ with
        | intro a₀ _ iha =>
          intro bs hlen_bs hbs
          have hsn_bs : Relation.SN (CompStep eqv lt) bs := ih bs hlen_bs hbs
          induction hsn_bs with
          | intro bs _ ihbs =>
            intro a' haa'
            refine Relation.SN.intro fun l₂ ⟨hl_eq, hwk, i, hst⟩ ↦ ?_
            cases l₂ with
            | nil => simp only [List.length_cons, List.length_nil] at hl_eq; omega
            | cons b cs =>
              have hlen_cs : cs.length = n := by
                simp only [List.length_cons] at hl_eq
                omega
              have hcs_sn : ∀ x ∈ cs, Relation.SN lt x := by
                intro x hx
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                have hj' : j + 1 < (a' :: bs).length := by
                  simp only [List.length_cons]
                  omega
                have hx_sn : Relation.SN lt bs[j] := hbs bs[j] (List.getElem_mem _)
                rcases hwk ⟨j + 1, hj'⟩ with hjeq | hjlt
                · exact sn_of_eqv hcompat hjeq hx_sn
                · exact hx_sn.of_rel hjlt
              by_cases hlt : lt a' b
              · exact iha b (hcompat haa' hlt) cs hlen_cs hcs_sn b (heqv.refl b)
              · have heq_ab : eqv a' b := by
                  rcases hwk ⟨0, Nat.zero_lt_succ _⟩ with h0 | h0
                  · exact h0
                  · exact (hlt h0).elim
                have hcomp_tail : CompStep eqv lt bs cs := by
                  rcases i with ⟨_ | k, hi⟩
                  · exact (hlt (by simpa only [List.getElem_cons_zero] using hst)).elim
                  · refine ⟨by omega, fun j ↦ ?_, ⟨k, by
                      simp only [List.length_cons] at hi; omega⟩, ?_⟩
                    · have hj1 : j.1 + 1 < (a' :: bs).length := by
                        simp only [List.length_cons]; omega
                      simpa only [List.getElem_cons_succ] using hwk ⟨j.1 + 1, hj1⟩
                    · simpa only [List.getElem_cons_succ] using hst
                exact ihbs cs hcomp_tail hlen_cs hcs_sn b (heqv.trans haa' heq_ab)
      exact hmain a ha as hlen_as has a (heqv.refl a)

/-- Bounded-length lexicographic decrease modulo `eqv` on lists of `SN lt` elements of length
at most `K`. -/
private def LexStep (K : ℕ) (eqv lt : α → α → Prop) (l₁ l₂ : List α) : Prop :=
  l₁.length ≤ K ∧ l₂.length ≤ K ∧
  (∀ x ∈ l₂, Relation.SN lt x) ∧
  ∃ i : ℕ, ∃ hi : i < min l₁.length l₂.length,
    lt (l₁[i]'(lt_of_lt_of_le hi (min_le_left _ _)))
      (l₂[i]'(lt_of_lt_of_le hi (min_le_right _ _))) ∧
    ∀ (j : ℕ) (hj : j < i),
      eqv (l₁[j]'(lt_trans hj (lt_of_lt_of_le hi (min_le_left _ _))))
        (l₂[j]'(lt_trans hj (lt_of_lt_of_le hi (min_le_right _ _)))) ∨
      lt (l₁[j]'(lt_trans hj (lt_of_lt_of_le hi (min_le_left _ _))))
        (l₂[j]'(lt_trans hj (lt_of_lt_of_le hi (min_le_right _ _))))

/-- Every list of `SN lt` elements of length at most `K` is `SN (LexStep K eqv lt)`. -/
private theorem sn_lexStep_of_sn (heqv : Equivalence eqv)
    (hcompat : ∀ ⦃a a' b⦄, eqv a a' → lt a' b → lt a b) :
    ∀ (K : ℕ) (l : List α), l.length ≤ K → (∀ x ∈ l, Relation.SN lt x) →
      Relation.SN (LexStep K eqv lt) l := by
  intro K
  induction K with
  | zero =>
    intro l hlen _
    refine Relation.SN.intro fun l₂ ⟨_, _, _, i, hi, _⟩ ↦ ?_
    have : l.length = 0 := Nat.le_zero.mp hlen
    omega
  | succ K ih =>
    intro l hlen hsn
    cases l with
    | nil =>
      refine Relation.SN.intro fun l₂ ⟨_, _, _, i, hi, _⟩ ↦ ?_
      simp only [List.length_nil] at hi
      omega
    | cons a as =>
      have hlen_as : as.length ≤ K := by simp only [List.length_cons] at hlen; omega
      have ha : Relation.SN lt a := hsn a (List.mem_cons_self ..)
      have has : ∀ x ∈ as, Relation.SN lt x := fun x hx ↦ hsn x (List.mem_cons_of_mem _ hx)
      have hmain : ∀ a₀ : α, Relation.SN lt a₀ →
          ∀ (bs : List α), bs.length ≤ K → (∀ x ∈ bs, Relation.SN lt x) →
          ∀ a' : α, eqv a₀ a' → Relation.SN (LexStep (K + 1) eqv lt) (a' :: bs) := by
        intro a₀ ha₀
        induction ha₀ with
        | intro a₀ _ iha =>
          intro bs hlen_bs hbs
          have hsn_bs : Relation.SN (LexStep K eqv lt) bs := ih bs hlen_bs hbs
          induction hsn_bs with
          | intro bs _ ihbs =>
            intro a' haa'
            refine Relation.SN.intro fun l₂ ⟨_, hl₂_len, hl₂_sn, i, hi, hst, hwk⟩ ↦ ?_
            cases l₂ with
            | nil => simp only [List.length_nil] at hi; omega
            | cons b cs =>
              have hlen_cs : cs.length ≤ K := by
                simp only [List.length_cons] at hl₂_len; omega
              have hcs_sn : ∀ x ∈ cs, Relation.SN lt x :=
                fun x hx ↦ hl₂_sn x (List.mem_cons_of_mem _ hx)
              cases i with
              | zero =>
                have hlt : lt a' b := by simpa only [List.getElem_cons_zero] using hst
                exact iha b (hcompat haa' hlt) cs hlen_cs hcs_sn b (heqv.refl b)
              | succ i' =>
                rcases hwk 0 (Nat.zero_lt_succ i') with h0eq | h0lt
                · have hlex_cs : LexStep K eqv lt bs cs := by
                    refine ⟨hlen_bs, hlen_cs, hcs_sn, i', by
                      simp only [List.length_cons] at hi; omega, ?_, fun j hj ↦ ?_⟩
                    · simpa only [List.getElem_cons_succ] using hst
                    · simpa only [List.getElem_cons_succ] using hwk (j + 1) (by omega)
                  exact ihbs cs hlex_cs hlen_cs hcs_sn b (heqv.trans haa' h0eq)
                · exact iha b (hcompat haa' h0lt) cs hlen_cs hcs_sn b (heqv.refl b)
      exact hmain a ha as hlen_as has a (heqv.refl a)

/-- Helper subtype of `SN lt` elements equipped with the reversed `TransGen lt` preorder for
invoking `Multiset.wellFounded_isDershowitzMannaLT`. -/
@[instance_reducible]
private def preorderOfSN (lt : α → α → Prop) : Preorder { a : α // Relation.SN lt a } where
  le x y := Relation.ReflTransGen lt y.1 x.1
  lt x y := Relation.TransGen lt y.1 x.1
  le_refl _ := .refl
  le_trans _ _ _ hxy hyz := hyz.trans hxy
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨h.to_reflTransGen, fun h' ↦ ?_⟩
      have hloop : Relation.TransGen lt y.1 y.1 := by
        rcases Relation.ReflTransGen.cases_tail h' with hxy | ⟨b, hxb, hby⟩
        · exact hxy ▸ h
        · exact h.trans (Relation.TransGen.tail' hxb hby)
      exact not_lt_self_of_sn y.2.transGen hloop
    · rintro ⟨h1, h2⟩
      rcases Relation.ReflTransGen.cases_tail h1 with hyx | ⟨b, hyb, hbx⟩
      · exact (h2 (hyx ▸ .refl)).elim
      · exact Relation.TransGen.tail' hyb hbx

/-- `preorderOfSN lt` is well-founded for `<`. -/
private theorem wellFoundedLT_preorderOfSN (lt : α → α → Prop) :
    @WellFoundedLT { a : α // Relation.SN lt a } (preorderOfSN lt).toLT := by
  let _ : Preorder { a : α // Relation.SN lt a } := preorderOfSN lt
  exact ⟨fun x ↦ InvImage.accessible Subtype.val (Relation.SN.transGen x.2)⟩

/-- Convert a list of `SN lt` elements into a multiset of normalized `SN lt` representatives. -/
private def toNfMultiset {nf : α → α}
    (hnf_sn : ∀ a, Relation.SN lt a → Relation.SN lt (nf a))
    (l : List α) (hl : ∀ a ∈ l, Relation.SN lt a) : Multiset { a : α // Relation.SN lt a } :=
  Multiset.ofList (l.attach.map fun ⟨a, ha⟩ ↦ ⟨nf a, hnf_sn a (hl a ha)⟩)

private theorem map_val_toNfMultiset {nf : α → α}
    (hnf_sn : ∀ a, Relation.SN lt a → Relation.SN lt (nf a))
    (l : List α) (hl : ∀ a ∈ l, Relation.SN lt a) :
    (toNfMultiset hnf_sn l hl).map Subtype.val = Multiset.ofList (l.map nf) := by
  unfold toNfMultiset
  rw [Multiset.map_coe, List.map_map]
  congr 1
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.attach_cons, List.map_cons, Function.comp_apply, List.map_map]
    congr 1
    exact ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))

private theorem toNfMultiset_eq_of_perm {nf : α → α}
    (hnf_sn : ∀ a, Relation.SN lt a → Relation.SN lt (nf a))
    {l₁ l₂ : List α} (hl₁ : ∀ a ∈ l₁, Relation.SN lt a) (hl₂ : ∀ a ∈ l₂, Relation.SN lt a)
    (hp : l₁.Perm l₂) :
    toNfMultiset hnf_sn l₁ hl₁ = toNfMultiset hnf_sn l₂ hl₂ := by
  apply Multiset.map_injective Subtype.val_injective
  rw [map_val_toNfMultiset, map_val_toNfMultiset]
  exact Multiset.coe_eq_coe.mpr (hp.map nf)

private theorem toNfMultiset_append {nf : α → α}
    (hnf_sn : ∀ a, Relation.SN lt a → Relation.SN lt (nf a))
    {l₁ l₂ : List α} (hl₁ : ∀ a ∈ l₁, Relation.SN lt a) (hl₂ : ∀ a ∈ l₂, Relation.SN lt a)
    (hl : ∀ a ∈ l₁ ++ l₂, Relation.SN lt a) :
    toNfMultiset hnf_sn (l₁ ++ l₂) hl =
      toNfMultiset hnf_sn l₁ hl₁ + toNfMultiset hnf_sn l₂ hl₂ := by
  apply Multiset.map_injective Subtype.val_injective
  rw [Multiset.map_add, map_val_toNfMultiset, map_val_toNfMultiset, map_val_toNfMultiset,
    List.map_append, Multiset.coe_add]

private theorem toNfMultiset_ne_zero_of_ne_nil {nf : α → α}
    (hnf_sn : ∀ a, Relation.SN lt a → Relation.SN lt (nf a))
    {l : List α} (hl : ∀ a ∈ l, Relation.SN lt a) (hne : l ≠ []) :
    toNfMultiset hnf_sn l hl ≠ 0 := by
  intro hz
  have hmap := congrArg (Multiset.map Subtype.val) hz
  rw [map_val_toNfMultiset, Multiset.map_zero] at hmap
  cases l with
  | nil => exact hne rfl
  | cons a as => simp only [List.map_cons, Multiset.coe_eq_zero] at hmap; cases hmap

/-- Split two equal-length lists pairwise related by `eqv ∨ lt` into a common normalized multiset
`X` and strictly decreasing multisets `(Z, Y)`. -/
private theorem split_pairwise_toNfMultiset {nf : α → α}
    (hnf_eq : ∀ a b, eqv a b ↔ nf a = nf b)
    (hnf_lt : ∀ a b, lt a b → lt (nf a) (nf b))
    (hnf_sn : ∀ a, Relation.SN lt a → Relation.SN lt (nf a)) :
    ∀ (xs xs' : List α) (hxs : ∀ a ∈ xs, Relation.SN lt a) (hxs' : ∀ a ∈ xs', Relation.SN lt a)
      (hlen : xs.length = xs'.length)
      (_hwk : ∀ j : Fin xs.length,
        eqv xs[j.1] (xs'[j.1]'(hlen ▸ j.2)) ∨ lt xs[j.1] (xs'[j.1]'(hlen ▸ j.2))),
      let _ : Preorder { a : α // Relation.SN lt a } := preorderOfSN lt
      ∃ X Y Z : Multiset { a : α // Relation.SN lt a },
        toNfMultiset hnf_sn xs hxs = X + Z ∧
        toNfMultiset hnf_sn xs' hxs' = X + Y ∧
        (∀ y ∈ Y, ∃ z ∈ Z, y < z) ∧
        ((∃ i : Fin xs.length, lt xs[i.1] (xs'[i.1]'(hlen ▸ i.2))) → Z ≠ 0) := by
  let _ : Preorder { a : α // Relation.SN lt a } := preorderOfSN lt
  intro xs
  induction xs with
  | nil =>
    intro xs' hxs hxs' hlen _
    cases xs' with
    | nil =>
      refine ⟨0, 0, 0, rfl, rfl, fun _ hy ↦ ?_, fun ⟨i, _⟩ ↦ i.elim0⟩
      simp only [Multiset.notMem_zero] at hy
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons a as ih =>
    intro xs' hxs hxs' hlen hwk
    cases xs' with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
    | cons b bs =>
      have hlen_tail : as.length = bs.length := by
        simp only [List.length_cons] at hlen; omega
      have has : ∀ x ∈ as, Relation.SN lt x := fun x hx ↦ hxs x (List.mem_cons_of_mem _ hx)
      have hbs : ∀ x ∈ bs, Relation.SN lt x := fun x hx ↦ hxs' x (List.mem_cons_of_mem _ hx)
      have hwk_tail : ∀ j : Fin as.length,
          eqv as[j.1] (bs[j.1]'(hlen_tail ▸ j.2)) ∨ lt as[j.1] (bs[j.1]'(hlen_tail ▸ j.2)) := by
        intro j
        have hj1 : j.1 + 1 < (a :: as).length := by simp only [List.length_cons]; omega
        simpa only [List.getElem_cons_succ] using hwk ⟨j.1 + 1, hj1⟩
      obtain ⟨X, Y, Z, hX1, hX2, hdom, hneZ⟩ := ih bs has hbs hlen_tail hwk_tail
      let a_sn : { x : α // Relation.SN lt x } := ⟨nf a, hnf_sn a (hxs a (List.mem_cons_self ..))⟩
      let b_sn : { x : α // Relation.SN lt x } :=
        ⟨nf b, hnf_sn b (hxs' b (List.mem_cons_self ..))⟩
      have hcons_a : toNfMultiset hnf_sn (a :: as) hxs = a_sn ::ₘ toNfMultiset hnf_sn as has := by
        apply Multiset.map_injective Subtype.val_injective
        rw [map_val_toNfMultiset, Multiset.map_cons, map_val_toNfMultiset]
        rfl
      have hcons_b : toNfMultiset hnf_sn (b :: bs) hxs' = b_sn ::ₘ toNfMultiset hnf_sn bs hbs := by
        apply Multiset.map_injective Subtype.val_injective
        rw [map_val_toNfMultiset, Multiset.map_cons, map_val_toNfMultiset]
        rfl
      by_cases hlt : lt a b
      · refine ⟨X, b_sn ::ₘ Y, a_sn ::ₘ Z, ?_, ?_, ?_, fun _ ↦ Multiset.cons_ne_zero⟩
        · rw [hcons_a, hX1, Multiset.add_cons]
        · rw [hcons_b, hX2, Multiset.add_cons]
        · intro y hy
          rcases Multiset.mem_cons.mp hy with rfl | hy'
          · exact ⟨a_sn, Multiset.mem_cons_self _ _, Relation.TransGen.single (hnf_lt a b hlt)⟩
          · obtain ⟨z, hz, hyz⟩ := hdom y hy'
            exact ⟨z, Multiset.mem_cons_of_mem hz, hyz⟩
      · have heq : eqv a b := by
          rcases hwk ⟨0, Nat.zero_lt_succ _⟩ with h0 | h0
          · exact h0
          · exact (hlt h0).elim
        have hab_sn : a_sn = b_sn := Subtype.ext ((hnf_eq a b).mp heq)
        refine ⟨a_sn ::ₘ X, Y, Z, ?_, ?_, hdom, ?_⟩
        · rw [hcons_a, hX1, Multiset.cons_add]
        · rw [hcons_b, hX2, ← hab_sn, Multiset.cons_add]
        · rintro ⟨⟨_ | k, hi_lt⟩, hi⟩
          · exact (hlt (by simpa only [List.getElem_cons_zero] using hi)).elim
          · refine hneZ ⟨⟨k, by simp only [List.length_cons] at hi_lt; omega⟩, ?_⟩
            simpa only [List.getElem_cons_succ] using hi

/-- Generalized multiset decrease on lists maps directly to `Multiset.IsDershowitzMannaLT` on
normalized `SN` multisets. -/
private theorem isDershowitzMannaLT_of_mul_witness {nf : α → α}
    (hnf_eq : ∀ a b, eqv a b ↔ nf a = nf b)
    (hnf_lt : ∀ a b, lt a b → lt (nf a) (nf b))
    (hnf_sn : ∀ a, Relation.SN lt a → Relation.SN lt (nf a))
    {l₁ l₂ xs ys xs' ys' : List α}
    (hl₁ : ∀ a ∈ l₁, Relation.SN lt a) (hl₂ : ∀ a ∈ l₂, Relation.SN lt a)
    (hp₁ : l₁.Perm (xs ++ ys)) (hp₂ : l₂.Perm (xs' ++ ys'))
    (hys : ys ≠ []) (hlen : xs.length = xs'.length)
    (hwk : ∀ j : Fin xs.length,
      eqv xs[j.1] (xs'[j.1]'(hlen ▸ j.2)) ∨ lt xs[j.1] (xs'[j.1]'(hlen ▸ j.2)))
    (pick : Fin ys'.length → Fin ys.length)
    (hst : ∀ j : Fin ys'.length, lt ys[(pick j).1] ys'[j.1]) :
    let _ : Preorder { a : α // Relation.SN lt a } := preorderOfSN lt
    Multiset.IsDershowitzMannaLT (toNfMultiset hnf_sn l₂ hl₂) (toNfMultiset hnf_sn l₁ hl₁) := by
  let _ : Preorder { a : α // Relation.SN lt a } := preorderOfSN lt
  have hxs : ∀ a ∈ xs, Relation.SN lt a :=
    fun a ha ↦ hl₁ a (hp₁.mem_iff.mpr (List.mem_append_left _ ha))
  have hys_sn : ∀ a ∈ ys, Relation.SN lt a :=
    fun a ha ↦ hl₁ a (hp₁.mem_iff.mpr (List.mem_append_right _ ha))
  have hxs' : ∀ a ∈ xs', Relation.SN lt a :=
    fun a ha ↦ hl₂ a (hp₂.mem_iff.mpr (List.mem_append_left _ ha))
  have hys'_sn : ∀ a ∈ ys', Relation.SN lt a :=
    fun a ha ↦ hl₂ a (hp₂.mem_iff.mpr (List.mem_append_right _ ha))
  have hxy : ∀ a ∈ xs ++ ys, Relation.SN lt a := fun a ha ↦ hl₁ a (hp₁.mem_iff.mpr ha)
  have hxy' : ∀ a ∈ xs' ++ ys', Relation.SN lt a := fun a ha ↦ hl₂ a (hp₂.mem_iff.mpr ha)
  obtain ⟨X, Y_x, Z_x, hX1, hX2, hdom, _⟩ :=
    split_pairwise_toNfMultiset hnf_eq hnf_lt hnf_sn xs xs' hxs hxs' hlen hwk
  refine ⟨X, Y_x + toNfMultiset hnf_sn ys' hys'_sn, Z_x + toNfMultiset hnf_sn ys hys_sn,
    ?_, ?_, ?_, ?_⟩
  · intro hz
    have hne := toNfMultiset_ne_zero_of_ne_nil hnf_sn hys_sn hys
    have h0 : toNfMultiset hnf_sn ys hys_sn = 0 := (add_eq_zero.mp hz).2
    exact hne h0
  · rw [toNfMultiset_eq_of_perm hnf_sn hl₂ hxy' hp₂,
      toNfMultiset_append hnf_sn hxs' hys'_sn hxy', hX2, add_assoc]
  · rw [toNfMultiset_eq_of_perm hnf_sn hl₁ hxy hp₁,
      toNfMultiset_append hnf_sn hxs hys_sn hxy, hX1, add_assoc]
  · intro y hy
    rcases Multiset.mem_add.mp hy with hyx | hyy
    · obtain ⟨z, hz, hyz⟩ := hdom y hyx
      exact ⟨z, Multiset.mem_add.mpr (Or.inl hz), hyz⟩
    · have hval_mem : y.1 ∈ ys'.map nf := by
        have hm := Multiset.mem_map_of_mem Subtype.val hyy
        rw [map_val_toNfMultiset] at hm
        exact Multiset.mem_coe.mp hm
      obtain ⟨a, ha_mem, ha_eq⟩ := List.mem_map.mp hval_mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha_mem
      let jfin : Fin ys'.length := ⟨j, hj⟩
      let z_sn : { x : α // Relation.SN lt x } :=
        ⟨nf ys[(pick jfin).1], hnf_sn _ (hys_sn _ (List.getElem_mem _))⟩
      have hz_mem : z_sn ∈ toNfMultiset hnf_sn ys hys_sn := by
        unfold toNfMultiset
        rw [Multiset.mem_coe, List.mem_map]
        exact ⟨⟨ys[(pick jfin).1], List.getElem_mem _⟩, List.mem_attach _ _, rfl⟩
      refine ⟨z_sn, Multiset.mem_add.mpr (Or.inr hz_mem), ?_⟩
      change Relation.TransGen lt z_sn.1 y.1
      rw [← ha_eq]
      exact Relation.TransGen.single (hnf_lt _ _ (hst jfin))

/-- Combined multiset-prefix / componentwise-tail decrease on lists of `SN lt` elements for a
multiset status of arity `k`. -/
private def MulStep (k : ℕ) (eqv lt : α → α → Prop) (nf : α → α)
    (hnf_sn : ∀ a, Relation.SN lt a → Relation.SN lt (nf a)) (l₁ l₂ : List α) : Prop :=
  ∃ (hl₁ : ∀ a ∈ l₁.take k, Relation.SN lt a) (hl₂ : ∀ a ∈ l₂.take k, Relation.SN lt a),
    (∀ a ∈ l₂, Relation.SN lt a) ∧
    (let _ : Preorder { a : α // Relation.SN lt a } := preorderOfSN lt
     Multiset.IsDershowitzMannaLT (toNfMultiset hnf_sn (l₂.take k) hl₂)
        (toNfMultiset hnf_sn (l₁.take k) hl₁) ∨
      (toNfMultiset hnf_sn (l₁.take k) hl₁ = toNfMultiset hnf_sn (l₂.take k) hl₂ ∧
        CompStep eqv lt (l₁.drop k) (l₂.drop k)))

/-- Every list of `SN lt` elements is `SN (MulStep k eqv lt nf hnf_sn)`. -/
private theorem sn_mulStep_of_sn (k : ℕ) (heqv : Equivalence eqv)
    (hcompat : ∀ ⦃a a' b⦄, eqv a a' → lt a' b → lt a b)
    {nf : α → α} (hnf_sn : ∀ a, Relation.SN lt a → Relation.SN lt (nf a)) :
    ∀ (l : List α), (∀ a ∈ l, Relation.SN lt a) →
      Relation.SN (MulStep k eqv lt nf hnf_sn) l := by
  let _ : Preorder { a : α // Relation.SN lt a } := preorderOfSN lt
  have _ : WellFoundedLT { a : α // Relation.SN lt a } := wellFoundedLT_preorderOfSN lt
  have hwf_dm : WellFounded (Multiset.IsDershowitzMannaLT :
      Multiset { a : α // Relation.SN lt a } → Multiset { a : α // Relation.SN lt a } → Prop) :=
    Multiset.wellFounded_isDershowitzMannaLT
  have houter : ∀ M : Multiset { a : α // Relation.SN lt a },
      ∀ (l : List α) (hl : ∀ a ∈ l, Relation.SN lt a),
        toNfMultiset hnf_sn (l.take k) (fun a ha ↦ hl a (List.mem_of_mem_take ha)) = M →
        Relation.SN (MulStep k eqv lt nf hnf_sn) l := by
    intro M
    induction M using hwf_dm.induction with
    | h M ihM =>
      intro l hl hMeq
      have hdrop_sn : Relation.SN (CompStep eqv lt) (l.drop k) :=
        sn_compStep_of_sn heqv hcompat (l.drop k).length (l.drop k) rfl
          (fun a ha ↦ hl a (List.mem_of_mem_drop ha))
      have hinner : ∀ (d : List α), Relation.SN (CompStep eqv lt) d →
          ∀ (l' : List α) (hl' : ∀ a ∈ l', Relation.SN lt a),
            l'.drop k = d →
            toNfMultiset hnf_sn (l'.take k) (fun a ha ↦ hl' a (List.mem_of_mem_take ha)) = M →
            Relation.SN (MulStep k eqv lt nf hnf_sn) l' := by
        intro d hd
        induction hd with
        | intro d _ ihd =>
          intro l' hl' hdeq hM'
          refine Relation.SN.intro fun l₂ ⟨hl₁_t, hl₂_t, hl₂, hcase⟩ ↦ ?_
          rcases hcase with hdm | ⟨heqM, hcomp⟩
          · have hdm' : Multiset.IsDershowitzMannaLT
                (toNfMultiset hnf_sn (l₂.take k) (fun a ha ↦ hl₂ a (List.mem_of_mem_take ha)))
                M := by
              rw [← hM']
              exact hdm
            exact ihM _ hdm' l₂ hl₂ rfl
          · have hM₂ : toNfMultiset hnf_sn (l₂.take k)
                (fun a ha ↦ hl₂ a (List.mem_of_mem_take ha)) = M := by
              rw [← hM', heqM]
            exact ihd (l₂.drop k) (hdeq ▸ hcomp) l₂ hl₂ rfl hM₂
      exact hinner (l.drop k) hdrop_sn l hl rfl hMeq
  intro l hl
  exact houter _ l hl rfl

/-- A componentwise decrease on equal-length lists induces a `MulStep k` decrease. -/
private theorem mulStep_of_compStep (k : ℕ)
    {nf : α → α}
    (hnf_eq : ∀ a b, eqv a b ↔ nf a = nf b)
    (hnf_lt : ∀ a b, lt a b → lt (nf a) (nf b))
    (hnf_sn : ∀ a, Relation.SN lt a → Relation.SN lt (nf a))
    {l₁ l₂ : List α}
    (hl₁ : ∀ a ∈ l₁, Relation.SN lt a) (hl₂ : ∀ a ∈ l₂, Relation.SN lt a)
    (hcomp : CompStep eqv lt l₁ l₂) :
    MulStep k eqv lt nf hnf_sn l₁ l₂ := by
  let _ : Preorder { a : α // Relation.SN lt a } := preorderOfSN lt
  obtain ⟨hlen, hwk, i, hst⟩ := hcomp
  have hl₁_t : ∀ a ∈ l₁.take k, Relation.SN lt a := fun a ha ↦ hl₁ a (List.mem_of_mem_take ha)
  have hl₂_t : ∀ a ∈ l₂.take k, Relation.SN lt a := fun a ha ↦ hl₂ a (List.mem_of_mem_take ha)
  refine ⟨hl₁_t, hl₂_t, hl₂, ?_⟩
  have hlen_t : (l₁.take k).length = (l₂.take k).length := by
    simp only [List.length_take, hlen]
  have hwk_t : ∀ j : Fin (l₁.take k).length,
      eqv (l₁.take k)[j.1] ((l₂.take k)[j.1]'(hlen_t ▸ j.2)) ∨
      lt (l₁.take k)[j.1] ((l₂.take k)[j.1]'(hlen_t ▸ j.2)) := by
    intro j
    have hj1 : j.1 < l₁.length := by
      have hlen_le := List.length_take (i := k) (l := l₁)
      have hj2 := j.2
      omega
    simp only [List.getElem_take]
    exact hwk ⟨j.1, hj1⟩
  by_cases hlt_pre : ∃ j : Fin (l₁.take k).length,
      lt (l₁.take k)[j.1] ((l₂.take k)[j.1]'(hlen_t ▸ j.2))
  · refine Or.inl ?_
    obtain ⟨X, Y, Z, hX1, hX2, hdom, hneZ⟩ :=
      split_pairwise_toNfMultiset hnf_eq hnf_lt hnf_sn (l₁.take k) (l₂.take k)
        hl₁_t hl₂_t hlen_t hwk_t
    exact ⟨X, Y, Z, hneZ hlt_pre, hX2, hX1, hdom⟩
  · refine Or.inr ?_
    push Not at hlt_pre
    constructor
    · apply Multiset.map_injective Subtype.val_injective
      rw [map_val_toNfMultiset, map_val_toNfMultiset]
      congr 1
      apply List.ext_getElem
      · simp only [List.length_map, hlen_t]
      · intro j hj1 hj2
        have hj : j < (l₁.take k).length := by simpa only [List.length_map] using hj1
        simp only [List.getElem_map]
        rcases hwk_t ⟨j, hj⟩ with hjeq | hjlt
        · exact (hnf_eq _ _).mp hjeq
        · exact (hlt_pre ⟨j, hj⟩ hjlt).elim
    · have hik : k ≤ i.1 := by
        by_contra hlt_k
        have hi_t : i.1 < (l₁.take k).length := by rw [List.length_take]; omega
        have hst_t : lt (l₁.take k)[i.1] ((l₂.take k)[i.1]'(hlen_t ▸ hi_t)) := by
          simpa only [List.getElem_take] using hst
        exact hlt_pre ⟨i.1, hi_t⟩ hst_t
      refine ⟨by simp only [List.length_drop, hlen], fun j ↦ ?_,
        ⟨i.1 - k, by rw [List.length_drop]; omega⟩, ?_⟩
      · have hj1 : k + j.1 < l₁.length := by
          have hj_len := List.length_drop (i := k) (l := l₁)
          have hj2 := j.2
          omega
        simp only [List.getElem_drop]
        exact hwk ⟨k + j.1, hj1⟩
      · simp only [List.getElem_drop]
        have hki : k + (i.1 - k) = i.1 := by omega
        simpa only [hki] using hst

end AbstractWF

/-! ### Tait–Girard Computability for `HorpoStrict P .top` -/

section Computability

variable {sig : Signature.{u}} {I : Interpretation.{u, v} sig} (P : HorpoParams I)

/-- Calculation joinability preserves `Relation.SN (HorpoStrict P .top)`. -/
private theorem sn_horpoStrict_of_calcJoinable {s t : Term sig} (hj : CalcJoinable I s t)
    (hs : Relation.SN (HorpoStrict P (.top sig)) s) :
    Relation.SN (HorpoStrict P (.top sig)) t :=
  sn_of_eqv (lt := HorpoStrict P (.top sig))
    (fun _ _ _ h1 h2 ↦ calcJoinable_horpoStrict_top_left h1 h2) hj hs

/-- Every theory term is strongly normalizing for `HorpoStrict P .top`. -/
private theorem sn_horpoStrict_of_isTheory {t : Term sig} (ht : t.IsTheory) :
    Relation.SN (HorpoStrict P (.top sig)) t := by
  cases hty : t.ty with
  | arr A B =>
    exact Relation.SN.intro fun t' hst ↦ (not_horpoStrict_top_of_theory_arr ht hty hst).elim
  | sort s =>
    by_cases hs : sig.isTheorySort s
    · let srt : sig.TheorySort := ⟨s, hs⟩
      by_cases hg : t.IsGround
      · have hgt : t.IsGroundTheory := ⟨ht, hg⟩
        have hacc : ∀ (v : I.Carrier srt) (u : Term sig) (hgtu : u.IsGroundTheory)
            (huty : u.ty = .sort srt.1),
            I.evalSort u hgtu srt huty = v → Relation.SN (HorpoStrict P (.top sig)) u := by
          intro v
          induction v using (P.gtRel_terminating srt).induction with
          | h v ih =>
            intro u hgtu huty hev
            refine Relation.SN.intro fun u' hst ↦ ?_
            cases hst with
            | @strictTheory _ _ srt' _ hu'_th huty' hu'_ty hvars hent =>
              have hsrt : srt' = srt := Subtype.ext (by
                have := huty'.symm.trans huty; injection this)
              subst hsrt
              have hgu' : u'.IsGround := by
                rw [Term.isGround_iff]
                apply Set.eq_empty_of_subset_empty
                intro x hx
                have := hvars (Or.inr hx)
                rw [LogicalConstraint.vars_top] at this
                exact this
              have hgtu' : u'.IsGroundTheory := ⟨hu'_th, hgu'⟩
              have hgt_rel := (P.entails_top_mkGtConstraint_iff srt u u' hgtu.is_theory hu'_th
                huty' hu'_ty hvars hgtu hgtu').mp hent
              rw [I.evalSort_congr rfl srt hgtu hgtu huty' huty, hev] at hgt_rel
              exact ih _ hgt_rel u' hgtu' hu'_ty rfl
            | strictOfUntyped _ hu => exact ((horpoUntyped_lhs_spec hu).1 hgtu.is_theory).elim
            | strictFunArgs _ hnt _ _ _ _ _ _ => exact (hnt hgtu.is_theory).elim
            | strictVarArgs _ hnt _ _ _ _ _ _ => exact (hnt hgtu.is_theory).elim
        exact hacc (I.evalSort t hgt srt hty) t hgt hty rfl
      · refine Relation.SN.intro fun t' hst ↦ ?_
        cases hst with
        | strictTheory _ _ _ _ _ hvars _ =>
          exfalso
          apply hg
          rw [Term.isGround_iff]
          apply Set.eq_empty_of_subset_empty
          intro x hx
          have := hvars (Or.inl hx)
          rw [LogicalConstraint.vars_top] at this
          exact this
        | strictOfUntyped _ hu => exact ((horpoUntyped_lhs_spec hu).1 ht).elim
        | strictFunArgs _ hnt _ _ _ _ _ _ => exact (hnt ht).elim
        | strictVarArgs _ hnt _ _ _ _ _ _ => exact (hnt ht).elim
    · refine Relation.SN.intro fun t' hst ↦ ?_
      cases hst with
      | strictTheory srt _ _ hty' _ _ _ =>
        have : s = srt.1 := by have := hty.symm.trans hty'; injection this
        exact (hs (this ▸ srt.2)).elim
      | strictOfUntyped _ hu => exact ((horpoUntyped_lhs_spec hu).1 ht).elim
      | strictFunArgs _ hnt _ _ _ _ _ _ => exact (hnt ht).elim
      | strictVarArgs _ hnt _ _ _ _ _ _ => exact (hnt ht).elim

/-- Computability indexed explicitly by a type `A` (called at `A = t.ty`). -/
private def ComputableAt : (A : Ty sig.BaseSort) → Term sig → Prop
  | .sort _, t => Relation.SN (HorpoStrict P (.top sig)) t
  | .arr A B, t =>
    Relation.SN (HorpoStrict P (.top sig)) t ∧
    ∀ (u : Term sig) (h : t.ty = .arr u.ty B), u.ty = A →
      ComputableAt A u → ComputableAt B (t.app u h)

/-- Tait–Girard computability of a well-typed term `t` under `HorpoStrict P .top`. -/
private def Computable (t : Term sig) : Prop :=
  ComputableAt P t.ty t

private theorem computable_sn {t : Term sig} (ht : Computable P t) :
    Relation.SN (HorpoStrict P (.top sig)) t := by
  unfold Computable at ht
  cases h : t.ty with
  | sort _ => rw [h] at ht; exact ht
  | arr _ _ => rw [h] at ht; exact ht.1

private theorem computable_iff_sort {t : Term sig} {s : sig.BaseSort} (h : t.ty = .sort s) :
    Computable P t ↔ Relation.SN (HorpoStrict P (.top sig)) t := by
  unfold Computable
  rw [h]
  rfl

private theorem computable_iff_arr {t : Term sig} {A B : Ty sig.BaseSort}
    (h : t.ty = .arr A B) :
    Computable P t ↔
      Relation.SN (HorpoStrict P (.top sig)) t ∧
      ∀ (u : Term sig) (hu : t.ty = .arr u.ty B), Computable P u → Computable P (t.app u hu) := by
  conv_lhs => unfold Computable; rw [h]
  dsimp only [ComputableAt]
  constructor
  · rintro ⟨hsn, happ⟩
    refine ⟨hsn, fun u hu hcu ↦ ?_⟩
    have huA : u.ty = A := by
      have := h.symm.trans hu
      injection this with hAu
      exact hAu.symm
    unfold Computable at hcu ⊢
    rw [Term.ty_app]
    exact happ u hu huA (huA ▸ hcu)
  · rintro ⟨hsn, happ⟩
    refine ⟨hsn, fun u hu huA hcu ↦ ?_⟩
    have hcu' : Computable P u := by unfold Computable; exact huA.symm ▸ hcu
    have hres := happ u hu hcu'
    unfold Computable at hres
    rwa [Term.ty_app] at hres

private theorem computable_app {t u : Term sig} {B : Ty sig.BaseSort}
    (ht : Computable P t) (hu : Computable P u) (h : t.ty = .arr u.ty B) :
    Computable P (t.app u h) :=
  ((computable_iff_arr P h).mp ht).2 u h hu

/-- Computability is preserved by `CalcJoinable I`. -/
private theorem computable_of_calcJoinable :
    ∀ (A : Ty sig.BaseSort) {s t : Term sig}, s.ty = A → Computable P s →
      CalcJoinable I s t → Computable P t := by
  intro A
  induction A with
  | sort r =>
    intro s t hs hcs hj
    have ht : t.ty = .sort r := (calcJoinable_ty_eq hj).symm.trans hs
    exact (computable_iff_sort P ht).mpr (sn_horpoStrict_of_calcJoinable P hj (computable_sn P hcs))
  | arr A B _ ihB =>
    intro s t hs hcs hj
    have ht : t.ty = .arr A B := (calcJoinable_ty_eq hj).symm.trans hs
    refine (computable_iff_arr P ht).mpr ⟨sn_horpoStrict_of_calcJoinable P hj
      (computable_sn P hcs), fun u hu hcu ↦ ?_⟩
    have hsu : s.ty = .arr u.ty B := (calcJoinable_ty_eq hj).trans hu
    exact ihB (Term.ty_app s u hsu) (computable_app P hcs hcu hsu)
      (calcJoinable_app hsu hu hj ((calcJoinable_equivalence I).refl u))

/-- Computability is preserved by `HorpoStrict P .top`. -/
private theorem computable_of_horpoStrict :
    ∀ (A : Ty sig.BaseSort) {s t : Term sig}, s.ty = A → Computable P s →
      HorpoStrict P (.top sig) s t → Computable P t := by
  intro A
  induction A with
  | sort r =>
    intro s t hs hcs hst
    have ht : t.ty = .sort r := (horpoStrict_ty_eq hst).symm.trans hs
    exact (computable_iff_sort P ht).mpr ((computable_sn P hcs).of_rel hst)
  | arr A B _ ihB =>
    intro s t hs hcs hst
    have ht : t.ty = .arr A B := (horpoStrict_ty_eq hst).symm.trans hs
    refine (computable_iff_arr P ht).mpr ⟨(computable_sn P hcs).of_rel hst, fun u hu hcu ↦ ?_⟩
    have hsu : s.ty = .arr u.ty B := (horpoStrict_ty_eq hst).trans hu
    have hnt : ¬ s.IsTheory := fun hth ↦ not_horpoStrict_top_of_theory_arr hth hsu hst
    exact ihB (Term.ty_app s u hsu) (computable_app P hcs hcu hsu)
      ((horpoStrict_top_ruleMonotonic P).app_left hsu hu hnt hst)

/-- Computability is preserved by `HorpoWeak P .top`. -/
private theorem computable_of_horpoWeak {s t : Term sig} (hcs : Computable P s)
    (hw : HorpoWeak P (.top sig) s t) : Computable P t := by
  rcases horpoWeak_top_iff.mp hw with hj | hst
  · exact computable_of_calcJoinable P s.ty rfl hcs hj
  · exact computable_of_horpoStrict P s.ty rfl hcs hst

/-- Every value is computable. -/
private theorem computable_of_isValue {t : Term sig} (hv : t.IsValue) : Computable P t := by
  have hts := hv.ty_isTheorySort
  cases hty : t.ty with
  | arr _ _ => rw [hty] at hts; exact hts.elim
  | sort s =>
    exact (computable_iff_sort P hty).mpr (sn_horpoStrict_of_isTheory P hv.isGroundTheory.is_theory)

/-- If the spine head of `t` and every spine argument of `t` are computable, then `t` is
computable. -/
private theorem computable_of_spineHead_computable {t : Term sig}
    (hhd : Computable P (Term.ofHead sig t.spineHead))
    (hargs : ∀ a ∈ t.spineArgs, Computable P a) : Computable P t := by
  cases t with | mk pre ty hty =>
  induction hty with
  | funSym f =>
    have heq : (⟨.funSym f, sig.funTy f, .funSym f⟩ : Term sig) =
        Term.ofHead sig (⟨.funSym f, sig.funTy f, .funSym f⟩ : Term sig).spineHead := by
      have hhd_f : (⟨.funSym f, sig.funTy f, .funSym f⟩ : Term sig) = Term.funSym sig f :=
        Term.ext (by rw [Term.pre_funSym])
      apply Term.ext
      rw [hhd_f, Term.spineHead_funSym, Term.pre_ofHead, PreTerm.ofHead_inl, Term.pre_funSym]
    exact heq ▸ hhd
  | var x =>
    have heq : (⟨.var x, sig.varTy x, .var x⟩ : Term sig) =
        Term.ofHead sig (⟨.var x, sig.varTy x, .var x⟩ : Term sig).spineHead := by
      have hhd_x : (⟨.var x, sig.varTy x, .var x⟩ : Term sig) = Term.var sig x :=
        Term.ext (by rw [Term.pre_var])
      apply Term.ext
      rw [hhd_x, Term.spineHead_var, Term.pre_ofHead, PreTerm.ofHead_inr, Term.pre_var]
    exact heq ▸ hhd
  | @app p₀ p₁ A B h₀ h₁ ih₀ _ =>
    let t₀ : Term sig := ⟨p₀, .arr A B, h₀⟩
    let t₁ : Term sig := ⟨p₁, A, h₁⟩
    have heq : (⟨p₀.app p₁, B, .app h₀ h₁⟩ : Term sig) = t₀.app t₁ rfl :=
      Term.ext (by rw [Term.pre_app])
    rw [heq] at hhd hargs ⊢
    have hhd0 : Computable P (Term.ofHead sig t₀.spineHead) := by
      simpa only [Term.spineHead_app] using hhd
    have hargs0 : ∀ a ∈ t₀.spineArgs, Computable P a := fun a ha ↦
      hargs a (by rw [Term.spineArgs_app]; exact List.mem_append_left _ ha)
    have h1 : Computable P t₁ :=
      hargs t₁ (by
        rw [Term.spineArgs_app]
        exact List.mem_append_right _ (List.mem_singleton_self _))
    exact computable_app P (ih₀ hhd0 hargs0) h1 rfl

/-- Reduction of computability of `t` to `SN` of every application of `t` to zero or more
computable arguments. -/
private theorem computable_of_forall_app_sn :
    ∀ (A : Ty sig.BaseSort) {t : Term sig}, t.ty = A →
      (∀ t' : Term sig, t'.spineHead = t.spineHead →
        (∃ ws : List (Term sig), t'.spineArgs = t.spineArgs ++ ws ∧
          ∀ w ∈ ws, Computable P w) →
        Relation.SN (HorpoStrict P (.top sig)) t') →
      Computable P t := by
  intro A
  induction A with
  | sort r =>
    intro t ht hall
    exact (computable_iff_sort P ht).mpr
      (hall t rfl ⟨[], by simp only [List.append_nil], fun _ h ↦ by cases h⟩)
  | arr A B _ ihB =>
    intro t ht hall
    refine (computable_iff_arr P ht).mpr
      ⟨hall t rfl ⟨[], by simp only [List.append_nil], fun _ h ↦ by cases h⟩, fun u hu hcu ↦ ?_⟩
    refine ihB (Term.ty_app t u hu) fun t' hhd ⟨ws, hsp, hws⟩ ↦ ?_
    refine hall t' (by simpa only [Term.spineHead_app] using hhd) ⟨u :: ws, ?_, ?_⟩
    · simpa only [Term.spineArgs_app, List.append_assoc, List.singleton_append] using hsp
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hcu
      · exact hws w hw'

/-- Every variable is computable. -/
private theorem var_computable (x : sig.Var) : Computable P (Term.var sig x) := by
  refine computable_of_forall_app_sn P (sig.varTy x) (Term.ty_var x) fun s hhs ⟨ws, hsp, hws⟩ ↦ ?_
  have hargs_comp : ∀ a ∈ s.spineArgs, Computable P a := by
    rw [Term.spineArgs_var, List.nil_append] at hsp
    rwa [hsp]
  have hargs_sn : ∀ a ∈ s.spineArgs, Relation.SN (HorpoStrict P (.top sig)) a :=
    fun a ha ↦ computable_sn P (hargs_comp a ha)
  have hcomp_sn : Relation.SN (CompStep (CalcJoinable I) (HorpoStrict P (.top sig))) s.spineArgs :=
    sn_compStep_of_sn (lt := HorpoStrict P (.top sig)) (calcJoinable_equivalence I)
      (fun _ _ _ h1 h2 ↦ calcJoinable_horpoStrict_top_left h1 h2)
      s.spineArgs.length s.spineArgs rfl hargs_sn
  have hmain : ∀ (as : List (Term sig)),
      Relation.SN (CompStep (CalcJoinable I) (HorpoStrict P (.top sig))) as →
      ∀ (t : Term sig), t.spineHead = .inr x → t.spineArgs = as →
        (∀ a ∈ t.spineArgs, Computable P a) →
        Relation.SN (HorpoStrict P (.top sig)) t := by
    intro as has
    induction has with
    | intro as _ ihas =>
      intro t hht hsp_t ht_comp
      by_cases hth : t.IsTheory
      · exact sn_horpoStrict_of_isTheory P hth
      · refine Relation.SN.intro fun t' hstep ↦ ?_
        cases hstep with
        | strictTheory _ hth' _ _ _ _ _ => exact (hth hth').elim
        | strictOfUntyped _ hu =>
          obtain ⟨_, f, hf⟩ := horpoUntyped_lhs_spec hu
          rw [hht] at hf; cases hf
        | strictFunArgs _ _ hf _ _ _ _ _ => rw [hht] at hf; cases hf
        | strictVarArgs y _ hhy hhy' hlen hwk i hst =>
          have hxy : x = y := by have := hht.symm.trans hhy; injection this
          subst hxy
          have ht'_comp : ∀ a ∈ t'.spineArgs, Computable P a := by
            intro a ha
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
            have hj1 : j < t.spineArgs.length := hlen ▸ hj
            exact computable_of_horpoWeak P (ht_comp _ (List.getElem_mem hj1)) (hwk ⟨j, hj1⟩)
          have hstep_args : CompStep (CalcJoinable I) (HorpoStrict P (.top sig))
              as t'.spineArgs := by
            rw [← hsp_t]
            exact ⟨hlen, fun j ↦ horpoWeak_top_iff.mp (hwk j), i, hst⟩
          exact ihas t'.spineArgs hstep_args t' hhy' rfl ht'_comp
  exact hmain s.spineArgs hcomp_sn s (by simpa only [Term.spineHead_var] using hhs) rfl hargs_comp

/-- Untyped HORPO preserves computability given the precedence IH and an argument-order IH for the
head symbol `f`. -/
private theorem untyped_computable {f : sig.FunSym}
    (ih_prec : ∀ g, P.prec f g → Computable P (Term.funSym sig g))
    {s : Term sig} (hhs : s.spineHead = .inl f) (hs_comp : ∀ a ∈ s.spineArgs, Computable P a)
    (hlex_ih : P.stat f = .lex → ∀ t' : Term sig, t'.spineHead = .inl f →
      (∀ a ∈ t'.spineArgs, Computable P a) →
      LexStep (sig.funTy f).arity (CalcJoinable I) (HorpoStrict P (.top sig))
        s.spineArgs t'.spineArgs →
      Relation.SN (HorpoStrict P (.top sig)) t')
    (hmul_ih : ∀ k (hk : 2 ≤ k), P.stat f = .mul k hk →
      ∀ t' : Term sig, t'.spineHead = .inl f →
        (∀ a ∈ t'.spineArgs, Computable P a) →
        MulStep k (CalcJoinable I) (HorpoStrict P (.top sig)) (calcNf I)
          (fun a ha ↦ sn_horpoStrict_of_calcJoinable P
            ⟨calcNf I a, calcSteps_to_calcNf I a, .refl⟩ ha)
          s.spineArgs t'.spineArgs →
        Relation.SN (HorpoStrict P (.top sig)) t')
    {t : Term sig} (hu : HorpoUntyped P (.top sig) s t) : Computable P t := by
  change HorpoRel P (.top sig) .untyped s t at hu
  generalize hk : HorpoKind.untyped = kind at hu
  induction hu with
  | weakTheory _ _ _ _ _ _ _ => cases hk
  | weakOfStrict _ _ => cases hk
  | weakCalcJoin _ => cases hk
  | weakApp _ _ _ _ _ _ _ => cases hk
  | strictTheory _ _ _ _ _ _ _ => cases hk
  | strictOfUntyped _ _ _ => cases hk
  | strictFunArgs _ _ _ _ _ _ _ _ _ _ => cases hk
  | strictVarArgs _ _ _ _ _ _ _ _ _ _ => cases hk
  | @untypedArg s₀ t₀ _ _ _ i hw =>
    exact computable_of_horpoWeak P (hs_comp _ (List.getElem_mem i.2)) hw
  | @untypedApp s₀ t₀ t₁ _ _ _ _ ht _ _ ih0 ih1 =>
    exact computable_app P (ih0 hhs hs_comp hlex_ih hmul_ih rfl)
      (ih1 hhs hs_comp hlex_ih hmul_ih rfl) ht
  | @untypedPrec s₀ t₀ f' g _ hhf' hhg hfg _ iha =>
    have hf_eq : f = f' := by have := hhs.symm.trans hhf'; injection this
    subst hf_eq
    refine computable_of_spineHead_computable P ?_ ?_
    · have hof : Term.ofHead sig t₀.spineHead = Term.funSym sig g :=
        Term.ext (by rw [Term.pre_ofHead, hhg, PreTerm.ofHead_inl, Term.pre_funSym])
      rw [hof]
      exact ih_prec g hfg
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact iha ⟨j, hj⟩ hhs hs_comp hlex_ih hmul_ih rfl
  | @untypedLex s₀ t₀ f' _ hhf' hht hstat i hi hst hwk _ _ _ iha =>
    have hf_eq : f = f' := by have := hhs.symm.trans hhf'; injection this
    subst hf_eq
    have ht_comp : ∀ a ∈ t₀.spineArgs, Computable P a := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact iha ⟨j, hj⟩ hhs hs_comp hlex_ih hmul_ih rfl
    refine computable_of_forall_app_sn P t₀.ty rfl fun t' hhd' ⟨ws, hsp', hws⟩ ↦ ?_
    have ht'_hd : t'.spineHead = .inl f := hhd'.trans hht
    have ht'_comp : ∀ a ∈ t'.spineArgs, Computable P a := by
      intro a ha
      rw [hsp', List.mem_append] at ha
      rcases ha with ha0 | haw
      · exact ht_comp a ha0
      · exact hws a haw
    have hs_len : s₀.spineArgs.length ≤ (sig.funTy f).arity := by
      simpa only [hhs, Term.headTy_inl] using s₀.spineArgs_length_le_arity
    have ht'_len : t'.spineArgs.length ≤ (sig.funTy f).arity := by
      simpa only [ht'_hd, Term.headTy_inl] using t'.spineArgs_length_le_arity
    have hit0 : i < t₀.spineArgs.length := lt_of_lt_of_le hi (min_le_right _ _)
    have hi' : i < min s₀.spineArgs.length t'.spineArgs.length := by
      rw [hsp', List.length_append]; omega
    refine hlex_ih hstat t' ht'_hd ht'_comp ⟨hs_len, ht'_len,
      fun a ha ↦ computable_sn P (ht'_comp a ha), i, hi', ?_, fun j hj ↦ ?_⟩
    · have heq : t'.spineArgs[i]'(lt_of_lt_of_le hi' (min_le_right _ _)) = t₀.spineArgs[i] := by
        simp only [hsp', List.getElem_append_left hit0]
      rwa [heq]
    · have hj0 : j < t₀.spineArgs.length := lt_trans hj hit0
      have heq : t'.spineArgs[j]'(lt_trans hj (lt_of_lt_of_le hi' (min_le_right _ _))) =
          t₀.spineArgs[j] := by
        simp only [hsp', List.getElem_append_left hj0]
      rw [heq]
      exact horpoWeak_top_iff.mp (hwk ⟨j, hj⟩)
  | @untypedMul s₀ t₀ f' k hk_le _ hhf' hht hstat hkn xs ys xs' ys' hps hpt hys hlen hwk pick
      hst _ _ _ iha =>
    have hf_eq : f = f' := by have := hhs.symm.trans hhf'; injection this
    subst hf_eq
    have ht_comp : ∀ a ∈ t₀.spineArgs, Computable P a := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact iha ⟨j, hj⟩ hhs hs_comp hlex_ih hmul_ih rfl
    refine computable_of_forall_app_sn P t₀.ty rfl fun t' hhd' ⟨ws, hsp', hws⟩ ↦ ?_
    have ht'_hd : t'.spineHead = .inl f := hhd'.trans hht
    have ht'_comp : ∀ a ∈ t'.spineArgs, Computable P a := by
      intro a ha
      rw [hsp', List.mem_append] at ha
      rcases ha with ha0 | haw
      · exact ht_comp a ha0
      · exact hws a haw
    have htake_eq : t'.spineArgs.take k = t₀.spineArgs.take k := by
      rw [hsp', List.take_append_of_le_length hkn]
    have hs_t_sn : ∀ a ∈ s₀.spineArgs.take k, Relation.SN (HorpoStrict P (.top sig)) a :=
      fun a ha ↦ computable_sn P (hs_comp a (List.mem_of_mem_take ha))
    have ht'_t_sn : ∀ a ∈ t'.spineArgs.take k, Relation.SN (HorpoStrict P (.top sig)) a :=
      fun a ha ↦ computable_sn P (ht'_comp a (List.mem_of_mem_take ha))
    refine hmul_ih k hk_le hstat t' ht'_hd ht'_comp
      ⟨hs_t_sn, ht'_t_sn, fun a ha ↦ computable_sn P (ht'_comp a ha), Or.inl ?_⟩
    exact isDershowitzMannaLT_of_mul_witness (eqv := CalcJoinable I)
      (lt := HorpoStrict P (.top sig)) (fun _ _ ↦ calcJoinable_iff_calcNf_eq I)
      (fun _ _ h ↦ horpoStrict_top_calcNf h)
      (fun a ha ↦ sn_horpoStrict_of_calcJoinable P ⟨calcNf I a, calcSteps_to_calcNf I a, .refl⟩ ha)
      hs_t_sn ht'_t_sn hps (htake_eq.symm ▸ hpt) hys hlen
      (fun j ↦ horpoWeak_top_iff.mp (hwk j)) pick hst
  | untypedVal _ _ _ hv => exact computable_of_isValue P hv
  | untypedVar _ _ _ _ hx => rw [LogicalConstraint.vars_top] at hx; exact hx.elim

/-- Every function symbol is computable. -/
private theorem funSym_computable (f : sig.FunSym) : Computable P (Term.funSym sig f) := by
  induction f using P.prec_wf.induction with
  | h f ih_prec =>
    refine computable_of_forall_app_sn P (sig.funTy f) (Term.ty_funSym f)
      fun s hhs ⟨ws, hsp, hws⟩ ↦ ?_
    have hhs' : s.spineHead = .inl f := by simpa only [Term.spineHead_funSym] using hhs
    have hs_comp : ∀ a ∈ s.spineArgs, Computable P a := by
      rw [Term.spineArgs_funSym, List.nil_append] at hsp
      rwa [hsp]
    have hs_sn : ∀ a ∈ s.spineArgs, Relation.SN (HorpoStrict P (.top sig)) a :=
      fun a ha ↦ computable_sn P (hs_comp a ha)
    cases hstat : P.stat f with
    | lex =>
      have hs_len : s.spineArgs.length ≤ (sig.funTy f).arity := by
        simpa only [hhs', Term.headTy_inl] using s.spineArgs_length_le_arity
      have hlex_sn : Relation.SN
          (LexStep (sig.funTy f).arity (CalcJoinable I) (HorpoStrict P (.top sig)))
          s.spineArgs :=
        sn_lexStep_of_sn (lt := HorpoStrict P (.top sig)) (calcJoinable_equivalence I)
          (fun _ _ _ h1 h2 ↦ calcJoinable_horpoStrict_top_left h1 h2)
          (sig.funTy f).arity s.spineArgs hs_len hs_sn
      have hmain : ∀ (as : List (Term sig)),
          Relation.SN
            (LexStep (sig.funTy f).arity (CalcJoinable I) (HorpoStrict P (.top sig))) as →
          ∀ (t : Term sig), t.spineHead = .inl f → t.spineArgs = as →
            (∀ a ∈ t.spineArgs, Computable P a) →
            Relation.SN (HorpoStrict P (.top sig)) t := by
        intro as has
        induction has with
        | intro as _ ihas =>
          intro t hht hsp_t ht_comp
          by_cases hth : t.IsTheory
          · exact sn_horpoStrict_of_isTheory P hth
          · refine Relation.SN.intro fun t' hstep ↦ ?_
            cases hstep with
            | strictTheory _ hth' _ _ _ _ _ => exact (hth hth').elim
            | strictOfUntyped _ hu =>
              refine computable_sn P (untyped_computable P ih_prec hht ht_comp
                (fun _ u hhu hu_comp hlex ↦ ihas u.spineArgs (hsp_t ▸ hlex) u hhu rfl hu_comp)
                (fun _ _ hm ↦ by rw [hstat] at hm; cases hm) hu)
            | strictFunArgs f' _ hhf' hht' hlen hwk i hst =>
              have hf_eq : f = f' := by have := hht.symm.trans hhf'; injection this
              subst hf_eq
              have ht'_comp : ∀ a ∈ t'.spineArgs, Computable P a := by
                intro a ha
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
                have hj1 : j < t.spineArgs.length := hlen ▸ hj
                exact computable_of_horpoWeak P (ht_comp _ (List.getElem_mem hj1)) (hwk ⟨j, hj1⟩)
              have ht_len : t.spineArgs.length ≤ (sig.funTy f).arity := by
                simpa only [hht, Term.headTy_inl] using t.spineArgs_length_le_arity
              have ht'_len : t'.spineArgs.length ≤ (sig.funTy f).arity := by
                simpa only [hht', Term.headTy_inl] using t'.spineArgs_length_le_arity
              have hlex : LexStep (sig.funTy f).arity (CalcJoinable I) (HorpoStrict P (.top sig))
                  as t'.spineArgs := by
                rw [← hsp_t]
                refine ⟨ht_len, ht'_len, fun a ha ↦ computable_sn P (ht'_comp a ha), i.1,
                  by omega, hst, fun j hj ↦ horpoWeak_top_iff.mp (hwk ⟨j, lt_trans hj i.2⟩)⟩
              exact ihas t'.spineArgs hlex t' hht' rfl ht'_comp
            | strictVarArgs _ _ hx _ _ _ _ _ => rw [hht] at hx; cases hx
      exact hmain s.spineArgs hlex_sn s hhs' rfl hs_comp
    | mul k hk =>
      have hnf_sn : ∀ a, Relation.SN (HorpoStrict P (.top sig)) a →
          Relation.SN (HorpoStrict P (.top sig)) (calcNf I a) :=
        fun a ha ↦ sn_horpoStrict_of_calcJoinable P
          ⟨calcNf I a, calcSteps_to_calcNf I a, .refl⟩ ha
      have hmul_sn : Relation.SN
          (MulStep k (CalcJoinable I) (HorpoStrict P (.top sig)) (calcNf I) hnf_sn)
          s.spineArgs :=
        sn_mulStep_of_sn (lt := HorpoStrict P (.top sig)) k (calcJoinable_equivalence I)
          (fun _ _ _ h1 h2 ↦ calcJoinable_horpoStrict_top_left h1 h2) hnf_sn s.spineArgs hs_sn
      have hmain : ∀ (as : List (Term sig)),
          Relation.SN
            (MulStep k (CalcJoinable I) (HorpoStrict P (.top sig)) (calcNf I) hnf_sn) as →
          ∀ (t : Term sig), t.spineHead = .inl f → t.spineArgs = as →
            (∀ a ∈ t.spineArgs, Computable P a) →
            Relation.SN (HorpoStrict P (.top sig)) t := by
        intro as has
        induction has with
        | intro as _ ihas =>
          intro t hht hsp_t ht_comp
          by_cases hth : t.IsTheory
          · exact sn_horpoStrict_of_isTheory P hth
          · refine Relation.SN.intro fun t' hstep ↦ ?_
            cases hstep with
            | strictTheory _ hth' _ _ _ _ _ => exact (hth hth').elim
            | strictOfUntyped _ hu =>
              refine computable_sn P (untyped_computable P ih_prec hht ht_comp
                (fun hl ↦ by rw [hstat] at hl; cases hl)
                (fun k' hk' hm u hhu hu_comp hmul ↦ by
                  rw [hstat] at hm
                  injection hm with hk_eq
                  subst hk_eq
                  exact ihas u.spineArgs (hsp_t ▸ hmul) u hhu rfl hu_comp) hu)
            | strictFunArgs f' _ hhf' hht' hlen hwk i hst =>
              have hf_eq : f = f' := by have := hht.symm.trans hhf'; injection this
              subst hf_eq
              have ht'_comp : ∀ a ∈ t'.spineArgs, Computable P a := by
                intro a ha
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
                have hj1 : j < t.spineArgs.length := hlen ▸ hj
                exact computable_of_horpoWeak P (ht_comp _ (List.getElem_mem hj1)) (hwk ⟨j, hj1⟩)
              have hcomp : CompStep (CalcJoinable I) (HorpoStrict P (.top sig))
                  t.spineArgs t'.spineArgs :=
                ⟨hlen, fun j ↦ horpoWeak_top_iff.mp (hwk j), i, hst⟩
              have hmul : MulStep k (CalcJoinable I) (HorpoStrict P (.top sig)) (calcNf I) hnf_sn
                  as t'.spineArgs := by
                rw [← hsp_t]
                exact mulStep_of_compStep (eqv := CalcJoinable I) (lt := HorpoStrict P (.top sig))
                  k (fun _ _ ↦ calcJoinable_iff_calcNf_eq I)
                  (fun _ _ h ↦ horpoStrict_top_calcNf h) hnf_sn
                  (fun a ha ↦ computable_sn P (ht_comp a ha))
                  (fun a ha ↦ computable_sn P (ht'_comp a ha)) hcomp
              exact ihas t'.spineArgs hmul t' hht' rfl ht'_comp
            | strictVarArgs _ _ hx _ _ _ _ _ => rw [hht] at hx; cases hx
      exact hmain s.spineArgs hmul_sn s hhs' rfl hs_comp

/-- Every well-typed term is computable. -/
private theorem term_computable (t : Term sig) : Computable P t := by
  cases t with | mk pre ty hty =>
  induction hty with
  | funSym f =>
    have heq : (⟨.funSym f, sig.funTy f, .funSym f⟩ : Term sig) = Term.funSym sig f :=
      Term.ext (by rw [Term.pre_funSym])
    rw [heq]
    exact funSym_computable P f
  | var x =>
    have heq : (⟨.var x, sig.varTy x, .var x⟩ : Term sig) = Term.var sig x :=
      Term.ext (by rw [Term.pre_var])
    rw [heq]
    exact var_computable P x
  | @app p₀ p₁ A B h₀ h₁ ih₀ ih₁ =>
    let t₀ : Term sig := ⟨p₀, .arr A B, h₀⟩
    let t₁ : Term sig := ⟨p₁, A, h₁⟩
    have heq : (⟨p₀.app p₁, B, .app h₀ h₁⟩ : Term sig) = t₀.app t₁ rfl :=
      Term.ext (by rw [Term.pre_app])
    rw [heq]
    exact computable_app P ih₀ ih₁ rfl

end Computability

/-! ### Main Termination Theorems (`main.tex:475-493`) -/

/-- Property 3 (`main.tex:487`): `≻_⊤` is well-founded (`Relation.Terminating`). -/
theorem horpoStrict_top_terminating {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    (P : HorpoParams I) :
    Relation.Terminating (HorpoStrict P (.top sig)) :=
  Relation.Terminating.iff_forall_sn.mpr fun t ↦ computable_sn P (term_computable P t)

/-- HORPO termination criterion via direct rule orientation by `≻_⊤`: if `≻_⊤` orients every rule
in `R`, then `→_R` is terminating. -/
theorem terminating_of_horpo_orients {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {R : Set (RewriteRule sig)} (P : HorpoParams I)
    (horient : ∀ ρ ∈ R, Orients I (HorpoStrict P (.top sig)) ρ) :
    Relation.Terminating (RewriteStep I R) :=
  terminating_of_orienting_relation horient (horpoStrict_top_ruleMonotonic P)
    (horpoStrict_top_terminating P) (calcStep_comp_horpoStrict_top P)

/-- Main HORPO soundness theorem for LCSTRSs (Section 3, `main.tex:475-489`): if `ℓ ≻_φ r` for
every constrained rewrite rule `ℓ → r [φ]` in `R`, then the rewrite relation `→_R` is
terminating. -/
theorem terminating_of_horpo {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {R : Set (RewriteRule sig)} (P : HorpoParams I)
    (horient : ∀ ρ ∈ R, HorpoStrict P ρ.constraint ρ.lhs ρ.rhs) :
    Relation.Terminating (RewriteStep I R) :=
  terminating_of_horpo_orients P fun ρ hρ ↦ horpoStrict_top_orients (horient ρ hρ)

end Papers.arxiv_2307_13519
