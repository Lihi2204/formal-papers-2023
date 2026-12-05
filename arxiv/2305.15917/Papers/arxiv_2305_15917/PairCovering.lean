module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
import Mathlib.Tactic.FinCases

/-!
# Pair-Covering Lemmas for Totally Ordered Pairs (TOPs)

This module proves the pair-covering lemmas used to establish the protection invariant of
4-consistency on TOPs (`arXiv:2305.15917`, Section 3.3):

- `pairCovering_isolated`: replacing `<`/`>` by `∥` on an incomparable TOP pair whose `g`-classes
  are singletons preserves consistency.
- `pairCovering_fin4`: on any 4-element TOP `P` with `0 ∥_P 1`, two consistent relational networks
  `g₁` (`g₁ 0 1 = .lt`) and `g₂` (`g₂ 0 1 = .gt`) respecting `P` yield a consistent `g₃` with
  `g₃ 0 1 = .par` and off-`{0, 1}` entries in `{g₁ i j, g₂ i j}`.
- `fourConsistentStep_preserves_pair_par` and `fourConsistentClosure_preserves_pair_par`:
  the 4-consistency closure preserves the protection invariant `(.lt ∈ f a b ∧ .gt ∈ f a b) →
  (.par ∈ f a b ∧ .par ∈ f b a)` on any incomparable pair `{a, b}` of a TOP.
-/

public section

namespace Papers.arxiv_2305_15917

universe u

/-- **Pair-Covering Lemma (isolated equivalence classes)**: In a TOP `P`, if a consistent
relational network `g` respects `P` and `{a, b}` is an incomparable pair whose `g`-equivalence
classes are singletons (`[a]_g = {a}`, `[b]_g = {b}`), then replacing `g(a, b)` and `g(b, a)` by
`.par` preserves consistency. -/
public theorem pairCovering_isolated {V : Type u} [DecidableEq V] {P : PartialOrder V}
    (hTOP : IsTOP P) {g : RelNet V} (hg : IsConsistentRelNet g)
    (hnogt : ∀ u v, P.lt u v → g u v ≠ .gt) {a b : V} (hab : inducedRel P a b = .par)
    (hiso_a : ∀ y, g y a = .eq → y = a) (hiso_b : ∀ y, g y b = .eq → y = b) :
    IsConsistentRelNet (fun u v =>
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then .par else g u v) := by
  have hgc := (isConsistentRelNet_iff g).mp hg
  have hab_ne : a ≠ b := by
    intro h
    exact (inducedRel_eq_par_iff P a b).mp hab |>.1 (h ▸ P.le_refl a)
  rw [isConsistentRelNet_iff]
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z hxy hyz => ?_⟩
  · have hnx : ¬ ((x = a ∧ x = b) ∨ (x = b ∧ x = a)) := by
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact hab_ne h
      · exact hab_ne h.symm
    simp [hnx, hgc.1 x]
  · by_cases hE : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · have hE' : (y = a ∧ x = b) ∨ (y = b ∧ x = a) := by tauto
      simp [hE, hE']
    · have hE' : ¬ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by tauto
      simp [hE, hE', hgc.2.1 x y]
  · have hxy_nE : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      intro h; simp [h] at hxy
    have hyz_nE : ¬ ((y = a ∧ z = b) ∨ (y = b ∧ z = a)) := by
      intro h; simp [h] at hyz
    simp only [hxy_nE, ↓reduceIte] at hxy
    simp only [hyz_nE, ↓reduceIte] at hyz
    have hxz_g := hgc.2.2 x y z hxy hyz
    have hxz_nE : ¬ ((x = a ∧ z = b) ∨ (x = b ∧ z = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rcases hxy with h1 | h1 <;> rcases hyz with h2 | h2
        · have hyx : y ≠ x := fun h => by subst h; rw [hgc.1] at h1; cases h1
          have hyz' : y ≠ z := fun h => by subst h; rw [hgc.1] at h2; cases h2
          rcases hTOP.lt_or_gt_of_par hab hyx hyz' with ⟨hya, _⟩ | ⟨_, hby⟩
          · exact hnogt y x hya (by rw [hgc.2.1 x y, h1]; rfl)
          · exact hnogt z y hby (by rw [hgc.2.1 y z, h2]; rfl)
        · exact hxy_nE (Or.inl ⟨rfl, hiso_b y h2⟩)
        · exact hyz_nE (Or.inl ⟨hiso_a y (by rw [hgc.2.1 x y, h1]; rfl), rfl⟩)
        · exact hab_ne ((hiso_a y (by rw [hgc.2.1 x y, h1]; rfl)).symm.trans (hiso_b y h2))
      · have hba : inducedRel P x z = .par := by rw [inducedRel_swap, hab]; rfl
        rcases hxy with h1 | h1 <;> rcases hyz with h2 | h2
        · have hyb : y ≠ x := fun h => by subst h; rw [hgc.1] at h1; cases h1
          have hya : y ≠ z := fun h => by subst h; rw [hgc.1] at h2; cases h2
          rcases hTOP.lt_or_gt_of_par hba hyb hya with ⟨hyb_lt, _⟩ | ⟨_, hay_lt⟩
          · exact hnogt y x hyb_lt (by rw [hgc.2.1 x y, h1]; rfl)
          · exact hnogt z y hay_lt (by rw [hgc.2.1 y z, h2]; rfl)
        · exact hxy_nE (Or.inr ⟨rfl, hiso_a y h2⟩)
        · exact hyz_nE (Or.inr ⟨hiso_b y (by rw [hgc.2.1 x y, h1]; rfl), rfl⟩)
        · exact hab_ne ((hiso_a y h2).symm.trans (hiso_b y (by rw [hgc.2.1 x y, h1]; rfl)))
    simp only [hxy_nE, hyz_nE, hxz_nE, ↓reduceIte]
    exact hxz_g

/-- Tiny finite classification: a triple of pairwise distinct elements of `Fin 4` containing both
`2` and `3` is one of the 6 permutations of `{a, 2, 3}` for `a ∈ {0, 1}`. -/
private theorem fin4_a23_cases (x y z : Fin 4) (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z)
    (ht : (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (y = 2 ∧ z = 3) ∨ (y = 3 ∧ z = 2) ∨
      (x = 2 ∧ z = 3) ∨ (x = 3 ∧ z = 2)) :
    ∃ a : Fin 4, (a = 0 ∨ a = 1) ∧
      ((x = a ∧ y = 2 ∧ z = 3) ∨ (x = a ∧ y = 3 ∧ z = 2) ∨
       (x = 2 ∧ y = a ∧ z = 3) ∨ (x = 3 ∧ y = a ∧ z = 2) ∨
       (x = 2 ∧ y = 3 ∧ z = a) ∨ (x = 3 ∧ y = 2 ∧ z = a)) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

/-- Tiny finite classification: a triple of pairwise distinct elements of `Fin 4` NOT containing
both `2` and `3` and NOT having `{x, y} = {0, 1}` or `{y, z} = {0, 1}` must have `{x, z} = {0, 1}`
and `y ∈ {2, 3}`. -/
private theorem fin4_23_free_cases (x y z : Fin 4) (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z)
    (hxy23 : ¬ ((x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)))
    (hyz23 : ¬ ((y = 2 ∧ z = 3) ∨ (y = 3 ∧ z = 2)))
    (hxz23 : ¬ ((x = 2 ∧ z = 3) ∨ (x = 3 ∧ z = 2)))
    (hxy01 : ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
    (hyz01 : ¬ ((y = 0 ∧ z = 1) ∨ (y = 1 ∧ z = 0))) :
    ((x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0)) ∧ (y = 2 ∨ y = 3) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

/-- **4-Element Pair-Covering Lemma**: On a 4-element TOP `P` on `Fin 4` with `0 ∥_P 1`, if two
consistent relational networks `g₁` (with `g₁ 0 1 = .lt`) and `g₂` (with `g₂ 0 1 = .gt`) both
respect `P`, then there exists a consistent relational network `g₃` on `Fin 4` with
`g₃ 0 1 = .par` whose off-`{0, 1}` entries all come from `{g₁ i j, g₂ i j}`. -/
public theorem pairCovering_fin4 {P : PartialOrder (Fin 4)} (hTOP : IsTOP P)
    (h01 : inducedRel P 0 1 = .par)
    {g₁ g₂ : RelNet (Fin 4)} (hg₁ : IsConsistentRelNet g₁) (hg₂ : IsConsistentRelNet g₂)
    (hnogt₁ : ∀ i j, P.lt i j → g₁ i j ≠ .gt) (hnogt₂ : ∀ i j, P.lt i j → g₂ i j ≠ .gt)
    (h1 : g₁ 0 1 = .lt) (h2 : g₂ 0 1 = .gt) :
    ∃ g₃ : RelNet (Fin 4), IsConsistentRelNet g₃ ∧ g₃ 0 1 = .par ∧
      ∀ i j, ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) → (g₃ i j = g₁ i j ∨ g₃ i j = g₂ i j) := by
  have hc₁ := (isConsistentRelNet_iff g₁).mp hg₁
  have hc₂ := (isConsistentRelNet_iff g₂).mp hg₂
  let modPar (g : RelNet (Fin 4)) : RelNet (Fin 4) := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then .par else g i j
  let mix (r23 : PotRel) : RelNet (Fin 4) := fun i j =>
    if i = j then .eq
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then .par
    else if i = 2 ∧ j = 3 then r23
    else if i = 3 ∧ j = 2 then r23.inv
    else if (i = 0 ∨ i = 1) then (if g₁ i j = .eq then g₂ i j else g₁ i j)
    else (if g₁ j i = .eq then (g₂ j i).inv else (g₁ j i).inv)
  have hmix_mem : ∀ r23, (r23 = g₁ 2 3 ∨ r23 = g₂ 2 3) →
      ∀ i j, ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
        mix r23 i j = g₁ i j ∨ mix r23 i j = g₂ i j := by
    intro r23 hr i j hne
    dsimp only [mix]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact Or.inl (hc₁.1 i).symm
    · simp only [hij, hne, ↓reduceIte]
      by_cases h23 : i = 2 ∧ j = 3
      · rcases h23 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact hr
      · simp only [h23, ↓reduceIte]
        by_cases h32 : i = 3 ∧ j = 2
        · rcases h32 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
          rcases hr with rfl | rfl
          · exact Or.inl (hc₁.2.1 2 3).symm
          · exact Or.inr (hc₂.2.1 2 3).symm
        · simp only [h32, ↓reduceIte]
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inr (hc₂.2.1 j i).symm
          · exact Or.inl (hc₁.2.1 j i).symm
  have h10_2 : g₂ 1 0 = .lt := by rw [hc₂.2.1 0 1, h2]; rfl
  have hu_pos : ∀ u : Fin 4, u ≠ 0 → u ≠ 1 →
      (P.lt u 0 ∧ P.lt u 1) ∨ (P.lt 0 u ∧ P.lt 1 u) := fun u hu0 hu1 =>
    hTOP.lt_or_gt_of_par h01 hu0 hu1
  by_cases h1_iso : (∀ u : Fin 4, g₁ u 0 = .eq → u = 0) ∧ (∀ u : Fin 4, g₁ u 1 = .eq → u = 1)
  · exact ⟨modPar g₁,
      pairCovering_isolated hTOP hg₁ hnogt₁ h01 h1_iso.1 h1_iso.2,
      by simp [modPar],
      fun i j hne => Or.inl (by simp [modPar, hne])⟩
  by_cases h2_iso : (∀ u : Fin 4, g₂ u 0 = .eq → u = 0) ∧ (∀ u : Fin 4, g₂ u 1 = .eq → u = 1)
  · exact ⟨modPar g₂,
      pairCovering_isolated hTOP hg₂ hnogt₂ h01 h2_iso.1 h2_iso.2,
      by simp [modPar],
      fun i j hne => Or.inr (by simp [modPar, hne])⟩
  have hmix_23 : ∀ r23, mix r23 2 3 = r23 ∧ mix r23 3 2 = r23.inv := fun r23 => by
    simp [mix]
  have hmix_au : ∀ r23 (a u : Fin 4), (a = 0 ∨ a = 1) → (u = 2 ∨ u = 3) →
      mix r23 a u = if g₁ a u = .eq then g₂ a u else g₁ a u := by
    intro r23 a u ha hu
    rcases ha with rfl | rfl <;> rcases hu with rfl | rfl <;> simp [mix]
  have hmix_symm : ∀ r23 (p q : Fin 4), mix r23 q p = (mix r23 p q).inv := by
    intro r23 p q
    dsimp only [mix]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hqp : q ≠ p := Ne.symm hpq
      simp only [hpq, hqp, ↓reduceIte]
      by_cases h01' : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
      · have h01'' : (q = 0 ∧ p = 1) ∨ (q = 1 ∧ p = 0) := by tauto
        simp [h01', h01'']
      · have h01'' : ¬ ((q = 0 ∧ p = 1) ∨ (q = 1 ∧ p = 0)) := by tauto
        simp only [h01', h01'', ↓reduceIte]
        by_cases h23 : p = 2 ∧ q = 3
        · rcases h23 with ⟨rfl, rfl⟩; simp
        · by_cases h32 : p = 3 ∧ q = 2
          · rcases h32 with ⟨rfl, rfl⟩; simp
          · have h23' : ¬ (q = 2 ∧ p = 3) := fun ⟨h1, h2⟩ => h32 ⟨h2, h1⟩
            have h32' : ¬ (q = 3 ∧ p = 2) := fun ⟨h1, h2⟩ => h23 ⟨h2, h1⟩
            simp only [h23, h32, h23', h32', ↓reduceIte]
            by_cases hp01 : p = 0 ∨ p = 1
            · have hq01 : ¬ (q = 0 ∨ q = 1) := by
                rcases hp01 with rfl | rfl <;> rintro (rfl | rfl) <;> tauto
              simp only [hp01, hq01, ↓reduceIte]
              split_ifs <;> rfl
            · have hq01 : q = 0 ∨ q = 1 := by
                have hp23 : p.val = 2 ∨ p.val = 3 := by
                  have hlt := p.isLt
                  have hp0 : p.val ≠ 0 := fun h => hp01 (Or.inl (Fin.ext h))
                  have hp1 : p.val ≠ 1 := fun h => hp01 (Or.inr (Fin.ext h))
                  omega
                have hq_lt := q.isLt
                have hqp_val : q.val ≠ p.val := fun h => hqp (Fin.ext h)
                have hnot23 : ¬ (p.val = 2 ∧ q.val = 3) :=
                  fun ⟨h1, h2⟩ => h23 ⟨Fin.ext h1, Fin.ext h2⟩
                have hnot32 : ¬ (p.val = 3 ∧ q.val = 2) :=
                  fun ⟨h1, h2⟩ => h32 ⟨Fin.ext h1, Fin.ext h2⟩
                have hq01' : q.val = 0 ∨ q.val = 1 := by omega
                rcases hq01' with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext h)
              simp only [hp01, hq01, ↓reduceIte]
              split_ifs <;> simp
  have hmix_refl : ∀ r23 (p : Fin 4), mix r23 p p = .eq := fun r23 p => by
    simp [mix]
  have hmix_ua : ∀ r23 (u a : Fin 4), (u = 2 ∨ u = 3) → (a = 0 ∨ a = 1) →
      mix r23 u a = if g₁ u a = .eq then g₂ u a else g₁ u a := by
    intro r23 u a hu ha
    rw [hmix_symm r23 a u, hmix_au r23 a u ha hu]
    by_cases h : g₁ a u = .eq
    · have h' : g₁ u a = .eq := by rw [hc₁.2.1 a u, h]; rfl
      simp [h, h', hc₂.2.1 a u]
    · have h' : g₁ u a ≠ .eq := fun heq => h (by rw [hc₁.2.1 u a, heq]; rfl)
      simp only [h, h', ↓reduceIte, ← hc₁.2.1 a u]
  have hno_both_eq : ∀ (a u : Fin 4), (a = 0 ∨ a = 1) → (u = 2 ∨ u = 3) →
      g₁ a u = .eq → g₂ a u ≠ .eq := by
    intro a u ha hu heq1 heq2
    have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
    have hu1 : u ≠ 1 := by rcases hu with rfl | rfl <;> decide
    rcases hu_pos u hu0 hu1 with ⟨hu0_lt, hu1_lt⟩ | ⟨h0u_lt, h1u_lt⟩
    · rcases ha with rfl | rfl
      · have h1u : g₂ 1 u = .lt :=
          ((hc₂.2.2 1 0 u (Or.inl h10_2) (Or.inr heq2)).2 (Or.inl h10_2))
        exact hnogt₂ u 1 hu1_lt (by rw [hc₂.2.1 1 u, h1u]; rfl)
      · have h0u : g₁ 0 u = .lt :=
          ((hc₁.2.2 0 1 u (Or.inl h1) (Or.inr heq1)).2 (Or.inl h1))
        exact hnogt₁ u 0 hu0_lt (by rw [hc₁.2.1 0 u, h0u]; rfl)
    · rcases ha with rfl | rfl
      · have hu0_eq : g₁ u 0 = .eq := by rw [hc₁.2.1 0 u, heq1]; rfl
        have hu1 : g₁ u 1 = .lt :=
          ((hc₁.2.2 u 0 1 (Or.inr hu0_eq) (Or.inl h1)).2 (Or.inr h1))
        exact hnogt₁ 1 u h1u_lt (by rw [hc₁.2.1 u 1, hu1]; rfl)
      · have hu1_eq : g₂ u 1 = .eq := by rw [hc₂.2.1 1 u, heq2]; rfl
        have hu0' : g₂ u 0 = .lt :=
          ((hc₂.2.2 u 1 0 (Or.inr hu1_eq) (Or.inl h10_2)).2 (Or.inr h10_2))
        exact hnogt₂ 0 u h0u_lt (by rw [hc₂.2.1 u 0, hu0']; rfl)
  have hmix_neq : ∀ r23 (a u : Fin 4), (a = 0 ∨ a = 1) → (u = 2 ∨ u = 3) →
      mix r23 a u ≠ .eq ∧ mix r23 u a ≠ .eq := by
    intro r23 a u ha hu
    have hne : mix r23 a u ≠ .eq := by
      rw [hmix_au r23 a u ha hu]
      split_ifs with heq
      · exact hno_both_eq a u ha hu heq
      · exact heq
    refine ⟨hne, ?_⟩
    rw [hmix_symm r23 a u]
    intro heq
    exact hne (by have := congrArg PotRel.inv heq; simpa using this)
  have hmix_sign : ∀ r23 (a u : Fin 4), (a = 0 ∨ a = 1) → (u = 2 ∨ u = 3) →
      (P.lt u a → mix r23 u a = .lt ∨ mix r23 u a = .par) ∧
      (P.lt a u → mix r23 a u = .lt ∨ mix r23 a u = .par) := by
    intro r23 a u ha hu
    have hneq := (hmix_neq r23 a u ha hu).1
    constructor
    · intro hlt
      have hgt1 : g₁ u a ≠ .gt := hnogt₁ u a hlt
      have hgt2 : g₂ u a ≠ .gt := hnogt₂ u a hlt
      have hlt1 : g₁ a u ≠ .lt := fun h => hgt1 (by rw [hc₁.2.1 a u, h]; rfl)
      have hlt2 : g₂ a u ≠ .lt := fun h => hgt2 (by rw [hc₂.2.1 a u, h]; rfl)
      have hne_lt : mix r23 a u ≠ .lt := by
        rw [hmix_au r23 a u ha hu]; split_ifs <;> assumption
      rw [hmix_symm r23 a u]
      cases hval : mix r23 a u
      · exact absurd hval hne_lt
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hval hneq
    · intro hlt
      have hgt1 : g₁ a u ≠ .gt := hnogt₁ a u hlt
      have hgt2 : g₂ a u ≠ .gt := hnogt₂ a u hlt
      have hne_gt : mix r23 a u ≠ .gt := by
        rw [hmix_au r23 a u ha hu]; split_ifs <;> assumption
      cases hval : mix r23 a u
      · exact Or.inl rfl
      · exact absurd hval hne_gt
      · exact Or.inr rfl
      · exact absurd hval hneq
  -- Clean consistency checker: only the 6 permutations of `{a, 2, 3}` (for `a ∈ {0, 1}`) matter!
  have hmix_of_a23 : ∀ r23,
      (∀ a : Fin 4, (a = 0 ∨ a = 1) →
        (∀ x y z : Fin 4,
          ((x = a ∧ y = 2 ∧ z = 3) ∨ (x = a ∧ y = 3 ∧ z = 2) ∨
           (x = 2 ∧ y = a ∧ z = 3) ∨ (x = 3 ∧ y = a ∧ z = 2) ∨
           (x = 2 ∧ y = 3 ∧ z = a) ∨ (x = 3 ∧ y = 2 ∧ z = a)) →
          (mix r23 x y = .lt ∨ mix r23 x y = .eq) →
          (mix r23 y z = .lt ∨ mix r23 y z = .eq) →
          (mix r23 x z = .lt ∨ mix r23 x z = .eq) ∧
            ((mix r23 x y = .lt ∨ mix r23 y z = .lt) → mix r23 x z = .lt))) →
      IsConsistentRelNet (mix r23) := by
    intro r23 ha23
    rw [isConsistentRelNet_iff]
    refine ⟨hmix_refl r23, hmix_symm r23, fun x y z hxy hyz => ?_⟩
    by_cases h1e : x = y
    · subst h1e; rw [hmix_refl] at hxy ⊢
      exact ⟨hyz, fun h => h.resolve_left (by simp)⟩
    by_cases h2e : y = z
    · subst h2e; rw [hmix_refl] at hyz ⊢
      exact ⟨hxy, fun h => h.resolve_right (by simp)⟩
    by_cases h3e : x = z
    · subst h3e; rw [hmix_symm r23 x y] at hyz
      rcases hxy with h | h <;> rcases hyz with h' | h'
      · rw [h] at h'; cases h'
      · rw [h] at h'; cases h'
      · rw [h] at h'; cases h'
      · rw [hmix_refl]
        refine ⟨Or.inr rfl, fun h2 => ?_⟩
        rcases h2 with h2 | h2
        · rw [h] at h2; cases h2
        · rw [hmix_symm r23 x y, h] at h2; cases h2
    by_cases ht : (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (y = 2 ∧ z = 3) ∨ (y = 3 ∧ z = 2) ∨
        (x = 2 ∧ z = 3) ∨ (x = 3 ∧ z = 2)
    · rcases fin4_a23_cases x y z h1e h2e h3e ht with ⟨a, ha, hperm⟩
      exact ha23 a ha x y z hperm hxy hyz
    · exfalso
      have hxy01 : ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [mix] at hxy
      have hyz01 : ¬ ((y = 0 ∧ z = 1) ∨ (y = 1 ∧ z = 0)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [mix] at hyz
      rcases fin4_23_free_cases x y z h1e h2e h3e
          (fun h => ht (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))))
          (fun h => ht (Or.inr (Or.inr (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))))))
          (fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr h))))) hxy01 hyz01
        with ⟨hxz01, hy23⟩
      rcases hxz01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hy0 : y ≠ 0 := by rcases hy23 with rfl | rfl <;> decide
        have hy1 : y ≠ 1 := by rcases hy23 with rfl | rfl <;> decide
        have hlt_xy : mix r23 0 y = .lt :=
          hxy.resolve_right (hmix_neq r23 0 y (Or.inl rfl) hy23).1
        have hlt_yz : mix r23 y 1 = .lt :=
          hyz.resolve_right (hmix_neq r23 1 y (Or.inr rfl) hy23).2
        rcases hu_pos y hy0 hy1 with ⟨hy0_lt, _⟩ | ⟨_, h1y_lt⟩
        · have := (hmix_sign r23 0 y (Or.inl rfl) hy23).1 hy0_lt
          rw [hmix_symm r23 0 y, hlt_xy] at this; rcases this with h | h <;> cases h
        · have := (hmix_sign r23 1 y (Or.inr rfl) hy23).2 h1y_lt
          rw [hmix_symm r23 y 1, hlt_yz] at this; rcases this with h | h <;> cases h
      · have hy0 : y ≠ 0 := by rcases hy23 with rfl | rfl <;> decide
        have hy1 : y ≠ 1 := by rcases hy23 with rfl | rfl <;> decide
        have hlt_xy : mix r23 1 y = .lt :=
          hxy.resolve_right (hmix_neq r23 1 y (Or.inr rfl) hy23).1
        have hlt_yz : mix r23 y 0 = .lt :=
          hyz.resolve_right (hmix_neq r23 0 y (Or.inl rfl) hy23).2
        rcases hu_pos y hy0 hy1 with ⟨_, hy1_lt⟩ | ⟨h0y_lt, _⟩
        · have := (hmix_sign r23 1 y (Or.inr rfl) hy23).1 hy1_lt
          rw [hmix_symm r23 1 y, hlt_xy] at this; rcases this with h | h <;> cases h
        · have := (hmix_sign r23 0 y (Or.inl rfl) hy23).2 h0y_lt
          rw [hmix_symm r23 y 0, hlt_yz] at this; rcases this with h | h <;> cases h
  have h_no_eq_1_below : ∀ u : Fin 4, (u = 2 ∨ u = 3) → P.lt u 0 → P.lt u 1 →
      g₁ u 1 ≠ .eq ∧ g₂ u 0 ≠ .eq := by
    intro u _ hu0 hu1
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have h0u : g₁ 0 u = .lt :=
        (hc₁.2.2 0 1 u (Or.inl h1) (Or.inr (by rw [hc₁.2.1 u 1, heq]; rfl))).2 (Or.inl h1)
      exact hnogt₁ u 0 hu0 (by rw [hc₁.2.1 0 u, h0u]; rfl)
    · have h1u : g₂ 1 u = .lt :=
        (hc₂.2.2 1 0 u (Or.inl h10_2) (Or.inr (by rw [hc₂.2.1 u 0, heq]; rfl))).2 (Or.inl h10_2)
      exact hnogt₂ u 1 hu1 (by rw [hc₂.2.1 1 u, h1u]; rfl)
  have h_no_eq_above : ∀ u : Fin 4, (u = 2 ∨ u = 3) → P.lt 0 u → P.lt 1 u →
      g₁ 0 u ≠ .eq ∧ g₂ 1 u ≠ .eq := by
    intro u _ h0u h1u
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have hu1 : g₁ u 1 = .lt :=
        (hc₁.2.2 u 0 1 (Or.inr (by rw [hc₁.2.1 0 u, heq]; rfl)) (Or.inl h1)).2 (Or.inr h1)
      exact hnogt₁ 1 u h1u (by rw [hc₁.2.1 u 1, hu1]; rfl)
    · have hu0 : g₂ u 0 = .lt :=
        (hc₂.2.2 u 1 0 (Or.inr (by rw [hc₂.2.1 1 u, heq]; rfl)) (Or.inl h10_2)).2 (Or.inr h10_2)
      exact hnogt₂ 0 u h0u (by rw [hc₂.2.1 u 0, hu0]; rfl)
  have h_contra_au_below : ∀ r23 (a u : Fin 4), (a = 0 ∨ a = 1) → (u = 2 ∨ u = 3) →
      P.lt u a → ¬ (mix r23 a u = .lt ∨ mix r23 a u = .eq) := by
    intro r23 a u ha hu hlt h
    have hs := (hmix_sign r23 a u ha hu).1 hlt
    rw [hmix_symm r23 a u] at hs
    rcases h with h | h <;> rw [h] at hs <;> rcases hs with hs | hs <;> cases hs
  have h_contra_ua_above : ∀ r23 (a u : Fin 4), (a = 0 ∨ a = 1) → (u = 2 ∨ u = 3) →
      P.lt a u → ¬ (mix r23 u a = .lt ∨ mix r23 u a = .eq) := by
    intro r23 a u ha hu hlt h
    have hs := (hmix_sign r23 a u ha hu).2 hlt
    rw [hmix_symm r23 u a] at hs
    rcases h with h | h <;> rw [h] at hs <;> rcases hs with hs | hs <;> cases hs
  have h2_pos := hu_pos 2 (by decide) (by decide)
  have h3_pos := hu_pos 3 (by decide) (by decide)
  rcases h2_pos with ⟨h20, h21⟩ | ⟨h02, h12⟩ <;>
    rcases h3_pos with ⟨h30, h31⟩ | ⟨h03, h13⟩
  · -- Pattern 1: `2, 3 <_P {0, 1}`
    have hneq_21 := (h_no_eq_1_below 2 (Or.inl rfl) h20 h21).1
    have hneq_31 := (h_no_eq_1_below 3 (Or.inr rfl) h30 h31).1
    by_cases h_both_eq : g₁ 2 0 = .eq ∧ g₁ 3 0 = .eq
    · have h21_lt : g₁ 2 1 = .lt :=
        (hc₁.2.2 2 0 1 (Or.inr h_both_eq.1) (Or.inl h1)).2 (Or.inr h1)
      have h31_lt : g₁ 3 1 = .lt :=
        (hc₁.2.2 3 0 1 (Or.inr h_both_eq.2) (Or.inl h1)).2 (Or.inr h1)
      refine ⟨mix (g₂ 2 3), hmix_of_a23 (g₂ 2 3) (fun a ha x y z hp hxy hyz => ?_),
        by simp [mix], hmix_mem (g₂ 2 3) (Or.inr rfl)⟩
      have hlt_a : P.lt 2 a ∧ P.lt 3 a := by rcases ha with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
      rcases hp with ⟨hxa, rfl, rfl⟩ | ⟨hxa, rfl, rfl⟩ | ⟨rfl, hya, rfl⟩ |
          ⟨rfl, hya, rfl⟩ | ⟨rfl, rfl, hza⟩ | ⟨rfl, rfl, hza⟩
      · subst x; exact absurd hxy (h_contra_au_below _ a 2 ha (Or.inl rfl) hlt_a.1)
      · subst x; exact absurd hxy (h_contra_au_below _ a 3 ha (Or.inr rfl) hlt_a.2)
      · subst y; exact absurd hyz (h_contra_au_below _ a 3 ha (Or.inr rfl) hlt_a.2)
      · subst y; exact absurd hyz (h_contra_au_below _ a 2 ha (Or.inl rfl) hlt_a.1)
      · subst z
        rcases ha with rfl | rfl
        · rw [(hmix_23 _).1] at hxy ⊢
          simp only [hmix_ua _ 3 0 (Or.inr rfl) (Or.inl rfl), h_both_eq.2, ↓reduceIte] at hyz ⊢
          simp only [hmix_ua _ 2 0 (Or.inl rfl) (Or.inl rfl), h_both_eq.1, ↓reduceIte]
          exact hc₂.2.2 2 3 0 hxy hyz
        · simp only [hmix_ua _ 2 1 (Or.inl rfl) (Or.inr rfl), hneq_21, ↓reduceIte]
          rw [h21_lt]
          exact ⟨Or.inl rfl, fun _ => rfl⟩
      · subst z
        rcases ha with rfl | rfl
        · rw [(hmix_23 _).2, ← hc₂.2.1 2 3] at hxy ⊢
          simp only [hmix_ua _ 2 0 (Or.inl rfl) (Or.inl rfl), h_both_eq.1, ↓reduceIte] at hyz ⊢
          simp only [hmix_ua _ 3 0 (Or.inr rfl) (Or.inl rfl), h_both_eq.2, ↓reduceIte]
          exact hc₂.2.2 3 2 0 hxy hyz
        · simp only [hmix_ua _ 3 1 (Or.inr rfl) (Or.inr rfl), hneq_31, ↓reduceIte]
          rw [h31_lt]
          exact ⟨Or.inl rfl, fun _ => rfl⟩
    · refine ⟨mix (g₁ 2 3), hmix_of_a23 (g₁ 2 3) (fun a ha x y z hp hxy hyz => ?_),
        by simp [mix], hmix_mem (g₁ 2 3) (Or.inl rfl)⟩
      have hlt_a : P.lt 2 a ∧ P.lt 3 a := by rcases ha with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
      rcases hp with ⟨hxa, rfl, rfl⟩ | ⟨hxa, rfl, rfl⟩ | ⟨rfl, hya, rfl⟩ |
          ⟨rfl, hya, rfl⟩ | ⟨rfl, rfl, hza⟩ | ⟨rfl, rfl, hza⟩
      · subst x; exact absurd hxy (h_contra_au_below _ a 2 ha (Or.inl rfl) hlt_a.1)
      · subst x; exact absurd hxy (h_contra_au_below _ a 3 ha (Or.inr rfl) hlt_a.2)
      · subst y; exact absurd hyz (h_contra_au_below _ a 3 ha (Or.inr rfl) hlt_a.2)
      · subst y; exact absurd hyz (h_contra_au_below _ a 2 ha (Or.inl rfl) hlt_a.1)
      · subst z
        rcases ha with rfl | rfl
        · rw [(hmix_23 _).1] at hxy
          have h30_lt : mix (g₁ 2 3) 3 0 = .lt :=
            hyz.resolve_right (hmix_neq _ 0 3 (Or.inl rfl) (Or.inr rfl)).2
          have hm20_lt : mix (g₁ 2 3) 2 0 = .lt := by
            rw [hmix_ua _ 2 0 (Or.inl rfl) (Or.inl rfl)]
            split_ifs with h2eq
            · exfalso
              have h30_neq : g₁ 3 0 ≠ .eq := fun h3eq => h_both_eq ⟨h2eq, h3eq⟩
              simp only [hmix_ua _ 3 0 (Or.inr rfl) (Or.inl rfl), h30_neq, ↓reduceIte] at h30_lt
              have h02_eq : g₁ 0 2 = .eq := by rw [hc₁.2.1 2 0, h2eq]; rfl
              have h32_lt : g₁ 3 2 = .lt :=
                (hc₁.2.2 3 0 2 (Or.inl h30_lt) (Or.inr h02_eq)).2 (Or.inl h30_lt)
              have h23_gt : g₁ 2 3 = .gt := by rw [hc₁.2.1 3 2, h32_lt]; rfl
              rw [h23_gt] at hxy; rcases hxy with h | h <;> cases h
            · rw [hmix_ua _ 3 0 (Or.inr rfl) (Or.inl rfl)] at h30_lt
              split_ifs at h30_lt with h3eq
              · exact (hc₁.2.2 2 3 0 hxy (Or.inr h3eq)).1.resolve_right h2eq
              · exact (hc₁.2.2 2 3 0 hxy (Or.inl h30_lt)).2 (Or.inr h30_lt)
          rw [hm20_lt]; exact ⟨Or.inl rfl, fun _ => rfl⟩
        · rw [(hmix_23 _).1] at hxy ⊢
          simp only [hmix_ua _ 3 1 (Or.inr rfl) (Or.inr rfl), hneq_31, ↓reduceIte] at hyz ⊢
          simp only [hmix_ua _ 2 1 (Or.inl rfl) (Or.inr rfl), hneq_21, ↓reduceIte]
          have h := hc₁.2.2 2 3 1 hxy (hyz.imp_right False.elim)
          exact ⟨h.1.imp_right hneq_21, h.2⟩
      · subst z
        rcases ha with rfl | rfl
        · rw [(hmix_23 _).2, ← hc₁.2.1 2 3] at hxy
          have h20_lt : mix (g₁ 2 3) 2 0 = .lt :=
            hyz.resolve_right (hmix_neq _ 0 2 (Or.inl rfl) (Or.inl rfl)).2
          have hm30_lt : mix (g₁ 2 3) 3 0 = .lt := by
            rw [hmix_ua _ 3 0 (Or.inr rfl) (Or.inl rfl)]
            split_ifs with h3eq
            · exfalso
              have h20_neq : g₁ 2 0 ≠ .eq := fun h2eq => h_both_eq ⟨h2eq, h3eq⟩
              simp only [hmix_ua _ 2 0 (Or.inl rfl) (Or.inl rfl), h20_neq, ↓reduceIte] at h20_lt
              have h03_eq : g₁ 0 3 = .eq := by rw [hc₁.2.1 3 0, h3eq]; rfl
              have h23_lt : g₁ 2 3 = .lt :=
                (hc₁.2.2 2 0 3 (Or.inl h20_lt) (Or.inr h03_eq)).2 (Or.inl h20_lt)
              have h32_gt : g₁ 3 2 = .gt := by rw [hc₁.2.1 2 3, h23_lt]; rfl
              rw [h32_gt] at hxy; rcases hxy with h | h <;> cases h
            · rw [hmix_ua _ 2 0 (Or.inl rfl) (Or.inl rfl)] at h20_lt
              split_ifs at h20_lt with h2eq
              · exact (hc₁.2.2 3 2 0 hxy (Or.inr h2eq)).1.resolve_right h3eq
              · exact (hc₁.2.2 3 2 0 hxy (Or.inl h20_lt)).2 (Or.inr h20_lt)
          rw [hm30_lt]; exact ⟨Or.inl rfl, fun _ => rfl⟩
        · rw [(hmix_23 _).2, ← hc₁.2.1 2 3] at hxy ⊢
          simp only [hmix_ua _ 2 1 (Or.inl rfl) (Or.inr rfl), hneq_21, ↓reduceIte] at hyz ⊢
          simp only [hmix_ua _ 3 1 (Or.inr rfl) (Or.inr rfl), hneq_31, ↓reduceIte]
          have h := hc₁.2.2 3 2 1 hxy (hyz.imp_right False.elim)
          exact ⟨h.1.imp_right hneq_31, h.2⟩
  · -- Pattern 3: `2 <_P {0, 1} <_P 3`
    have hneq_21 := (h_no_eq_1_below 2 (Or.inl rfl) h20 h21).1
    have hneq_03 := (h_no_eq_above 3 (Or.inr rfl) h03 h13).1
    refine ⟨mix (g₁ 2 3), hmix_of_a23 (g₁ 2 3) (fun a ha x y z hp hxy hyz => ?_),
      by simp [mix], hmix_mem (g₁ 2 3) (Or.inl rfl)⟩
    have hlt_a : P.lt 2 a ∧ P.lt a 3 := by rcases ha with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have h_no_32 : mix (g₁ 2 3) 3 2 ≠ .lt := by
      rw [(hmix_23 _).2]
      have hgt := hnogt₁ 2 3 (lt_trans h20 h03)
      cases hval : g₁ 2 3
      · decide
      · exact absurd hval hgt
      · decide
      · decide
    rcases hp with ⟨hxa, rfl, rfl⟩ | ⟨hxa, rfl, rfl⟩ | ⟨rfl, hya, rfl⟩ |
        ⟨rfl, hya, rfl⟩ | ⟨rfl, rfl, hza⟩ | ⟨rfl, rfl, hza⟩
    · subst x; exact absurd hxy (h_contra_au_below _ a 2 ha (Or.inl rfl) hlt_a.1)
    · subst x; exfalso
      have h32_eq : g₁ 3 2 = .eq := by
        rw [(hmix_23 _).2] at hyz
        have : (g₁ 2 3).inv = .eq := hyz.resolve_left (by rw [← (hmix_23 _).2]; exact h_no_32)
        rw [hc₁.2.1 2 3, this]
      have ha3_lt : mix (g₁ 2 3) a 3 = .lt :=
        hxy.resolve_right (hmix_neq _ a 3 ha (Or.inr rfl)).1
      rw [hmix_au _ a 3 ha (Or.inr rfl)] at ha3_lt
      rcases ha with rfl | rfl
      · simp only [hneq_03, ↓reduceIte] at ha3_lt
        have h02_lt := (hc₁.2.2 0 3 2 (Or.inl ha3_lt) (Or.inr h32_eq)).2 (Or.inl ha3_lt)
        exact hnogt₁ 2 0 h20 (by rw [hc₁.2.1 0 2, h02_lt]; rfl)
      · split_ifs at ha3_lt with h13_eq
        · have h12_eq : g₁ 1 2 = .eq := by
            have := (hc₁.2.2 1 3 2 (Or.inr h13_eq) (Or.inr h32_eq)).1
            rcases this with hlt | heq
            · exact absurd (by rw [hc₁.2.1 1 2, hlt]; rfl) (hnogt₁ 2 1 h21)
            · exact heq
          exact hneq_21 (by rw [hc₁.2.1 1 2, h12_eq]; rfl)
        · have h12_lt := (hc₁.2.2 1 3 2 (Or.inl ha3_lt) (Or.inr h32_eq)).2 (Or.inl ha3_lt)
          exact hnogt₁ 2 1 h21 (by rw [hc₁.2.1 1 2, h12_lt]; rfl)
    · subst y
      rcases ha with rfl | rfl
      · have h03_lt : g₁ 0 3 = .lt := by
          simp only [hmix_au _ 0 3 (Or.inl rfl) (Or.inr rfl), hneq_03, ↓reduceIte] at hyz
          exact hyz.resolve_right id
        have h20_lt : mix (g₁ 2 3) 2 0 = .lt :=
          hxy.resolve_right (hmix_neq _ 0 2 (Or.inl rfl) (Or.inl rfl)).2
        rw [hmix_ua _ 2 0 (Or.inl rfl) (Or.inl rfl)] at h20_lt
        have h23_lt : g₁ 2 3 = .lt := by
          split_ifs at h20_lt with h20_eq
          · exact (hc₁.2.2 2 0 3 (Or.inr h20_eq) (Or.inl h03_lt)).2 (Or.inr h03_lt)
          · exact (hc₁.2.2 2 0 3 (Or.inl h20_lt) (Or.inl h03_lt)).2 (Or.inl h20_lt)
        rw [(hmix_23 _).1, h23_lt]; exact ⟨Or.inl rfl, fun _ => rfl⟩
      · have h21_lt : g₁ 2 1 = .lt := by
          simp only [hmix_ua _ 2 1 (Or.inl rfl) (Or.inr rfl), hneq_21, ↓reduceIte] at hxy
          exact hxy.resolve_right id
        have h13_lt : mix (g₁ 2 3) 1 3 = .lt :=
          hyz.resolve_right (hmix_neq _ 1 3 (Or.inr rfl) (Or.inr rfl)).1
        rw [hmix_au _ 1 3 (Or.inr rfl) (Or.inr rfl)] at h13_lt
        have h23_lt : g₁ 2 3 = .lt := by
          split_ifs at h13_lt with h13_eq
          · exact (hc₁.2.2 2 1 3 (Or.inl h21_lt) (Or.inr h13_eq)).2 (Or.inl h21_lt)
          · exact (hc₁.2.2 2 1 3 (Or.inl h21_lt) (Or.inl h13_lt)).2 (Or.inl h21_lt)
        rw [(hmix_23 _).1, h23_lt]; exact ⟨Or.inl rfl, fun _ => rfl⟩
    · subst y; exact absurd hxy (h_contra_ua_above _ a 3 ha (Or.inr rfl) hlt_a.2)
    · subst z; exact absurd hyz (h_contra_ua_above _ a 3 ha (Or.inr rfl) hlt_a.2)
    · subst z; exfalso
      have h32_eq : g₁ 3 2 = .eq := by
        rw [(hmix_23 _).2] at hxy
        have : (g₁ 2 3).inv = .eq := hxy.resolve_left (by rw [← (hmix_23 _).2]; exact h_no_32)
        rw [hc₁.2.1 2 3, this]
      have h2a_lt : mix (g₁ 2 3) 2 a = .lt :=
        hyz.resolve_right (hmix_neq _ a 2 ha (Or.inl rfl)).2
      rw [hmix_ua _ 2 a (Or.inl rfl) ha] at h2a_lt
      rcases ha with rfl | rfl
      · split_ifs at h2a_lt with h20_eq
        · have h30_eq : g₁ 3 0 = .eq := by
            have := (hc₁.2.2 3 2 0 (Or.inr h32_eq) (Or.inr h20_eq)).1
            rcases this with hlt | heq
            · exact absurd (by rw [hc₁.2.1 3 0, hlt]; rfl) (hnogt₁ 0 3 h03)
            · exact heq
          exact hneq_03 (by rw [hc₁.2.1 3 0, h30_eq]; rfl)
        · have h30_lt := (hc₁.2.2 3 2 0 (Or.inr h32_eq) (Or.inl h2a_lt)).2 (Or.inr h2a_lt)
          exact hnogt₁ 0 3 h03 (by rw [hc₁.2.1 3 0, h30_lt]; rfl)
      · simp only [hneq_21, ↓reduceIte] at h2a_lt
        have h31_lt := (hc₁.2.2 3 2 1 (Or.inr h32_eq) (Or.inl h2a_lt)).2 (Or.inr h2a_lt)
        exact hnogt₁ 1 3 h13 (by rw [hc₁.2.1 3 1, h31_lt]; rfl)
  · -- Pattern 4: `3 <_P {0, 1} <_P 2`
    have hneq_31 := (h_no_eq_1_below 3 (Or.inr rfl) h30 h31).1
    have hneq_02 := (h_no_eq_above 2 (Or.inl rfl) h02 h12).1
    refine ⟨mix (g₁ 2 3), hmix_of_a23 (g₁ 2 3) (fun a ha x y z hp hxy hyz => ?_),
      by simp [mix], hmix_mem (g₁ 2 3) (Or.inl rfl)⟩
    have hlt_a : P.lt 3 a ∧ P.lt a 2 := by rcases ha with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have h_no_23 : mix (g₁ 2 3) 2 3 ≠ .lt := by
      rw [(hmix_23 _).1]
      intro hlt; exact hnogt₁ 3 2 (lt_trans h30 h02) (by rw [hc₁.2.1 2 3, hlt]; rfl)
    rcases hp with ⟨hxa, rfl, rfl⟩ | ⟨hxa, rfl, rfl⟩ | ⟨rfl, hya, rfl⟩ |
        ⟨rfl, hya, rfl⟩ | ⟨rfl, rfl, hza⟩ | ⟨rfl, rfl, hza⟩
    · subst x; exfalso
      have h23_eq : g₁ 2 3 = .eq := by
        rw [(hmix_23 (g₁ 2 3)).1] at hyz
        exact hyz.resolve_left (by rw [← (hmix_23 (g₁ 2 3)).1]; exact h_no_23)
      have ha2_lt : mix (g₁ 2 3) a 2 = .lt :=
        hxy.resolve_right (hmix_neq _ a 2 ha (Or.inl rfl)).1
      rw [hmix_au _ a 2 ha (Or.inl rfl)] at ha2_lt
      rcases ha with rfl | rfl
      · simp only [hneq_02, ↓reduceIte] at ha2_lt
        have h03_lt := (hc₁.2.2 0 2 3 (Or.inl ha2_lt) (Or.inr h23_eq)).2 (Or.inl ha2_lt)
        exact hnogt₁ 3 0 h30 (by rw [hc₁.2.1 0 3, h03_lt]; rfl)
      · split_ifs at ha2_lt with h12_eq
        · have h13_eq : g₁ 1 3 = .eq := by
            have := (hc₁.2.2 1 2 3 (Or.inr h12_eq) (Or.inr h23_eq)).1
            rcases this with hlt | heq
            · exact absurd (by rw [hc₁.2.1 1 3, hlt]; rfl) (hnogt₁ 3 1 h31)
            · exact heq
          exact hneq_31 (by rw [hc₁.2.1 1 3, h13_eq]; rfl)
        · have h13_lt := (hc₁.2.2 1 2 3 (Or.inl ha2_lt) (Or.inr h23_eq)).2 (Or.inl ha2_lt)
          exact hnogt₁ 3 1 h31 (by rw [hc₁.2.1 1 3, h13_lt]; rfl)
    · subst x; exact absurd hxy (h_contra_au_below _ a 3 ha (Or.inr rfl) hlt_a.1)
    · subst y; exact absurd hxy (h_contra_ua_above _ a 2 ha (Or.inl rfl) hlt_a.2)
    · subst y
      rcases ha with rfl | rfl
      · have h02_lt : g₁ 0 2 = .lt := by
          simp only [hmix_au _ 0 2 (Or.inl rfl) (Or.inl rfl), hneq_02, ↓reduceIte] at hyz
          exact hyz.resolve_right id
        have h30_lt : mix (g₁ 2 3) 3 0 = .lt :=
          hxy.resolve_right (hmix_neq _ 0 3 (Or.inl rfl) (Or.inr rfl)).2
        rw [hmix_ua _ 3 0 (Or.inr rfl) (Or.inl rfl)] at h30_lt
        have h32_lt : g₁ 3 2 = .lt := by
          split_ifs at h30_lt with h30_eq
          · exact (hc₁.2.2 3 0 2 (Or.inr h30_eq) (Or.inl h02_lt)).2 (Or.inr h02_lt)
          · exact (hc₁.2.2 3 0 2 (Or.inl h30_lt) (Or.inl h02_lt)).2 (Or.inl h30_lt)
        rw [(hmix_23 _).2, ← hc₁.2.1 2 3, h32_lt]; exact ⟨Or.inl rfl, fun _ => rfl⟩
      · have h31_lt : g₁ 3 1 = .lt := by
          simp only [hmix_ua _ 3 1 (Or.inr rfl) (Or.inr rfl), hneq_31, ↓reduceIte] at hxy
          exact hxy.resolve_right id
        have h12_lt : mix (g₁ 2 3) 1 2 = .lt :=
          hyz.resolve_right (hmix_neq _ 1 2 (Or.inr rfl) (Or.inl rfl)).1
        rw [hmix_au _ 1 2 (Or.inr rfl) (Or.inl rfl)] at h12_lt
        have h32_lt : g₁ 3 2 = .lt := by
          split_ifs at h12_lt with h12_eq
          · exact (hc₁.2.2 3 1 2 (Or.inl h31_lt) (Or.inr h12_eq)).2 (Or.inl h31_lt)
          · exact (hc₁.2.2 3 1 2 (Or.inl h31_lt) (Or.inl h12_lt)).2 (Or.inl h31_lt)
        rw [(hmix_23 _).2, ← hc₁.2.1 2 3, h32_lt]; exact ⟨Or.inl rfl, fun _ => rfl⟩
    · subst z; exfalso
      have h23_eq : g₁ 2 3 = .eq := by
        rw [(hmix_23 (g₁ 2 3)).1] at hxy
        exact hxy.resolve_left (by rw [← (hmix_23 (g₁ 2 3)).1]; exact h_no_23)
      have h3a_lt : mix (g₁ 2 3) 3 a = .lt :=
        hyz.resolve_right (hmix_neq _ a 3 ha (Or.inr rfl)).2
      rw [hmix_ua _ 3 a (Or.inr rfl) ha] at h3a_lt
      rcases ha with rfl | rfl
      · split_ifs at h3a_lt with h30_eq
        · have h20_eq : g₁ 2 0 = .eq := by
            have := (hc₁.2.2 2 3 0 (Or.inr h23_eq) (Or.inr h30_eq)).1
            rcases this with hlt | heq
            · exact absurd (by rw [hc₁.2.1 2 0, hlt]; rfl) (hnogt₁ 0 2 h02)
            · exact heq
          exact hneq_02 (by rw [hc₁.2.1 2 0, h20_eq]; rfl)
        · have h20_lt := (hc₁.2.2 2 3 0 (Or.inr h23_eq) (Or.inl h3a_lt)).2 (Or.inr h3a_lt)
          exact hnogt₁ 0 2 h02 (by rw [hc₁.2.1 2 0, h20_lt]; rfl)
      · simp only [hneq_31, ↓reduceIte] at h3a_lt
        have h21_lt := (hc₁.2.2 2 3 1 (Or.inr h23_eq) (Or.inl h3a_lt)).2 (Or.inr h3a_lt)
        exact hnogt₁ 1 2 h12 (by rw [hc₁.2.1 2 1, h21_lt]; rfl)
    · subst z; exact absurd hyz (h_contra_ua_above _ a 2 ha (Or.inl rfl) hlt_a.2)
  · -- Pattern 2: `{0, 1} <_P 2, 3`
    have hneq_02 := (h_no_eq_above 2 (Or.inl rfl) h02 h12).1
    have hneq_03 := (h_no_eq_above 3 (Or.inr rfl) h03 h13).1
    by_cases h_both_eq : g₁ 1 2 = .eq ∧ g₁ 1 3 = .eq
    · have h02_lt : g₁ 0 2 = .lt :=
        (hc₁.2.2 0 1 2 (Or.inl h1) (Or.inr h_both_eq.1)).2 (Or.inl h1)
      have h03_lt : g₁ 0 3 = .lt :=
        (hc₁.2.2 0 1 3 (Or.inl h1) (Or.inr h_both_eq.2)).2 (Or.inl h1)
      refine ⟨mix (g₂ 2 3), hmix_of_a23 (g₂ 2 3) (fun a ha x y z hp hxy hyz => ?_),
        by simp [mix], hmix_mem (g₂ 2 3) (Or.inr rfl)⟩
      have hlt_a : P.lt a 2 ∧ P.lt a 3 := by rcases ha with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
      rcases hp with ⟨hxa, rfl, rfl⟩ | ⟨hxa, rfl, rfl⟩ | ⟨rfl, hya, rfl⟩ |
          ⟨rfl, hya, rfl⟩ | ⟨rfl, rfl, hza⟩ | ⟨rfl, rfl, hza⟩
      · subst x
        rcases ha with rfl | rfl
        · simp only [hmix_au _ 0 3 (Or.inl rfl) (Or.inr rfl), hneq_03, ↓reduceIte]
          rw [h03_lt]
          exact ⟨Or.inl rfl, fun _ => rfl⟩
        · simp only [hmix_au _ 1 2 (Or.inr rfl) (Or.inl rfl), h_both_eq.1, ↓reduceIte] at hxy ⊢
          rw [(hmix_23 _).1] at hyz ⊢
          simp only [hmix_au _ 1 3 (Or.inr rfl) (Or.inr rfl), h_both_eq.2, ↓reduceIte]
          exact hc₂.2.2 1 2 3 hxy hyz
      · subst x
        rcases ha with rfl | rfl
        · simp only [hmix_au _ 0 2 (Or.inl rfl) (Or.inl rfl), hneq_02, ↓reduceIte]
          rw [h02_lt]
          exact ⟨Or.inl rfl, fun _ => rfl⟩
        · simp only [hmix_au _ 1 3 (Or.inr rfl) (Or.inr rfl), h_both_eq.2, ↓reduceIte] at hxy ⊢
          rw [(hmix_23 _).2, ← hc₂.2.1 2 3] at hyz ⊢
          simp only [hmix_au _ 1 2 (Or.inr rfl) (Or.inl rfl), h_both_eq.1, ↓reduceIte]
          exact hc₂.2.2 1 3 2 hxy hyz
      · subst y; exact absurd hxy (h_contra_ua_above _ a 2 ha (Or.inl rfl) hlt_a.1)
      · subst y; exact absurd hxy (h_contra_ua_above _ a 3 ha (Or.inr rfl) hlt_a.2)
      · subst z; exact absurd hyz (h_contra_ua_above _ a 3 ha (Or.inr rfl) hlt_a.2)
      · subst z; exact absurd hyz (h_contra_ua_above _ a 2 ha (Or.inl rfl) hlt_a.1)
    · refine ⟨mix (g₁ 2 3), hmix_of_a23 (g₁ 2 3) (fun a ha x y z hp hxy hyz => ?_),
        by simp [mix], hmix_mem (g₁ 2 3) (Or.inl rfl)⟩
      have hlt_a : P.lt a 2 ∧ P.lt a 3 := by rcases ha with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
      rcases hp with ⟨hxa, rfl, rfl⟩ | ⟨hxa, rfl, rfl⟩ | ⟨rfl, hya, rfl⟩ |
          ⟨rfl, hya, rfl⟩ | ⟨rfl, rfl, hza⟩ | ⟨rfl, rfl, hza⟩
      · subst x
        rcases ha with rfl | rfl
        · simp only [hmix_au _ 0 2 (Or.inl rfl) (Or.inl rfl), hneq_02, ↓reduceIte] at hxy ⊢
          rw [(hmix_23 _).1] at hyz ⊢
          simp only [hmix_au _ 0 3 (Or.inl rfl) (Or.inr rfl), hneq_03, ↓reduceIte]
          have h := hc₁.2.2 0 2 3 (hxy.imp_right False.elim) hyz
          exact ⟨h.1.imp_right hneq_03, h.2⟩
        · rw [(hmix_23 _).1] at hyz
          have h12_lt : mix (g₁ 2 3) 1 2 = .lt :=
            hxy.resolve_right (hmix_neq _ 1 2 (Or.inr rfl) (Or.inl rfl)).1
          have hm13_lt : mix (g₁ 2 3) 1 3 = .lt := by
            rw [hmix_au _ 1 3 (Or.inr rfl) (Or.inr rfl)]
            split_ifs with h3eq
            · exfalso
              have h12_neq : g₁ 1 2 ≠ .eq := fun h2eq => h_both_eq ⟨h2eq, h3eq⟩
              simp only [hmix_au _ 1 2 (Or.inr rfl) (Or.inl rfl), h12_neq, ↓reduceIte] at h12_lt
              have h31_eq : g₁ 3 1 = .eq := by rw [hc₁.2.1 1 3, h3eq]; rfl
              have h32_lt : g₁ 3 2 = .lt :=
                (hc₁.2.2 3 1 2 (Or.inr h31_eq) (Or.inl h12_lt)).2 (Or.inr h12_lt)
              have h23_gt : g₁ 2 3 = .gt := by rw [hc₁.2.1 3 2, h32_lt]; rfl
              rw [h23_gt] at hyz; rcases hyz with h | h <;> cases h
            · rw [hmix_au _ 1 2 (Or.inr rfl) (Or.inl rfl)] at h12_lt
              split_ifs at h12_lt with h2eq
              · exact (hc₁.2.2 1 2 3 (Or.inr h2eq) hyz).1.resolve_right h3eq
              · exact (hc₁.2.2 1 2 3 (Or.inl h12_lt) hyz).2 (Or.inl h12_lt)
          rw [hm13_lt]; exact ⟨Or.inl rfl, fun _ => rfl⟩
      · subst x
        rcases ha with rfl | rfl
        · simp only [hmix_au _ 0 3 (Or.inl rfl) (Or.inr rfl), hneq_03, ↓reduceIte] at hxy ⊢
          rw [(hmix_23 _).2, ← hc₁.2.1 2 3] at hyz ⊢
          simp only [hmix_au _ 0 2 (Or.inl rfl) (Or.inl rfl), hneq_02, ↓reduceIte]
          have h := hc₁.2.2 0 3 2 (hxy.imp_right False.elim) hyz
          exact ⟨h.1.imp_right hneq_02, h.2⟩
        · rw [(hmix_23 _).2, ← hc₁.2.1 2 3] at hyz
          have h13_lt : mix (g₁ 2 3) 1 3 = .lt :=
            hxy.resolve_right (hmix_neq _ 1 3 (Or.inr rfl) (Or.inr rfl)).1
          have hm12_lt : mix (g₁ 2 3) 1 2 = .lt := by
            rw [hmix_au _ 1 2 (Or.inr rfl) (Or.inl rfl)]
            split_ifs with h2eq
            · exfalso
              have h13_neq : g₁ 1 3 ≠ .eq := fun h3eq => h_both_eq ⟨h2eq, h3eq⟩
              simp only [hmix_au _ 1 3 (Or.inr rfl) (Or.inr rfl), h13_neq, ↓reduceIte] at h13_lt
              have h21_eq : g₁ 2 1 = .eq := by rw [hc₁.2.1 1 2, h2eq]; rfl
              have h23_lt : g₁ 2 3 = .lt :=
                (hc₁.2.2 2 1 3 (Or.inr h21_eq) (Or.inl h13_lt)).2 (Or.inr h13_lt)
              have h32_gt : g₁ 3 2 = .gt := by rw [hc₁.2.1 2 3, h23_lt]; rfl
              rw [h32_gt] at hyz; rcases hyz with h | h <;> cases h
            · rw [hmix_au _ 1 3 (Or.inr rfl) (Or.inr rfl)] at h13_lt
              split_ifs at h13_lt with h3eq
              · exact (hc₁.2.2 1 3 2 (Or.inr h3eq) hyz).1.resolve_right h2eq
              · exact (hc₁.2.2 1 3 2 (Or.inl h13_lt) hyz).2 (Or.inl h13_lt)
          rw [hm12_lt]; exact ⟨Or.inl rfl, fun _ => rfl⟩
      · subst y; exact absurd hxy (h_contra_ua_above _ a 2 ha (Or.inl rfl) hlt_a.1)
      · subst y; exact absurd hxy (h_contra_ua_above _ a 3 ha (Or.inr rfl) hlt_a.2)
      · subst z; exact absurd hyz (h_contra_ua_above _ a 3 ha (Or.inr rfl) hlt_a.2)
      · subst z; exact absurd hyz (h_contra_ua_above _ a 2 ha (Or.inl rfl) hlt_a.1)

/-- **Protection Invariant under 4-Consistency**: For any TOP `P` and incomparable pair `{a, b}`,
`fourConsistentStep` preserves the invariant `(.lt ∈ f a b ∧ .gt ∈ f a b) →
(.par ∈ f a b ∧ .par ∈ f b a)`. -/
public theorem fourConsistentStep_preserves_pair_par {V : Type u} [Fintype V]
    {P : PartialOrder V} (hTOP : IsTOP P) {f : MultiRelNet V} (hfP : composePO P f = f)
    {a b : V} (hab : inducedRel P a b = .par)
    (hinv : (.lt ∈ f a b ∧ .gt ∈ f a b) → (.par ∈ f a b ∧ .par ∈ f b a)) :
    (.lt ∈ fourConsistentStep f a b ∧ .gt ∈ fourConsistentStep f a b) →
      (.par ∈ fourConsistentStep f a b ∧ .par ∈ fourConsistentStep f b a) := by
  classical
  rintro ⟨hlt, hgt⟩
  have hlt_f : .lt ∈ f a b := fourConsistentStep_le f a b hlt
  have hgt_f : .gt ∈ f a b := fourConsistentStep_le f a b hgt
  obtain ⟨hpar_ab, hpar_ba⟩ := hinv ⟨hlt_f, hgt_f⟩
  have hab_ne : a ≠ b := fun h =>
    (inducedRel_eq_par_iff P a b).mp hab |>.1 (h ▸ P.le_refl a)
  have hmem_P : ∀ u v r, r ∈ f u v → P.lt u v → r ≠ .gt := by
    intro u v r hr hltP
    rw [← hfP, mem_composePO_iff] at hr
    exact hr.2.1 ((inducedRel_eq_lt_iff P u v).mpr hltP)
  have hex : ∀ (w₁ w₂ w₃ w₄ : V) (ha : a ∈ ({w₁, w₂, w₃, w₄} : Set V))
      (hb : b ∈ ({w₁, w₂, w₃, w₄} : Set V)),
      ∃ g₃ : RelNet ({w₁, w₂, w₃, w₄} : Set V), IsConsistentRelNet g₃ ∧
        (∀ u v, g₃ u v ∈ f u.1 v.1) ∧ g₃ ⟨a, ha⟩ ⟨b, hb⟩ = .par := by
    intro w₁ w₂ w₃ w₄ ha hb
    let s : Set V := {w₁, w₂, w₃, w₄}
    obtain ⟨g₁, hg₁, hgm₁, hg₁ab⟩ :=
      ((mem_fourConsistentStep_iff f a b .lt).mp hlt).2 w₁ w₂ w₃ w₄ ha hb
    obtain ⟨g₂, hg₂, hgm₂, hg₂ab⟩ :=
      ((mem_fourConsistentStep_iff f a b .gt).mp hgt).2 w₁ w₂ w₃ w₄ ha hb
    let rem : Finset V := (({w₁, w₂, w₃, w₄} : Finset V).erase a).erase b
    have hrem_card : rem.card ≤ 2 := by
      have hcard4 : ({w₁, w₂, w₃, w₄} : Finset V).card ≤ 4 := by
        calc ({w₁, w₂, w₃, w₄} : Finset V).card
            ≤ ({w₂, w₃, w₄} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({w₃, w₄} : Finset V).card + 1 + 1 := by
              have := Finset.card_insert_le w₂ ({w₃, w₄} : Finset V); omega
          _ ≤ ({w₄} : Finset V).card + 1 + 1 + 1 := by
              have := Finset.card_insert_le w₃ ({w₄} : Finset V); omega
          _ ≤ 4 := by simp
      have ha_mem : a ∈ ({w₁, w₂, w₃, w₄} : Finset V) := by simpa [s] using ha
      have hb_mem : b ∈ ({w₁, w₂, w₃, w₄} : Finset V).erase a :=
        Finset.mem_erase.mpr ⟨hab_ne.symm, by simpa [s] using hb⟩
      have h1 := Finset.card_erase_of_mem ha_mem
      have h2 := Finset.card_erase_of_mem hb_mem
      change (({w₁, w₂, w₃, w₄} : Finset V).erase a |>.erase b).card ≤ 2
      omega
    let remList : List V := rem.toList
    have hremList_len : remList.length ≤ 2 := by
      simpa [remList, Finset.length_toList] using hrem_card
    have hrem_mem_s : ∀ v ∈ remList, v ∈ s ∧ v ≠ a ∧ v ≠ b := by
      intro v hv
      have hv1 := Finset.mem_erase.mp (Finset.mem_toList.mp hv)
      have hv2 := Finset.mem_erase.mp hv1.2
      exact ⟨by simpa [s] using hv2.2, hv2.1, hv1.1⟩
    let slot : Fin 4 → Option s := fun i =>
      match i with
      | ⟨0, _⟩ => some ⟨a, ha⟩
      | ⟨1, _⟩ => some ⟨b, hb⟩
      | ⟨2, _⟩ => if h : 0 < remList.length then
          some ⟨remList[0], (hrem_mem_s _ (List.getElem_mem h)).1⟩ else none
      | ⟨3, _⟩ => if h : 1 < remList.length then
          some ⟨remList[1], (hrem_mem_s _ (List.getElem_mem h)).1⟩ else none
    have hslot_val_ne : ∀ i j (x y : s), slot i = some x → slot j = some y → i ≠ j → x.1 ≠ y.1 := by
      intro i j x y hi hj hij heq
      have hnodup : remList.Nodup := Finset.nodup_toList rem
      have hval : ∀ (k : Fin 4) (u : s), slot k = some u →
          (k = 0 ∧ u.1 = a) ∨ (k = 1 ∧ u.1 = b) ∨
          (k = 2 ∧ ∃ h : 0 < remList.length, u.1 = remList[0]) ∨
          (k = 3 ∧ ∃ h : 1 < remList.length, u.1 = remList[1]) := by
        intro k u hk
        fin_cases k <;> dsimp only [slot] at hk
        · exact Or.inl ⟨rfl, (congrArg Subtype.val (Option.some.inj hk)).symm⟩
        · exact Or.inr (Or.inl ⟨rfl, (congrArg Subtype.val (Option.some.inj hk)).symm⟩)
        · split_ifs at hk with h0
          exact Or.inr (Or.inr (Or.inl ⟨rfl, h0, (congrArg Subtype.val (Option.some.inj hk)).symm⟩))
        · split_ifs at hk with h1
          exact Or.inr (Or.inr (Or.inr ⟨rfl, h1, (congrArg Subtype.val (Option.some.inj hk)).symm⟩))
      rcases hval i x hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h0, hx0⟩ | ⟨rfl, h1, hx1⟩ <;>
        rcases hval j y hj with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, h0', hy0⟩ | ⟨rfl, h1', hy1⟩
      · exact hij rfl
      · exact hab_ne (heq.trans hy)
      · exact (hrem_mem_s _ (List.getElem_mem h0')).2.1 (heq.trans hy0).symm
      · exact (hrem_mem_s _ (List.getElem_mem h1')).2.1 (heq.trans hy1).symm
      · exact hab_ne (heq.trans hy).symm
      · exact hij rfl
      · exact (hrem_mem_s _ (List.getElem_mem h0')).2.2 (heq.trans hy0).symm
      · exact (hrem_mem_s _ (List.getElem_mem h1')).2.2 (heq.trans hy1).symm
      · exact (hrem_mem_s _ (List.getElem_mem h0)).2.1 (hx0.symm.trans (heq.trans hy))
      · exact (hrem_mem_s _ (List.getElem_mem h0)).2.2 (hx0.symm.trans (heq.trans hy))
      · exact hij rfl
      · have h01' := (List.Nodup.getElem_inj_iff hnodup).mp (hx0.symm.trans (heq.trans hy1))
        omega
      · exact (hrem_mem_s _ (List.getElem_mem h1)).2.1 (hx1.symm.trans (heq.trans hy))
      · exact (hrem_mem_s _ (List.getElem_mem h1)).2.2 (hx1.symm.trans (heq.trans hy))
      · have h10' := (List.Nodup.getElem_inj_iff hnodup).mp (hx1.symm.trans (heq.trans hy0))
        omega
      · exact hij rfl
    have hslot_inj : ∀ i j x, slot i = some x → slot j = some x → i = j := by
      intro i j x hi hj
      by_contra hij
      exact hslot_val_ne i j x x hi hj hij rfl
    let le4 : Fin 4 → Fin 4 → Prop := fun i j =>
      match slot i, slot j with
      | some x, some y => P.le x.1 y.1
      | some _, none => True
      | none, some _ => False
      | none, none => i.val ≤ j.val
    let P4 : PartialOrder (Fin 4) :=
      { le := le4
        lt := fun i j => le4 i j ∧ ¬ le4 j i
        lt_iff_le_not_ge := fun _ _ => Iff.rfl
        le_refl := fun i => by
          dsimp only [le4]; cases slot i
          · exact Nat.le_refl _
          · exact P.le_refl _
        le_trans := fun i j k hij hjk => by
          dsimp only [le4] at hij hjk ⊢
          rcases hi : slot i with _ | x <;> rcases hj : slot j with _ | y <;>
            rcases hk : slot k with _ | z <;> simp only [hi, hj, hk] at hij hjk ⊢
          · exact Nat.le_trans hij hjk
          · exact P.le_trans x.1 y.1 z.1 hij hjk
        le_antisymm := fun i j hij hji => by
          dsimp only [le4] at hij hji
          rcases hi : slot i with _ | x <;> rcases hj : slot j with _ | y <;>
            simp only [hi, hj] at hij hji
          · exact Fin.ext (Nat.le_antisymm hij hji)
          · exact hslot_inj i j x hi (Subtype.ext (P.le_antisymm x.1 y.1 hij hji) ▸ hj) }
    have hP4_TOP : IsTOP P4 := by
      intro i j k hji hki hij hik
      rw [inducedRel_eq_par_iff] at hij hik
      change ¬ le4 i j ∧ ¬ le4 j i at hij
      change ¬ le4 i k ∧ ¬ le4 k i at hik
      dsimp only [le4] at hij hik
      cases hi : slot i <;> cases hj : slot j <;> rw [hi, hj] at hij <;> dsimp only at hij
      · exfalso; rcases Nat.le_total i.val j.val with h | h <;> [exact hij.1 h; exact hij.2 h]
      · exact False.elim (hij.2 trivial)
      · exact False.elim (hij.1 trivial)
      · rename_i x y
        cases hk : slot k <;> rw [hi, hk] at hik <;> dsimp only at hik
        · exact False.elim (hik.1 trivial)
        · rename_i z
          have hxy : inducedRel P x.1 y.1 = .par := (inducedRel_eq_par_iff P x.1 y.1).mpr hij
          have hxz : inducedRel P x.1 z.1 = .par := (inducedRel_eq_par_iff P x.1 z.1).mpr hik
          have hyx : y.1 ≠ x.1 := fun h => hij.1 (h ▸ P.le_refl _)
          have hzx : z.1 ≠ x.1 := fun h => hik.1 (h ▸ P.le_refl _)
          have hyz : y = z := Subtype.ext (hTOP x.1 y.1 z.1 hyx hzx hxy hxz)
          exact hslot_inj j k y hj (hyz ▸ hk)
    let lift (g : RelNet s) : RelNet (Fin 4) := fun i j =>
      match slot i, slot j with
      | some x, some y => g x y
      | some _, none => .lt
      | none, some _ => .gt
      | none, none => if i.val < j.val then .lt else if j.val < i.val then .gt else .eq
    have hlift_cons : ∀ g : RelNet s, IsConsistentRelNet g → IsConsistentRelNet (lift g) := by
      intro g hg
      have hgc := (isConsistentRelNet_iff g).mp hg
      rw [isConsistentRelNet_iff]
      refine ⟨fun i => ?_, fun i j => ?_, fun i j k hij hjk => ?_⟩
      · dsimp only [lift]; cases slot i
        · simp
        · exact hgc.1 _
      · dsimp only [lift]
        cases hi : slot i <;> cases hj : slot j
        · dsimp only; split_ifs <;> first | rfl | omega
        · rfl
        · rfl
        · exact hgc.2.1 _ _
      · dsimp only [lift] at hij hjk ⊢
        rcases hi : slot i with _ | x <;> rcases hj : slot j with _ | y <;>
          rcases hk : slot k with _ | z <;> simp only [hi, hj, hk] at hij hjk ⊢
        · have hle_ij : i.val ≤ j.val := by
            split_ifs at hij <;> first | omega | (rcases hij with h | h <;> cases h)
          have hle_jk : j.val ≤ k.val := by
            split_ifs at hjk <;> first | omega | (rcases hjk with h | h <;> cases h)
          have hlt_ij : (if i.val < j.val then PotRel.lt else if j.val < i.val then .gt else .eq) =
              .lt → i.val < j.val := by intro h; split_ifs at h; assumption
          have hlt_jk : (if j.val < k.val then PotRel.lt else if k.val < j.val then .gt else .eq) =
              .lt → j.val < k.val := by intro h; split_ifs at h; assumption
          by_cases hik : i.val < k.val
          · simp only [hik, ↓reduceIte]
            exact ⟨Or.inl trivial, fun _ => trivial⟩
          · have hki : ¬ k.val < i.val := by omega
            simp only [hik, hki, ↓reduceIte]
            refine ⟨Or.inr trivial, fun h => ?_⟩
            rcases h with h | h
            · have := hlt_ij h; omega
            · have := hlt_jk h; omega
        · rcases hjk with h | h <;> cases h
        · rcases hij with h | h <;> cases h
        · rcases hij with h | h <;> cases h
        · exact ⟨Or.inl trivial, fun _ => trivial⟩
        · rcases hjk with h | h <;> cases h
        · exact ⟨Or.inl trivial, fun _ => trivial⟩
        · exact hgc.2.2 x y z hij hjk
    have hlift_nogt : ∀ g : RelNet s, (∀ u v : s, g u v ∈ f u.1 v.1) →
        ∀ i j : Fin 4, P4.lt i j → lift g i j ≠ .gt := by
      intro g hgm i j hlt
      change le4 i j ∧ ¬ le4 j i at hlt
      dsimp only [lift, le4] at hlt ⊢
      cases hi : slot i <;> cases hj : slot j <;>
        rw [hi, hj] at hlt <;> dsimp only at hlt ⊢
      · split_ifs <;> first | decide | omega
      · exact False.elim hlt.1
      · decide
      · exact hmem_P _ _ _ (hgm _ _) ((P.lt_iff_le_not_ge _ _).mpr hlt)
    have hP4_01 : inducedRel P4 0 1 = .par := by
      rw [inducedRel_eq_par_iff]
      exact (inducedRel_eq_par_iff P a b).mp hab
    obtain ⟨g₃', hg₃', hg₃'01, hg₃'mem⟩ :=
      pairCovering_fin4 hP4_TOP hP4_01 (hlift_cons g₁ hg₁) (hlift_cons g₂ hg₂)
        (hlift_nogt g₁ hgm₁) (hlift_nogt g₂ hgm₂) hg₁ab hg₂ab
    let idx (u : s) : Fin 4 :=
      if u.1 = a then 0
      else if u.1 = b then 1
      else if ∃ h : 0 < remList.length, remList[0] = u.1 then 2
      else 3
    have hslot_idx : ∀ u : s, slot (idx u) = some u := by
      intro u
      dsimp only [idx]
      split_ifs with hua hub h0
      · exact congrArg some (Subtype.ext hua.symm)
      · exact congrArg some (Subtype.ext hub.symm)
      · rcases h0 with ⟨hl, heq⟩
        dsimp only [slot]; rw [dite_eq_left hl]
        exact congrArg some (Subtype.ext heq)
      · have hu_s : u.1 = w₁ ∨ u.1 = w₂ ∨ u.1 = w₃ ∨ u.1 = w₄ := by
          have hu2 : u.1 ∈ ({w₁, w₂, w₃, w₄} : Set V) := u.2
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hu2
        have hu_rem : u.1 ∈ rem := by
          simp only [rem, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨hub, hua, hu_s⟩
        have hu_list : u.1 ∈ remList := Finset.mem_toList.mpr hu_rem
        obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp hu_list
        have hk0 : k ≠ 0 := by
          intro h; apply h0
          refine ⟨by omega, ?_⟩
          simpa [h] using hku
        have hk1 : k = 1 := by omega
        subst hk1
        dsimp only [slot]; rw [dite_eq_left hk]
        exact congrArg some (Subtype.ext hku)
    let g₃ : RelNet s := fun u v => g₃' (idx u) (idx v)
    have hg₃_cons : IsConsistentRelNet g₃ := by
      have hc := (isConsistentRelNet_iff g₃').mp hg₃'
      rw [isConsistentRelNet_iff]
      exact ⟨fun u => hc.1 (idx u), fun u v => hc.2.1 (idx u) (idx v),
        fun u v w h1 h2 => hc.2.2 (idx u) (idx v) (idx w) h1 h2⟩
    have hg₃_mem : ∀ u v : s, g₃ u v ∈ f u.1 v.1 := by
      intro u v
      by_cases hE : (idx u = 0 ∧ idx v = 1) ∨ (idx u = 1 ∧ idx v = 0)
      · rcases hE with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
        · have hua : u.1 = a := by
            have := hslot_idx u; rw [hu0] at this
            exact (congrArg Subtype.val (Option.some.inj this)).symm
          have hvb : v.1 = b := by
            have := hslot_idx v; rw [hv1] at this
            exact (congrArg Subtype.val (Option.some.inj this)).symm
          dsimp only [g₃]; rw [hu0, hv1, hg₃'01, hua, hvb]; exact hpar_ab
        · have hub : u.1 = b := by
            have := hslot_idx u; rw [hu1] at this
            exact (congrArg Subtype.val (Option.some.inj this)).symm
          have hva : v.1 = a := by
            have := hslot_idx v; rw [hv0] at this
            exact (congrArg Subtype.val (Option.some.inj this)).symm
          have hg₃'10 : g₃' 1 0 = .par := by
            rw [((isConsistentRelNet_iff g₃').mp hg₃').2.1 0 1, hg₃'01]; rfl
          dsimp only [g₃]; rw [hu1, hv0, hg₃'10, hub, hva]; exact hpar_ba
      · rcases hg₃'mem (idx u) (idx v) hE with h1 | h2
        · dsimp only [g₃]; rw [h1]; dsimp only [lift]
          rw [hslot_idx u, hslot_idx v]; exact hgm₁ u v
        · dsimp only [g₃]; rw [h2]; dsimp only [lift]
          rw [hslot_idx u, hslot_idx v]; exact hgm₂ u v
    have hg₃_ab : g₃ ⟨a, ha⟩ ⟨b, hb⟩ = .par := by
      have h0 : idx ⟨a, ha⟩ = 0 := by simp [idx]
      have h1 : idx ⟨b, hb⟩ = 1 := by simp [idx, hab_ne.symm]
      dsimp only [g₃]; rw [h0, h1, hg₃'01]
    exact ⟨g₃, hg₃_cons, hg₃_mem, hg₃_ab⟩
  constructor
  · rw [mem_fourConsistentStep_iff]
    exact ⟨hpar_ab, fun w₁ w₂ w₃ w₄ ha hb => hex w₁ w₂ w₃ w₄ ha hb⟩
  · rw [mem_fourConsistentStep_iff]
    refine ⟨hpar_ba, fun w₁ w₂ w₃ w₄ hb ha => ?_⟩
    obtain ⟨g₃, hg₃, hgm₃, hg₃ab⟩ := hex w₁ w₂ w₃ w₄ ha hb
    exact ⟨g₃, hg₃, hgm₃, by rw [((isConsistentRelNet_iff g₃).mp hg₃).2.1, hg₃ab]; rfl⟩

/-- **Protection Invariant for `fourConsistentClosure`**: Iterating 4-consistency on a TOP `P`
preserves `(.lt ∈ f a b ∧ .gt ∈ f a b) → (.par ∈ f a b ∧ .par ∈ f b a)` on every incomparable
pair `{a, b}` of `P`. -/
public theorem fourConsistentClosure_preserves_pair_par {V : Type u} [Fintype V]
    {P : PartialOrder V} (hTOP : IsTOP P) {f : MultiRelNet V} (hfP : composePO P f = f)
    {a b : V} (hab : inducedRel P a b = .par)
    (hinv : (.lt ∈ f a b ∧ .gt ∈ f a b) → (.par ∈ f a b ∧ .par ∈ f b a)) :
    (.lt ∈ fourConsistentClosure f a b ∧ .gt ∈ fourConsistentClosure f a b) →
      (.par ∈ fourConsistentClosure f a b ∧ .par ∈ fourConsistentClosure f b a) := by
  have hiter : ∀ k : ℕ,
      composePO P (fourConsistentStep^[k] f) = fourConsistentStep^[k] f ∧
      ((.lt ∈ fourConsistentStep^[k] f a b ∧ .gt ∈ fourConsistentStep^[k] f a b) →
        (.par ∈ fourConsistentStep^[k] f a b ∧ .par ∈ fourConsistentStep^[k] f b a)) := by
    intro k
    induction k with
    | zero => exact ⟨hfP, hinv⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨composePO_eq_self_of_le (fourConsistentStep_le _) ih.1,
        fourConsistentStep_preserves_pair_par hTOP ih.1 hab ih.2⟩
  rw [fourConsistentClosure_eq_iterate]
  exact (hiter (4 * Fintype.card V * Fintype.card V)).2

end Papers.arxiv_2305_15917
