module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.Complexity
import Mathlib.Data.Finset.Card

/-!
# First polynomial-time case: zig-zag queries and `Cert_2`

This file formalizes Section 6 (`main.tex:544-625`) of Padmanabha, Segoufin, and Sirangelo
(`arXiv:2309.12059`):

## Main results

* `lemma_hp` (`Lemma 6.2` / `lemma-hp`): if `vars(A) ∩ vars(B) ⊆ key(B)` or `key(A) ⊆ key(B)`,
  then `q = AB` satisfies the zig-zag property.
* `lemma_hp_X_plus` (`Lemma 6.3` / `lemma-hp-X+`): if `q = AB` satisfies `ZigZag` and `r ⊨ q(a, b)`
  for a repair `r` of `D`, then `{a} ∈ Δ_2(q, D)` or there exists a repair `s` of `D` with
  `q(s) ⊂neq q(r)`.
* `thm_hp_X_plus` (`Theorem 6.1` / `thm-hp-X+`): if `key(A) ⊆ key(B)` or
  `vars(A) ∩ vars(B) ⊆ key(B)`, then `Certain q D ↔ CertK q 2 D` for every database `D`, and
  hence `CertainLang q ∈ P (encDB S.arity)`.
* `thm_hp_X_plus_symm`: the symmetric case `key(B) ⊆ key(A)` or `vars(A) ∩ vars(B) ⊆ key(A)`.
-/

public section

namespace Papers.arxiv_2309_12059

open Cslib.Complexity

/-- `Lemma 6.2` (`lemma-hp`, `main.tex:574-577`): if `vars(A) ∩ vars(B) ⊆ key(B)` or
`key(A) ⊆ key(B)`, then `q = AB` satisfies the zig-zag property. -/
theorem lemma_hp {S : Schema} {q : Query S}
    (h : (vars q.atomA ∩ vars q.atomB ⊆ key S q.atomB) ∨ (key S q.atomA ⊆ key S q.atomB)) :
    ZigZag q := by
  intro α a b b' c hnac _ hbb' ⟨μ, hμA, hμB⟩ ⟨ν, hνA, hνB⟩
  rcases h with hshared | hkey
  · classical
    refine ⟨fun v => if v ∈ vars q.atomA then μ v else ν v, fun i => ?_, fun j => ?_⟩
    · have hi : q.atomA i ∈ vars q.atomA := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp [hi, hμA i]
    · by_cases hj : q.atomB j ∈ vars q.atomA
      · have hmem : q.atomB j ∈ key S q.atomB :=
          hshared (Finset.mem_inter.mpr ⟨hj, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
        rcases Finset.mem_image.mp hmem with ⟨p, -, hp⟩
        have hbp : b ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩ =
            b' ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩ := congrFun hbb' p
        simp only [hj, ↓reduceIte]
        calc
          μ (q.atomB j) = μ (bkey S q.atomB p) := by rw [hp]
          _ = b ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩ := hμB _
          _ = b' ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩ := hbp
          _ = ν (bkey S q.atomB p) := (hνB _).symm
          _ = ν (q.atomB j) := by rw [hp]
          _ = b' j := hνB j
      · simp [hj, hνB j]
  · exfalso
    apply hnac
    funext i
    have hAi : q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomB :=
      hkey (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rcases Finset.mem_image.mp hAi with ⟨j, -, hj⟩
    have hbj : b ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ =
        b' ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ := congrFun hbb' j
    simp only [bkey_apply]
    calc
      a ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩
        = μ (q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) := (hμA _).symm
      _ = μ (bkey S q.atomB j) := by rw [hj]
      _ = b ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ := hμB _
      _ = b' ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ := hbj
      _ = ν (bkey S q.atomB j) := (hνB _).symm
      _ = ν (q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) := by rw [hj]
      _ = c ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ := hνA _

private theorem deltaK_step_witness {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {k : ℕ} {D K : Database α S.arity} (hK : IsKSet S k D K) (hnot : ¬DeltaK q k D K)
    {c : Fact α S.arity} (hcD : c ∈ D) :
    ∃ c' ∈ blockByKey S D (bkey S c), ∀ K', K' ⊆ insert c' K → ¬DeltaK q k D K' := by
  by_contra hall
  push Not at hall
  exact hnot (DeltaK.step_of_exists (bkey S c) hK
    (Finset.mem_image.mpr ⟨c, hcD, rfl⟩) hall)

/-- `Lemma 6.3` (`lemma-hp-X+`, `main.tex:583-602`): if `q = AB` satisfies `ZigZag` and
`r ⊨ q(a, b)` for a repair `r` of `D`, then `{a} ∈ Δ_2(q, D)` or there exists a repair `s` of `D`
with `q(s) ⊂neq q(r)`. -/
theorem lemma_hp_X_plus.{u} {α : Type u} [DecidableEq α] {S : Schema} {q : Query S}
    (hzz : ZigZag.{u} q) {D r : Database α S.arity} (hr : IsRepair S D r)
    {a b : Fact α S.arity} (ha : a ∈ r) (hb : b ∈ r) (hab : MatchesPair q a b) :
    DeltaK q 2 D {a} ∨ ∃ s, IsRepair S D s ∧ Solutions q s ⊂ Solutions q r := by
  by_cases hda : DeltaK q 2 D {a}
  · exact Or.inl hda
  right
  have haD : a ∈ D := (isRepair_iff.mp hr).1 ha
  have hbD : b ∈ D := (isRepair_iff.mp hr).1 hb
  have ha_isK : IsKSet S 2 D {a} :=
    ⟨Finset.singleton_subset_iff.mpr haD, by simp, fun x hx y hy _ => by
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]⟩
  have hne_ab : a ≠ b := by
    rintro rfl
    exact hda (DeltaK.base ha_isK ⟨a, Finset.mem_singleton_self a,
      a, Finset.mem_singleton_self a, hab⟩)
  -- Step 1: replace b by b' with {a, b'} ∉ Δ_2
  obtain ⟨b', hb'B, hb'not⟩ := deltaK_step_witness ha_isK hda hbD
  rcases Finset.mem_filter.mp hb'B with ⟨hb'D, hbb'⟩
  have hnot_ab' : ¬MatchesPair q a b' := by
    intro hpair
    have hcon : Consistent S {b', a} := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · rfl
      · rw [Finset.mem_singleton.mp hy'] at hxy ⊢
        have hba : b = a := (isRepair_iff.mp hr).2.1 b hb a ha (hbb'.symm.trans hxy)
        exact absurd hba.symm hne_ab
      · rw [Finset.mem_singleton.mp hx'] at hxy ⊢
        have hba : b = a := (isRepair_iff.mp hr).2.1 b hb a ha (hbb'.symm.trans hxy.symm)
        exact absurd hba.symm hne_ab
      · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy']
    have hks : IsKSet S 2 D {b', a} :=
      ⟨Finset.insert_subset hb'D (Finset.singleton_subset_iff.mpr haD),
        (Finset.card_insert_le _ _).trans (by simp), hcon⟩
    exact hb'not {b', a} Finset.Subset.rfl
      (DeltaK.base hks ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        b', Finset.mem_insert_self _ _, hpair⟩)
  have hb'_ne_b : b' ≠ b := fun h => hnot_ab' (h ▸ hab)
  let r₁ := replaceFact r b b'
  have hr₁ : IsRepair S D r₁ := isRepair_replaceFact hr hb hb'D hbb'.symm
  have ha_r₁ : a ∈ r₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_ab, ha⟩)
  have hb'_r₁ : b' ∈ r₁ := Finset.mem_insert_self _ _
  have hb_not_r₁ : b ∉ r₁ := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | her
    · exact hb'_ne_b heq.symm
    · exact (Finset.mem_erase.mp her).1 rfl
  -- Main inductive loop on remaining unvisited blocks: (r_cur.card - U.card)
  suffices hloop : ∀ (m : ℕ) (r_cur U : Database α S.arity),
      IsRepair S D r_cur →
      U ⊆ r_cur →
      a ∈ U →
      b' ∈ U →
      b ∉ r_cur →
      (∀ x ∈ r_cur, x ∉ r → x ∈ U) →
      (∀ u ∈ U, ¬DeltaK q 2 D ({a, u} : Database α S.arity)) →
      (∀ u ∈ U, u ≠ a → ∃ p ∈ U, ∃ old ∈ D, KeyEq S old u ∧ p ≠ old ∧
        MatchesPair q p old ∧ ¬MatchesPair q p u) →
      r_cur.card - U.card ≤ m →
      ∃ s, IsRepair S D s ∧ Solutions q s ⊂ Solutions q r by
    refine hloop (r₁.card - ({a, b'} : Database α S.arity).card) r₁ {a, b'} hr₁
      (Finset.insert_subset ha_r₁ (Finset.singleton_subset_iff.mpr hb'_r₁))
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      hb_not_r₁ ?_ ?_ ?_ le_rfl
    · intro x hxr₁ hxnr
      rcases Finset.mem_insert.mp hxr₁ with rfl | her
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact absurd (Finset.mem_of_mem_erase her) hxnr
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · simpa using hda
      · rw [Finset.mem_singleton.mp hu']
        exact hb'not {a, b'} (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          simp_all)
    · intro u hu hne
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp hu']
        exact ⟨a, Finset.mem_insert_self _ _, b, hbD, hbb'.symm, hne_ab, hab, hnot_ab'⟩
  intro m
  induction m with
  | zero =>
    intro r_cur U hr_cur hUr haU _ hbnr _ hnotD hwit hcard
    have hUeq : U = r_cur := Finset.eq_of_subset_of_card_le hUr (by omega)
    refine ⟨r_cur, hr_cur, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
    · rintro ⟨x, y⟩ hp
      rcases mem_solutions.mp hp with ⟨hx, hy, hxy⟩
      have hyU : y ∈ U := hUeq ▸ hy
      have hxU : x ∈ U := hUeq ▸ hx
      by_cases hya : y = a
      · exfalso
        have hks : IsKSet S 2 D ({a, x} : Database α S.arity) :=
          ⟨Finset.insert_subset ((isRepair_iff.mp hr_cur).1 (hUr haU))
            (Finset.singleton_subset_iff.mpr ((isRepair_iff.mp hr_cur).1 hx)),
           (Finset.card_insert_le _ _).trans (by simp),
           fun u hu v hv huv => (isRepair_iff.mp hr_cur).2.1 u
             (by rcases Finset.mem_insert.mp hu with rfl | hu'
                 · exact hUr haU
                 · exact (Finset.mem_singleton.mp hu') ▸ hx) v
             (by rcases Finset.mem_insert.mp hv with rfl | hv'
                 · exact hUr haU
                 · exact (Finset.mem_singleton.mp hv') ▸ hx) huv⟩
        exact hnotD x hxU (DeltaK.base hks
          ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
           a, Finset.mem_insert_self _ _, hya ▸ hxy⟩)
      · exfalso
        obtain ⟨p0, hp0U, old, -, holdy, hp0ne, hqpold, hnqpy⟩ := hwit y hyU hya
        by_cases hxp0 : KeyEq S x p0
        · have heq : x = p0 := (isRepair_iff.mp hr_cur).2.1 x hx p0 (hUr hp0U) hxp0
          exact hnqpy (heq ▸ hxy)
        · exact hnqpy (hzz p0 old y x (fun h => hxp0 h.symm) hp0ne holdy hqpold hxy)
    · intro heq
      have hab_in : (a, b) ∈ Solutions q r := mem_solutions.mpr ⟨ha, hb, hab⟩
      rw [← heq] at hab_in
      exact hbnr (mem_solutions.mp hab_in).2.1
  | succ m ih =>
    intro r_cur U hr_cur hUr haU hb'U hbnr hdiff hnotD hwit hcard
    have hno_right_U : ∀ x ∈ r_cur, ∀ y ∈ U, y ≠ a → ¬MatchesPair q x y := by
      intro x hx y hyU hya hxy
      obtain ⟨p0, hp0U, old, -, holdy, hp0ne, hqpold, hnqpy⟩ := hwit y hyU hya
      by_cases hxp0 : KeyEq S x p0
      · have heq : x = p0 := (isRepair_iff.mp hr_cur).2.1 x hx p0 (hUr hp0U) hxp0
        exact hnqpy (heq ▸ hxy)
      · exact hnqpy (hzz p0 old y x (fun h => hxp0 h.symm) hp0ne holdy hqpold hxy)
    have hno_Ua : ∀ x ∈ U, ¬MatchesPair q x a := by
      intro x hxU hxa
      have hks : IsKSet S 2 D ({a, x} : Database α S.arity) :=
        ⟨Finset.insert_subset ((isRepair_iff.mp hr_cur).1 (hUr haU))
          (Finset.singleton_subset_iff.mpr ((isRepair_iff.mp hr_cur).1 (hUr hxU))),
         (Finset.card_insert_le _ _).trans (by simp),
         fun u hu v hv huv => (isRepair_iff.mp hr_cur).2.1 u
           (by rcases Finset.mem_insert.mp hu with rfl | hu'
               · exact hUr haU
               · exact (Finset.mem_singleton.mp hu') ▸ hUr hxU) v
           (by rcases Finset.mem_insert.mp hv with rfl | hv'
               · exact hUr haU
               · exact (Finset.mem_singleton.mp hv') ▸ hUr hxU) huv⟩
      exact hnotD x hxU (DeltaK.base hks
        ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
         a, Finset.mem_insert_self _ _, hxa⟩)
    by_cases hex : ∃ u ∈ U, ∃ c ∈ r_cur, c ∉ U ∧ MatchesPair q u c
    · rcases hex with ⟨u, huU, c, hcr, hcnU, hquc⟩
      have hcD : c ∈ D := (isRepair_iff.mp hr_cur).1 hcr
      have hks_au : IsKSet S 2 D ({a, u} : Database α S.arity) :=
        ⟨Finset.insert_subset ((isRepair_iff.mp hr_cur).1 (hUr haU))
          (Finset.singleton_subset_iff.mpr ((isRepair_iff.mp hr_cur).1 (hUr huU))),
         (Finset.card_insert_le _ _).trans (by simp),
         fun x hx y hy hxy => (isRepair_iff.mp hr_cur).2.1 x
           (by rcases Finset.mem_insert.mp hx with rfl | hx'
               · exact hUr haU
               · exact (Finset.mem_singleton.mp hx') ▸ hUr huU) y
           (by rcases Finset.mem_insert.mp hy with rfl | hy'
               · exact hUr haU
               · exact (Finset.mem_singleton.mp hy') ▸ hUr huU) hxy⟩
      obtain ⟨c', hc'B, hc'not⟩ := deltaK_step_witness hks_au (hnotD u huU) hcD
      rcases Finset.mem_filter.mp hc'B with ⟨hc'D, hcc'⟩
      have huc_ne : u ≠ c := fun h => hcnU (h ▸ huU)
      have hnot_uc' : ¬MatchesPair q u c' := by
        intro hpair
        have hcon : Consistent S ({u, c'} : Database α S.arity) := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hxu | hx' <;>
            rcases Finset.mem_insert.mp hy with hyu | hy'
          · rw [hxu, hyu]
          · rw [hxu, Finset.mem_singleton.mp hy'] at hxy ⊢
            exact absurd ((isRepair_iff.mp hr_cur).2.1 u (hUr huU) c hcr (hxy.trans hcc')) huc_ne
          · rw [Finset.mem_singleton.mp hx', hyu] at hxy ⊢
            exact absurd ((isRepair_iff.mp hr_cur).2.1 c hcr u (hUr huU)
              (hcc'.symm.trans hxy)) huc_ne.symm
          · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy']
        have hks_uc' : IsKSet S 2 D ({u, c'} : Database α S.arity) :=
          ⟨Finset.insert_subset ((isRepair_iff.mp hr_cur).1 (hUr huU))
            (Finset.singleton_subset_iff.mpr hc'D),
           (Finset.card_insert_le _ _).trans (by simp), hcon⟩
        exact hc'not {u, c'} (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · rw [Finset.mem_singleton.mp hx']
              exact Finset.mem_insert_self _ _)
          (DeltaK.base hks_uc' ⟨u, Finset.mem_insert_self _ _,
            c', Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hpair⟩)
      have hc'_ne_c : c' ≠ c := fun h => hnot_uc' (h ▸ hquc)
      have hc'_not_U : c' ∉ U := by
        intro hmem
        have := (isRepair_iff.mp hr_cur).2.1 c' (hUr hmem) c hcr hcc'
        exact hc'_ne_c this
      have hc'_ne_b : c' ≠ b := by
        rintro rfl
        have hcb' : KeyEq S c b' := hcc'.symm.trans hbb'.symm
        have heq : c = b' := (isRepair_iff.mp hr_cur).2.1 c hcr b' (hUr hb'U) hcb'
        exact hcnU (heq ▸ hb'U)
      let r_next := replaceFact r_cur c c'
      let U_next := insert c' U
      have hr_next : IsRepair S D r_next := isRepair_replaceFact hr_cur hcr hc'D hcc'.symm
      have hUr_next : U_next ⊆ r_next := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun hxc => hcnU (hxc ▸ hxU), hUr hxU⟩)
      have hbnr_next : b ∉ r_next := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | her
        · exact hc'_ne_b heq.symm
        · exact hbnr (Finset.mem_of_mem_erase her)
      have hcard_r : r_next.card = r_cur.card := by
        have hc'_not_er : c' ∉ r_cur.erase c := by
          intro hmem
          have h1 := (isRepair_iff.mp hr_cur).2.1 c' (Finset.mem_of_mem_erase hmem) c hcr hcc'
          exact hc'_ne_c h1
        change (insert c' (r_cur.erase c)).card = r_cur.card
        rw [Finset.card_insert_of_notMem hc'_not_er,
          Finset.card_erase_of_mem hcr, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨c, hcr⟩)]
      have hcard_U : U_next.card = U.card + 1 := Finset.card_insert_of_notMem hc'_not_U
      refine ih r_next U_next hr_next hUr_next
        (Finset.mem_insert_of_mem haU) (Finset.mem_insert_of_mem hb'U) hbnr_next ?_ ?_ ?_ ?_
      · intro x hxr hxnr
        rcases Finset.mem_insert.mp hxr with rfl | her
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hdiff x (Finset.mem_of_mem_erase her) hxnr)
      · intro v hv
        rcases Finset.mem_insert.mp hv with hvc' | hvU
        · rw [hvc']
          exact hc'not {a, c'} (by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · rw [Finset.mem_singleton.mp hx']
                exact Finset.mem_insert_self _ _)
        · exact hnotD v hvU
      · intro v hv hvne
        rcases Finset.mem_insert.mp hv with rfl | hvU
        · exact ⟨u, Finset.mem_insert_of_mem huU, c, hcD, hcc'.symm, huc_ne, hquc, hnot_uc'⟩
        · obtain ⟨p0, hp0U, old, holdD, holdv, hp0ne, hqp, hnqp⟩ := hwit v hvU hvne
          exact ⟨p0, Finset.mem_insert_of_mem hp0U, old, holdD, holdv, hp0ne, hqp, hnqp⟩
      · have hleU : U.card + 1 ≤ r_cur.card := by
          have : (insert c U).card ≤ r_cur.card :=
            Finset.card_le_card (Finset.insert_subset hcr hUr)
          rwa [Finset.card_insert_of_notMem hcnU] at this
        omega
    · refine ⟨r_cur, hr_cur, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
      · rintro ⟨x, y⟩ hp
        rcases mem_solutions.mp hp with ⟨hx, hy, hxy⟩
        have hxr : x ∈ r := by
          by_contra hxnr
          have hxU : x ∈ U := hdiff x hx hxnr
          by_cases hyU : y ∈ U
          · by_cases hya : y = a
            · exact hno_Ua x hxU (hya ▸ hxy)
            · exact hno_right_U x hx y hyU hya hxy
          · exact hex ⟨x, hxU, y, hy, hyU, hxy⟩
        have hyr : y ∈ r := by
          by_contra hynr
          have hyU : y ∈ U := hdiff y hy hynr
          by_cases hya : y = a
          · exact hynr (hya ▸ ha)
          · exact hno_right_U x hx y hyU hya hxy
        exact mem_solutions.mpr ⟨hxr, hyr, hxy⟩
      · intro heq
        have hab_in : (a, b) ∈ Solutions q r := mem_solutions.mpr ⟨ha, hb, hab⟩
        rw [← heq] at hab_in
        exact hbnr (mem_solutions.mp hab_in).2.1

/-- `Theorem 6.1` (`thm-hp-X+`, `main.tex:554-558`, database characterization): if
`key(A) ⊆ key(B)` or `vars(A) ∩ vars(B) ⊆ key(B)`, then `Certain q D ↔ CertK q 2 D`. -/
theorem thm_hp_X_plus_iff.{u} {α : Type u} [DecidableEq α] {S : Schema} {q : Query S}
    (h : (key S q.atomA ⊆ key S q.atomB) ∨ (vars q.atomA ∩ vars q.atomB ⊆ key S q.atomB))
    (D : Database α S.arity) : Certain q D ↔ CertK q 2 D := by
  refine ⟨fun hcert => ?_, CertK.certain⟩
  have hzz : ZigZag.{u} q := lemma_hp h.symm
  -- Step 1: Every repair r of D contains some a ∈ r with {a} ∈ Δ_2(q, D).
  have hex_in_repair : ∀ r, IsRepair S D r → ∃ a ∈ r, DeltaK q 2 D {a} := by
    intro r hr
    let cands : Finset (Database α S.arity) :=
      D.powerset.filter fun r' => IsRepair S D r' ∧ Solutions q r' ⊆ Solutions q r
    have hcands_ne : cands.Nonempty :=
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (isRepair_iff.mp hr).1,
        hr, Finset.Subset.rfl⟩⟩
    obtain ⟨r', hr'mem, hr'min⟩ := Finset.exists_min_image cands (fun s => (Solutions q s).card)
      hcands_ne
    rcases Finset.mem_filter.mp hr'mem with ⟨-, hr', hsub⟩
    obtain ⟨a, har', b, hbr', hab⟩ := hcert r' hr'
    rcases lemma_hp_X_plus hzz hr' har' hbr' hab with hda | ⟨s, hs, hssub⟩
    · have hab_r : (a, b) ∈ Solutions q r := hsub (mem_solutions.mpr ⟨har', hbr', hab⟩)
      exact ⟨a, (mem_solutions.mp hab_r).1, hda⟩
    · exfalso
      have hs_mem : s ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (isRepair_iff.mp hs).1, hs, hssub.subset.trans hsub⟩
      have hle := hr'min s hs_mem
      have hlt := Finset.card_lt_card hssub
      omega
  -- Step 2: Take a repair minimizing the count of facts a with {a} ∈ Δ_2(q, D).
  classical
  let reps : Finset (Database α S.arity) := D.powerset.filter fun r => IsRepair S D r
  have hreps_ne : reps.Nonempty := by
    obtain ⟨r, -, hr⟩ := exists_repair_supset (D := D) (s := ∅) (Finset.empty_subset _)
      (fun _ h => absurd h (Finset.notMem_empty _))
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (isRepair_iff.mp hr).1, hr⟩⟩
  let badCount : Database α S.arity → ℕ :=
    fun r => (r.filter fun a => DeltaK q 2 D {a}).card
  obtain ⟨r_min, hr_min_mem, hr_min_le⟩ := Finset.exists_min_image reps badCount hreps_ne
  have hr_min : IsRepair S D r_min := (Finset.mem_filter.mp hr_min_mem).2
  obtain ⟨b, hbr, hdb⟩ := hex_in_repair r_min hr_min
  have hbD : b ∈ D := (isRepair_iff.mp hr_min).1 hbr
  refine DeltaK.step_of_exists (bkey S b)
    ⟨Finset.empty_subset _, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    (Finset.mem_image.mpr ⟨b, hbD, rfl⟩) ?_
  intro b' hb'B
  rcases Finset.mem_filter.mp hb'B with ⟨hb'D, hbb'⟩
  refine ⟨{b'}, by simp, ?_⟩
  by_contra hnot
  let r' := replaceFact r_min b b'
  have hr' : IsRepair S D r' := isRepair_replaceFact hr_min hbr hb'D hbb'.symm
  have hr'_mem : r' ∈ reps :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (isRepair_iff.mp hr').1, hr'⟩
  have hsub_bad : (r'.filter fun a => DeltaK q 2 D {a}) ⊂
      (r_min.filter fun a => DeltaK q 2 D {a}) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxr', hdx⟩
      rcases Finset.mem_insert.mp hxr' with rfl | her
      · exact absurd hdx hnot
      · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase her, hdx⟩
    · intro heq
      have hb_in : b ∈ r_min.filter (fun a => DeltaK q 2 D {a}) :=
        Finset.mem_filter.mpr ⟨hbr, hdb⟩
      rw [← heq] at hb_in
      rcases Finset.mem_filter.mp hb_in with ⟨hbr', _⟩
      rcases Finset.mem_insert.mp hbr' with hbb'eq | her
      · exact hnot (hbb'eq ▸ hdb)
      · exact (Finset.mem_erase.mp her).1 rfl
  have hlt : badCount r' < badCount r_min := Finset.card_lt_card hsub_bad
  have hle := hr_min_le r' hr'_mem
  omega

/-- `Theorem 6.1` (`thm-hp-X+`, `main.tex:554-558`, complexity): if `key(A) ⊆ key(B)` or
`vars(A) ∩ vars(B) ⊆ key(B)`, then `certain(q)` is in `P`. -/
theorem thm_hp_X_plus {S : Schema} {q : Query S}
    (h : (key S q.atomA ⊆ key S q.atomB) ∨ (vars q.atomA ∩ vars q.atomB ⊆ key S q.atomB)) :
    CertainLang q ∈ P (encDB S.arity) := by
  have heq : CertainLang q = CertKLang q 2 := by
    ext L
    exact thm_hp_X_plus_iff h L.toFinset
  rw [heq]
  exact certK_mem_P q 2

/-- Symmetric counterpart of `thm_hp_X_plus` when `key(B) ⊆ key(A)` or
`vars(A) ∩ vars(B) ⊆ key(A)` (`main.tex:550-552`). -/
theorem thm_hp_X_plus_symm {S : Schema} {q : Query S}
    (h : (key S q.atomB ⊆ key S q.atomA) ∨ (vars q.atomA ∩ vars q.atomB ⊆ key S q.atomA)) :
    CertainLang q ∈ P (encDB S.arity) := by
  have heq : CertainLang q = CertainLang q.swap := by
    ext L
    exact certain_swap_iff.symm
  rw [heq]
  refine thm_hp_X_plus ?_
  simpa [Finset.inter_comm] using h

end Papers.arxiv_2309_12059
