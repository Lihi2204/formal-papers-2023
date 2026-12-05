module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.CFGCore
import Mathlib.Tactic.Linarith

/-!
# Section 3 (Part 2b): Linear Upper Bound `CF ⊆ DNREG(n)`

Minimal-parse-tree linear size bound proving that every context-free grammar `G` satisfies
`dnreg_G(n) ∈ O(n)`, hence `CF ⊆ DNREG(n)`, from Section 3 of Victor Mitrana and Mihaela Păun,
*"On the Degree of Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`,
`main.tex:240-245`).

## Main results

* `dnregGrammar_isBigO_id`: every CFG `G` over a finite alphabet satisfies `dnreg_G(n) ∈ O(n)`.
* `isContextFree_subset_dnreg_id` (Theorem, `main.tex:242-244`): `CF ⊆ DNREG(n)`.
-/

public section

namespace Papers.arxiv_2309_02749

section MinTreeBound

universe u

mutual
  private theorem parseTree_nonregCount_le_size {T : Type u} {G : ContextFreeGrammar T} :
      {x : Symbol T G.NT} → (t : ParseTree G x) → t.nonregCount ≤ t.size
    | _, .leaf _ => by simp
    | _, .node r _ ch => by
      have hch := parseForest_nonregCount_le_size ch
      simp only [ParseTree.nonregCount_node, ParseTree.size_node]
      split_ifs <;> omega

  private theorem parseForest_nonregCount_le_size {T : Type u} {G : ContextFreeGrammar T} :
      {xs : List (Symbol T G.NT)} → (f : ParseForest G xs) → f.nonregCount ≤ f.size
    | _, .nil => by simp
    | _, .cons h tl => by
      have hh := parseTree_nonregCount_le_size h
      have ht := parseForest_nonregCount_le_size tl
      simp only [ParseForest.nonregCount_cons, ParseForest.size_cons]
      omega
end

mutual
  private def TreeAllMin {T : Type u} {G : ContextFreeGrammar T} :
      {x : Symbol T G.NT} → ParseTree G x → Prop
    | _, .leaf _ => True
    | _, .node r _ ch =>
      (∀ t' : ParseTree G (.nonterminal r.input), t'.yield = ch.yield → 1 + ch.size ≤ t'.size) ∧
      ForestAllMin ch

  private def ForestAllMin {T : Type u} {G : ContextFreeGrammar T} :
      {xs : List (Symbol T G.NT)} → ParseForest G xs → Prop
    | _, .nil => True
    | _, .cons h tl => TreeAllMin h ∧ ForestAllMin tl
end

mutual
  private def TreeAvoidsYield {T : Type u} {G : ContextFreeGrammar T} (bad : Finset G.NT)
      (w : List T) : {x : Symbol T G.NT} → ParseTree G x → Prop
    | _, .leaf _ => True
    | _, .node r _ ch => (ch.yield = w → r.input ∉ bad) ∧ ForestAvoidsYield bad w ch

  private def ForestAvoidsYield {T : Type u} {G : ContextFreeGrammar T} (bad : Finset G.NT)
      (w : List T) : {xs : List (Symbol T G.NT)} → ParseForest G xs → Prop
    | _, .nil => True
    | _, .cons h tl => TreeAvoidsYield bad w h ∧ ForestAvoidsYield bad w tl
end

private lemma exists_treeAllMin {T : Type u} {G : ContextFreeGrammar T} :
    ∀ (n : ℕ),
      (∀ (x : Symbol T G.NT) (t : ParseTree G x), t.size ≤ n →
        ∃ t₀ : ParseTree G x, t₀.yield = t.yield ∧ t₀.size ≤ t.size ∧ TreeAllMin t₀) ∧
      (∀ (xs : List (Symbol T G.NT)) (f : ParseForest G xs), f.size ≤ n →
        ∃ f₀ : ParseForest G xs, f₀.yield = f.yield ∧ f₀.size ≤ f.size ∧ ForestAllMin f₀) := by
  classical
  intro n; induction n with
  | zero =>
    refine ⟨fun x t hs ↦ ?_, fun xs f hs ↦ ?_⟩
    · match t with
      | .leaf _ | .node _ _ _ => simp at hs
    · match f with
      | .nil => exact ⟨.nil, rfl, le_rfl, trivial⟩
      | .cons _ _ => simp at hs
  | succ n' ih =>
    refine ⟨fun x t hs ↦ ?_, fun xs f hs ↦ ?_⟩
    · let wy := t.yield
      let sz := t.size
      have hex : ∃ k, ∃ t₁ : ParseTree G x, t₁.yield = wy ∧ t₁.size = k :=
        ⟨sz, t, rfl, rfl⟩
      rcases Nat.find_spec hex with ⟨t₁, hy₁, hsz₁⟩
      have hmin₁ : ∀ t' : ParseTree G x, t'.yield = wy → t₁.size ≤ t'.size := by
        intro t' ht'; rw [hsz₁]; exact Nat.find_min' hex ⟨t', ht', rfl⟩
      have ht₁_le : t₁.size ≤ sz := hmin₁ t rfl
      have hsz_le : sz ≤ n' + 1 := hs
      change ∃ t₀ : ParseTree G x, t₀.yield = wy ∧ t₀.size ≤ sz ∧ TreeAllMin t₀
      match x, t₁, hy₁, hmin₁, ht₁_le with
      | _, .leaf a, hy₁, _, ht₁_le => exact ⟨.leaf a, hy₁, ht₁_le, trivial⟩
      | _, .node r hr ch, hy₁, hmin₁, ht₁_le =>
        simp only [ParseTree.size_node] at ht₁_le
        simp only [ParseTree.yield_node] at hy₁
        rcases ih.2 _ ch (by omega) with ⟨ch₀, hch₀_y, hch₀_s, hch₀_min⟩
        refine ⟨.node r hr ch₀, by simpa using hch₀_y.trans hy₁,
          by simp only [ParseTree.size_node]; omega, ?_, hch₀_min⟩
        intro t' ht'
        have hle := hmin₁ t' (by rw [ht', hch₀_y]; exact hy₁)
        simp only [ParseTree.size_node] at hle; omega
    · match f with
      | .nil => exact ⟨.nil, rfl, le_rfl, trivial⟩
      | .cons h tl =>
        simp only [ParseForest.size_cons] at hs
        rcases ih.1 _ h (by omega) with ⟨h₀, hh₀_y, hh₀_s, hh₀_min⟩
        rcases ih.2 _ tl (by omega) with ⟨tl₀, htl₀_y, htl₀_s, htl₀_min⟩
        exact ⟨.cons h₀ tl₀, by simp [hh₀_y, htl₀_y],
          by simp only [ParseForest.size_cons]; omega, hh₀_min, htl₀_min⟩

mutual
  private theorem tree_avoidsYield_of_min {T : Type u} {G : ContextFreeGrammar T}
      (A : G.NT) (w : List T) (sz : ℕ) :
      {x : Symbol T G.NT} → (t : ParseTree G x) → t.size < sz →
      (∀ t' : ParseTree G (.nonterminal A), t'.yield = w → sz ≤ t'.size) →
      TreeAvoidsYield {A} w t
    | _, .leaf _, _, _ => trivial
    | _, .node r hr ch, hlt, hmin => by
      simp only [ParseTree.size_node] at hlt
      refine ⟨fun hy hmem ↦ ?_, forest_avoidsYield_of_min A w sz ch (by omega) hmin⟩
      simp only [Finset.mem_singleton] at hmem
      subst hmem
      have := hmin (.node r hr ch) (by simpa using hy)
      simp only [ParseTree.size_node] at this; omega

  private theorem forest_avoidsYield_of_min {T : Type u} {G : ContextFreeGrammar T}
      (A : G.NT) (w : List T) (sz : ℕ) :
      {xs : List (Symbol T G.NT)} → (f : ParseForest G xs) → f.size < sz →
      (∀ t' : ParseTree G (.nonterminal A), t'.yield = w → sz ≤ t'.size) →
      ForestAvoidsYield {A} w f
    | _, .nil, _, _ => trivial
    | _, .cons h tl, hlt, hmin => by
      simp only [ParseForest.size_cons] at hlt
      exact ⟨tree_avoidsYield_of_min A w sz h (by omega) hmin,
        forest_avoidsYield_of_min A w sz tl (by omega) hmin⟩
end

mutual
  private theorem tree_avoidsYield_union {T : Type u} {G : ContextFreeGrammar T}
      [DecidableEq G.NT] (b₁ b₂ : Finset G.NT) (w : List T) :
      {x : Symbol T G.NT} → (t : ParseTree G x) →
      TreeAvoidsYield b₁ w t → TreeAvoidsYield b₂ w t → TreeAvoidsYield (b₁ ∪ b₂) w t
    | _, .leaf _, _, _ => trivial
    | _, .node _ _ ch, h1, h2 =>
      ⟨fun hy hmem ↦ (Finset.mem_union.mp hmem).elim (h1.1 hy) (h2.1 hy),
        forest_avoidsYield_union b₁ b₂ w ch h1.2 h2.2⟩

  private theorem forest_avoidsYield_union {T : Type u} {G : ContextFreeGrammar T}
      [DecidableEq G.NT] (b₁ b₂ : Finset G.NT) (w : List T) :
      {xs : List (Symbol T G.NT)} → (f : ParseForest G xs) →
      ForestAvoidsYield b₁ w f → ForestAvoidsYield b₂ w f → ForestAvoidsYield (b₁ ∪ b₂) w f
    | _, .nil, _, _ => trivial
    | _, .cons h tl, h1, h2 =>
      ⟨tree_avoidsYield_union b₁ b₂ w h h1.1 h2.1,
        forest_avoidsYield_union b₁ b₂ w tl h1.2 h2.2⟩
end

mutual
  private theorem tree_avoidsYield_empty {T : Type u} {G : ContextFreeGrammar T} (w : List T) :
      {x : Symbol T G.NT} → (t : ParseTree G x) → TreeAvoidsYield ∅ w t
    | _, .leaf _ => trivial
    | _, .node _ _ ch => ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), forest_avoidsYield_empty w ch⟩

  private theorem forest_avoidsYield_empty {T : Type u} {G : ContextFreeGrammar T} (w : List T) :
      {xs : List (Symbol T G.NT)} → (f : ParseForest G xs) → ForestAvoidsYield ∅ w f
    | _, .nil => trivial
    | _, .cons h tl => ⟨tree_avoidsYield_empty w h, forest_avoidsYield_empty w tl⟩
end

end MinTreeBound

/-- Bound on empty-yield minimal parse trees avoiding `bad` nonterminals. -/
private def emptyTreeBound (R : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 1 + R * (1 + emptyTreeBound R d)

/-- Every context-free grammar `G` over a finite alphabet `T` has `dnreg_G(n) ∈ O(n)`. -/
theorem dnregGrammar_isBigO_id {T : Type*} [Finite T] (G : ContextFreeGrammar T) :
    IsBigO (dnregGrammar G) id := by
  classical
  let N_act : Finset G.NT := activeNTs G
  let m : ℕ := N_act.card
  let R : ℕ := G.rules.sup fun r ↦ r.output.length
  let E := emptyTreeBound R
  let B : ℕ := 1 + R * (2 + E m)
  let M : ℕ := (m + 1) * B
  have hempty : ∀ (d : ℕ) (bad : Finset G.NT), (N_act \ bad).card ≤ d →
      ∀ {x : Symbol T G.NT} (t : ParseTree G x),
        TreeAllMin t → t.yield = [] → TreeAvoidsYield bad [] t → t.size ≤ E d := by
    intro d; induction d with
    | zero =>
      intro bad hd x t hmin hy hav
      match t with
      | .leaf _ => simp at hy
      | .node r hr ch =>
        exfalso
        simp only [ParseTree.yield_node] at hy
        have hin : r.input ∈ N_act := input_mem_activeNTs hr
        have hnot : r.input ∉ bad := hav.1 hy
        have hpos : 0 < (N_act \ bad).card :=
          Finset.card_pos.mpr ⟨_, Finset.mem_sdiff.mpr ⟨hin, hnot⟩⟩
        omega
    | succ d' ih =>
      intro bad hd x t hmin hy hav
      match t with
      | .leaf _ => simp at hy
      | .node r hr ch =>
        simp only [ParseTree.yield_node] at hy
        have hin : r.input ∈ N_act := input_mem_activeNTs hr
        have hnot : r.input ∉ bad := hav.1 hy
        have hmem : r.input ∈ N_act \ bad := Finset.mem_sdiff.mpr ⟨hin, hnot⟩
        have hcard : (N_act \ (bad ∪ {r.input})).card ≤ d' := by
          have hsdiff : N_act \ (bad ∪ {r.input}) = (N_act \ bad).erase r.input := by
            ext z; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
          rw [hsdiff, Finset.card_erase_of_mem hmem]; omega
        have hav_sing : ForestAvoidsYield {r.input} [] ch :=
          forest_avoidsYield_of_min r.input [] (1 + ch.size) ch (by omega)
            (fun t' ht' ↦ hmin.1 t' (ht'.trans hy.symm))
        have hav_ch : ForestAvoidsYield (bad ∪ {r.input}) [] ch :=
          forest_avoidsYield_union bad {r.input} [] ch hav.2 hav_sing
        have hforest : ∀ {xs : List (Symbol T G.NT)} (f : ParseForest G xs),
            ForestAllMin f → f.yield = [] → ForestAvoidsYield (bad ∪ {r.input}) [] f →
            f.size ≤ xs.length * (1 + E d') := by
          intro xs; induction xs with
          | nil =>
            intro f _ _ _; match f with | .nil => simp
          | cons s rest ihxs =>
            intro f hfmin hfy hfav
            match f with
            | .cons h tl =>
              simp only [ParseForest.yield_cons, List.append_eq_nil_iff] at hfy
              have hh := ih (bad ∪ {r.input}) hcard h hfmin.1 hfy.1 hfav.1
              have htl := ihxs tl hfmin.2 hfy.2 hfav.2
              simp only [ParseForest.size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              omega
        have hch_le := hforest ch hmin.2 hy hav_ch
        have hlen_le : r.output.length ≤ R := Finset.le_sup (f := fun r ↦ r.output.length) hr
        have hmul := Nat.mul_le_mul_right (1 + E d') hlen_le
        simp only [ParseTree.size_node]
        change 1 + ch.size ≤ 1 + R * (1 + E d')
        omega
  have hempty_any : ∀ {x : Symbol T G.NT} (t : ParseTree G x),
      TreeAllMin t → t.yield = [] → t.size ≤ E m := by
    intro x t hmin hy
    exact hempty m ∅ (by simp [m]) t hmin hy (tree_avoidsYield_empty [] t)
  have hmain : ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ) (bad : Finset G.NT), (N_act \ bad).card ≤ d → d ≤ m →
      ∀ {x : Symbol T G.NT} (t : ParseTree G x),
        TreeAllMin t → t.yield.length = n → TreeAvoidsYield bad t.yield t →
        t.size + (m - d) * B ≤ M * (2 * n - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro hn d
      induction d with
      | zero =>
        intro bad hd _ x t hmin hy hav
        match t with
        | .leaf _ =>
          simp only [ParseTree.size_leaf, ParseTree.yield_leaf, List.length_singleton] at hy ⊢
          subst hy
          have : 1 ≤ B := by simp [B]
          simp only [Nat.sub_zero, M, Nat.mul_one]; nlinarith
        | .node r hr ch =>
          exfalso
          simp only [ParseTree.yield_node] at hav
          have hin : r.input ∈ N_act := input_mem_activeNTs hr
          have hnot : r.input ∉ bad := hav.1 rfl
          have hpos : 0 < (N_act \ bad).card :=
            Finset.card_pos.mpr ⟨_, Finset.mem_sdiff.mpr ⟨hin, hnot⟩⟩
          omega
      | succ d' ihd =>
        intro bad hd hdm x t hmin hy hav
        match t with
        | .leaf _ =>
          simp only [ParseTree.size_leaf, ParseTree.yield_leaf, List.length_singleton] at hy ⊢
          subst hy
          have h1 : 1 ≤ B := by simp [B]
          have h2 : (m - (d' + 1)) * B ≤ m * B := Nat.mul_le_mul_right B (Nat.sub_le _ _)
          simp only [M]; nlinarith
        | .node r hr ch =>
          simp only [ParseTree.yield_node] at hy hav
          have hin : r.input ∈ N_act := input_mem_activeNTs hr
          have hnot : r.input ∉ bad := hav.1 rfl
          have hmem : r.input ∈ N_act \ bad := Finset.mem_sdiff.mpr ⟨hin, hnot⟩
          have hcard : (N_act \ (bad ∪ {r.input})).card ≤ d' := by
            have hsdiff : N_act \ (bad ∪ {r.input}) = (N_act \ bad).erase r.input := by
              ext z; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
            rw [hsdiff, Finset.card_erase_of_mem hmem]; omega
          have hav_sing : ForestAvoidsYield {r.input} ch.yield ch :=
            forest_avoidsYield_of_min r.input ch.yield (1 + ch.size) ch (by omega)
              (fun t' ht' ↦ hmin.1 t' ht')
          have hav_ch : ForestAvoidsYield (bad ∪ {r.input}) ch.yield ch :=
            forest_avoidsYield_union bad {r.input} ch.yield ch hav.2 hav_sing
          have hforest_bound : ∀ {xs : List (Symbol T G.NT)} (f : ParseForest G xs),
              ForestAllMin f → ForestAvoidsYield (bad ∪ {r.input}) ch.yield f →
              f.yield.length ≤ n →
              (f.yield.length = 0 → f.size ≤ xs.length * (1 + E m)) ∧
              (f.yield.length = n → f.yield = ch.yield →
                f.size + (m - d') * B ≤ xs.length * (1 + E m) + M * (2 * n - 1) ∨
                f.size ≤ xs.length * (1 + E m) + M * (2 * n - 2)) ∧
              (1 ≤ f.yield.length → f.yield.length < n →
                f.size ≤ xs.length * (1 + E m) + M * (2 * f.yield.length - 1)) := by
            intro xs; induction xs with
            | nil =>
              intro f _ _ _
              match f with
              | .nil =>
                refine ⟨fun _ ↦ by simp,
                  fun h0 _ ↦ by simp at h0; omega,
                  fun h1 _ ↦ by simp at h1⟩
            | cons s rest ihxs =>
              intro f hfmin hfav hlen
              match f with
              | .cons h tl =>
                have hyl : (ParseForest.cons h tl).yield.length =
                    h.yield.length + tl.yield.length := by
                  simp [ParseForest.yield_cons]
                rcases ihxs tl hfmin.2 hfav.2 (by omega) with ⟨htl0, htl_eq, htl_lt⟩
                refine ⟨fun h0 ↦ ?_, fun heqn hyeq ↦ ?_, fun hge1 hlt ↦ ?_⟩
                · have hh0 : h.yield = [] := List.eq_nil_of_length_eq_zero (by omega)
                  have hs_h : h.size ≤ E m := hempty_any h hfmin.1 hh0
                  have hs_tl : tl.size ≤ rest.length * (1 + E m) := htl0 (by omega)
                  simp only [ParseForest.size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                  omega
                · by_cases hh0 : h.yield.length = 0
                  · have hhnil : h.yield = [] := List.eq_nil_of_length_eq_zero hh0
                    have hs_h : h.size ≤ E m := hempty_any h hfmin.1 hhnil
                    have htly : tl.yield = ch.yield := by
                      simpa [ParseForest.yield_cons, hhnil] using hyeq
                    rcases htl_eq (by omega) htly with hcase1 | hcase2
                    · left
                      simp only [ParseForest.size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                      omega
                    · right
                      simp only [ParseForest.size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                      omega
                  · by_cases htl0' : tl.yield.length = 0
                    · have htlnil : tl.yield = [] := List.eq_nil_of_length_eq_zero htl0'
                      have hhy : h.yield = ch.yield := by
                        simpa [ParseForest.yield_cons, htlnil] using hyeq
                      have hav_h : TreeAvoidsYield (bad ∪ {r.input}) h.yield h := by
                        rw [hhy]; exact hfav.1
                      have hh_b := ihd (bad ∪ {r.input}) hcard (by omega) h hfmin.1 (by omega) hav_h
                      have hs_tl := htl0 htl0'
                      left
                      simp only [ParseForest.size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                      omega
                    · right
                      have hh_lt : h.yield.length < n := by omega
                      have htl_lt' : tl.yield.length < n := by omega
                      have hh_b := ihn h.yield.length hh_lt (by omega) m ∅ (by simp [m]) le_rfl h
                        hfmin.1 rfl (tree_avoidsYield_empty h.yield h)
                      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hh_b
                      have htl_b := htl_lt (by omega) htl_lt'
                      simp only [ParseForest.size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                      have harith : (2 * h.yield.length - 1) + (2 * tl.yield.length - 1) =
                          2 * n - 2 := by omega
                      have hmul_sum : M * (2 * h.yield.length - 1) + M * (2 * tl.yield.length - 1) =
                          M * (2 * n - 2) := by rw [← Nat.mul_add, harith]
                      nlinarith
                · by_cases hh0 : h.yield.length = 0
                  · have hhnil : h.yield = [] := List.eq_nil_of_length_eq_zero hh0
                    have hs_h : h.size ≤ E m := hempty_any h hfmin.1 hhnil
                    have htl_b := htl_lt (by omega) (by omega)
                    simp only [ParseForest.size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                    have : tl.yield.length = (ParseForest.cons h tl).yield.length := by omega
                    rw [this] at htl_b; omega
                  · by_cases htl0' : tl.yield.length = 0
                    · have hh_b := ihn h.yield.length (by omega) (by omega) m ∅ (by simp [m])
                        le_rfl h hfmin.1 rfl (tree_avoidsYield_empty h.yield h)
                      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hh_b
                      have hs_tl := htl0 htl0'
                      simp only [ParseForest.size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                      have : h.yield.length = (ParseForest.cons h tl).yield.length := by omega
                      rw [this] at hh_b; omega
                    · have hh_b := ihn h.yield.length (by omega) (by omega) m ∅ (by simp [m])
                        le_rfl h hfmin.1 rfl (tree_avoidsYield_empty h.yield h)
                      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hh_b
                      have htl_b := htl_lt (by omega) (by omega)
                      simp only [ParseForest.size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                      have hle2 : (2 * h.yield.length - 1) + (2 * tl.yield.length - 1) ≤
                          2 * (ParseForest.cons h tl).yield.length - 1 := by omega
                      have hmul_le := Nat.mul_le_mul_left M hle2
                      rw [Nat.mul_add] at hmul_le
                      nlinarith
          have hch_len : r.output.length ≤ R := Finset.le_sup (f := fun r ↦ r.output.length) hr
          have hB_ge : 1 + r.output.length * (1 + E m) ≤ B := by
            have := Nat.mul_le_mul_right (1 + E m) hch_len
            have := Nat.mul_le_mul_left R (show 1 + E m ≤ 2 + E m by omega)
            simp only [B]; omega
          rcases (hforest_bound ch hmin.2 hav_ch (le_of_eq hy)).2.1
            hy rfl with h1 | h2
          · simp only [ParseTree.size_node]
            have hsub : m - d' = (m - (d' + 1)) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul] at h1
            omega
          · simp only [ParseTree.size_node]
            have hsub : (m - (d' + 1)) * B ≤ m * B := Nat.mul_le_mul_right B (Nat.sub_le _ _)
            have hM_diff : M * (2 * n - 2) + B + m * B = M * (2 * n - 1) := by
              calc M * (2 * n - 2) + B + m * B
                  = M * (2 * n - 2) + (m + 1) * B := by
                    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm B (m * B)]
                _ = M * (2 * n - 2) + M * 1 := by simp only [M, Nat.mul_one]
                _ = M * (2 * n - 2 + 1) := (Nat.mul_add M (2 * n - 2) 1).symm
                _ = M * (2 * n - 1) := by congr 1; omega
            omega
  rw [isBigO_iff]
  refine ⟨2 * M + 1, by omega, 1, le_rfl, fun n hn ↦ ?_⟩
  rw [dnregGrammar_le_iff]
  intro w hlen hne
  by_cases hw : w ∈ G.language
  · rcases derives_iff_exists_cfgDeriv.mp hw with ⟨k, hd⟩
    rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, hy, _⟩
    rcases (exists_treeAllMin t.size).1 _ t le_rfl with ⟨t₀, hy₀, _, hmin₀⟩
    have hwy : t₀.yield = w := hy₀.trans hy
    have hsz := hmain n hn m ∅ (by simp [m]) le_rfl t₀ hmin₀ (by rw [hwy, hlen])
      (tree_avoidsYield_empty t₀.yield t₀)
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hsz
    have hdn : dnregWord G w ≤ t₀.nonregCount :=
      dnregWord_le_of_deriv G (hwy ▸ t₀.toCFGDeriv)
    have hcnt : t₀.nonregCount ≤ t₀.size := parseTree_nonregCount_le_size t₀
    have h2n : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    have hmul : M * (2 * n - 1) ≤ M * (2 * n) := Nat.mul_le_mul_left M h2n
    simp only [id_eq]
    nlinarith
  · rw [dnregWord_eq_zero_of_not_mem G hw]; exact Nat.zero_le _

/-- **Theorem (`main.tex:242-244`)**: `CF ⊆ DNREG(n)` — every context-free language over a finite
alphabet is at most linearly non-regular. -/
theorem isContextFree_subset_dnreg_id {T : Type*} [Finite T] :
    { L : Language T | L.IsContextFree } ⊆ DNREG (T := T) id := by
  rintro L ⟨G, rfl⟩
  rw [mem_dnreg_iff]
  exact ⟨G, rfl, dnregGrammar_isBigO_id G⟩

end Papers.arxiv_2309_02749
