module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Truthe, "Merging two Hierarchies of
   Internal Contextual Grammars with Subregular Selection", arXiv:2309.08724,
   https://arxiv.org/abs/2309.08724, DOI: https://doi.org/10.4204/EPTCS.388.12. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08724.Defs
public import PaperLib.Computability.Automata.Subregular.Separations

/-!
# Circular and Power-Separating `cIC(F)` Separation Witnesses

This module establishes the strict separation witnesses `cIC(CIRC) \ cIC(COMM)` and
`cIC(PS) \ (cIC(NC) ∪ cIC(SUF))` needed for Figures 2 and 3 (`\label{ic-fig-sep}`, **Theorem
3.15** `\label{th-ec-comp}`) of `arXiv:2309.08724`.
-/

public section

open scoped Computability List
open PaperLib

namespace Papers.arxiv_2309_08724

/-! ## 5. `cIC(CIRC) \ cIC(COMM)` -/

/-- Five-letter alphabet `{a0, a1, a2, c, d}` for `cIC(CIRC) \ cIC(COMM)`. -/
inductive AlphaCirc : Type
  | a0 | a1 | a2 | c | d
deriving DecidableEq, Repr

namespace AlphaCirc

instance instFintype : Fintype AlphaCirc where
  elems := {.a0, .a1, .a2, .c, .d}
  complete x := by cases x <;> simp

end AlphaCirc

/-- Witness showing `¬ cIC(CIRC) ⊆ cIC(COMM)`. -/
theorem not_cIC_circ_subset_cIC_comm : ¬ cIC .circ ⊆ cIC .comm := by
  intro hsub
  let U : Finset AlphaCirc := {.a0, .a1, .a2}
  let s0 : { x : AlphaCirc // x ∈ U } := ⟨.a0, by simp [U]⟩
  let s1 : { x : AlphaCirc // x ∈ U } := ⟨.a1, by simp [U]⟩
  let s2 : { x : AlphaCirc // x ∈ U } := ⟨.a2, by simp [U]⟩
  let S_even : Language { x : AlphaCirc // x ∈ U } :=
    ({[s0, s1, s2], [s1, s2, s0], [s2, s0, s1]} : Set _)
  let S_odd : Language { x : AlphaCirc // x ∈ U } :=
    ({[s0, s2, s1], [s2, s1, s0], [s1, s0, s2]} : Set _)
  have hS_even_fin : (S_even : Set _).Finite :=
    ((Set.finite_singleton [s2, s0, s1]).insert [s1, s2, s0]).insert [s0, s1, s2]
  have hS_odd_fin : (S_odd : Set _).Finite :=
    ((Set.finite_singleton [s1, s0, s2]).insert [s2, s1, s0]).insert [s0, s2, s1]
  have hcirc3 : ∀ (x y z_el : { x : AlphaCirc // x ∈ U }),
      Language.IsCircular ({[x, y, z_el], [y, z_el, x], [z_el, x, y]} :
        Language { x : AlphaCirc // x ∈ U }) := by
    intro x y z_el u v huv
    change u ++ v = [x, y, z_el] ∨ u ++ v = [y, z_el, x] ∨ u ++ v = [z_el, x, y] at huv
    change v ++ u = [x, y, z_el] ∨ v ++ u = [y, z_el, x] ∨ v ++ u = [z_el, x, y]
    rcases huv with h | h | h <;>
      (rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
        first | (cases h; simp) |
          (have hl := congrArg List.length h; simp at hl))
  let G : ContextualGrammar AlphaCirc .circ :=
    { pairs :=
        [ { subalphabet := U, selLang := S_even,
            sel_mem := ⟨(Language.HasRightLinearVarBound.of_finite hS_even_fin).isRegular,
              hcirc3 s0 s1 s2⟩,
            contexts := {([.c], [.d])},
            contexts_nonempty :=
              fun _ h ↦ by rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) },
          { subalphabet := U, selLang := S_odd,
            sel_mem := ⟨(Language.HasRightLinearVarBound.of_finite hS_odd_fin).isRegular,
              hcirc3 s0 s2 s1⟩,
            contexts := {([.c], [.d, .d])},
            contexts_nonempty :=
              fun _ h ↦ by rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) } ]
      axioms := {[.a0, .a1, .a2], [.a0, .a2, .a1]} }
  let proj (w : List AlphaCirc) : List AlphaCirc :=
    w.filter fun x ↦ x == .a0 || x == .a1 || x == .a2
  have hproj_app : ∀ u v, proj (u ++ v) = proj u ++ proj v := fun u v ↦
    List.filter_append _ _
  -- Invariant on `G.internalLanguage`:
  have hinv : ∀ z ∈ G.internalLanguage,
      (proj z = [.a0, .a1, .a2] ∧ z.count .d = z.count .c) ∨
      (proj z = [.a0, .a2, .a1] ∧ z.count .d = 2 * z.count .c) := by
    rintro z ⟨x, hx, hder⟩
    have hx_inv : (proj x = [.a0, .a1, .a2] ∧ x.count .d = x.count .c) ∨
        (proj x = [.a0, .a2, .a1] ∧ x.count .d = 2 * x.count .c) := by
      simp only [G, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    clear hx
    induction hder with
    | refl => exact hx_inv
    | @tail w y _ hstep ih =>
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, ⟨u, hu, rfl⟩, rfl⟩ := hstep
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hsp
      have hproj_same : ∀ c_ctx d_ctx : List AlphaCirc,
          proj c_ctx = [] → proj d_ctx = [] →
          proj (x₁ ++ c_ctx ++ u.map Subtype.val ++ d_ctx ++ x₃) =
            proj (x₁ ++ u.map Subtype.val ++ x₃) := by
        intro c_ctx d_ctx hc hd
        simp [hproj_app, hc, hd]
      rcases hsp with rfl | rfl
      · simp only [Finset.mem_singleton] at huv; subst huv
        have hp_y := hproj_same [.c] [.d] rfl rfl
        have hucd : (u.map Subtype.val).count AlphaCirc.c = 0 ∧
            (u.map Subtype.val).count AlphaCirc.d = 0 := by
          rcases hu with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
        have hu_proj : proj (u.map Subtype.val) = [.a0, .a1, .a2] ∨
            proj (u.map Subtype.val) = [.a1, .a2, .a0] ∨
            proj (u.map Subtype.val) = [.a2, .a0, .a1] := by
          rcases hu with rfl | rfl | rfl <;> simp [proj, s0, s1, s2]
        rcases ih with ⟨hpw, hcnt⟩ | ⟨hpw, _⟩
        · refine Or.inl ⟨hp_y.trans hpw, ?_⟩
          have hcd1 : [AlphaCirc.c].count .c = 1 ∧ [AlphaCirc.c].count .d = 0 ∧
              [AlphaCirc.d].count .c = 0 ∧ [AlphaCirc.d].count .d = 1 := ⟨rfl, rfl, rfl, rfl⟩
          simp only [List.count_append, hucd.1, hucd.2, hcd1.1, hcd1.2.1,
            hcd1.2.2.1, hcd1.2.2.2] at hcnt ⊢
          omega
        · exfalso
          have hsub_p : proj (u.map Subtype.val) <+ [.a0, .a2, .a1] := by
            rw [← hpw, hproj_app, hproj_app]
            exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
          rcases hu_proj with h1 | h1 | h1 <;>
            (rw [h1] at hsub_p; cases List.Sublist.eq_of_length hsub_p rfl)
      · simp only [Finset.mem_singleton] at huv; subst huv
        have hp_y := hproj_same [.c] [.d, .d] rfl rfl
        have hucd : (u.map Subtype.val).count AlphaCirc.c = 0 ∧
            (u.map Subtype.val).count AlphaCirc.d = 0 := by
          rcases hu with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
        have hu_proj : proj (u.map Subtype.val) = [.a0, .a2, .a1] ∨
            proj (u.map Subtype.val) = [.a2, .a1, .a0] ∨
            proj (u.map Subtype.val) = [.a1, .a0, .a2] := by
          rcases hu with rfl | rfl | rfl <;> simp [proj, s0, s1, s2]
        rcases ih with ⟨hpw, _⟩ | ⟨hpw, hcnt⟩
        · exfalso
          have hsub_p : proj (u.map Subtype.val) <+ [.a0, .a1, .a2] := by
            rw [← hpw, hproj_app, hproj_app]
            exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
          rcases hu_proj with h1 | h1 | h1 <;>
            (rw [h1] at hsub_p; cases List.Sublist.eq_of_length hsub_p rfl)
        · refine Or.inr ⟨hp_y.trans hpw, ?_⟩
          have hcd2 : [AlphaCirc.c].count .c = 1 ∧ [AlphaCirc.c].count .d = 0 ∧
              [AlphaCirc.d, .d].count .c = 0 ∧ [AlphaCirc.d, .d].count .d = 2 :=
            ⟨rfl, rfl, rfl, rfl⟩
          simp only [List.count_append, hucd.1, hucd.2, hcd2.1, hcd2.2.1,
            hcd2.2.2.1, hcd2.2.2.2] at hcnt ⊢
          omega
  -- Forward generation for `c^m [a0, a1, a2] d^m` and `c^m [a0, a2, a1] d^{2m}`!
  have hgen_even : ∀ m : ℕ,
      List.replicate m .c ++ [.a0, .a1, .a2] ++ List.replicate m .d ∈ G.internalLanguage := by
    intro m; induction m with
    | zero => exact G.axiom_mem_internalLanguage (by simp [G])
    | succ m ih =>
      refine G.step_mem_internalLanguage ih
        ⟨G.pairs[0]'(by simp [G]), by simp [G], List.replicate m .c, [.a0, .a1, .a2],
          List.replicate m .d, ([.c], [.d]), by simp [G], by simp [List.append_assoc],
          ⟨[s0, s1, s2], Or.inl rfl, rfl⟩, ?_⟩
      dsimp only
      rw [List.replicate_succ', List.replicate_succ]
      simp [List.append_assoc]
  have hgen_odd : ∀ m : ℕ,
      List.replicate m .c ++ [.a0, .a2, .a1] ++ List.replicate (2 * m) .d ∈
        G.internalLanguage := by
    intro m; induction m with
    | zero => exact G.axiom_mem_internalLanguage (by simp [G])
    | succ m ih =>
      refine G.step_mem_internalLanguage ih
        ⟨G.pairs[1]'(by simp [G]), by simp [G], List.replicate m .c, [.a0, .a2, .a1],
          List.replicate (2 * m) .d, ([.c], [.d, .d]), by simp [G],
          by simp [List.append_assoc], ⟨[s0, s2, s1], Or.inl rfl, rfl⟩, ?_⟩
      dsimp only
      rw [List.replicate_succ', show 2 * (m + 1) = 2 + 2 * m from by omega,
        List.replicate_add]
      simp [List.append_assoc]
  -- Assume `G.internalLanguage ∈ cIC .comm`:
  obtain ⟨G', hG'⟩ := hsub AlphaCirc G.internalLanguage ⟨G, rfl⟩
  let K : ℕ := G'.maxAxiomLen + G'.maxContextLen + 2
  let z : List AlphaCirc := List.replicate K .c ++ [.a0, .a1, .a2] ++ List.replicate K .d
  have hz_mem : z ∈ G'.internalLanguage := hG'.symm ▸ hgen_even K
  have hz_not_ax : z ∉ G'.axioms := fun hax ↦ by
    have := G'.length_le_maxAxiomLen hax
    simp only [z, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at this; omega
  obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, ⟨u, v⟩, huv, rfl, hx₂, hz_eq⟩ :=
    G'.exists_prev_of_mem_internalLanguage hz_mem hz_not_ax
  have hw'_G : x₁ ++ x₂ ++ x₃ ∈ G.internalLanguage := hG' ▸ hw'_mem
  -- `proj w'` has length 3 (`proj z` has length 3), so `proj u = []` and `proj v = []`,
  -- hence `proj w' = proj z = [.a0, .a1, .a2]` and `w'.count .d = w'.count .c`!
  have hw'_proj_len : (proj (x₁ ++ x₂ ++ x₃)).length = 3 := by
    rcases hinv _ hw'_G with ⟨hp, _⟩ | ⟨hp, _⟩ <;> (rw [hp]; rfl)
  have hz_proj : proj z = [.a0, .a1, .a2] := by
    have hc0 : proj (List.replicate K AlphaCirc.c) = [] := by
      rw [List.filter_eq_nil_iff]; intro _ hm; rw [(List.mem_replicate.mp hm).2]; decide
    have hd0 : proj (List.replicate K AlphaCirc.d) = [] := by
      rw [List.filter_eq_nil_iff]; intro _ hm; rw [(List.mem_replicate.mp hm).2]; decide
    simp [z, hproj_app, hc0, hd0, proj]
  have huv_proj : proj u = [] ∧ proj v = [] := by
    have hplen := congrArg (fun l ↦ (proj l).length) hz_eq
    have hzl3 : (proj z).length = 3 := by rw [hz_proj]; rfl
    rw [hzl3] at hplen
    simp only [hproj_app, List.length_append] at hplen hw'_proj_len
    exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
  have hw'_proj : proj (x₁ ++ x₂ ++ x₃) = [.a0, .a1, .a2] := by
    have hp := congrArg proj hz_eq
    rw [hz_proj] at hp
    simpa [hproj_app, huv_proj.1, huv_proj.2] using hp.symm
  have hw'_dc : (x₁ ++ x₂ ++ x₃).count AlphaCirc.d = (x₁ ++ x₂ ++ x₃).count AlphaCirc.c := by
    rcases hinv _ hw'_G with ⟨_, hcnt⟩ | ⟨hp, _⟩
    · exact hcnt
    · rw [hw'_proj] at hp; cases hp
  have huv_cd : 1 ≤ u.count .c + v.count .c ∧
      u.count .c + v.count .c = u.count .d + v.count .d := by
    have hsc : z.count .c = (x₁ ++ x₂ ++ x₃).count AlphaCirc.c + u.count .c + v.count .c := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hsd : z.count .d = (x₁ ++ x₂ ++ x₃).count AlphaCirc.d + u.count .d + v.count .d := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hzc : z.count .c = K := by simp [z, List.count_append, List.count_replicate]
    have hzd : z.count .d = K := by simp [z, List.count_append, List.count_replicate]
    have hu_cd_only : u.length = u.count .c + u.count .d := by
      have h0 : ∀ a ∈ u, a = .c ∨ a = .d := fun a ha ↦ by
        have hnil := List.filter_eq_nil_iff.mp huv_proj.1 a ha
        cases a <;> simp at hnil ⊢
      clear * - h0
      induction u with
      | nil => rfl
      | cons a us ih =>
        rcases h0 a List.mem_cons_self with rfl | rfl <;>
          (simp [ih fun b hb ↦ h0 b (List.mem_cons_of_mem _ hb)]; omega)
    have hv_cd_only : v.length = v.count .c + v.count .d := by
      have h0 : ∀ a ∈ v, a = .c ∨ a = .d := fun a ha ↦ by
        have hnil := List.filter_eq_nil_iff.mp huv_proj.2 a ha
        cases a <;> simp at hnil ⊢
      clear * - h0
      induction v with
      | nil => rfl
      | cons a vs ih =>
        rcases h0 a List.mem_cons_self with rfl | rfl <;>
          (simp [ih fun b hb ↦ h0 b (List.mem_cons_of_mem _ hb)]; omega)
    have hpq : 1 ≤ u.length + v.length := by
      rcases sp.contexts_nonempty (u, v) huv with h | h
      · exact Nat.le_trans (List.length_pos_iff.mpr h) (Nat.le_add_right _ _)
      · exact Nat.le_trans (List.length_pos_iff.mpr h) (Nat.le_add_left _ _)
    omega
  -- Since all `.c`s in `z` sit at `< K`, `[.a0, .a1, .a2]` sits at `[K, K + 3)`, and all `.d`s sit
  -- at `≥ K + 3`, `(x₁ ++ u).length ≤ K` and `(x₁ ++ u ++ x₂).length ≥ K + 3`, so
  -- `x₂ = c^r ++ [.a0, .a1, .a2] ++ d^s`!
  have hx₁u_le : (x₁ ++ u).length ≤ K := by
    by_contra hgt
    -- If `(x₁ ++ u).length ≥ K + 1`:
    -- If `x₁.length ≥ K`, then `u ++ v` sits at `≥ K` where `z` has NO `.c`s, contradicting `u.c +
    -- v.c ≥ 1`!
    -- If `x₁.length ≤ K < (x₁ ++ u).length`, then `z[K] = .a0 ∈ u`, contradicting `proj u = []`!
    by_cases hx₁_ge : K ≤ x₁.length
    · have hd := congrArg (List.drop K) hz_eq
      have hlhs : z.drop K = [.a0, .a1, .a2] ++ List.replicate K .d := by
        simp only [z, List.append_assoc]; rw [List.drop_left' (by simp)]
      have hc_in : 1 ≤ (z.drop K).count AlphaCirc.c := by
        rw [hd, List.append_assoc, List.append_assoc, List.append_assoc,
          List.drop_append_of_le_length hx₁_ge]
        simp only [List.count_append]; omega
      rw [hlhs] at hc_in; simp [List.count_replicate] at hc_in
    · have hget := congrArg (fun l : List AlphaCirc ↦ l[K]?) hz_eq
      have hlhs : z[K]? = some .a0 := by
        rw [show z = List.replicate K .c ++ ([.a0, .a1, .a2] ++ List.replicate K .d) from
              by simp [z, List.append_assoc],
          List.getElem?_append_right (by simp),
          show K - (List.replicate K AlphaCirc.c).length = 0 from by simp]; rfl
      have hu_mem : (x₁ ++ u ++ x₂ ++ v ++ x₃)[K]? ∈ u.map some := by
        rw [List.append_assoc (x₁ ++ u), List.append_assoc (x₁ ++ u),
          List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]
        have hlt_u : K - x₁.length < u.length := by simp at hgt; omega
        rw [List.getElem?_eq_getElem hlt_u]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt_u, rfl⟩
      rw [← hget, hlhs] at hu_mem
      have ha0_u : AlphaCirc.a0 ∈ u := by simpa using hu_mem
      have hbad := List.filter_eq_nil_iff.mp huv_proj.1 .a0 ha0_u
      simp at hbad
  have hx₁ux₂_ge : K + 3 ≤ (x₁ ++ u ++ x₂).length := by
    by_contra hlt
    -- Symmetrically, if `(x₁ ++ u ++ x₂).length ≤ K + 2`:
    -- Either `(x₁ ++ u ++ x₂ ++ v).length ≤ K + 3`, so `u` and `v` sit inside `z.take (K + 3)`
    -- which
    -- has NO `.d`s (`u.d + v.d ≥ 1` contradiction!), OR `(x₁ ++ u ++ x₂).length ≤ K + 2` and
    -- `(x₁ ++ u ++ x₂ ++ v).length > K + 2`, so `z[K + 2] = .a2 ∈ v` (`proj v = []`
    -- contradiction!)!
    by_cases hp_le : (x₁ ++ u ++ x₂ ++ v).length ≤ K + 3
    · have ht := congrArg (List.take (K + 3)) hz_eq
      have hlhs : z.take (K + 3) = List.replicate K .c ++ [.a0, .a1, .a2] := by
        rw [show z = (List.replicate K .c ++ [.a0, .a1, .a2]) ++ List.replicate K .d from
              by simp [z, List.append_assoc],
          List.take_left' (by simp)]
      have hd_in : 1 ≤ (z.take (K + 3)).count AlphaCirc.d := by
        rw [ht, List.take_append, List.take_of_length_le hp_le]
        simp only [List.count_append]; omega
      rw [hlhs] at hd_in; simp at hd_in
    · have hget := congrArg (fun l : List AlphaCirc ↦ l[K + 2]?) hz_eq
      have hlhs : z[K + 2]? = some .a2 := by
        rw [show z = List.replicate K .c ++ ([.a0, .a1, .a2] ++ List.replicate K .d) from
              by simp [z, List.append_assoc],
          List.getElem?_append_right (by simp),
          show K + 2 - (List.replicate K AlphaCirc.c).length = 2 from by simp]; rfl
      have hv_mem : (x₁ ++ u ++ x₂ ++ v ++ x₃)[K + 2]? ∈ v.map some := by
        rw [List.append_assoc (x₁ ++ u ++ x₂),
          List.getElem?_append_right (by omega),
          List.getElem?_append_left (by simp only [List.length_append] at hlt hp_le ⊢; omega)]
        have hlt_v : K + 2 - (x₁ ++ u ++ x₂).length < v.length := by
          simp only [List.length_append] at hlt hp_le ⊢; omega
        rw [List.getElem?_eq_getElem hlt_v]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt_v, rfl⟩
      rw [← hget, hlhs] at hv_mem
      have ha2_v : AlphaCirc.a2 ∈ v := by simpa using hv_mem
      have hbad := List.filter_eq_nil_iff.mp huv_proj.2 .a2 ha2_v
      simp at hbad
  -- Extract `x₂ = c^r ++ [.a0, .a1, .a2] ++ d^s` via slice of `z`:
  let r := K - (x₁ ++ u).length
  let s := (x₁ ++ u ++ x₂).length - (K + 3)
  have hx₂_eq : x₂ = List.replicate r .c ++ [.a0, .a1, .a2] ++ List.replicate s .d := by
    have h1 : x₂ = (z.drop (x₁ ++ u).length).take x₂.length := by
      rw [hz_eq, show x₁ ++ u ++ x₂ ++ v ++ x₃ = (x₁ ++ u) ++ (x₂ ++ (v ++ x₃)) from
            by simp [List.append_assoc],
        List.drop_left, List.take_left]
    rw [h1]
    have hz_split : z = List.replicate (x₁ ++ u).length .c ++
        (List.replicate r .c ++ [.a0, .a1, .a2] ++ List.replicate s .d) ++
        List.replicate (K - s) .d := by
      have hs_le : s ≤ K := by
        have hlen := congrArg List.length hz_eq
        simp only [z, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at hlen hx₁ux₂_ge ⊢
        dsimp only [s]; simp only [List.length_append]; omega
      have hcr : List.replicate (x₁ ++ u).length AlphaCirc.c ++ List.replicate r .c =
          List.replicate K .c := by
        rw [← List.replicate_add, show (x₁ ++ u).length + r = K from by omega]
      have hds : List.replicate s AlphaCirc.d ++ List.replicate (K - s) .d =
          List.replicate K .d := by
        rw [← List.replicate_add, show s + (K - s) = K from by omega]
      dsimp only [z]
      rw [← hcr, ← hds]
      simp only [List.append_assoc]
    rw [hz_split, List.append_assoc, List.drop_left' (by simp), List.take_left' ?_]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    dsimp only [r, s]
    simp only [List.length_append] at hx₁u_le hx₁ux₂_ge ⊢
    omega
  -- Permute `x₂` to `x₂' := c^r ++ [.a0, .a2, .a1] ++ d^s ∈ sp.liftLang`!
  let x₂' := List.replicate r AlphaCirc.c ++ [.a0, .a2, .a1] ++ List.replicate s .d
  have hx₂'_lift : x₂' ∈ sp.liftLang := by
    have hall : ∀ a ∈ x₂, a ∈ sp.subalphabet := sp.subset_subalphabet_of_mem_liftLang hx₂
    let u_c : List { a // a ∈ sp.subalphabet } :=
      (List.replicate r AlphaCirc.c).attach.map fun x ↦
        ⟨x.1, hall x.1 (by rw [hx₂_eq]; exact List.mem_append_left _ (List.mem_append_left _ x.2))⟩
    let u_d : List { a // a ∈ sp.subalphabet } :=
      (List.replicate s AlphaCirc.d).attach.map fun x ↦
        ⟨x.1, hall x.1 (by rw [hx₂_eq]; exact List.mem_append_right _ x.2)⟩
    let a0U : { a // a ∈ sp.subalphabet } := ⟨.a0, hall .a0 (by rw [hx₂_eq]; simp)⟩
    let a1U : { a // a ∈ sp.subalphabet } := ⟨.a1, hall .a1 (by rw [hx₂_eq]; simp)⟩
    let a2U : { a // a ∈ sp.subalphabet } := ⟨.a2, hall .a2 (by rw [hx₂_eq]; simp)⟩
    let u_orig := u_c ++ [a0U, a1U, a2U] ++ u_d
    let u_perm := u_c ++ [a0U, a2U, a1U] ++ u_d
    have huc_map : u_c.map Subtype.val = List.replicate r AlphaCirc.c := by
      dsimp only [u_c]; rw [List.map_map]; exact List.attach_map_subtype_val _
    have hud_map : u_d.map Subtype.val = List.replicate s AlphaCirc.d := by
      dsimp only [u_d]; rw [List.map_map]; exact List.attach_map_subtype_val _
    obtain ⟨u₀, hu₀_sel, hu₀_map⟩ := hx₂
    have hu_orig_eq : u_orig = u₀ := by
      apply List.map_injective_iff.mpr Subtype.val_injective
      rw [hu₀_map, hx₂_eq]
      simp only [u_orig, List.map_append, huc_map, hud_map]; rfl
    have hu_orig_sel : u_orig ∈ sp.selLang := hu_orig_eq.symm ▸ hu₀_sel
    have hperm : u_orig ~ u_perm :=
      (List.Perm.append_left u_c
        (List.Perm.cons a0U (List.Perm.swap a2U a1U []))).append_right u_d
    refine ⟨u_perm, sp.sel_mem.2 u_orig u_perm hu_orig_sel hperm, ?_⟩
    simp only [u_perm, List.map_append, huc_map, hud_map]; rfl
  -- Embed `x₂'` inside `w_host = c^{r+s} ++ [.a0, .a2, .a1] ++ d^{2*(r+s)} ∈ G.internalLanguage`!
  let m_host := r + s
  have hw_host := hgen_odd m_host
  let pre_h := List.replicate s AlphaCirc.c
  let post_h := List.replicate (2 * r + s) AlphaCirc.d
  have hw_host_split : List.replicate m_host .c ++ [.a0, .a2, .a1] ++
      List.replicate (2 * m_host) .d = pre_h ++ x₂' ++ post_h := by
    have hc_sp : List.replicate m_host AlphaCirc.c = pre_h ++ List.replicate r .c := by
      simp only [m_host, pre_h, ← List.replicate_add, Nat.add_comm r s]
    have hd_sp : List.replicate (2 * m_host) AlphaCirc.d = List.replicate s .d ++ post_h := by
      simp only [m_host, post_h, ← List.replicate_add]
      congr 1; omega
    rw [hc_sp, hd_sp]; simp [x₂', List.append_assoc]
  have hbad_G : pre_h ++ u ++ x₂' ++ v ++ post_h ∈ G.internalLanguage := by
    rw [← hG']
    exact G'.step_mem_internalLanguage (hG'.symm ▸ hw_host)
      ⟨sp, hsp, pre_h, x₂', post_h, (u, v), huv, hw_host_split, hx₂'_lift, rfl⟩
  have hbad_proj : proj (pre_h ++ u ++ x₂' ++ v ++ post_h) = [.a0, .a2, .a1] := by
    have h1 : proj (pre_h ++ u ++ x₂' ++ v ++ post_h) = proj (pre_h ++ x₂' ++ post_h) := by
      simp [hproj_app, huv_proj.1, huv_proj.2]
    rw [h1, ← hw_host_split]
    have hc0 : proj (List.replicate m_host AlphaCirc.c) = [] := by
      rw [List.filter_eq_nil_iff]; intro _ hm; rw [(List.mem_replicate.mp hm).2]; decide
    have hd0 : proj (List.replicate (2 * m_host) AlphaCirc.d) = [] := by
      rw [List.filter_eq_nil_iff]; intro _ hm; rw [(List.mem_replicate.mp hm).2]; decide
    simp [hproj_app, hc0, hd0, proj]
  rcases hinv _ hbad_G with ⟨hp, _⟩ | ⟨_, hcnt_bad⟩
  · rw [hbad_proj] at hp; cases hp
  · have hcnt_host_c : (pre_h ++ x₂' ++ post_h).count AlphaCirc.c = m_host := by
      rw [← hw_host_split]; simp [List.count_append, List.count_replicate]
    have hcnt_host_d : (pre_h ++ x₂' ++ post_h).count AlphaCirc.d = 2 * m_host := by
      rw [← hw_host_split]; simp [List.count_append, List.count_replicate]
    simp only [List.count_append] at hcnt_bad hcnt_host_c hcnt_host_d
    omega

/-! ## 6. `cIC(PS) \ (cIC(NC) ∪ cIC(SUF))` -/

/-- Six-letter alphabet `{a, b, c, d, e, g}` for `cIC(PS) \ (cIC(NC) ∪ cIC(SUF))`. -/
inductive AlphaPS : Type
  | a | b | c | d | e | g
deriving DecidableEq, Repr

namespace AlphaPS

instance instFintype : Fintype AlphaPS where
  elems := {.a, .b, .c, .d, .e, .g}
  complete x := by cases x <;> simp

end AlphaPS

/-- Witness language in `cIC(PS) \ (cIC(NC) ∪ cIC(SUF))`, establishing both `cIC(NC) ⊂ cIC(PS)`
and `cIC(SUF) ⊂ cIC(PS)`. -/
theorem exists_cIC_ps_not_nc_suf :
    ∃ L : Language AlphaPS,
      (cIC .ps).mem AlphaPS L ∧
      ¬ (cIC .nc).mem AlphaPS L ∧
      ¬ (cIC .suf).mem AlphaPS L := by
  -- `U1 = {.b, .c}` with `S1 = ⊤ * {[.c]}` (combinational, hence in `PS`) on words with one `.c`!
  let U1 : Finset AlphaPS := {.b, .c}
  let c1 : { x : AlphaPS // x ∈ U1 } := ⟨.c, by simp [U1]⟩
  let S1 : Language { x : AlphaPS // x ∈ U1 } :=
    ⊤ * (show Language _ from { w | ∃ x ∈ ({c1} : Set _), w = [x] })
  have hS1_comb : Language.IsCombinational S1 := ⟨{c1}, rfl⟩
  have hS1_ps : LanguageFamily.ps.mem { x : AlphaPS // x ∈ U1 } S1 :=
    ⟨hS1_comb.isRegular, hS1_comb.isDefinite.isOrdered.isNonCounting.isPowerSeparating⟩
  -- `U2 = {.g, .a}` with `S2 = { g a^{2r} | r ≥ 0 }` (isomorphic to `b(aa)^*` over `Bool`, hence in
  -- `PS`!)
  let U2 : Finset AlphaPS := {.g, .a}
  let g2 : { x : AlphaPS // x ∈ U2 } := ⟨.g, by simp [U2]⟩
  let a2 : { x : AlphaPS // x ∈ U2 } := ⟨.a, by simp [U2]⟩
  let S2 : Language { x : AlphaPS // x ∈ U2 } :=
    { u | ∃ r : ℕ, u = g2 :: List.replicate (2 * r) a2 }
  have hS2_ps : LanguageFamily.ps.mem { x : AlphaPS // x ∈ U2 } S2 := by
    let rS2 : RegularExpression { x : AlphaPS // x ∈ U2 } :=
      RegularExpression.char g2 * (RegularExpression.char a2 * RegularExpression.char a2).star
    have hrS2 : rS2.matches' = S2 := by
      ext u
      simp only [rS2, RegularExpression.matches'_mul, RegularExpression.matches'_char,
        RegularExpression.matches'_star, S2]
      constructor
      · intro hu
        obtain ⟨p, hp, q, hq, rfl⟩ := Language.mem_mul.mp hu
        change p = [g2] at hp; subst hp
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hq
        have hpair : ∀ s ∈ S, s = [a2, a2] := fun s hs ↦ by
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Language.mem_mul.mp (hS s hs)
          change u1 = [a2] at hu1; change u2 = [a2] at hu2; subst hu1 hu2; rfl
        suffices ∀ T : List (List { x : AlphaPS // x ∈ U2 }), (∀ s ∈ T, s = [a2, a2]) →
            ∃ r : ℕ, T.flatten = List.replicate (2 * r) a2 by
          obtain ⟨r, hr⟩ := this S hpair
          exact ⟨r, by simp [hr]⟩
        intro T hT; induction T with
        | nil => exact ⟨0, rfl⟩
        | cons s T ih =>
          obtain ⟨r, hr⟩ := ih fun t ht ↦ hT t (List.mem_cons_of_mem _ ht)
          refine ⟨r + 1, ?_⟩
          rw [List.flatten_cons, hT s List.mem_cons_self, hr,
            show 2 * (r + 1) = 2 + 2 * r from by omega, List.replicate_add]; rfl
      · rintro ⟨r, rfl⟩
        refine Language.append_mem_mul (a := [g2]) rfl ?_
        rw [Language.mem_kstar]
        refine ⟨List.replicate r [a2, a2], ?_, fun s hs ↦ ?_⟩
        · induction r with
          | zero => rfl
          | succ r ih =>
            rw [List.replicate_succ (a := [a2, a2]), List.flatten_cons, ← ih,
              show 2 * (r + 1) = 2 + 2 * r from by omega, List.replicate_add]; rfl
        · rw [(List.mem_replicate.mp hs).2]
          exact Language.append_mem_mul (a := [a2]) (b := [a2]) rfl rfl
    refine ⟨hrS2 ▸ Language.IsUnionFree.isRegular ⟨rS2, .comp (.char g2)
      (.star (.comp (.char a2) (.char a2))), rfl⟩, ⟨2, by decide, fun x ↦ ?_⟩⟩
    left
    intro n hn ⟨r, hr⟩
    by_cases hg_in : g2 ∈ x
    · have hc1 : (List.repeatWord x n).count g2 = 1 := by
        rw [hr, List.count_cons_self, List.count_replicate]; simp [g2, a2]
      have hc2 : 1 ≤ x.count g2 := List.count_pos_iff.mpr hg_in
      have hc_rep : ∀ k : ℕ, (List.repeatWord x k).count g2 = k * x.count g2 := by
        intro k; induction k with
        | zero => simp [List.repeatWord_zero]
        | succ k ih =>
          rw [List.repeatWord_succ, List.count_append, ih, Nat.succ_mul, Nat.add_comm]
      rw [hc_rep] at hc1
      have := Nat.mul_le_mul hn hc2; omega
    · have hg_mem : g2 ∈ List.repeatWord x n := by rw [hr]; simp
      exact hg_in ((List.mem_repeatWord_iff (by omega)).mp hg_mem)
  let G : ContextualGrammar AlphaPS .ps :=
    { pairs :=
        [ { subalphabet := U1, selLang := S1, sel_mem := hS1_ps,
            contexts := {([.a, .b], [.a, .b])},
            contexts_nonempty :=
              fun _ h ↦ by rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) },
          { subalphabet := U2, selLang := S2, sel_mem := hS2_ps,
            contexts := {([.d], [.e])},
            contexts_nonempty :=
              fun _ h ↦ by rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) } ]
      axioms := {[.g, .c]} }
  let L := G.internalLanguage
  -- Invariant on `z ∈ L` (direct 6-letter analog of `InvL1`):
  have hinv : ∀ z ∈ L,
      z.count .g = 1 ∧ z.count .d = z.count .e ∧
      (∃ Lz Rz : List AlphaPS,
        z = Lz ++ [.c] ++ Rz ∧ .c ∉ Lz ∧ .c ∉ Rz ∧
        Lz.count .a = Lz.count .b ∧ Rz.count .a = Lz.count .a ∧ Rz.count .b = Lz.count .a) ∧
      (z.count .d = 1 →
        ∃ p q : List AlphaPS, ∃ r : ℕ,
          z = p ++ ([.d, .g] ++ List.replicate (2 * r) .a ++ [.e]) ++ q) := by
    rintro z ⟨x, hx, hder⟩
    simp only [G, Finset.mem_singleton] at hx; subst hx
    induction hder with
    | refl =>
      exact ⟨rfl, rfl, ⟨[.g], [], rfl, by simp, by simp, rfl, rfl, rfl⟩,
        fun h ↦ by simp at h⟩
    | @tail w y _ hstep ih =>
      obtain ⟨hg1, hde, ⟨Lz, Rz, hw_eq, hcL, hcR, habL, haR, hbR⟩, hd1⟩ := ih
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, hx₂, rfl⟩ := hstep
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hsp
      have hwc : (x₁ ++ x₂ ++ x₃).count AlphaPS.c = 1 := by
        rw [hw_eq, List.count_append, List.count_append,
          List.count_eq_zero.mpr hcL, List.count_eq_zero.mpr hcR]; rfl
      rcases hsp with rfl | rfl
      · simp only [Finset.mem_singleton] at huv; subst huv
        obtain ⟨u_sel, hu_sel, rfl⟩ := hx₂
        obtain ⟨p_u, c_u, hc_u, rfl⟩ :=
          (Language.mem_univ_mul_singletons_iff {c1} u_sel).mp hu_sel
        simp only [Set.mem_singleton_iff] at hc_u; subst hc_u
        -- Since `w.count .c = 1` and `p_u` is over `{.b, .c}`, `p_u.map val = replicate m .b`!
        have hp_b : p_u.map Subtype.val = List.replicate p_u.length .b := by
          refine List.eq_replicate_iff.mpr ⟨by simp, fun ch hch ↦ ?_⟩
          obtain ⟨⟨v, hv⟩, hv_mem, rfl⟩ := List.mem_map.mp hch
          simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with hb | rfl
          · exact hb
          · exfalso
            have hc_map : AlphaPS.c ∈ p_u.map Subtype.val :=
              List.mem_map.mpr ⟨⟨AlphaPS.c, hv⟩, hv_mem, rfl⟩
            have := List.count_pos_iff.mpr hc_map
            simp only [List.map_append, List.map_singleton, c1, List.count_append,
              List.count_singleton_self] at this hwc; omega
        let m := p_u.length
        have hx₂_eq : (p_u ++ [c1]).map Subtype.val = List.replicate m .b ++ [.c] := by
          rw [List.map_append, hp_b]; rfl
        rw [hx₂_eq] at hw_eq hwc hg1 hde hd1 ⊢
        have hc_not : AlphaPS.c ∉ x₁ ++ List.replicate m .b := by
          intro hm; have := List.count_pos_iff.mpr hm
          simp only [List.count_append, List.count_singleton_self] at this hwc; omega
        obtain ⟨hLz_eq, hRz_eq⟩ := unique_split_single
          (by simpa [List.append_assoc] using hw_eq) hc_not hcL
        subst hRz_eq
        refine ⟨by simpa [List.count_append, List.count_replicate] using hg1,
          by
            have h1 : [AlphaPS.a, AlphaPS.b].count .d = 0 ∧
                [AlphaPS.a, AlphaPS.b].count .e = 0 := ⟨rfl, rfl⟩
            simp only [List.count_append, h1.1, h1.2] at hde ⊢; omega,
          ⟨x₁ ++ [.a, .b] ++ List.replicate m .b, [.a, .b] ++ x₃,
            by simp [List.append_assoc], ?_, by simp [hcR], ?_, ?_, ?_⟩, ?_⟩
        · intro hm; apply hc_not
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          rcases hm with (h1 | (ha | hb | hf)) | h2
          · exact Or.inl h1
          · cases ha
          · cases hb
          · cases hf
          · exact Or.inr h2
        · have h1 : [AlphaPS.a, AlphaPS.b].count .a = 1 ∧
              [AlphaPS.a, AlphaPS.b].count .b = 1 := ⟨rfl, rfl⟩
          rw [← hLz_eq] at habL
          simp only [List.count_append, List.count_replicate, h1.1, h1.2,
            beq_iff_eq, reduceCtorEq, ↓reduceIte] at habL ⊢
          omega
        · have h1 : [AlphaPS.a, AlphaPS.b].count .a = 1 := rfl
          rw [← hLz_eq] at haR
          simp only [List.count_append, List.count_replicate, h1,
            beq_iff_eq, reduceCtorEq, ↓reduceIte] at haR ⊢
          omega
        · have h1 : [AlphaPS.a, AlphaPS.b].count .a = 1 ∧
              [AlphaPS.a, AlphaPS.b].count .b = 1 := ⟨rfl, rfl⟩
          rw [← hLz_eq] at hbR
          simp only [List.count_append, List.count_replicate, h1.1, h1.2,
            beq_iff_eq, reduceCtorEq, ↓reduceIte] at hbR ⊢
          omega
        · intro hd_y
          have hd_w : (x₁ ++ (List.replicate m AlphaPS.b ++ [AlphaPS.c]) ++ x₃).count
              AlphaPS.d = 1 := by
            have h1 : [AlphaPS.a, AlphaPS.b].count .d = 0 := rfl
            simp only [List.count_append, h1] at hd_y ⊢
            omega
          obtain ⟨p, q, r₀, hwp⟩ := hd1 hd_w
          let X := List.replicate m AlphaPS.b ++ [AlphaPS.c]
          let D := [AlphaPS.d, AlphaPS.g] ++ List.replicate (2 * r₀) AlphaPS.a ++ [AlphaPS.e]
          change x₁ ++ X ++ x₃ = p ++ D ++ q at hwp
          by_cases h1 : p.length + D.length ≤ x₁.length
          · have ht := congrArg (List.take x₁.length) hwp
            rw [List.append_assoc x₁ X x₃, List.take_left, List.take_append,
              List.take_of_length_le (by rw [List.length_append]; exact h1),
              List.length_append] at ht
            rw [ht]
            exact ⟨p, q.take (x₁.length - (p.length + D.length)) ++ [.a, .b] ++ X ++ [.a, .b] ++ x₃,
              r₀, by simp [D, X, List.append_assoc]⟩
          · by_cases h2 : x₁.length + X.length ≤ p.length
            · have ht := congrArg (List.take p.length) hwp.symm
              rw [List.append_assoc p D q, List.take_left, List.take_append,
                List.take_of_length_le (by rw [List.length_append]; exact h2),
                List.length_append] at ht
              have hRz_sp : x₃ = x₃.take (p.length - (x₁.length + X.length)) ++ D ++ q := by
                have hap : p ++ D ++ q =
                    (x₁ ++ X) ++ (x₃.take (p.length - (x₁.length + X.length)) ++ D ++ q) := by
                  conv_lhs => rw [ht]
                  simp only [List.append_assoc]
                exact List.append_cancel_left (hwp.trans hap)
              rw [hRz_sp]
              exact ⟨x₁ ++ [.a, .b] ++ X ++ [.a, .b] ++
                  x₃.take (p.length - (x₁.length + X.length)), q, r₀,
                by simp [D, X, List.append_assoc]⟩
            · exfalso
              have hX_pos : 1 ≤ X.length := by simp [X]
              have hD_pos : 1 ≤ D.length := by simp [D]
              let idx := max x₁.length p.length
              have hidx_eq : idx = max x₁.length p.length := rfl
              have hget := congrArg (fun l : List AlphaPS ↦ l[idx]?) hwp
              have hX_mem : (x₁ ++ X ++ x₃)[idx]? ∈ X.map some := by
                rw [List.append_assoc, List.getElem?_append_right (le_max_left _ _),
                  List.getElem?_append_left (by omega)]
                have hltX : idx - x₁.length < X.length := by omega
                rw [List.getElem?_eq_getElem hltX]
                exact List.mem_map.mpr ⟨_, List.getElem_mem hltX, rfl⟩
              have hD_mem : (p ++ D ++ q)[idx]? ∈ D.map some := by
                rw [List.append_assoc, List.getElem?_append_right (le_max_right _ _),
                  List.getElem?_append_left (by omega)]
                have hltD : idx - p.length < D.length := by omega
                rw [List.getElem?_eq_getElem hltD]
                exact List.mem_map.mpr ⟨_, List.getElem_mem hltD, rfl⟩
              rw [hget] at hX_mem
              obtain ⟨ch, hchX, hsome⟩ := List.mem_map.mp hX_mem
              rw [← hsome] at hD_mem
              have hchD : ch ∈ D := by simpa using hD_mem
              simp only [X, D, List.mem_append, List.mem_replicate, List.mem_cons,
                List.not_mem_nil, or_false] at hchX hchD
              rcases hchX with ⟨_, rfl⟩ | rfl <;>
                rcases hchD with ((hbad | hbad) | ⟨_, hbad⟩) | hbad <;> cases hbad
      · simp only [Finset.mem_singleton] at huv; subst huv
        obtain ⟨u_sel, ⟨r, rfl⟩, rfl⟩ := hx₂
        have hx₂_eq : (g2 :: List.replicate (2 * r) a2).map Subtype.val =
            [.g] ++ List.replicate (2 * r) .a := by
          simp [g2, a2, List.map_replicate]
        rw [hx₂_eq] at hw_eq hwc hg1 hde ⊢
        -- `.c ∉ [.g] ++ replicate (2 * r) .a`, so `.c ∈ x₁` or `.c ∈ x₃`!
        have hc_mem : AlphaPS.c ∈ x₁ ++ ([.g] ++ List.replicate (2 * r) .a) ++ x₃ :=
          List.count_pos_iff.mp (by omega)
        have hc_not_mid : AlphaPS.c ∉ [.g] ++ List.replicate (2 * r) AlphaPS.a := by simp
        have hLzRz' : ∃ Lz' Rz' : List AlphaPS,
            x₁ ++ [.d] ++ ([.g] ++ List.replicate (2 * r) .a) ++ [.e] ++ x₃ =
              Lz' ++ [.c] ++ Rz' ∧ .c ∉ Lz' ∧ .c ∉ Rz' ∧
            Lz'.count .a = Lz'.count .b ∧ Rz'.count .a = Lz'.count .a ∧
            Rz'.count .b = Lz'.count .a := by
          rcases List.mem_append.mp hc_mem with hc12 | hc3
          · have hc1 : AlphaPS.c ∈ x₁ := (List.mem_append.mp hc12).resolve_right hc_not_mid
            obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hc1
            have hnq1 : AlphaPS.c ∉ q₁ := by
              intro hm; have := List.count_pos_iff.mpr hm
              simp only [List.count_append, List.count_cons_self] at this hwc; omega
            have hnrest : AlphaPS.c ∉ q₂ ++ ([.g] ++ List.replicate (2 * r) .a) ++ x₃ := by
              intro hm; have := List.count_pos_iff.mpr hm
              simp only [List.count_append, List.count_cons_self] at this hwc; omega
            obtain ⟨rfl, hRz_eq⟩ := unique_split_single
              (by simpa [List.append_assoc] using hw_eq) hnq1 hcL
            refine ⟨q₁, q₂ ++ [.d] ++ ([.g] ++ List.replicate (2 * r) .a) ++ [.e] ++ x₃,
              by simp [List.append_assoc], hnq1, ?_, habL, ?_, ?_⟩
            · intro hm; apply hnrest
              simp only [List.mem_append, List.mem_singleton] at hm ⊢
              rcases hm with (((h1 | hd) | h2) | he) | h3
              · exact Or.inl (Or.inl h1)
              · cases hd
              · exact Or.inl (Or.inr h2)
              · cases he
              · exact Or.inr h3
            · rw [← haR, ← hRz_eq]; simp [List.count_append]
            · rw [← hbR, ← hRz_eq]; simp [List.count_append, List.count_replicate]
          · obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hc3
            have hnleft : AlphaPS.c ∉ x₁ ++ ([.g] ++ List.replicate (2 * r) .a) ++ q₁ := by
              intro hm; have := List.count_pos_iff.mpr hm
              simp only [List.count_append, List.count_cons_self] at this hwc; omega
            have hnq2 : AlphaPS.c ∉ q₂ := by
              intro hm; have := List.count_pos_iff.mpr hm
              simp only [List.count_append, List.count_cons_self] at this hwc; omega
            obtain ⟨hLz_eq, rfl⟩ := unique_split_single
              (by simpa [List.append_assoc] using hw_eq) hnleft hcL
            refine ⟨x₁ ++ [.d] ++ ([.g] ++ List.replicate (2 * r) .a) ++ [.e] ++ q₁, q₂,
              by simp [List.append_assoc], ?_, hnq2, ?_, ?_, ?_⟩
            · intro hm; apply hnleft
              simp only [List.mem_append, List.mem_singleton] at hm ⊢
              rcases hm with (((h1 | hd) | h2) | he) | h3
              · exact Or.inl (Or.inl h1)
              · cases hd
              · exact Or.inl (Or.inr h2)
              · cases he
              · exact Or.inr h3
            · rw [← hLz_eq] at habL; simp only [List.count_append, List.count_replicate,
                List.count_singleton, beq_iff_eq, reduceCtorEq, ↓reduceIte] at habL ⊢; omega
            · rw [← hLz_eq] at haR; simp only [List.count_append, List.count_replicate,
                List.count_singleton, beq_iff_eq, reduceCtorEq, ↓reduceIte] at haR ⊢; omega
            · rw [← hLz_eq] at hbR; simp only [List.count_append, List.count_replicate,
                List.count_singleton, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hbR ⊢; omega
        refine ⟨by simpa [List.count_append, List.count_replicate] using hg1,
          by simp only [List.count_append, List.count_replicate, List.count_singleton,
            beq_iff_eq, reduceCtorEq, ↓reduceIte] at hde ⊢; omega,
          hLzRz', fun _ ↦ ⟨x₁, x₃, r, by simp [List.append_assoc]⟩⟩
  -- Forward generation of `basePS n := [.g] ++ a^n ++ b^n ++ [.c] ++ (ab)^n ∈ L`!
  let basePS (n : ℕ) : List AlphaPS :=
    [.g] ++ List.replicate n .a ++ List.replicate n .b ++ [.c] ++ List.repeatWord [.a, .b] n
  have hbase_mem : ∀ n : ℕ, basePS n ∈ L := by
    intro n; induction n with
    | zero => exact G.axiom_mem_internalLanguage (by simp [G, basePS])
    | succ n ih =>
      refine G.step_mem_internalLanguage ih
        ⟨G.pairs[0]'(by simp [G]), by simp [G], [.g] ++ List.replicate n .a,
          List.replicate n .b ++ [.c], List.repeatWord [.a, .b] n,
          ([.a, .b], [.a, .b]), by simp [G], by simp [basePS, List.append_assoc], ?_, ?_⟩
      · let ub := List.replicate n (⟨.b, by simp [U1]⟩ : { x : AlphaPS // x ∈ U1 })
        exact ⟨ub ++ [c1], (Language.mem_univ_mul_singletons_iff {c1} _).mpr ⟨ub, c1, rfl, rfl⟩,
          by simp [ub, c1, List.map_replicate]⟩
      · have ha : List.replicate n AlphaPS.a ++ [AlphaPS.a] = List.replicate (n + 1) AlphaPS.a := by
          rw [List.replicate_succ']
        have hb : [AlphaPS.b] ++ List.replicate n AlphaPS.b = List.replicate (n + 1) AlphaPS.b := by
          rw [List.replicate_succ]; rfl
        simp only [basePS, List.repeatWord_succ]
        symm
        calc ([AlphaPS.g] ++ List.replicate n AlphaPS.a) ++ [AlphaPS.a, AlphaPS.b] ++
                (List.replicate n AlphaPS.b ++ [AlphaPS.c]) ++
                [AlphaPS.a, AlphaPS.b] ++ List.repeatWord [AlphaPS.a, AlphaPS.b] n
            = [AlphaPS.g] ++ (List.replicate n AlphaPS.a ++ [AlphaPS.a]) ++
                ([AlphaPS.b] ++ List.replicate n AlphaPS.b) ++ [AlphaPS.c] ++
                ([AlphaPS.a, AlphaPS.b] ++ List.repeatWord [AlphaPS.a, AlphaPS.b] n) := by
              simp [List.append_assoc]
          _ = [AlphaPS.g] ++ List.replicate (n + 1) AlphaPS.a ++
                List.replicate (n + 1) AlphaPS.b ++ [AlphaPS.c] ++
                ([AlphaPS.a, AlphaPS.b] ++ List.repeatWord [AlphaPS.a, AlphaPS.b] n) := by
              rw [ha, hb]
  have heven_mem : ∀ k : ℕ,
      [.d, .g] ++ List.replicate (2 * k) .a ++ [.e] ++ List.replicate (2 * k) .b ++ [.c] ++
        List.repeatWord [.a, .b] (2 * k) ∈ L := fun k ↦ by
    refine G.step_mem_internalLanguage (hbase_mem (2 * k))
      ⟨G.pairs[1]'(by simp [G]), by simp [G], [], [.g] ++ List.replicate (2 * k) .a,
        List.replicate (2 * k) .b ++ [.c] ++ List.repeatWord [.a, .b] (2 * k),
        ([.d], [.e]), by simp [G], by simp [basePS, List.append_assoc],
        ⟨g2 :: List.replicate (2 * k) a2, ⟨k, rfl⟩, by simp [g2, a2, List.map_replicate]⟩,
        by simp [List.append_assoc]⟩
  -- Shared last-step lemma on `w_k = [.d, .g] ++ a^{2k} ++ [.e] ++ b^{2k} ++ [.c] ++ (ab)^{2k}`:
  have hstep_forced : ∀ {F : LanguageFamily} (G' : ContextualGrammar AlphaPS F) (m : ℕ),
      G'.internalLanguage = L → 1 ≤ m →
      let k := max G'.maxAxiomLen G'.maxContextLen + m
      ∃ sp ∈ G'.pairs,
        ([.d], [.e]) ∈ sp.contexts ∧ [.g] ++ List.replicate (2 * k) .a ∈ sp.liftLang := by
    intro F G' m hG' hm_pos k
    let Lw : List AlphaPS :=
      [.d, .g] ++ List.replicate (2 * k) .a ++ [.e] ++ List.replicate (2 * k) .b
    let Rw : List AlphaPS := List.repeatWord [.a, .b] (2 * k)
    let w : List AlphaPS := Lw ++ [.c] ++ Rw
    have hw_mem : w ∈ G'.internalLanguage := by
      rw [hG']; simpa [w, Lw, Rw, List.append_assoc] using heven_mem k
    have hLw_len : Lw.length = 4 * k + 3 := by simp [Lw]; omega
    have hRw_len : Rw.length = 4 * k := by simp [Rw]; omega
    have hw_not_ax : w ∉ G'.axioms := fun hax ↦ by
      have := G'.length_le_maxAxiomLen hax
      have hMa : G'.maxAxiomLen ≤ max G'.maxAxiomLen G'.maxContextLen := le_max_left _ _
      simp only [w, hLw_len, hRw_len, List.length_append, List.length_singleton] at this; omega
    obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, ⟨u, v⟩, huv, rfl, hx₂, hw_eq⟩ :=
      G'.exists_prev_of_mem_internalLanguage hw_mem hw_not_ax
    obtain ⟨hg1, hde', ⟨Lz', Rz', hw'_sp, hcLz', hcRz', habLz', haRz', hbRz'⟩, _⟩ :=
      hinv _ (hG' ▸ hw'_mem)
    have huv_le : u.length + v.length < k := by
      have h1 := G'.context_length_le_maxContextLen hsp huv
      dsimp only at h1
      have h2 : G'.maxContextLen ≤ max G'.maxAxiomLen G'.maxContextLen := le_max_right _ _
      omega
    have huv_pos : 1 ≤ u.length + v.length := by
      rcases sp.contexts_nonempty (u, v) huv with h | h
      · exact Nat.le_trans (List.length_pos_iff.mpr h) (Nat.le_add_right _ _)
      · exact Nat.le_trans (List.length_pos_iff.mpr h) (Nat.le_add_left _ _)
    have hRw_cnt : Rw.count .a = 2 * k ∧ Rw.count .b = 2 * k ∧ Rw.count .c = 0 ∧
        Rw.count .d = 0 ∧ Rw.count .e = 0 ∧ Rw.count .g = 0 := by
      have hgen : ∀ n : ℕ,
          (List.repeatWord [AlphaPS.a, AlphaPS.b] n).count AlphaPS.a = n ∧
          (List.repeatWord [AlphaPS.a, AlphaPS.b] n).count AlphaPS.b = n ∧
          (List.repeatWord [AlphaPS.a, AlphaPS.b] n).count AlphaPS.c = 0 ∧
          (List.repeatWord [AlphaPS.a, AlphaPS.b] n).count AlphaPS.d = 0 ∧
          (List.repeatWord [AlphaPS.a, AlphaPS.b] n).count AlphaPS.e = 0 ∧
          (List.repeatWord [AlphaPS.a, AlphaPS.b] n).count AlphaPS.g = 0 := by
        intro n; induction n with
        | zero => simp [List.repeatWord_zero]
        | succ n ih =>
          obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih
          simp only [List.repeatWord_succ, List.count_append]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [ih1]; omega
          · simp [ih2]; omega
          · simp [ih3]
          · simp [ih4]
          · simp [ih5]
          · simp [ih6]
      exact hgen (2 * k)
    have hLw_cnt : Lw.count .a = 2 * k ∧ Lw.count .b = 2 * k ∧ Lw.count .c = 0 ∧
        Lw.count .d = 1 ∧ Lw.count .e = 1 ∧ Lw.count .g = 1 := by
      simp [Lw, List.count_append, List.count_replicate]
    have hw'_c : (x₁ ++ x₂ ++ x₃).count AlphaPS.c = 1 := by
      rw [hw'_sp, List.count_append, List.count_append,
        List.count_eq_zero.mpr hcLz', List.count_eq_zero.mpr hcRz']; rfl
    have hucg : u.count .c = 0 ∧ v.count .c = 0 ∧ u.count .g = 0 ∧ v.count .g = 0 := by
      have hsc : w.count .c = (x₁ ++ x₂ ++ x₃).count AlphaPS.c + u.count .c + v.count .c := by
        rw [hw_eq]; simp [List.count_append]; omega
      have hsg : w.count .g = (x₁ ++ x₂ ++ x₃).count AlphaPS.g + u.count .g + v.count .g := by
        rw [hw_eq]; simp [List.count_append]; omega
      have hwc : w.count .c = 1 := by
        dsimp only [w]; rw [List.count_append, List.count_append, hLw_cnt.2.2.1, hRw_cnt.2.2.1]; rfl
      have hwg : w.count .g = 1 := by
        simp [w, List.count_append, hLw_cnt.2.2.2.2.2, hRw_cnt.2.2.2.2.2]
      omega
    have hall_len : ∀ l : List AlphaPS,
        l.length = l.count .a + l.count .b + l.count .c +
          l.count .d + l.count .e + l.count .g := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => cases x <;> (simp; omega)
    have hcLw : AlphaPS.c ∉ Lw := List.count_eq_zero.mp hLw_cnt.2.2.1
    have hw_d : w.count .d = 1 := by
      dsimp only [w]
      rw [List.count_append, List.count_append, hLw_cnt.2.2.2.1, hRw_cnt.2.2.2.1]; rfl
    have hw_e : w.count .e = 1 := by
      dsimp only [w]
      rw [List.count_append, List.count_append, hLw_cnt.2.2.2.2.1, hRw_cnt.2.2.2.2.1]; rfl
    have hd_le : (x₁ ++ x₂ ++ x₃).count AlphaPS.d ≤ 1 := by
      have hsd : w.count .d = (x₁ ++ x₂ ++ x₃).count AlphaPS.d + u.count .d + v.count .d := by
        rw [hw_eq]; simp [List.count_append]; omega
      omega
    rcases Nat.eq_zero_or_eq_succ_pred ((x₁ ++ x₂ ++ x₃).count AlphaPS.d) with hd0 | hds
    · -- `w'.count .d = 0`: `x₁ = []`, `u = [.d]`, `v = [.e]`, `x₂ = [.g] ++ a^{2k}`!
      have he0 : (x₁ ++ x₂ ++ x₃).count AlphaPS.e = 0 := hde' ▸ hd0
      have hud_vd : u.count .d + v.count .d = 1 ∧ u.count .e + v.count .e = 1 := by
        have hsd : w.count .d = (x₁ ++ x₂ ++ x₃).count AlphaPS.d + u.count .d + v.count .d := by
          rw [hw_eq]; simp [List.count_append]; omega
        have hse : w.count .e = (x₁ ++ x₂ ++ x₃).count AlphaPS.e + u.count .e + v.count .e := by
          rw [hw_eq]; simp [List.count_append]; omega
        omega
      have hx₁_nil : x₁ = [] := by
        cases x₁ with
        | nil => rfl
        | cons f _ =>
          have hf : f = .d := by
            have := congrArg List.head? hw_eq; simpa [w, Lw] using this.symm
          subst hf; simp [List.count_append] at hd0
      subst hx₁_nil
      have hud1 : u.count .d = 1 := by
        by_contra hne
        have hud0 : u.count .d = 0 := by omega
        have hu_nil : u = [] := by
          cases u with
          | nil => rfl
          | cons f _ =>
            have hf : f = .d := by
              have := congrArg List.head? hw_eq; simpa [w, Lw] using this.symm
            subst hf; simp at hud0
        subst hu_nil
        have hx₂_nil : x₂ = [] := by
          cases x₂ with
          | nil => rfl
          | cons f _ =>
            have hf : f = .d := by
              have := congrArg List.head? hw_eq; simpa [w, Lw] using this.symm
            subst hf; simp [List.count_append] at hd0
        subst hx₂_nil
        -- `w = v ++ x₃` with `.e` at index `2k + 2` and `.e ∉ x₃`, so `v.length ≥ 2k + 3 > k`!
        have he_x₃ : AlphaPS.e ∉ x₃ := fun hm ↦ by
          have := List.count_pos_iff.mpr hm; simp at he0; omega
        have hv_ge : 2 * k + 3 ≤ v.length := by
          by_contra hlt
          have hget := congrArg (fun l : List AlphaPS ↦ l[2 * k + 2]?) hw_eq
          have hlhs : w[2 * k + 2]? = some .e := by
            have hw_sp : w = ([AlphaPS.d, AlphaPS.g] ++ List.replicate (2 * k) AlphaPS.a) ++
                ([AlphaPS.e] ++ List.replicate (2 * k) AlphaPS.b ++ [AlphaPS.c] ++ Rw) := by
              simp [w, Lw, List.append_assoc]
            rw [hw_sp, List.getElem?_append_right (by simp),
              show 2 * k + 2 - ([AlphaPS.d, AlphaPS.g] ++
                List.replicate (2 * k) AlphaPS.a).length = 0 from by simp]
            rfl
          rw [hlhs] at hget
          simp only [List.nil_append] at hget
          rw [List.getElem?_append_right (by omega)] at hget
          have hlt3 : 2 * k + 2 - v.length < x₃.length := by
            have hl := congrArg List.length hw_eq
            simp only [w, hLw_len, hRw_len, List.nil_append, List.length_append,
              List.length_singleton] at hl; omega
          rw [List.getElem?_eq_getElem hlt3] at hget
          exact he_x₃ (Option.some.inj hget.symm ▸ List.getElem_mem hlt3)
        omega
      have hue0 : u.count .e = 0 := by
        by_contra hne
        have he_rest : AlphaPS.e ∉ x₂ ++ v ++ x₃ := fun hm ↦ by
          have hpos := List.count_pos_iff.mpr hm
          simp only [List.nil_append, List.count_append] at he0 hpos; omega
        have hu_ge : 2 * k + 3 ≤ u.length := by
          by_contra hlt
          have hget := congrArg (fun l : List AlphaPS ↦ l[2 * k + 2]?) hw_eq
          have hlhs : w[2 * k + 2]? = some .e := by
            have hw_sp : w = ([AlphaPS.d, AlphaPS.g] ++ List.replicate (2 * k) AlphaPS.a) ++
                ([AlphaPS.e] ++ List.replicate (2 * k) AlphaPS.b ++ [AlphaPS.c] ++ Rw) := by
              simp [w, Lw, List.append_assoc]
            rw [hw_sp, List.getElem?_append_right (by simp),
              show 2 * k + 2 - ([AlphaPS.d, AlphaPS.g] ++
                List.replicate (2 * k) AlphaPS.a).length = 0 from by simp]
            rfl
          have hrw : [] ++ u ++ x₂ ++ v ++ x₃ = u ++ (x₂ ++ v ++ x₃) := by simp [List.append_assoc]
          rw [hlhs, hrw, List.getElem?_append_right (by omega)] at hget
          have hlt_r : 2 * k + 2 - u.length < (x₂ ++ v ++ x₃).length := by
            have hl := congrArg List.length (hw_eq.trans hrw)
            simp only [w, hLw_len, hRw_len, List.length_append, List.length_singleton] at hl ⊢
            omega
          rw [List.getElem?_eq_getElem hlt_r] at hget
          exact he_rest (Option.some.inj hget.symm ▸ List.getElem_mem hlt_r)
        omega
      have hc_in_x₃ : AlphaPS.c ∈ x₃ := by
        have hcx : AlphaPS.c ∈ x₂ ++ x₃ := by
          simp only [List.nil_append] at hw'_c
          exact List.count_pos_iff.mp (by omega)
        rcases List.mem_append.mp hcx with hc2 | hc3
        · exfalso
          obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hc2
          have hnot_c : AlphaPS.c ∉ u ++ q₁ := fun hm ↦ by
            rcases List.mem_append.mp hm with hcu | hcq1
            · exact absurd (List.count_pos_iff.mpr hcu) (by omega)
            · have := List.count_pos_iff.mpr hcq1
              simp only [List.nil_append, List.count_append, List.count_cons_self] at this hw'_c
              omega
          obtain ⟨_, hRw_eq⟩ := unique_split_single
            (l₁ := Lw) (r₁ := Rw) (l₂ := u ++ q₁) (r₂ := q₂ ++ v ++ x₃)
            (by simpa [w, List.append_assoc] using hw_eq) hcLw hnot_c
          have he_v : AlphaPS.e ∈ v := List.count_pos_iff.mp (by omega)
          have he_Rw : AlphaPS.e ∈ Rw := by
            rw [hRw_eq]
            exact List.mem_append_left _ (List.mem_append_right _ he_v)
          exact absurd (List.count_pos_iff.mpr he_Rw) (by rw [hRw_cnt.2.2.2.2.1]; omega)
        · exact hc3
      obtain ⟨p₃, q₃, rfl⟩ := List.append_of_mem hc_in_x₃
      have hnp : AlphaPS.c ∉ x₂ ++ p₃ := fun hm ↦ by
        have := List.count_pos_iff.mpr hm
        simp only [List.nil_append, List.count_append, List.count_cons_self] at this hw'_c; omega
      have hnuvp : AlphaPS.c ∉ u ++ x₂ ++ v ++ p₃ := fun hm ↦ by
        have := List.count_pos_iff.mpr hm
        have h0 : (x₂ ++ p₃).count AlphaPS.c = 0 := List.count_eq_zero.mpr hnp
        simp only [List.count_append] at this h0; omega
      obtain ⟨hLw_eq, hRw_eq⟩ := unique_split_single
        (l₁ := Lw) (r₁ := Rw) (l₂ := u ++ x₂ ++ v ++ p₃) (r₂ := q₃)
        (by simpa [w, List.append_assoc] using hw_eq) hcLw hnuvp
      obtain ⟨hLz'_eq, hRz'_eq⟩ := unique_split_single
        (l₁ := x₂ ++ p₃) (r₁ := q₃) (l₂ := Lz') (r₂ := Rz')
        (by simpa [List.append_assoc] using hw'_sp) hnp hcLz'
      subst hRw_eq hRz'_eq
      have huv_ab : u.count .a = 0 ∧ v.count .a = 0 ∧ u.count .b = 0 ∧ v.count .b = 0 := by
        have ha_s := congrArg (fun l : List AlphaPS ↦ l.count .a) hLw_eq
        have hb_s := congrArg (fun l : List AlphaPS ↦ l.count .b) hLw_eq
        have h1 : (x₂ ++ p₃).count AlphaPS.a = 2 * k := by rw [hLz'_eq, ← haRz', hRw_cnt.1]
        have h2 : (x₂ ++ p₃).count AlphaPS.b = 2 * k := by
          rw [hLz'_eq, ← habLz', ← haRz', hRw_cnt.1]
        simp only [List.count_append] at ha_s hb_s h1 h2
        rw [hLw_cnt.1] at ha_s; rw [hLw_cnt.2.1] at hb_s; omega
      have hu_eq : u = [.d] := by
        have hd_in_u : AlphaPS.d ∈ u := List.count_pos_iff.mp (by omega)
        have hul : u.length = 1 := by have := hall_len u; omega
        rcases u with _ | ⟨x, _ | _⟩
        · simp at hul
        · exact congrArg (· :: []) (List.mem_singleton.mp hd_in_u).symm
        · simp at hul
      have hv_eq : v = [.e] := by
        have he_in_v : AlphaPS.e ∈ v := List.count_pos_iff.mp (by omega)
        have hvl : v.length = 1 := by have := hall_len v; omega
        rcases v with _ | ⟨x, _ | _⟩
        · simp at hvl
        · exact congrArg (· :: []) (List.mem_singleton.mp he_in_v).symm
        · simp at hvl
      subst hu_eq hv_eq
      have htail_d : ([.g] ++ List.replicate (2 * k) .a) ++ [.e] ++ List.replicate (2 * k) .b =
          x₂ ++ [.e] ++ p₃ := by
        simpa [Lw, List.append_assoc] using hLw_eq
      have he_not_x₂ : AlphaPS.e ∉ x₂ := fun hm ↦ by
        have := List.count_pos_iff.mpr hm
        simp only [List.nil_append, List.count_append] at he0; omega
      obtain ⟨hx₂_eq, _⟩ := unique_split_single htail_d (by simp) he_not_x₂
      exact ⟨sp, hsp, huv, hx₂_eq ▸ hx₂⟩
    · -- `w'.count .d = 1`: impossible!
      exfalso
      have hd1_w' : (x₁ ++ x₂ ++ x₃).count AlphaPS.d = 1 := by omega
      have he1_w' : (x₁ ++ x₂ ++ x₃).count AlphaPS.e = 1 := hde' ▸ hd1_w'
      have hud0 : u.count .d = 0 ∧ v.count .d = 0 ∧ u.count .e = 0 ∧ v.count .e = 0 := by
        have hsd : w.count .d = (x₁ ++ x₂ ++ x₃).count AlphaPS.d + u.count .d + v.count .d := by
          rw [hw_eq]; simp [List.count_append]; omega
        have hse : w.count .e = (x₁ ++ x₂ ++ x₃).count AlphaPS.e + u.count .e + v.count .e := by
          rw [hw_eq]; simp [List.count_append]; omega
        omega
      have hc_mem : AlphaPS.c ∈ x₁ ++ x₂ ++ x₃ := List.count_pos_iff.mp (by omega)
      rcases List.mem_append.mp hc_mem with hc12 | hc3
      · rcases List.mem_append.mp hc12 with hc1 | hc2
        · obtain ⟨p₁, q₁, rfl⟩ := List.append_of_mem hc1
          have hnp1 : AlphaPS.c ∉ p₁ := fun hm ↦ by
            have := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at this hw'_c; omega
          obtain ⟨hLw_eq, _⟩ := unique_split_single
            (l₁ := Lw) (r₁ := Rw) (l₂ := p₁) (r₂ := q₁ ++ u ++ x₂ ++ v ++ x₃)
            (by simpa [w, List.append_assoc] using hw_eq) hcLw hnp1
          obtain ⟨hLz'_eq, _⟩ := unique_split_single
            (l₁ := p₁) (r₁ := q₁ ++ x₂ ++ x₃) (l₂ := Lz') (r₂ := Rz')
            (by simpa [List.append_assoc] using hw'_sp) hnp1 hcLz'
          subst hLw_eq hLz'_eq
          have hw'_ab : (Lw ++ [AlphaPS.c] ++ Rz').count AlphaPS.a = 4 * k ∧
              (Lw ++ [AlphaPS.c] ++ Rz').count AlphaPS.b = 4 * k := by
            simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq,
              reduceCtorEq, ↓reduceIte, haRz', hbRz', hLw_cnt.1, hLw_cnt.2.1]; omega
          rw [← hw'_sp] at hw'_ab
          have hlen_w' := hall_len (Lw ++ .c :: q₁ ++ x₂ ++ x₃)
          rw [hw'_ab.1, hw'_ab.2, hw'_c, hd1_w', he1_w', hg1] at hlen_w'
          have hlen_eq := congrArg List.length hw_eq
          simp only [w, hLw_len, hRw_len, List.length_append, List.length_cons,
            List.length_nil] at hlen_eq hlen_w'
          omega
        · obtain ⟨p₂, q₂, rfl⟩ := List.append_of_mem hc2
          have hnl : AlphaPS.c ∉ x₁ ++ p₂ := fun hm ↦ by
            have := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at this hw'_c; omega
          have hnul : AlphaPS.c ∉ x₁ ++ u ++ p₂ := fun hm ↦ by
            have := List.count_pos_iff.mpr hm
            have h0 : (x₁ ++ p₂).count AlphaPS.c = 0 := List.count_eq_zero.mpr hnl
            simp only [List.count_append] at this h0; omega
          obtain ⟨hLw_eq, hRw_eq⟩ := unique_split_single
            (l₁ := Lw) (r₁ := Rw) (l₂ := x₁ ++ u ++ p₂) (r₂ := q₂ ++ v ++ x₃)
            (by simpa [w, List.append_assoc] using hw_eq) hcLw hnul
          obtain ⟨hLz'_eq, hRz'_eq⟩ := unique_split_single
            (l₁ := x₁ ++ p₂) (r₁ := q₂ ++ x₃) (l₂ := Lz') (r₂ := Rz')
            (by simpa [List.append_assoc] using hw'_sp) hnl hcLz'
          have hua : Lz'.count .a + u.count .a = 2 * k := by
            have := congrArg (fun l : List AlphaPS ↦ l.count .a) hLw_eq
            rw [hLw_cnt.1] at this; rw [← hLz'_eq]; simp only [List.count_append] at this ⊢; omega
          have hub : Lz'.count .b + u.count .b = 2 * k := by
            have := congrArg (fun l : List AlphaPS ↦ l.count .b) hLw_eq
            rw [hLw_cnt.2.1] at this; rw [← hLz'_eq]; simp only [List.count_append] at this ⊢; omega
          have hva : Rz'.count .a + v.count .a = 2 * k := by
            have := congrArg (fun l : List AlphaPS ↦ l.count .a) hRw_eq
            rw [hRw_cnt.1] at this; rw [← hRz'_eq]; simp only [List.count_append] at this ⊢; omega
          have hvb : Rz'.count .b + v.count .b = 2 * k := by
            have := congrArg (fun l : List AlphaPS ↦ l.count .b) hRw_eq
            rw [hRw_cnt.2.1] at this; rw [← hRz'_eq]; simp only [List.count_append] at this ⊢; omega
          have hulen := hall_len u; have hvlen := hall_len v
          have hua_pos : 1 ≤ u.count .a ∧ 1 ≤ u.count .b := by omega
          -- In `Lw = [.d, .g] ++ a^{2k} ++ [.e] ++ b^{2k}`, `.e` sits at `2k + 2` separating all
          -- `.a`s from all `.b`s, so any subword `u` containing `.a` and `.b` contains `.e`!
          have he_in_u : AlphaPS.e ∈ u := by
            by_cases h1 : x₁.length ≤ 2 * k + 2
            · by_cases h2 : 2 * k + 3 ≤ x₁.length + u.length
              · have hget := congrArg (fun l : List AlphaPS ↦ l[2 * k + 2]?) hLw_eq
                have hlhs : Lw[2 * k + 2]? = some .e := by
                  have hLw_sp : Lw = ([AlphaPS.d, AlphaPS.g] ++
                      List.replicate (2 * k) AlphaPS.a) ++
                      ([AlphaPS.e] ++ List.replicate (2 * k) AlphaPS.b) := by
                    simp [Lw, List.append_assoc]
                  rw [hLw_sp, List.getElem?_append_right (by simp),
                    show 2 * k + 2 - ([AlphaPS.d, AlphaPS.g] ++
                      List.replicate (2 * k) AlphaPS.a).length = 0 from by simp]; rfl
                have hrhs_mem : (x₁ ++ u ++ p₂)[2 * k + 2]? ∈ u.map some := by
                  rw [List.append_assoc, List.getElem?_append_right h1,
                    List.getElem?_append_left (by omega)]
                  have hlt : 2 * k + 2 - x₁.length < u.length := by omega
                  rw [List.getElem?_eq_getElem hlt]
                  exact List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩
                rw [← hget, hlhs] at hrhs_mem
                simpa using hrhs_mem
              · exfalso
                have ht := congrArg (List.take (2 * k + 3)) hLw_eq
                have hlhs : Lw.take (2 * k + 3) =
                  [.d, .g] ++ List.replicate (2 * k) .a ++ [.e] := by
                  rw [show Lw = ([.d, .g] ++ List.replicate (2 * k) .a ++ [.e]) ++
                        List.replicate (2 * k) .b from by simp [Lw, List.append_assoc],
                    List.take_left' (by simp)]
                have hb_in : AlphaPS.b ∈ Lw.take (2 * k + 3) := by
                  rw [ht, List.take_append, List.take_of_length_le (by simp; omega)]
                  exact List.mem_append_left _
                    (List.mem_append_right _ (List.count_pos_iff.mp hua_pos.2))
                rw [hlhs] at hb_in; simp at hb_in
            · exfalso
              have hd := congrArg (List.drop (2 * k + 3)) hLw_eq
              have hlhs : Lw.drop (2 * k + 3) = List.replicate (2 * k) .b := by
                rw [show Lw = ([.d, .g] ++ List.replicate (2 * k) .a ++ [.e]) ++
                      List.replicate (2 * k) .b from by simp [Lw, List.append_assoc],
                  List.drop_left' (by simp)]
              have ha_in : AlphaPS.a ∈ Lw.drop (2 * k + 3) := by
                rw [hd, List.append_assoc, List.drop_append_of_le_length (by omega)]
                exact List.mem_append_right _
                  (List.mem_append_left _ (List.count_pos_iff.mp hua_pos.1))
              rw [hlhs] at ha_in; simp at ha_in
          exact absurd (List.count_pos_iff.mpr he_in_u) (by omega)
      · obtain ⟨p₃, q₃, rfl⟩ := List.append_of_mem hc3
        have hnl : AlphaPS.c ∉ x₁ ++ x₂ ++ p₃ := fun hm ↦ by
          have := List.count_pos_iff.mpr hm
          simp only [List.count_append, List.count_cons_self] at this hw'_c; omega
        have hnuvl : AlphaPS.c ∉ x₁ ++ u ++ x₂ ++ v ++ p₃ := fun hm ↦ by
          have := List.count_pos_iff.mpr hm
          have h0 : (x₁ ++ x₂ ++ p₃).count AlphaPS.c = 0 := List.count_eq_zero.mpr hnl
          simp only [List.count_append] at this h0; omega
        obtain ⟨_, hRw_eq⟩ := unique_split_single
          (l₁ := Lw) (r₁ := Rw) (l₂ := x₁ ++ u ++ x₂ ++ v ++ p₃) (r₂ := q₃)
          (by simpa [w, List.append_assoc] using hw_eq) hcLw hnuvl
        obtain ⟨_, hRz'_eq⟩ := unique_split_single
          (l₁ := x₁ ++ x₂ ++ p₃) (r₁ := q₃) (l₂ := Lz') (r₂ := Rz')
          (by simpa [List.append_assoc] using hw'_sp) hnl hcLz'
        subst hRw_eq hRz'_eq
        have hw'_ab : (Lz' ++ [AlphaPS.c] ++ Rw).count AlphaPS.a = 4 * k ∧
            (Lz' ++ [AlphaPS.c] ++ Rw).count AlphaPS.b = 4 * k := by
          have ha' : Lz'.count .a = 2 * k := haRz'.symm.trans hRw_cnt.1
          have hb' : Lz'.count .b = 2 * k := habLz'.symm.trans ha'
          simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq,
            reduceCtorEq, ↓reduceIte, ha', hb', hRw_cnt.1, hRw_cnt.2.1]; omega
        rw [← hw'_sp] at hw'_ab
        have hlen_w' := hall_len (x₁ ++ x₂ ++ (p₃ ++ .c :: Rw))
        rw [hw'_ab.1, hw'_ab.2, hw'_c, hd1_w', he1_w', hg1] at hlen_w'
        have hlen_eq := congrArg List.length hw_eq
        simp only [w, hLw_len, hRw_len, List.length_append, List.length_cons,
          List.length_nil] at hlen_eq hlen_w'
        omega
  refine ⟨L, ⟨G, rfl⟩, ?_, ?_⟩
  · -- `L ∉ cIC .nc`:
    rintro ⟨G', hG'⟩
    let m : ℕ := (G'.pairs.map fun sp ↦ sp.sel_mem.2.choose).foldr max 1
    have hfold_ge1 : ∀ ns : List ℕ, 1 ≤ ns.foldr max 1 := by
      intro ns; induction ns with
      | nil => exact le_rfl
      | cons _ _ ih => exact ih.trans (le_max_right _ _)
    have hm_pos : 1 ≤ m := hfold_ge1 _
    have hfold_mem : ∀ (ns : List ℕ) (x : ℕ), x ∈ ns → x ≤ ns.foldr max 1 := by
      intro ns x hx; induction ns with
      | nil => cases hx
      | cons _ _ ih =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact (ih hx').trans (le_max_right _ _)
    have hm_ge : ∀ sp ∈ G'.pairs, sp.sel_mem.2.choose ≤ m := fun sp hsp ↦
      hfold_mem _ _ (List.mem_map.mpr ⟨sp, hsp, rfl⟩)
    let k := max G'.maxAxiomLen G'.maxContextLen + m
    obtain ⟨sp, hsp, huv, hx₂⟩ := hstep_forced G' m hG' hm_pos
    have hall : ∀ ch ∈ [AlphaPS.g] ++ List.replicate (2 * k) AlphaPS.a, ch ∈ sp.subalphabet :=
      sp.subset_subalphabet_of_mem_liftLang hx₂
    let gU : { x : AlphaPS // x ∈ sp.subalphabet } := ⟨.g, hall .g (by simp)⟩
    let aU : { x : AlphaPS // x ∈ sp.subalphabet } :=
      ⟨.a, hall .a (by simp [show 2 * k ≠ 0 from by omega])⟩
    have hrep1 : ∀ (a : { x : AlphaPS // x ∈ sp.subalphabet }) (n : ℕ),
        List.repeatWord [a] n = List.replicate n a := by
      intro a n; induction n with
      | zero => simp [List.repeatWord_zero]
      | succ n ih => rw [List.repeatWord_succ, ih, List.singleton_append, ← List.replicate_succ]
    obtain ⟨u_sel, hu_sel, hu_map⟩ := hx₂
    have h2k_sel : [gU] ++ List.repeatWord [aU] (2 * k) ++ [] ∈ sp.selLang := by
      have heq_u : [gU] ++ List.repeatWord [aU] (2 * k) ++ [] = u_sel := by
        apply List.map_injective_iff.mpr Subtype.val_injective
        rw [hu_map, List.append_nil, hrep1, List.map_append, List.map_replicate]; rfl
      rwa [heq_u]
    have hmk_le : sp.sel_mem.2.choose ≤ 2 * k := by have := hm_ge sp hsp; omega
    have h2k1_sel : [gU] ++ List.repeatWord [aU] (2 * k + 1) ++ [] ∈ sp.selLang :=
      (Language.IsNonCounting.iff_of_ge sp.sel_mem.2.choose_spec.2 hmk_le 1 [gU] [aU] []).mp h2k_sel
    have h2k1_lift : [AlphaPS.g] ++ List.replicate (2 * k + 1) AlphaPS.a ∈ sp.liftLang := by
      refine ⟨[gU] ++ List.repeatWord [aU] (2 * k + 1) ++ [], h2k1_sel, ?_⟩
      rw [List.append_nil, hrep1, List.map_append, List.map_replicate]; rfl
    have hbad : [.d, .g] ++ List.replicate (2 * k + 1) .a ++ [.e] ++
        List.replicate (2 * k + 1) .b ++ [.c] ++ List.repeatWord [.a, .b] (2 * k + 1) ∈ L := by
      rw [← hG']
      exact G'.step_mem_internalLanguage (hG'.symm ▸ hbase_mem (2 * k + 1))
        ⟨sp, hsp, [], [.g] ++ List.replicate (2 * k + 1) .a,
          List.replicate (2 * k + 1) .b ++ [.c] ++ List.repeatWord [.a, .b] (2 * k + 1),
          ([.d], [.e]), huv, by simp [basePS, List.append_assoc], h2k1_lift,
          by simp [List.append_assoc]⟩
    have hinv_bad := hinv _ hbad
    have hd1_bad : ([AlphaPS.d, AlphaPS.g] ++ List.replicate (2 * k + 1) AlphaPS.a ++
        [AlphaPS.e] ++ List.replicate (2 * k + 1) AlphaPS.b ++ [AlphaPS.c] ++
        List.repeatWord [AlphaPS.a, AlphaPS.b] (2 * k + 1)).count AlphaPS.d = 1 := by
      have hr0 : ∀ n, (List.repeatWord [AlphaPS.a, AlphaPS.b] n).count AlphaPS.d = 0 := by
        intro n; induction n with
        | zero => simp [List.repeatWord_zero]
        | succ n ih => simp [List.repeatWord_succ, ih]
      simp [List.count_append, List.count_replicate, hr0]
    obtain ⟨p, q, r, heq⟩ := hinv_bad.2.2.2 hd1_bad
    have hp_nil : p = [] := by
      cases p with
      | nil => rfl
      | cons f p' =>
        have hf : f = .d := by have := congrArg List.head? heq; simpa using this.symm
        subst hf
        have hcnt : ((AlphaPS.d :: p') ++ ([AlphaPS.d, AlphaPS.g] ++
            List.replicate (2 * r) AlphaPS.a ++ [AlphaPS.e]) ++ q).count AlphaPS.d ≥ 2 := by
          simp only [List.cons_append, List.count_append, List.count_cons_self]
          omega
        rw [← heq] at hcnt; omega
    subst hp_nil
    simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at heq
    obtain ⟨ha_eq, _⟩ := unique_split_single
      (a := AlphaPS.e)
      (l₁ := List.replicate (2 * k + 1) .a) (l₂ := List.replicate (2 * r) .a)
      (by simpa [List.append_assoc] using heq) (by simp) (by simp)
    have hlen := congrArg List.length ha_eq
    simp at hlen; omega
  · -- `L ∉ cIC .suf`:
    rintro ⟨G', hG'⟩
    obtain ⟨sp, hsp, huv, hx₂⟩ := hstep_forced G' 1 hG' le_rfl
    obtain ⟨u_sel, hu_sel, _⟩ := hx₂
    have hnil_lift : ([] : List AlphaPS) ∈ sp.liftLang :=
      ⟨[], Language.nil_mem_of_isSuffixClosed_of_nonempty sp.sel_mem.2 ⟨u_sel, hu_sel⟩, rfl⟩
    have hgdec : ([.g, .d, .e, .c] : List AlphaPS) ∈ L := by
      rw [← hG']
      exact G'.step_mem_internalLanguage
        (hG'.symm ▸ G.axiom_mem_internalLanguage (by simp [G]))
        ⟨sp, hsp, [.g], [], [.c], ([.d], [.e]), huv, rfl, hnil_lift, rfl⟩
    obtain ⟨_, _, _, hd1_bad⟩ := hinv _ hgdec
    obtain ⟨p, q, r, heq⟩ := hd1_bad rfl
    rcases p with _ | ⟨x, _ | ⟨y, _⟩⟩
    · simp at heq
    · have hc := congrArg (fun l : List AlphaPS ↦ l[2]?) heq
      simp at hc
    · have hlen := congrArg List.length heq
      simp at hlen; omega

end Papers.arxiv_2309_08724
