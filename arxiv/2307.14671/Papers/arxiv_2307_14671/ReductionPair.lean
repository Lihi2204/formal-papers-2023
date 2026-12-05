module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Thiemann, Elias Wenninger, "A Verified
   Efficient Implementation of the Weighted Path Order", arXiv:2307.14671,
   https://arxiv.org/abs/2307.14671. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14671.WPO

/-!
# Yamada's Reduction Pair Theorem for WPO and RPO

This module proves that the Weighted Path Order `(wpoStrict, wpoWeak)` and its RPO instantiation
`(rpoStrict, rpoWeak)` are reduction pairs (cited in Section 3, line 707 of René Thiemann and
Elias Wenninger, *A Verified Efficient Implementation of the Weighted Path Order*,
`arXiv:2307.14671`).

## Main results

* `wpoWeak_refl`, `wpoStrict_of_mem_args`, `wpoWeak_of_subterm`: reflexivity and subterm properties.
* `wpo_compat_left`, `wpo_compat_right`, `wpoWeak_trans`, `wpoStrict_trans`, `wpo_upTo_le`:
  compatibility (`≻sim_WPO ∘ ≻_WPO ∘ ≻sim_WPO ⊆ ≻_WPO`) and transitivity.
* `wpoStrict_terminating`: well-foundedness (`Relation.Terminating`) of `wpoStrict`.
* `wpo_subst_closed`, `wpoWeak_context_closed`: closure under substitutions and contexts.
* `wpo_isReductionPair`: Yamada's reduction pair theorem for WPO.
* `rpo_isReductionPair`: corollary that `(rpoStrict prec, rpoWeak prec)` is a reduction pair for
  any precedence `prec`.
* `wpo_isReductionPair_requires_gt_le_ge`: counterexample showing that without `gt ≤ ge`,
  `wpoWeak` need not be closed under contexts under the hypotheses stated at `main.tex:673–675`.
-/

public section

namespace Papers.arxiv_2307_14671

universe u v

section YamadaTheorem

variable {F : Type u} {V : Type v}
variable {prec : F → F → Prop} {gt ge : Term F V → Term F V → Prop}

/-- Non-strict WPO is reflexive whenever `ge` is reflexive and satisfies the subterm property. -/
theorem wpoWeak_refl (hge_refl : ∀ t, ge t t)
    (hsub : ∀ {s t}, Subterm s t → ge t s) (t : Term F V) :
    wpoWeak prec gt ge t t := by
  induction t using Term.ind with
  | hvar x =>
    rw [wpoWeak_iff]
    exact Or.inr ⟨hge_refl _, Or.inl ⟨x, rfl, rfl⟩⟩
  | hfunc f ss ih =>
    rw [wpoWeak_iff]
    refine Or.inr ⟨hge_refl _, Or.inr (Or.inr ⟨f, ss, f, ss, rfl, rfl, ?_,
      Or.inr ⟨rfl, rfl, lexExtWeak_iff.mpr (Or.inr ⟨rfl, fun i hi =>
        ih _ (List.getElem_mem hi)⟩)⟩⟩)⟩
    intro v hv
    rw [wpoStrict_iff]
    exact Or.inr ⟨hsub (Subterm.of_mem_args hv), Or.inl ⟨f, ss, rfl, v, hv, ih v hv⟩⟩

/-- Subterm property for WPO: every function application is strictly WPO-greater than its
immediate arguments. -/
theorem wpoStrict_of_mem_args (hge_refl : ∀ t, ge t t)
    (hsub : ∀ {s t}, Subterm s t → ge t s) {f : F} {ss : List (Term F V)} {u : Term F V}
    (hu : u ∈ ss) :
    wpoStrict prec gt ge (.func f ss) u := by
  rw [wpoStrict_iff]
  exact Or.inr ⟨hsub (Subterm.of_mem_args hu),
    Or.inl ⟨f, ss, rfl, u, hu, wpoWeak_refl hge_refl hsub u⟩⟩

/-- Every term is non-strictly WPO-greater than or equal to each of its subterms. -/
theorem wpoWeak_of_subterm (hge_refl : ∀ t, ge t t)
    (hsub : ∀ {s t}, Subterm s t → ge t s) {s t : Term F V} (h : Subterm s t) :
    wpoWeak prec gt ge t s := by
  induction h with
  | refl => exact wpoWeak_refl hge_refl hsub _
  | @step u f ss hu h' ih =>
    rw [wpoWeak_iff]
    exact Or.inr ⟨hsub (Subterm.step hu h'), Or.inr (Or.inl ⟨f, ss, rfl, u, hu, ih⟩)⟩

/-- Helper: every WPO-related pair satisfies `gt s t ∨ ge s t`. -/
private theorem gt_or_ge_of_wpoWeak {s t : Term F V} (h : wpoWeak prec gt ge s t) :
    gt s t ∨ ge s t := by
  rw [wpoWeak_iff] at h
  rcases h with hgt | ⟨hge, _⟩
  · exact Or.inl hgt
  · exact Or.inr hge

/-- Helper: `gt a b` and `(gt b c ∨ ge b c)` imply `gt a c`. -/
private theorem gt_of_gt_ge (hgt_trans : ∀ a b c, gt a b → gt b c → gt a c)
    (hge_refl : ∀ t, ge t t) (hcompat : Relation.UpTo gt ge ≤ gt)
    {a b c : Term F V} (hab : gt a b) (hbc : gt b c ∨ ge b c) : gt a c := by
  rcases hbc with hbc | hbc
  · exact hgt_trans a b c hab hbc
  · exact hcompat a c ⟨a, hge_refl a, b, hab, hbc⟩

/-- Helper: `(gt a b ∨ ge a b)` and `gt b c` imply `gt a c`. -/
private theorem gt_of_ge_gt (hgt_trans : ∀ a b c, gt a b → gt b c → gt a c)
    (hge_refl : ∀ t, ge t t) (hcompat : Relation.UpTo gt ge ≤ gt)
    {a b c : Term F V} (hab : gt a b ∨ ge a b) (hbc : gt b c) : gt a c := by
  rcases hab with hab | hab
  · exact hgt_trans a b c hab hbc
  · exact hcompat a c ⟨b, hab, c, hbc, hge_refl c⟩

/-- Helper: combine a strict and weak lexicographic comparison pointwise via an inductive
hypothesis on smaller terms. -/
private theorem lex_strict_weak_step {ss ts us : List (Term F V)}
    (ih_sw : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
      wpoStrict prec gt ge a b → wpoWeak prec gt ge b c → wpoStrict prec gt ge a c)
    (ih_ws : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
      wpoWeak prec gt ge a b → wpoStrict prec gt ge b c → wpoStrict prec gt ge a c)
    (ih_ww : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
      wpoWeak prec gt ge a b → wpoWeak prec gt ge b c → wpoWeak prec gt ge a c)
    (h1 : LexExtStrict (wpoStrict prec gt ge) (wpoWeak prec gt ge) ss ts)
    (h2 : LexExtWeak (wpoStrict prec gt ge) (wpoWeak prec gt ge) ts us) :
    LexExtStrict (wpoStrict prec gt ge) (wpoWeak prec gt ge) ss us := by
  rcases lexExtStrict_iff.mp h1 with ⟨hl1, i, hi, hlt1, hgt1⟩
  rcases lexExtWeak_iff.mp h2 with h2s | ⟨hl2, hall2⟩
  · rcases lexExtStrict_iff.mp h2s with ⟨hl2, j, hj, hlt2, hgt2⟩
    refine lexExtStrict_iff.mpr ⟨hl1.trans hl2, min i j,
      lt_of_le_of_lt (Nat.min_le_left i j) hi, ?_, ?_⟩
    · intro m hm
      have hmi : m < i := lt_of_lt_of_le hm (Nat.min_le_left i j)
      have hmj : m < j := lt_of_lt_of_le hm (Nat.min_le_right i j)
      exact ih_ww _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
        (hlt1 m hmi) (hlt2 m hmj)
    · by_cases hij : i ≤ j
      · have hmin : min i j = i := Nat.min_eq_left hij
        simp only [hmin]
        by_cases heq : i = j
        · subst heq
          exact ih_sw _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
            hgt1 (wpoStrict_le_wpoWeak hgt2)
        · exact ih_sw _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
            hgt1 (hlt2 i (by omega))
      · have hmin : min i j = j := Nat.min_eq_right (by omega)
        simp only [hmin]
        exact ih_ws _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
          (hlt1 j (by omega)) hgt2
  · refine lexExtStrict_iff.mpr ⟨hl1.trans hl2, i, hi, ?_, ?_⟩
    · intro m hm
      exact ih_ww _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
        (hlt1 m hm) (hall2 m (by omega))
    · exact ih_sw _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
        hgt1 (hall2 i (by omega))

/-- Helper: combine a weak and strict lexicographic comparison pointwise. -/
private theorem lex_weak_strict_step {ss ts us : List (Term F V)}
    (ih_sw : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
      wpoStrict prec gt ge a b → wpoWeak prec gt ge b c → wpoStrict prec gt ge a c)
    (ih_ws : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
      wpoWeak prec gt ge a b → wpoStrict prec gt ge b c → wpoStrict prec gt ge a c)
    (ih_ww : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
      wpoWeak prec gt ge a b → wpoWeak prec gt ge b c → wpoWeak prec gt ge a c)
    (h1 : LexExtWeak (wpoStrict prec gt ge) (wpoWeak prec gt ge) ss ts)
    (h2 : LexExtStrict (wpoStrict prec gt ge) (wpoWeak prec gt ge) ts us) :
    LexExtStrict (wpoStrict prec gt ge) (wpoWeak prec gt ge) ss us := by
  rcases lexExtWeak_iff.mp h1 with h1s | ⟨hl1, hall1⟩
  · exact lex_strict_weak_step ih_sw ih_ws ih_ww h1s h2.toWeak
  · rcases lexExtStrict_iff.mp h2 with ⟨hl2, j, hj, hlt2, hgt2⟩
    refine lexExtStrict_iff.mpr ⟨hl1.trans hl2, j, by omega, ?_, ?_⟩
    · intro m hm
      exact ih_ww _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
        (hall1 m (by omega)) (hlt2 m hm)
    · exact ih_ws _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
        (hall1 j (by omega)) hgt2

/-- Helper: combine two weak lexicographic comparisons pointwise. -/
private theorem lex_weak_weak_step {ss ts us : List (Term F V)}
    (ih_sw : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
      wpoStrict prec gt ge a b → wpoWeak prec gt ge b c → wpoStrict prec gt ge a c)
    (ih_ws : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
      wpoWeak prec gt ge a b → wpoStrict prec gt ge b c → wpoStrict prec gt ge a c)
    (ih_ww : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
      wpoWeak prec gt ge a b → wpoWeak prec gt ge b c → wpoWeak prec gt ge a c)
    (h1 : LexExtWeak (wpoStrict prec gt ge) (wpoWeak prec gt ge) ss ts)
    (h2 : LexExtWeak (wpoStrict prec gt ge) (wpoWeak prec gt ge) ts us) :
    LexExtWeak (wpoStrict prec gt ge) (wpoWeak prec gt ge) ss us := by
  rcases lexExtWeak_iff.mp h1 with h1s | ⟨hl1, hall1⟩
  · exact (lex_strict_weak_step ih_sw ih_ws ih_ww h1s h2).toWeak
  · rcases lexExtWeak_iff.mp h2 with h2s | ⟨hl2, hall2⟩
    · exact (lex_weak_strict_step ih_sw ih_ws ih_ww
        (lexExtWeak_iff.mpr (Or.inr ⟨hl1, hall1⟩)) h2s).toWeak
    · refine lexExtWeak_iff.mpr (Or.inr ⟨hl1.trans hl2, fun i hi => ?_⟩)
      exact ih_ww _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
        (hall1 i hi) (hall2 i (by omega))

/-- Simultaneous compatibility and transitivity of `(wpoStrict, wpoWeak)` by strong induction on
`s.size + t.size + u.size`. -/
private theorem wpo_compat_trans_aux
    (hprec_trans : ∀ f g h, prec f g → prec g h → prec f h)
    (hgt_trans : ∀ a b c, gt a b → gt b c → gt a c)
    (hge_refl : ∀ t, ge t t)
    (hge_trans : ∀ a b c, ge a b → ge b c → ge a c)
    (hcompat : Relation.UpTo gt ge ≤ gt) :
    ∀ n (s t u : Term F V), s.size + t.size + u.size ≤ n →
      (wpoStrict prec gt ge s t → wpoWeak prec gt ge t u → wpoStrict prec gt ge s u) ∧
      (wpoWeak prec gt ge s t → wpoStrict prec gt ge t u → wpoStrict prec gt ge s u) ∧
      (wpoWeak prec gt ge s t → wpoWeak prec gt ge t u → wpoWeak prec gt ge s u) := by
  intro n
  induction n with
  | zero =>
    intro s t u hle
    have := s.size_pos
    omega
  | succ k ih =>
    intro s t u hle
    have hcore :
        ∀ (b1 b2 : Bool),
          (if b1 then wpoStrict prec gt ge s t else wpoWeak prec gt ge s t) →
          (if b2 then wpoStrict prec gt ge t u else wpoWeak prec gt ge t u) →
          (if b1 || b2 then wpoStrict prec gt ge s u else wpoWeak prec gt ge s u) := by
      intro b1 b2 hst htu
      have hst_w : wpoWeak prec gt ge s t := by
        cases b1
        · exact hst
        · exact wpoStrict_le_wpoWeak hst
      have htu_w : wpoWeak prec gt ge t u := by
        cases b2
        · exact htu
        · exact wpoStrict_le_wpoWeak htu
      have finish_gt : gt s u →
          (if b1 || b2 then wpoStrict prec gt ge s u else wpoWeak prec gt ge s u) := by
        intro hgt
        cases b1 || b2
        · rw [wpoWeak_iff]; exact Or.inl hgt
        · rw [wpoStrict_iff]; exact Or.inl hgt
      have finish_2a : ge s u →
          (∃ f ss, s = .func f ss ∧ ∃ v ∈ ss, wpoWeak prec gt ge v u) →
          (if b1 || b2 then wpoStrict prec gt ge s u else wpoWeak prec gt ge s u) := by
        intro hge h2a
        cases b1 || b2
        · rw [wpoWeak_iff]; exact Or.inr ⟨hge, Or.inr (Or.inl h2a)⟩
        · rw [wpoStrict_iff]; exact Or.inr ⟨hge, Or.inl h2a⟩
      have finish_2b_prec : ge s u →
          ∀ f ss h' us, (∀ w ∈ us, wpoStrict prec gt ge s w) → prec f h' →
            s = .func f ss → u = .func h' us →
            (if b1 || b2 then wpoStrict prec gt ge s u else wpoWeak prec gt ge s u) := by
        intro hge f ss h' us hall hp hs_eq hu_eq
        cases b1 || b2
        · rw [wpoWeak_iff]
          exact Or.inr ⟨hge, Or.inr (Or.inr ⟨f, ss, h', us, hs_eq, hu_eq, hall, Or.inl hp⟩)⟩
        · rw [wpoStrict_iff]
          exact Or.inr ⟨hge, Or.inr ⟨f, ss, h', us, hs_eq, hu_eq, hall, Or.inl hp⟩⟩
      have hst_w' := hst_w
      have htu_w' := htu_w
      rw [wpoWeak_iff] at hst_w htu_w
      rcases hst_w with hgt_st | ⟨hge_st, hst_body⟩
      · exact finish_gt (gt_of_gt_ge hgt_trans hge_refl hcompat hgt_st (gt_or_ge_of_wpoWeak htu_w'))
      rcases htu_w with hgt_tu | ⟨hge_tu, htu_body⟩
      · exact finish_gt (gt_of_ge_gt hgt_trans hge_refl hcompat (Or.inr hge_st) hgt_tu)
      have hge_su : ge s u := hge_trans s t u hge_st hge_tu
      rcases hst_body with ⟨x, rfl, rfl⟩ | ⟨f, ss, rfl, v, hv, hvt⟩ |
          ⟨f, ss, g, ts, rfl, rfl, hall_st, hst_2b⟩
      · cases b1
        · cases b2 <;> simpa using htu
        · rw [wpoStrict_iff] at hst
          rcases hst with hgt_xx | ⟨_, ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩⟩
          · exact finish_gt (gt_of_gt_ge hgt_trans hge_refl hcompat hgt_xx (Or.inr hge_tu))
          · cases h1
          · cases h1
      · have hlt := Term.size_lt_of_mem_args (f := f) hv
        have hvu : wpoWeak prec gt ge v u := (ih v t u (by omega)).2.2 hvt htu_w'
        exact finish_2a hge_su ⟨f, ss, rfl, v, hv, hvu⟩
      · rcases htu_body with ⟨x, h1, _⟩ | ⟨g', ts', h1, w, hw, hwu⟩ |
            ⟨g', ts', h', us, h1, rfl, hall_tu, htu_2b⟩
        · cases h1
        · cases h1
          have hsw : wpoStrict prec gt ge (.func f ss) w := hall_st w hw
          have hlt := Term.size_lt_of_mem_args (f := g) hw
          have hsu : wpoStrict prec gt ge (.func f ss) u := (ih _ w u (by omega)).1 hsw hwu
          cases b1 || b2
          · exact wpoStrict_le_wpoWeak hsu
          · exact hsu
        · cases h1
          have hall_su : ∀ w ∈ us, wpoStrict prec gt ge (.func f ss) w := by
            intro w hw
            have hlt := Term.size_lt_of_mem_args (f := h') hw
            exact (ih _ _ w (by omega)).2.1 hst_w' (hall_tu w hw)
          rcases hst_2b with hfg | ⟨rfl, hlen_st, hlex_st⟩
          · rcases htu_2b with hgh | ⟨rfl, _, _⟩
            · exact finish_2b_prec hge_su f ss h' us hall_su (hprec_trans f g h' hfg hgh) rfl rfl
            · exact finish_2b_prec hge_su f ss g us hall_su hfg rfl rfl
          · rcases htu_2b with hgh | ⟨rfl, hlen_tu, hlex_tu⟩
            · exact finish_2b_prec hge_su f ss h' us hall_su hgh rfl rfl
            · have ih_sw : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
                  wpoStrict prec gt ge a b → wpoWeak prec gt ge b c → wpoStrict prec gt ge a c := by
                intro a ha b hb c hc
                have h1 := Term.size_lt_of_mem_args (f := f) ha
                have h2 := Term.size_lt_of_mem_args (f := f) hb
                have h3 := Term.size_lt_of_mem_args (f := f) hc
                exact (ih a b c (by omega)).1
              have ih_ws : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
                  wpoWeak prec gt ge a b → wpoStrict prec gt ge b c → wpoStrict prec gt ge a c := by
                intro a ha b hb c hc
                have h1 := Term.size_lt_of_mem_args (f := f) ha
                have h2 := Term.size_lt_of_mem_args (f := f) hb
                have h3 := Term.size_lt_of_mem_args (f := f) hc
                exact (ih a b c (by omega)).2.1
              have ih_ww : ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
                  wpoWeak prec gt ge a b → wpoWeak prec gt ge b c → wpoWeak prec gt ge a c := by
                intro a ha b hb c hc
                have h1 := Term.size_lt_of_mem_args (f := f) ha
                have h2 := Term.size_lt_of_mem_args (f := f) hb
                have h3 := Term.size_lt_of_mem_args (f := f) hc
                exact (ih a b c (by omega)).2.2
              cases b1 with
              | false =>
                cases b2 with
                | false =>
                  have hlex := lex_weak_weak_step ih_sw ih_ws ih_ww hlex_st hlex_tu
                  rw [wpoWeak_iff]
                  exact Or.inr ⟨hge_su, Or.inr (Or.inr ⟨f, ss, f, us, rfl, rfl, hall_su,
                    Or.inr ⟨rfl, hlen_st.trans hlen_tu, hlex⟩⟩)⟩
                | true =>
                  rw [wpoStrict_iff] at htu
                  rcases htu with hgt2 | ⟨_, ⟨_, _, h1, w, hw, hwu⟩ |
                      ⟨_, _, _, _, h1, h2, _, hpp | ⟨_, _, hlex_tu_s⟩⟩⟩
                  · exact finish_gt (gt_of_ge_gt hgt_trans hge_refl hcompat (Or.inr hge_st) hgt2)
                  · cases h1
                    have hlt := Term.size_lt_of_mem_args (f := f) hw
                    exact (ih (.func f ss) w (.func f us) (by omega)).1 (hall_st w hw) hwu
                  · cases h1; cases h2
                    exact finish_2b_prec hge_su f ss f us hall_su hpp rfl rfl
                  · cases h1; cases h2
                    have hlex := lex_weak_strict_step ih_sw ih_ws ih_ww hlex_st hlex_tu_s
                    rw [wpoStrict_iff]
                    exact Or.inr ⟨hge_su, Or.inr ⟨f, ss, f, us, rfl, rfl, hall_su,
                      Or.inr ⟨rfl, hlen_st.trans hlen_tu, hlex⟩⟩⟩
              | true =>
                rw [wpoStrict_iff] at hst
                rcases hst with hgt1 | ⟨_, ⟨_, _, h1, v, hv, hvt⟩ |
                    ⟨_, _, _, _, h1, h2, _, hpp | ⟨_, _, hlex_st_s⟩⟩⟩
                · exact finish_gt (gt_of_gt_ge hgt_trans hge_refl hcompat hgt1 (Or.inr hge_tu))
                · cases h1
                  have hlt := Term.size_lt_of_mem_args (f := f) hv
                  have hvu := (ih v (.func f ts) (.func f us) (by omega)).2.2 hvt htu_w'
                  exact finish_2a hge_su ⟨f, ss, rfl, v, hv, hvu⟩
                · cases h1; cases h2
                  exact finish_2b_prec hge_su f ss f us hall_su hpp rfl rfl
                · cases h1; cases h2
                  have hlex := lex_strict_weak_step ih_sw ih_ws ih_ww hlex_st_s hlex_tu
                  simp only [Bool.true_or, ↓reduceIte]
                  rw [wpoStrict_iff]
                  exact Or.inr ⟨hge_su, Or.inr ⟨f, ss, f, us, rfl, rfl, hall_su,
                    Or.inr ⟨rfl, hlen_st.trans hlen_tu, hlex⟩⟩⟩
    exact ⟨fun h1 h2 => hcore true false h1 h2,
      fun h1 h2 => hcore false true h1 h2,
      fun h1 h2 => hcore false false h1 h2⟩

/-- Left compatibility `≻_WPO ∘ ≻sim_WPO ⊆ ≻_WPO`. -/
theorem wpo_compat_left
    (hprec_trans : ∀ {f g h}, prec f g → prec g h → prec f h)
    (hgt_trans : ∀ {a b c}, gt a b → gt b c → gt a c)
    (hge_refl : ∀ t, ge t t)
    (hge_trans : ∀ {a b c}, ge a b → ge b c → ge a c)
    (hcompat : Relation.UpTo gt ge ≤ gt)
    {s t u : Term F V} (hst : wpoStrict prec gt ge s t) (htu : wpoWeak prec gt ge t u) :
    wpoStrict prec gt ge s u :=
  (wpo_compat_trans_aux (prec := prec) (gt := gt) (ge := ge)
    (fun _ _ _ => hprec_trans) (fun _ _ _ => hgt_trans) hge_refl (fun _ _ _ => hge_trans) hcompat
    (s.size + t.size + u.size) s t u le_rfl).1 hst htu

/-- Right compatibility `≻sim_WPO ∘ ≻_WPO ⊆ ≻_WPO`. -/
theorem wpo_compat_right
    (hprec_trans : ∀ {f g h}, prec f g → prec g h → prec f h)
    (hgt_trans : ∀ {a b c}, gt a b → gt b c → gt a c)
    (hge_refl : ∀ t, ge t t)
    (hge_trans : ∀ {a b c}, ge a b → ge b c → ge a c)
    (hcompat : Relation.UpTo gt ge ≤ gt)
    {s t u : Term F V} (hst : wpoWeak prec gt ge s t) (htu : wpoStrict prec gt ge t u) :
    wpoStrict prec gt ge s u :=
  (wpo_compat_trans_aux (prec := prec) (gt := gt) (ge := ge)
    (fun _ _ _ => hprec_trans) (fun _ _ _ => hgt_trans) hge_refl (fun _ _ _ => hge_trans) hcompat
    (s.size + t.size + u.size) s t u le_rfl).2.1 hst htu

/-- Transitivity of non-strict WPO. -/
theorem wpoWeak_trans
    (hprec_trans : ∀ {f g h}, prec f g → prec g h → prec f h)
    (hgt_trans : ∀ {a b c}, gt a b → gt b c → gt a c)
    (hge_refl : ∀ t, ge t t)
    (hge_trans : ∀ {a b c}, ge a b → ge b c → ge a c)
    (hcompat : Relation.UpTo gt ge ≤ gt)
    {s t u : Term F V} (hst : wpoWeak prec gt ge s t) (htu : wpoWeak prec gt ge t u) :
    wpoWeak prec gt ge s u :=
  (wpo_compat_trans_aux (prec := prec) (gt := gt) (ge := ge)
    (fun _ _ _ => hprec_trans) (fun _ _ _ => hgt_trans) hge_refl (fun _ _ _ => hge_trans) hcompat
    (s.size + t.size + u.size) s t u le_rfl).2.2 hst htu

/-- Transitivity of strict WPO. -/
theorem wpoStrict_trans
    (hprec_trans : ∀ {f g h}, prec f g → prec g h → prec f h)
    (hgt_trans : ∀ {a b c}, gt a b → gt b c → gt a c)
    (hge_refl : ∀ t, ge t t)
    (hge_trans : ∀ {a b c}, ge a b → ge b c → ge a c)
    (hcompat : Relation.UpTo gt ge ≤ gt)
    {s t u : Term F V} (hst : wpoStrict prec gt ge s t) (htu : wpoStrict prec gt ge t u) :
    wpoStrict prec gt ge s u :=
  wpo_compat_left (prec := prec) (gt := gt) (ge := ge)
    hprec_trans hgt_trans hge_refl hge_trans hcompat hst (wpoStrict_le_wpoWeak htu)

/-- Full reduction-pair compatibility `≻sim_WPO ∘ ≻_WPO ∘ ≻sim_WPO ⊆ ≻_WPO`. -/
theorem wpo_upTo_le
    (hprec_trans : ∀ {f g h}, prec f g → prec g h → prec f h)
    (hgt_trans : ∀ {a b c}, gt a b → gt b c → gt a c)
    (hge_refl : ∀ t, ge t t)
    (hge_trans : ∀ {a b c}, ge a b → ge b c → ge a c)
    (hcompat : Relation.UpTo gt ge ≤ gt) :
    Relation.UpTo (wpoStrict prec gt ge) (wpoWeak prec gt ge) ≤ wpoStrict prec gt ge := by
  rintro s v ⟨t, hst, u, htu, huv⟩
  exact wpo_compat_left (prec := prec) (gt := gt) (ge := ge)
    hprec_trans hgt_trans hge_refl hge_trans hcompat
    (wpo_compat_right (prec := prec) (gt := gt) (ge := ge)
      hprec_trans hgt_trans hge_refl hge_trans hcompat hst htu) huv

/-- Generic fixed-length lexicographic accessibility for a compatible pair `(gtR, geR)`. -/
private theorem lexStep_acc {α : Type*} {gtR geR : α → α → Prop}
    (hge_refl : ∀ a, geR a a)
    (hge_trans : ∀ a b c, geR a b → geR b c → geR a c)
    (hcompat_r : ∀ a b c, geR a b → gtR b c → gtR a c) :
    ∀ n (ss : List α), ss.length = n → (∀ u ∈ ss, Relation.SN gtR u) →
      Acc (fun ts us => us.length = ts.length ∧ (∀ v ∈ ts, Relation.SN gtR v) ∧
        LexExtStrict gtR geR us ts) ss := by
  intro n
  induction n with
  | zero =>
    intro ss hlen _
    cases ss with
    | nil =>
      refine Acc.intro [] ?_
      rintro ts ⟨hlen', _, hlex⟩
      cases ts with
      | nil => exact absurd hlex lexExtStrict_nil_nil
      | cons _ _ => simp at hlen'
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro ss hlen hsn
    cases ss with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ha : Relation.SN gtR a := hsn a (List.mem_cons_self ..)
      have has : ∀ u ∈ as, Relation.SN gtR u := fun u hu => hsn u (List.mem_cons_of_mem _ hu)
      clear hsn
      have hgen :
          ∀ a', geR a a' → ∀ bs : List α, bs.length = k → (∀ u ∈ bs, Relation.SN gtR u) →
            Acc (fun ts us => us.length = ts.length ∧ (∀ v ∈ ts, Relation.SN gtR v) ∧
              LexExtStrict gtR geR us ts) (a' :: bs) := by
        induction ha with
        | intro a _ iha =>
          intro a' haa' bs hbs hsn_bs
          have hacc_bs := ih bs hbs hsn_bs
          induction hacc_bs generalizing a' with
          | intro bs _ ihbs =>
            refine Acc.intro (a' :: bs) ?_
            rintro ts ⟨hlen_ts, hsn_ts, hlex⟩
            cases ts with
            | nil => simp at hlen_ts
            | cons b bs' =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_ts
              rw [lexExtStrict_cons_cons] at hlex
              have hsn_bs' : ∀ u ∈ bs', Relation.SN gtR u :=
                fun u hu => hsn_ts u (List.mem_cons_of_mem _ hu)
              rcases hlex with ⟨_, ha'b⟩ | ⟨ha'b, hlex_tail⟩
              · exact iha b (hcompat_r a a' b haa' ha'b) b (hge_refl b) bs'
                  (hlen_ts.symm.trans hbs) hsn_bs'
              · exact ihbs bs' ⟨hlen_ts, hsn_bs', hlex_tail⟩ b (hge_trans a a' b haa' ha'b)
                  (hlen_ts.symm.trans hbs) hsn_bs'
      exact hgen a (hge_refl a) as hlen has

/-- Well-foundedness (termination) of strict WPO (Yamada's theorem, `main.tex:673–675, 707`). -/
theorem wpoStrict_terminating
    (hprec : IsPrecedence prec)
    (hgt_wf : Relation.Terminating gt)
    (hgt_trans : ∀ {a b c}, gt a b → gt b c → gt a c)
    (hge_refl : ∀ t, ge t t)
    (hge_trans : ∀ {a b c}, ge a b → ge b c → ge a c)
    (hcompat : Relation.UpTo gt ge ≤ gt)
    (hsub : ∀ {s t}, Subterm s t → ge t s) :
    Relation.Terminating (wpoStrict prec gt ge) := by
  have hcr : ∀ {a b c}, wpoWeak prec gt ge a b → wpoStrict prec gt ge b c →
      wpoStrict prec gt ge a c :=
    wpo_compat_right (prec := prec) (gt := gt) (ge := ge)
      hprec.trans hgt_trans hge_refl hge_trans hcompat
  have hw_trans : ∀ {a b c}, wpoWeak prec gt ge a b → wpoWeak prec gt ge b c →
      wpoWeak prec gt ge a c :=
    wpoWeak_trans (prec := prec) (gt := gt) (ge := ge)
      hprec.trans hgt_trans hge_refl hge_trans hcompat
  have hw_refl : ∀ a, wpoWeak prec gt ge a a := wpoWeak_refl hge_refl hsub
  have sn_of_weak : ∀ {a b}, Relation.SN (wpoStrict prec gt ge) a → wpoWeak prec gt ge a b →
      Relation.SN (wpoStrict prec gt ge) b := by
    intro a b ha hab
    exact Acc.intro b (fun c hbc => ha.inv (hcr hab hbc))
  have houter : ∀ s : Term F V, ∀ s₀ : Term F V, ge s s₀ →
      Relation.SN (wpoStrict prec gt ge) s₀ := by
    intro s
    have hacc_s := hgt_wf.apply s
    induction hacc_s with
    | intro s _ ih_gt =>
      have hfunc_sn : ∀ f : F, ∀ ss : List (Term F V),
          (∀ u ∈ ss, Relation.SN (wpoStrict prec gt ge) u) →
          ge s (.func f ss) →
          Relation.SN (wpoStrict prec gt ge) (.func f ss) := by
        intro f
        have hacc_f := hprec.terminating.apply f
        induction hacc_f with
        | intro f _ ih_f =>
          intro ss hsn_ss hge_f
          have hacc_lex := lexStep_acc (gtR := wpoStrict prec gt ge) (geR := wpoWeak prec gt ge)
            hw_refl (fun _ _ _ => hw_trans) (fun _ _ _ => hcr) ss.length ss rfl hsn_ss
          induction hacc_lex with
          | intro ss _ ih_lex =>
            refine Acc.intro (Term.func f ss) ?_
            intro t hst
            induction t using Term.ind with
            | hvar y =>
              rw [wpoStrict_iff] at hst
              rcases hst with hgt_t | ⟨_, ⟨_, _, h1, u, hu, hwu⟩ | ⟨_, _, _, _, _, h2, _⟩⟩
              · exact ih_gt (.var y)
                  (hcompat s (.var y) ⟨.func f ss, hge_f, .var y, hgt_t, hge_refl _⟩)
                  (.var y) (hge_refl _)
              · cases h1
                exact sn_of_weak (hsn_ss u hu) hwu
              · cases h2
            | hfunc g ts ih_t =>
              rw [wpoStrict_iff] at hst
              rcases hst with hgt_t | ⟨hge_t, ⟨_, _, h1, u, hu, hwu⟩ |
                  ⟨_, _, _, _, h1, h2, hall_t, hfg | ⟨rfl, hlen, hlex⟩⟩⟩
              · exact ih_gt (.func g ts)
                  (hcompat s (.func g ts) ⟨.func f ss, hge_f, .func g ts, hgt_t, hge_refl _⟩)
                  (.func g ts) (hge_refl _)
              · cases h1
                exact sn_of_weak (hsn_ss u hu) hwu
              · cases h1; cases h2
                have hsn_ts : ∀ v ∈ ts, Relation.SN (wpoStrict prec gt ge) v :=
                  fun v hv => ih_t v hv (hall_t v hv)
                exact ih_f g hfg ts hsn_ts (hge_trans hge_f hge_t)
              · cases h1; cases h2
                have hsn_ts : ∀ v ∈ ts, Relation.SN (wpoStrict prec gt ge) v :=
                  fun v hv => ih_t v hv (hall_t v hv)
                exact ih_lex ts ⟨hlen, hsn_ts, hlex⟩ hsn_ts (hge_trans hge_f hge_t)
      intro s₀ hs₀
      induction s₀ using Term.ind with
      | hvar x =>
        refine Acc.intro (Term.var x) ?_
        intro t hxt
        rw [wpoStrict_iff] at hxt
        rcases hxt with hgt_t | ⟨_, ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩⟩
        · exact ih_gt t (hcompat s t ⟨Term.var x, hs₀, t, hgt_t, hge_refl t⟩) t (hge_refl t)
        · cases h1
        · cases h1
      | hfunc f ss ih_s₀ =>
        have hsn_ss : ∀ u ∈ ss, Relation.SN (wpoStrict prec gt ge) u :=
          fun u hu => ih_s₀ u hu (hge_trans hs₀ (hsub (Subterm.of_mem_args hu)))
        exact hfunc_sn f ss hsn_ss hs₀
  exact WellFounded.intro (fun s => houter s s (hge_refl s))

/-- Closure of both `wpoStrict` and `wpoWeak` under substitutions. -/
theorem wpo_subst_closed
    (hge_refl : ∀ t, ge t t)
    (hsub : ∀ {s t}, Subterm s t → ge t s)
    (hsubst_gt : ∀ (σ : V → Term F V) {s t}, gt s t → gt (s.subst σ) (t.subst σ))
    (hsubst_ge : ∀ (σ : V → Term F V) {s t}, ge s t → ge (s.subst σ) (t.subst σ))
    (σ : V → Term F V) (s t : Term F V) :
    (wpoStrict prec gt ge s t → wpoStrict prec gt ge (s.subst σ) (t.subst σ)) ∧
    (wpoWeak prec gt ge s t → wpoWeak prec gt ge (s.subst σ) (t.subst σ)) := by
  have hstrong : ∀ n (s t : Term F V), s.size + t.size ≤ n →
      (wpoStrict prec gt ge s t → wpoStrict prec gt ge (s.subst σ) (t.subst σ)) ∧
      (wpoWeak prec gt ge s t → wpoWeak prec gt ge (s.subst σ) (t.subst σ)) := by
    intro n
    induction n with
    | zero =>
      intro s t hle
      have := s.size_pos
      omega
    | succ k ih =>
      intro s t hle
      constructor
      · intro h
        rw [wpoStrict_iff] at h ⊢
        rcases h with hgt | ⟨hge, ⟨f, ss, rfl, u, hu, hwu⟩ |
            ⟨f, ss, g, ts, rfl, rfl, hall, hprec | ⟨rfl, hlen, hlex⟩⟩⟩
        · exact Or.inl (hsubst_gt σ hgt)
        · have hlt := Term.size_lt_of_mem_args (f := f) hu
          exact Or.inr ⟨hsubst_ge σ hge, Or.inl ⟨f, ss.map (Term.subst σ), Term.subst_func σ f ss,
            u.subst σ, List.mem_map_of_mem hu, (ih u t (by omega)).2 hwu⟩⟩
        · refine Or.inr ⟨hsubst_ge σ hge, Or.inr ⟨f, ss.map (Term.subst σ),
            g, ts.map (Term.subst σ), Term.subst_func σ f ss, Term.subst_func σ g ts, ?_,
            Or.inl hprec⟩⟩
          intro v hv
          rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
          have hlt := Term.size_lt_of_mem_args (f := g) hw
          exact (ih (.func f ss) w (by omega)).1 (hall w hw)
        · refine Or.inr ⟨hsubst_ge σ hge, Or.inr ⟨f, ss.map (Term.subst σ),
            f, ts.map (Term.subst σ), Term.subst_func σ f ss, Term.subst_func σ f ts, ?_,
            Or.inr ⟨rfl, by simp [hlen], ?_⟩⟩⟩
          · intro v hv
            rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
            have hlt := Term.size_lt_of_mem_args (f := f) hw
            exact (ih (.func f ss) w (by omega)).1 (hall w hw)
          · rcases lexExtStrict_iff.mp hlex with ⟨hl, i, hi, hlt_i, hgt_i⟩
            refine lexExtStrict_iff.mpr ⟨by simp [hl], i, by simp [hi], ?_, ?_⟩
            · intro j hj
              simp only [List.getElem_map]
              have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (lt_trans hj hi))
              have h2 := Term.size_lt_of_mem_args (f := f)
                (List.getElem_mem (hl ▸ lt_trans hj hi))
              exact (ih _ _ (by omega)).2 (hlt_i j hj)
            · simp only [List.getElem_map]
              have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
              have h2 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (hl ▸ hi))
              exact (ih _ _ (by omega)).1 hgt_i
      · intro h
        rw [wpoWeak_iff] at h
        rcases h with hgt | ⟨hge, ⟨x, rfl, rfl⟩ | ⟨f, ss, rfl, u, hu, hwu⟩ |
            ⟨f, ss, g, ts, rfl, rfl, hall, hprec | ⟨rfl, hlen, hlex⟩⟩⟩
        · rw [wpoWeak_iff]; exact Or.inl (hsubst_gt σ hgt)
        · simp only [Term.subst_var]
          exact wpoWeak_refl hge_refl hsub (σ x)
        · rw [wpoWeak_iff]
          have hlt := Term.size_lt_of_mem_args (f := f) hu
          exact Or.inr ⟨hsubst_ge σ hge, Or.inr (Or.inl ⟨f, ss.map (Term.subst σ),
            Term.subst_func σ f ss, u.subst σ, List.mem_map_of_mem hu,
            (ih u t (by omega)).2 hwu⟩)⟩
        · rw [wpoWeak_iff]
          refine Or.inr ⟨hsubst_ge σ hge, Or.inr (Or.inr ⟨f, ss.map (Term.subst σ),
            g, ts.map (Term.subst σ), Term.subst_func σ f ss, Term.subst_func σ g ts, ?_,
            Or.inl hprec⟩)⟩
          intro v hv
          rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
          have hlt := Term.size_lt_of_mem_args (f := g) hw
          exact (ih (.func f ss) w (by omega)).1 (hall w hw)
        · rw [wpoWeak_iff]
          refine Or.inr ⟨hsubst_ge σ hge, Or.inr (Or.inr ⟨f, ss.map (Term.subst σ),
            f, ts.map (Term.subst σ), Term.subst_func σ f ss, Term.subst_func σ f ts, ?_,
            Or.inr ⟨rfl, by simp [hlen], ?_⟩⟩)⟩
          · intro v hv
            rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
            have hlt := Term.size_lt_of_mem_args (f := f) hw
            exact (ih (.func f ss) w (by omega)).1 (hall w hw)
          · rcases lexExtWeak_iff.mp hlex with hstrict | ⟨hl, hall_w⟩
            · rcases lexExtStrict_iff.mp hstrict with ⟨hl, i, hi, hlt_i, hgt_i⟩
              refine lexExtWeak_iff.mpr (Or.inl (lexExtStrict_iff.mpr
                ⟨by simp [hl], i, by simp [hi], ?_, ?_⟩))
              · intro j hj
                simp only [List.getElem_map]
                have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (lt_trans hj hi))
                have h2 := Term.size_lt_of_mem_args (f := f)
                  (List.getElem_mem (hl ▸ lt_trans hj hi))
                exact (ih _ _ (by omega)).2 (hlt_i j hj)
              · simp only [List.getElem_map]
                have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
                have h2 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (hl ▸ hi))
                exact (ih _ _ (by omega)).1 hgt_i
            · refine lexExtWeak_iff.mpr (Or.inr ⟨by simp [hl], fun i hi => ?_⟩)
              simp only [List.getElem_map]
              have hi' : i < ss.length := by simpa using hi
              have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi')
              have h2 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (hl ▸ hi'))
              exact (ih _ _ (by omega)).2 (hall_w i hi')
  exact hstrong (s.size + t.size) s t le_rfl

/-- Closure of non-strict WPO under single-hole contexts, assuming `gt ≤ ge`. -/
theorem wpoWeak_context_closed
    (hge_refl : ∀ t, ge t t)
    (hge_trans : ∀ {a b c}, ge a b → ge b c → ge a c)
    (hsub : ∀ {s t}, Subterm s t → ge t s)
    (hctx_ge : ∀ (C : TermContext F V) {s t}, ge s t → ge (C.fill s) (C.fill t))
    (hgt_le_ge : ∀ {s t}, gt s t → ge s t)
    (C : TermContext F V) {s t : Term F V} (h : wpoWeak prec gt ge s t) :
    wpoWeak prec gt ge (C.fill s) (C.fill t) := by
  induction C with
  | hole =>
    simp only [TermContext.fill_hole]
    exact h
  | more f l c r ih =>
    simp only [TermContext.fill_more]
    have hge_ct : ge (c.fill s) (c.fill t) := by
      rcases gt_or_ge_of_wpoWeak ih with h1 | h2
      · exact hgt_le_ge h1
      · exact h2
    have hge_top : ge (.func f (l ++ c.fill s :: r)) (.func f (l ++ c.fill t :: r)) := by
      simpa only [TermContext.fill_more, TermContext.fill_hole] using
        hctx_ge (.more f l .hole r) hge_ct
    rw [wpoWeak_iff]
    refine Or.inr ⟨hge_top, Or.inr (Or.inr ⟨f, l ++ c.fill s :: r, f, l ++ c.fill t :: r,
      rfl, rfl, ?_, Or.inr ⟨rfl, by simp, lexExtWeak_iff.mpr (Or.inr ⟨by simp, ?_⟩)⟩⟩)⟩
    · intro v hv
      simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hl | rfl | hr
      · exact wpoStrict_of_mem_args hge_refl hsub (List.mem_append_left _ hl)
      · rw [wpoStrict_iff]
        have hge_sub : ge (.func f (l ++ c.fill s :: r)) (c.fill t) :=
          hge_trans (hsub (Subterm.of_mem_args (by simp))) hge_ct
        exact Or.inr ⟨hge_sub, Or.inl ⟨f, l ++ c.fill s :: r, rfl, c.fill s, by simp, ih⟩⟩
      · exact wpoStrict_of_mem_args hge_refl hsub
          (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
    · intro i hi
      by_cases hlt : i < l.length
      · simp only [List.getElem_append_left hlt]
        exact wpoWeak_refl hge_refl hsub _
      · by_cases heq : i = l.length
        · subst heq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
          exact ih
        · have hge_l : l.length ≤ i := by omega
          simp only [List.length_append, List.length_cons] at hi
          simp only [List.getElem_append_right hge_l]
          obtain ⟨m, hm⟩ : ∃ m, i - l.length = m + 1 := ⟨i - l.length - 1, by omega⟩
          simp only [hm, List.getElem_cons_succ]
          exact wpoWeak_refl hge_refl hsub _

/-- Yamada's Reduction Pair Theorem (`arXiv:2307.14671`, Section 3, line 707):
given a precedence `prec` and a reduction pair `(gt, ge)` such that `gt` is transitive, `ge` is a
preorder satisfying the subterm property, and `gt ≤ ge`, `(wpoStrict prec gt ge,
wpoWeak prec gt ge)` is a reduction pair. -/
theorem wpo_isReductionPair
    (hprec : IsPrecedence prec)
    (hrp : IsReductionPair gt ge)
    (hgt_trans : ∀ {a b c}, gt a b → gt b c → gt a c)
    (hge_refl : ∀ t, ge t t)
    (hge_trans : ∀ {a b c}, ge a b → ge b c → ge a c)
    (hsub : ∀ {s t}, Subterm s t → ge t s)
    (hgt_le_ge : ∀ {s t}, gt s t → ge s t) :
    IsReductionPair (wpoStrict prec gt ge) (wpoWeak prec gt ge) where
  terminating := wpoStrict_terminating hprec hrp.terminating hgt_trans hge_refl hge_trans
    hrp.compat hsub
  compat := wpo_upTo_le hprec.trans hgt_trans hge_refl hge_trans hrp.compat
  subst_gt := fun σ {_ _} h =>
    (wpo_subst_closed hge_refl hsub hrp.subst_gt hrp.subst_ge σ _ _).1 h
  subst_ge := fun σ {_ _} h =>
    (wpo_subst_closed hge_refl hsub hrp.subst_gt hrp.subst_ge σ _ _).2 h
  context_ge := fun C {_ _} h =>
    wpoWeak_context_closed hge_refl hge_trans hsub hrp.context_ge hgt_le_ge C h

/-- For any precedence `prec`, `(rpoStrict prec, rpoWeak prec)` is a reduction pair (corollary of
Yamada's theorem applied to the trivial reduction pair). -/
theorem rpo_isReductionPair {prec : F → F → Prop} (hprec : IsPrecedence prec) :
    IsReductionPair (V := V) (rpoStrict prec) (rpoWeak prec) := by
  rw [← wpoStrict_trivial_eq_rpoStrict, ← wpoWeak_trivial_eq_rpoWeak]
  exact wpo_isReductionPair hprec trivial_isReductionPair
    (fun h => False.elim h) (fun _ => trivial) (fun _ _ => trivial)
    (fun _ => trivial) (fun h => False.elim h)

end YamadaTheorem

section ContextClosureCounterexample

/-- Number of occurrences of symbol `c` in a term over `(Fin 3, Bool)`. -/
private def cexSymCount (c : Fin 3) : Term (Fin 3) Bool → ℕ
  | .var _ => 0
  | .func f ts => (if f = c then 1 else 0) + cexSymCountList c ts
where
  cexSymCountList (c : Fin 3) : List (Term (Fin 3) Bool) → ℕ
    | [] => 0
    | t :: ts => cexSymCount c t + cexSymCountList c ts

/-- Number of occurrences of variable `x` in a term over `(Fin 3, Bool)`. -/
private def cexVarCount (x : Bool) : Term (Fin 3) Bool → ℕ
  | .var y => if y = x then 1 else 0
  | .func _ ts => cexVarCountList x ts
where
  cexVarCountList (x : Bool) : List (Term (Fin 3) Bool) → ℕ
    | [] => 0
    | t :: ts => cexVarCount x t + cexVarCountList x ts

private theorem cexSymCountList_eq (c : Fin 3) (ts : List (Term (Fin 3) Bool)) :
    cexSymCount.cexSymCountList c ts = (ts.map (cexSymCount c)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [cexSymCount.cexSymCountList, ih]

private theorem cexVarCountList_eq (x : Bool) (ts : List (Term (Fin 3) Bool)) :
    cexVarCount.cexVarCountList x ts = (ts.map (cexVarCount x)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [cexVarCount.cexVarCountList, ih]

private theorem cexSymCount_le_of_mem {c : Fin 3} {t : Term (Fin 3) Bool}
    {ts : List (Term (Fin 3) Bool)} (ht : t ∈ ts) :
    cexSymCount c t ≤ (ts.map (cexSymCount c)).sum := by
  induction ts with
  | nil => cases ht
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem cexVarCount_le_of_mem {x : Bool} {t : Term (Fin 3) Bool}
    {ts : List (Term (Fin 3) Bool)} (ht : t ∈ ts) :
    cexVarCount x t ≤ (ts.map (cexVarCount x)).sum := by
  induction ts with
  | nil => cases ht
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem cexSymCount_subterm {c : Fin 3} {s t : Term (Fin 3) Bool} (h : Subterm s t) :
    cexSymCount c s ≤ cexSymCount c t := by
  induction h with
  | refl => exact le_rfl
  | step hmem _ ih =>
    have h1 := cexSymCount_le_of_mem (c := c) hmem
    simp only [cexSymCount, cexSymCountList_eq]
    omega

private theorem cexVarCount_subterm {x : Bool} {s t : Term (Fin 3) Bool} (h : Subterm s t) :
    cexVarCount x s ≤ cexVarCount x t := by
  induction h with
  | refl => exact le_rfl
  | step hmem _ ih =>
    have h1 := cexVarCount_le_of_mem (x := x) hmem
    simp only [cexVarCount, cexVarCountList_eq]
    omega

private theorem cexSymCount_subst (c : Fin 3) (σ : Bool → Term (Fin 3) Bool)
    (t : Term (Fin 3) Bool) :
    cexSymCount c (t.subst σ) =
      cexSymCount c t + cexVarCount false t * cexSymCount c (σ false) +
        cexVarCount true t * cexSymCount c (σ true) := by
  induction t using Term.ind with
  | hvar y =>
    cases y <;> simp [Term.subst_var, cexSymCount, cexVarCount]
  | hfunc f ts ih =>
    simp only [Term.subst_func, cexSymCount, cexVarCount, cexSymCountList_eq, cexVarCountList_eq]
    have hlist : ∀ (us : List (Term (Fin 3) Bool)),
        (∀ u ∈ us, cexSymCount c (u.subst σ) =
          cexSymCount c u + cexVarCount false u * cexSymCount c (σ false) +
            cexVarCount true u * cexSymCount c (σ true)) →
        ((us.map (Term.subst σ)).map (cexSymCount c)).sum =
          (us.map (cexSymCount c)).sum +
            (us.map (cexVarCount false)).sum * cexSymCount c (σ false) +
            (us.map (cexVarCount true)).sum * cexSymCount c (σ true) := by
      intro us hus
      induction us with
      | nil => simp
      | cons u us ihu =>
        simp only [List.map_cons, List.sum_cons]
        rw [hus u (List.mem_cons_self ..),
          ihu (fun v hv => hus v (List.mem_cons_of_mem _ hv)),
          Nat.add_mul, Nat.add_mul]
        omega
    rw [hlist ts ih]
    omega

private theorem cexVarCount_subst (x : Bool) (σ : Bool → Term (Fin 3) Bool)
    (t : Term (Fin 3) Bool) :
    cexVarCount x (t.subst σ) =
      cexVarCount false t * cexVarCount x (σ false) +
        cexVarCount true t * cexVarCount x (σ true) := by
  induction t using Term.ind with
  | hvar y =>
    cases y <;> simp [Term.subst_var, cexVarCount]
  | hfunc f ts ih =>
    simp only [Term.subst_func, cexVarCount, cexVarCountList_eq]
    have hlist : ∀ (us : List (Term (Fin 3) Bool)),
        (∀ u ∈ us, cexVarCount x (u.subst σ) =
          cexVarCount false u * cexVarCount x (σ false) +
            cexVarCount true u * cexVarCount x (σ true)) →
        ((us.map (Term.subst σ)).map (cexVarCount x)).sum =
          (us.map (cexVarCount false)).sum * cexVarCount x (σ false) +
            (us.map (cexVarCount true)).sum * cexVarCount x (σ true) := by
      intro us hus
      induction us with
      | nil => simp
      | cons u us ihu =>
        simp only [List.map_cons, List.sum_cons]
        rw [hus u (List.mem_cons_self ..),
          ihu (fun v hv => hus v (List.mem_cons_of_mem _ hv)),
          Nat.add_mul, Nat.add_mul]
        omega
    exact hlist ts ih

private theorem subst_eq_self_of_cexGround (σ : Bool → Term (Fin 3) Bool)
    {t : Term (Fin 3) Bool} (hg : ∀ x, cexVarCount x t = 0) :
    t.subst σ = t := by
  induction t using Term.ind with
  | hvar y =>
    have h := hg y
    simp [cexVarCount] at h
  | hfunc f ts ih =>
    rw [Term.subst_func]
    congr 1
    conv_rhs => rw [← List.map_id ts]
    apply List.map_congr_left
    intro u hu
    apply ih u hu
    intro x
    have hle := cexVarCount_subterm (x := x) (Subterm.of_mem_args (f := f) hu)
    have h0 := hg x
    omega

/-- Counterexample showing that the inclusion `∀ s t, gt s t → ge s t` is mathematically necessary
for context closure of `wpoWeak` in Yamada's reduction pair theorem (`arXiv:2307.14671`,
Section 3, `main.tex:673–708`): over the 3-symbol signature `Fin 3` and variable set `Bool`,
there exist a precedence `prec` and a reduction pair `(gt, ge)` with `gt` transitive and `ge` a
preorder satisfying the subterm property, for which `(wpoStrict prec gt ge, wpoWeak prec gt ge)`
fails to be a reduction pair (context closure of `wpoWeak` fails). -/
theorem wpo_isReductionPair_requires_gt_le_ge :
    ∃ (prec : Fin 3 → Fin 3 → Prop) (gt ge : Term (Fin 3) Bool → Term (Fin 3) Bool → Prop),
      IsPrecedence prec ∧
      IsReductionPair gt ge ∧
      (∀ {a b c}, gt a b → gt b c → gt a c) ∧
      (∀ t, ge t t) ∧
      (∀ {a b c}, ge a b → ge b c → ge a c) ∧
      (∀ {s t}, Subterm s t → ge t s) ∧
      ¬ IsReductionPair (wpoStrict prec gt ge) (wpoWeak prec gt ge) := by
  let prec : Fin 3 → Fin 3 → Prop := fun _ _ => False
  let ge : Term (Fin 3) Bool → Term (Fin 3) Bool → Prop := fun s t =>
    (∀ c, cexSymCount c t ≤ cexSymCount c s) ∧ (∀ x, cexVarCount x t ≤ cexVarCount x s)
  let gt : Term (Fin 3) Bool → Term (Fin 3) Bool → Prop := fun s t =>
    cexSymCount 1 t < cexSymCount 1 s ∧ cexSymCount 0 t = 0 ∧ (∀ x, cexVarCount x t = 0)
  refine ⟨prec, gt, ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun h => False.elim h, ⟨fun _ => Acc.intro _ fun _ h => False.elim h⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun t => ?_⟩
      have hwf : WellFounded (InvImage (· < ·) (cexSymCount 1)) :=
        InvImage.wf (cexSymCount 1) Nat.lt_wfRel.wf
      exact (hwf.apply t).rec fun a _ ih =>
        Acc.intro a fun b hab => ih b hab.1
    · rintro a b ⟨x, hax, y, hxy, hyb⟩
      exact ⟨Nat.lt_of_le_of_lt (hyb.1 1) (Nat.lt_of_lt_of_le hxy.1 (hax.1 1)),
        Nat.eq_zero_of_le_zero (hxy.2.1 ▸ hyb.1 0),
        fun v => Nat.eq_zero_of_le_zero (hxy.2.2 v ▸ hyb.2 v)⟩
    · intro σ s t h
      rw [subst_eq_self_of_cexGround σ h.2.2]
      have hs : cexSymCount 1 s ≤ cexSymCount 1 (s.subst σ) := by
        rw [cexSymCount_subst]; omega
      exact ⟨Nat.lt_of_lt_of_le h.1 hs, h.2.1, h.2.2⟩
    · intro σ s t h
      refine ⟨fun c => ?_, fun x => ?_⟩
      · rw [cexSymCount_subst, cexSymCount_subst]
        have h0 := h.1 c
        have h1 := Nat.mul_le_mul_right (cexSymCount c (σ false)) (h.2 false)
        have h2 := Nat.mul_le_mul_right (cexSymCount c (σ true)) (h.2 true)
        omega
      · rw [cexVarCount_subst, cexVarCount_subst]
        have h1 := Nat.mul_le_mul_right (cexVarCount x (σ false)) (h.2 false)
        have h2 := Nat.mul_le_mul_right (cexVarCount x (σ true)) (h.2 true)
        omega
    · intro C s t h
      induction C with
      | hole => simpa only [TermContext.fill_hole] using h
      | more f l c r ih =>
        refine ⟨fun sym => ?_, fun x => ?_⟩
        · simp only [TermContext.fill_more, cexSymCount, cexSymCountList_eq,
            List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          have := ih.1 sym; omega
        · simp only [TermContext.fill_more, cexVarCount, cexVarCountList_eq,
            List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          have := ih.2 x; omega
  · intro a b c hab hbc
    exact ⟨Nat.lt_trans hbc.1 hab.1, hbc.2.1, hbc.2.2⟩
  · intro t; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · intro a b c hab hbc
    exact ⟨fun sym => le_trans (hbc.1 sym) (hab.1 sym),
      fun x => le_trans (hbc.2 x) (hab.2 x)⟩
  · intro s t hsub
    exact ⟨fun _ => cexSymCount_subterm hsub, fun _ => cexVarCount_subterm hsub⟩
  · intro hrp
    let s : Term (Fin 3) Bool := .func 1 []
    let t : Term (Fin 3) Bool := .func 2 []
    let C : TermContext (Fin 3) Bool := .more 0 [] .hole []
    have hgt : gt s t := by
      refine ⟨?_, ?_, fun _ => rfl⟩ <;> decide
    have hw : wpoWeak prec gt ge s t := (wpoWeak_iff (prec := prec) (gt := gt) (ge := ge) s t).mpr
      (Or.inl hgt)
    have hcw : wpoWeak prec gt ge (C.fill s) (C.fill t) := hrp.context_ge C hw
    rw [wpoWeak_iff] at hcw
    rcases hcw with h1 | ⟨h2, _⟩
    · have h0 : cexSymCount 0 (C.fill t) = 0 := h1.2.1
      simp [C, t, TermContext.fill_more, TermContext.fill_hole, cexSymCount,
        cexSymCount.cexSymCountList] at h0
    · have hb : cexSymCount 2 (C.fill t) ≤ cexSymCount 2 (C.fill s) := h2.1 2
      simp [C, s, t, TermContext.fill_more, TermContext.fill_hole, cexSymCount,
        cexSymCount.cexSymCountList] at hb

end ContextClosureCounterexample

end Papers.arxiv_2307_14671
