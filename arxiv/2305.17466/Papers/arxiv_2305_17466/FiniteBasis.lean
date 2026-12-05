module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskiǐ, "Semiring
   identities in the semigroup $B_0$", arXiv:2305.17466v1, https://arxiv.org/abs/2305.17466v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17466.PrecedenceInvariance

/-!
# Lemma 7 and Theorem 1 (Soundness & Chain Completeness) for $B_0$

This module formalizes Lemma 7 (`\label{final}`) and the sound and chain-poset parts of
Theorem 1 (`\label{main}`) from Vyacheslav Yu. Shaprynskiǐ, *Semiring identities in the
semigroup $B_0$* (`arXiv:2305.17466`):

- **Lemma 7** (`lemma7_derives_of_invariants`, `\label{final}`, lines 333–351): holds
  unconditionally — every identity $\mathbf{p} \approx \mathbf{q}$ satisfying
  $c(\mathbf{p}) = c(\mathbf{q})$, $R(\mathbf{p}) = R(\mathbf{q})$, and
  ${\xrightarrow{\mathbf{p}}} = {\xrightarrow{\mathbf{q}}}$ follows syntactically from
  `baseAxioms = aiAxioms ∪ Σ`.
- **Theorem 1 (soundness)** (`theorem1_soundness_brandtB0`): holds unconditionally — every
  identity in `baseAxioms` holds in the 4-element flat semiring $B_0$.
- **Theorem 1 (completeness for chain rare-letter posets)**
  (`theorem1_derives_of_satisfies_brandtB0_of_isChain`): establishes the sharp chain-poset
  special case of completeness — every identity $\mathbf{p} \approx \mathbf{q}$ satisfied by
  $B_0$ whose rare-letter poset $(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$ is
  a chain is syntactically derivable from `baseAxioms = aiAxioms ∪ Σ`.

The full completeness claim of Theorem 1 (`\label{main}`, lines 91–109) is refuted in
`Counterexample.lean` (`theorem1_disproof_not_isBasisFor`, `theorem1_disproof_not_derives`).

## Source correspondence

- Source: `main.tex` (`arXiv:2305.17466`).
- Lemma 7 (`\label{final}`, lines 333–351): `lemma7_derives_of_invariants`.
- Theorem 1 (`\label{main}`, lines 91–109 & 353): `theorem1_soundness_brandtB0`,
  `theorem1_derives_of_satisfies_brandtB0_of_isChain`.

## Formalization notes

- Full completeness of `baseAxioms` for $B_0$ fails for non-chain rare-letter posets; see
  `Counterexample.lean` (`theorem1_disproof_not_isBasisFor`, `theorem1_disproof_not_derives`)
  and `Papers/arxiv-2305.17466/README.md` (`## Refuted Key Results` and
  `## Formalization Notes`).
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

namespace Papers.arxiv_2305_17466

section FiniteBasisProof

variable {α : Type u}

/-! ### Lemma 7 (`\label{final}`) -/

private lemma prefix_extend_sigmaLe [DecidableEq α] {p q : addIdempSemiring.Term α}
    (hvars : p.varFinset = q.varFinset) (hrare : rareLetters p = rareLetters q)
    (hprec : Precedes p = Precedes q) {w : FreeSemigroup α} (hw : SigmaLe p w.toTerm) :
    ∀ (l₁ : List α) (hl₁ : l₁ ≠ []), (∃ l₂ : List α, w.toList = l₁ ++ l₂) →
      ∃ l'₂ : List α, SigmaLe q
        (FreeSemigroup.ofList (l₁ ++ l'₂) (List.append_ne_nil_of_left_ne_nil hl₁ l'₂)).toTerm := by
  intro l₁
  induction l₁ using List.reverseRecOn with
  | nil => intro hl₁ _; exact (hl₁ rfl).elim
  | append_singleton l'₁ x ih =>
    intro _ ⟨l₂, hw_eq⟩
    cases l'₁ with
    | nil =>
      -- Induction base: l₁ = [x]
      have hx_in_p : x ∈ p.varFinset := vars_subset_of_sigmaLe hw
        (FreeSemigroup.mem_vars.mpr (by simp [hw_eq]))
      have hx_in_q : x ∈ q.varFinset := hvars ▸ hx_in_p
      rw [Term.varFinset_eq_biUnion_vars, Finset.mem_biUnion] at hx_in_q
      rcases hx_in_q with ⟨u, hu, hxu⟩
      rcases List.append_of_mem (FreeSemigroup.mem_vars.mp hxu) with ⟨u₁, u₂, hu_eq⟩
      have hu1_no : ∀ y ∈ u₁, ¬ IsRare q y := by
        intro y hy hyr
        rcases List.append_of_mem hy with ⟨s₁, s₂, hu1_eq⟩
        have hyx_q : Precedes q y x :=
          Or.inr ⟨u, sigmaLe_of_mem_wordSupport hu, s₁, s₂, u₂,
            by simp [hu_eq, hu1_eq, List.append_assoc]⟩
        have hyx_p : Precedes p y x := hprec ▸ hyx_q
        have hy_rp : y ∈ rareLetters p := hrare ▸ (mem_rareLetters.mpr hyr)
        have hnd : ¬ IsDegenerate p := fun hdeg ↦ by
          have hy' := hy_rp; rw [hdeg] at hy'; exact Finset.notMem_empty y hy'
        have hC := rareLetters_inter_vars_isMaxChain hnd hw
        let yc : RarePoset p := ⟨y, hy_rp⟩
        have hch : IsChain (fun a b : RarePoset p ↦ a ≤ b)
            (insert yc {a : RarePoset p | a.1 ∈ w.vars}) := by
          refine hC.1.insert fun c hc _ ↦ ?_
          rcases List.append_of_mem (FreeSemigroup.mem_vars.mp hc) with ⟨b₁, b₂, hc_eq⟩
          have hxc_p : Precedes p x c.1 := by
            rw [hw_eq, List.nil_append, List.singleton_append] at hc_eq
            cases b₁ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hc_eq
              exact hc_eq.1 ▸ precedes_refl p x
            | cons b₀ bs =>
              simp only [List.cons_append, List.cons.injEq] at hc_eq
              exact Or.inr ⟨w, hw, [], bs, b₂, by simp [hw_eq, hc_eq.2]⟩
          exact Or.inl (precedes_trans hyx_p hxc_p)
        have heq_ch := hC.2 hch (Set.subset_insert _ _)
        have hy_in : yc ∈ {a : RarePoset p | a.1 ∈ w.vars} :=
          heq_ch ▸ Set.mem_insert yc _
        have hy_w : y ∈ w.toList := FreeSemigroup.mem_vars.mp hy_in
        rw [hw_eq, List.nil_append, List.singleton_append, List.mem_cons] at hy_w
        rcases hy_w with rfl | hyl2
        · exact hyr.2 u (sigmaLe_of_mem_wordSupport hu)
            ⟨s₁, s₂, u₂, by simp [hu_eq, hu1_eq, List.append_assoc]⟩
        · rcases List.append_of_mem hyl2 with ⟨t₁, t₂, hl2_eq⟩
          have hxy_p : Precedes p x y :=
            Or.inr ⟨w, hw, [], t₁, t₂, by simp [hw_eq, hl2_eq]⟩
          have hyx_eq := precedes_antisymm_of_isRare (mem_rareLetters.mp hy_rp) hyx_p hxy_p
          subst hyx_eq
          exact hyr.2 u (sigmaLe_of_mem_wordSupport hu)
            ⟨s₁, s₂, u₂, by simp [hu_eq, hu1_eq, List.append_assoc]⟩
      have hu_sq := squaring_lemma (p := q) [] u₁ (x :: u₂) (by simp) (by simp)
        (by have heq : FreeSemigroup.ofList ([] ++ u₁ ++ (x :: u₂)) (by simp) = u :=
              FreeSemigroup.toList_injective (by simp [hu_eq])
            rw [heq]; exact sigmaLe_of_mem_wordSupport hu)
        hu1_no
      have hdel := sigmaLe_sqList_prefix u₁ (x :: u₂) (List.cons_ne_nil x u₂)
      have heq1 : FreeSemigroup.ofList ([] ++ sqList u₁ ++ (x :: u₂)) (by simp) =
          FreeSemigroup.ofList (sqList u₁ ++ (x :: u₂))
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x u₂)) :=
        FreeSemigroup.toList_injective rfl
      refine ⟨u₂, ?_⟩
      have heq2 : FreeSemigroup.ofList ((([] : List α) ++ [x]) ++ u₂)
          (List.append_ne_nil_of_left_ne_nil (by simp) u₂) =
          FreeSemigroup.ofList (x :: u₂) (List.cons_ne_nil x u₂) :=
        FreeSemigroup.toList_injective rfl
      rw [heq2]
      exact sigmaLe_trans (heq1 ▸ hu_sq) hdel
    | cons a as =>
      -- Induction step: l'₁ = a :: as ≠ []
      have hl'₁_ne' : a :: as ≠ [] := List.cons_ne_nil a as
      obtain ⟨w'₂, hw'₂⟩ := ih hl'₁_ne' ⟨[x] ++ l₂, by simp [hw_eq, List.append_assoc]⟩
      have hrev_ne : (a :: as).reverse ≠ [] := by simp
      obtain ⟨y, rev_tail, hrev⟩ : ∃ y rev_tail, (a :: as).reverse = y :: rev_tail := by
        cases h : (a :: as).reverse with
        | nil => exact (hrev_ne h).elim
        | cons y rev_tail => exact ⟨y, rev_tail, rfl⟩
      let l''₁ : List α := rev_tail.reverse
      have hy_eq : a :: as = l''₁ ++ [y] := by
        have h1 := congr_arg List.reverse hrev
        simpa [l''₁] using h1
      have hw_full : w.toList = l''₁ ++ [y] ++ [x] ++ l₂ := by
        simpa [hy_eq, List.append_assoc] using hw_eq
      by_cases hyx : y = x
      · rw [hyx] at hw_full
        have hx_nrp : ¬ IsRare p x := fun hxr ↦
          hxr.2 w hw ⟨l''₁, [], l₂, by simp [hw_full]⟩
        have hx_nrq : ¬ IsRare q x := fun hxq ↦
          hx_nrp (mem_rareLetters.mp (hrare ▸ (mem_rareLetters.mpr hxq)))
        have hsq := squaring_lemma (p := q) l''₁ [x] w'₂ (by simp) (by simp)
          (by have heq : FreeSemigroup.ofList (l''₁ ++ [x] ++ w'₂) (by simp) =
                FreeSemigroup.ofList ((a :: as) ++ w'₂)
                  (List.append_ne_nil_of_left_ne_nil hl'₁_ne' w'₂) :=
                FreeSemigroup.toList_injective (by simp [hy_eq, hyx, List.append_assoc])
              rwa [heq])
          (fun z hz ↦ by simp only [List.mem_singleton] at hz; subst hz; exact hx_nrq)
        refine ⟨w'₂, ?_⟩
        have heq_out : FreeSemigroup.ofList (l''₁ ++ sqList [x] ++ w'₂) (by simp) =
            FreeSemigroup.ofList (((a :: as) ++ [x]) ++ w'₂)
              (List.append_ne_nil_of_left_ne_nil (by simp) w'₂) :=
          FreeSemigroup.toList_injective (by simp [hy_eq, hyx, List.append_assoc])
        rwa [heq_out] at hsq
      · have hyx_p : Precedes p y x :=
          Or.inr ⟨w, hw, l''₁, [], l₂, by simp [hw_full]⟩
        have hyx_q : Precedes q y x := hprec ▸ hyx_p
        rcases hyx_q with rfl | ⟨v, hv, v₁, v₂, v₃, hv_eq⟩
        · exact (hyx rfl).elim
        · have hv2_no : ∀ z ∈ v₂, ¬ IsRare q z := by
            intro z hz hzr
            rcases List.append_of_mem hz with ⟨s₁, s₂, hv2_eq⟩
            have hyz_q : Precedes q y z :=
              Or.inr ⟨v, hv, v₁, s₁, s₂ ++ [x] ++ v₃, by simp [hv_eq, hv2_eq, List.append_assoc]⟩
            have hzx_q : Precedes q z x :=
              Or.inr ⟨v, hv, v₁ ++ [y] ++ s₁, s₂, v₃, by simp [hv_eq, hv2_eq, List.append_assoc]⟩
            have hyz_p : Precedes p y z := hprec ▸ hyz_q
            have hzx_p : Precedes p z x := hprec ▸ hzx_q
            have hz_rp : z ∈ rareLetters p := hrare ▸ (mem_rareLetters.mpr hzr)
            have hnd : ¬ IsDegenerate p := fun hdeg ↦ by
              have hz' := hz_rp; rw [hdeg] at hz'; exact Finset.notMem_empty z hz'
            have hC := rareLetters_inter_vars_isMaxChain hnd hw
            let zc : RarePoset p := ⟨z, hz_rp⟩
            have hch : IsChain (fun a b : RarePoset p ↦ a ≤ b)
                (insert zc {a : RarePoset p | a.1 ∈ w.vars}) := by
              refine hC.1.insert fun c hc _ ↦ ?_
              have hc_mem : c.1 ∈ w.toList := FreeSemigroup.mem_vars.mp hc
              rw [hw_full] at hc_mem
              simp only [List.mem_append, List.mem_singleton] at hc_mem
              rcases hc_mem with ((hc1 | hc_y) | hc_x) | hc2
              · rcases List.append_of_mem hc1 with ⟨a₁, a₂, hca⟩
                have hcy : Precedes p c.1 y :=
                  Or.inr ⟨w, hw, a₁, a₂, [x] ++ l₂, by simp [hw_full, hca, List.append_assoc]⟩
                exact Or.inr (precedes_trans hcy hyz_p)
              · exact Or.inr (by change Precedes p c.1 zc.1; dsimp [zc]; rw [hc_y]; exact hyz_p)
              · exact Or.inl (by change Precedes p zc.1 c.1; dsimp [zc]; rw [hc_x]; exact hzx_p)
              · rcases List.append_of_mem hc2 with ⟨a₁, a₂, hca⟩
                have hxc : Precedes p x c.1 :=
                  Or.inr ⟨w, hw, l''₁ ++ [y], a₁, a₂, by simp [hw_full, hca, List.append_assoc]⟩
                exact Or.inl (precedes_trans hzx_p hxc)
            have heq_ch := hC.2 hch (Set.subset_insert _ _)
            have hz_in : zc ∈ {a : RarePoset p | a.1 ∈ w.vars} :=
              heq_ch ▸ Set.mem_insert zc _
            have hz_w : z ∈ w.toList := FreeSemigroup.mem_vars.mp hz_in
            rw [hw_full] at hz_w
            simp only [List.mem_append, List.mem_singleton] at hz_w
            rcases hz_w with ((hz1 | rfl) | rfl) | hz2
            · rcases List.append_of_mem hz1 with ⟨a₁, a₂, hza⟩
              have hzy_p : Precedes p z y :=
                Or.inr ⟨w, hw, a₁, a₂, [x] ++ l₂, by simp [hw_full, hza, List.append_assoc]⟩
              have hyz_eq := precedes_antisymm_of_isRare (mem_rareLetters.mp hz_rp) hzy_p hyz_p
              subst hyz_eq
              exact hzr.2 v hv ⟨v₁, s₁, s₂ ++ [x] ++ v₃, by simp [hv_eq, hv2_eq, List.append_assoc]⟩
            · exact hzr.2 v hv ⟨v₁, s₁, s₂ ++ [x] ++ v₃, by simp [hv_eq, hv2_eq, List.append_assoc]⟩
            · exact hzr.2 v hv ⟨v₁ ++ [y] ++ s₁, s₂, v₃, by simp [hv_eq, hv2_eq, List.append_assoc]⟩
            · rcases List.append_of_mem hz2 with ⟨a₁, a₂, hza⟩
              have hxz_p : Precedes p x z :=
                Or.inr ⟨w, hw, l''₁ ++ [y], a₁, a₂, by simp [hw_full, hza, List.append_assoc]⟩
              have hxz_eq := precedes_antisymm_of_isRare (mem_rareLetters.mp hz_rp) hzx_p hxz_p
              subst hxz_eq
              exact hzr.2 v hv ⟨v₁ ++ [y] ++ s₁, s₂, v₃, by simp [hv_eq, hv2_eq, List.append_assoc]⟩
          have hv_sq := squaring_lemma (p := q) (v₁ ++ [y]) v₂ ([x] ++ v₃) (by simp) (by simp)
            (by have heq : FreeSemigroup.ofList ((v₁ ++ [y]) ++ v₂ ++ ([x] ++ v₃)) (by simp) = v :=
                  FreeSemigroup.toList_injective (by simp [hv_eq, List.append_assoc])
                rw [heq]; exact hv)
            hv2_no
          have hv_yx : SigmaLe q
              (FreeSemigroup.ofList ((v₁ ++ [y]) ++ ([x] ++ v₃)) (by simp)).toTerm :=
            sigmaLe_trans hv_sq
              (sigmaLe_sqList_infix (v₁ ++ [y]) v₂ ([x] ++ v₃) (by simp) (by simp))
          have hw_wrap : FreeSemigroup.ofList ((a :: as) ++ w'₂)
              (List.append_ne_nil_of_left_ne_nil hl'₁_ne' w'₂) =
              FreeSemigroup.wrapList l''₁ (FreeSemigroup.of y) w'₂ :=
            FreeSemigroup.toList_injective (by simp [hy_eq, List.append_assoc])
          have hv_wrap : FreeSemigroup.ofList ((v₁ ++ [y]) ++ ([x] ++ v₃)) (by simp) =
              FreeSemigroup.wrapList v₁ (FreeSemigroup.of y) ([x] ++ v₃) :=
            FreeSemigroup.toList_injective (by simp [List.append_assoc])
          have hcross := sigmaLe_crossing_list l''₁ (FreeSemigroup.of y) w'₂ v₁ ([x] ++ v₃)
          have hres :=
            sigmaLe_trans (sigmaLe_add_of_sigmaLe (hw_wrap ▸ hw'₂) (hv_wrap ▸ hv_yx)) hcross
          refine ⟨v₃, ?_⟩
          have heq_res : FreeSemigroup.wrapList l''₁ (FreeSemigroup.of y) ([x] ++ v₃) =
              FreeSemigroup.ofList (((a :: as) ++ [x]) ++ v₃)
                (List.append_ne_nil_of_left_ne_nil (by simp) v₃) :=
            FreeSemigroup.toList_injective (by simp [hy_eq, List.append_assoc])
          rwa [heq_res] at hres

private lemma sigmaLe_of_invariants [DecidableEq α] {p q : addIdempSemiring.Term α}
    (hvars : p.varFinset = q.varFinset) (hrare : rareLetters p = rareLetters q)
    (hprec : Precedes p = Precedes q) :
    SigmaLe q p := by
  rw [sigmaLe_iff_forall_mem_wordSupport]
  intro w hw
  have hw_p : SigmaLe p w.toTerm := sigmaLe_of_mem_wordSupport hw
  have hw_ne : w.toList ≠ [] := w.toList_ne_nil
  obtain ⟨w', hw'⟩ := prefix_extend_sigmaLe hvars hrare hprec hw_p w.toList hw_ne ⟨[], by simp⟩
  have hw'_no : ∀ z ∈ w', ¬ IsRare q z := by
    intro z hz hzr
    have hz_rp : z ∈ rareLetters p := hrare ▸ (mem_rareLetters.mpr hzr)
    have hnd : ¬ IsDegenerate p := fun hdeg ↦ by
      have hz' := hz_rp; rw [hdeg] at hz'; exact Finset.notMem_empty z hz'
    have hC := rareLetters_inter_vars_isMaxChain hnd hw_p
    let zc : RarePoset p := ⟨z, hz_rp⟩
    let ww' := FreeSemigroup.ofList (w.toList ++ w') (List.append_ne_nil_of_left_ne_nil hw_ne w')
    rcases List.append_of_mem hz with ⟨a₁, a₂, hw'_eq⟩
    have hch : IsChain (fun a b : RarePoset p ↦ a ≤ b)
        (insert zc {a : RarePoset p | a.1 ∈ w.vars}) := by
      refine hC.1.insert fun c hc _ ↦ ?_
      rcases List.append_of_mem (FreeSemigroup.mem_vars.mp hc) with ⟨b₁, b₂, hw_eq⟩
      have hcz_q : Precedes q c.1 z :=
        Or.inr ⟨ww', hw', b₁, b₂ ++ a₁, a₂, by simp [ww', hw_eq, hw'_eq, List.append_assoc]⟩
      exact Or.inr (by change Precedes p c.1 zc.1; dsimp [zc]; rw [hprec]; exact hcz_q)
    have heq_ch := hC.2 hch (Set.subset_insert _ _)
    have hz_in : zc ∈ {a : RarePoset p | a.1 ∈ w.vars} :=
      heq_ch ▸ Set.mem_insert zc _
    have hz_w : z ∈ w.toList := FreeSemigroup.mem_vars.mp hz_in
    rcases List.append_of_mem hz_w with ⟨b₁, b₂, hw_eq⟩
    exact hzr.2 ww' hw' ⟨b₁, b₂ ++ a₁, a₂, by simp [ww', hw_eq, hw'_eq, List.append_assoc]⟩
  have hsq := squaring_lemma (p := q) w.toList w' [] (by simp [hw_ne]) (by simp [hw_ne])
    (by have heq : FreeSemigroup.ofList (w.toList ++ w' ++ []) (by simp [hw_ne]) =
          FreeSemigroup.ofList (w.toList ++ w') (List.append_ne_nil_of_left_ne_nil hw_ne w') :=
          FreeSemigroup.toList_injective (by simp)
        rwa [heq])
    hw'_no
  have hdel := sigmaLe_sqList_suffix w.toList w' hw_ne
  have heq1 : FreeSemigroup.ofList (w.toList ++ sqList w' ++ []) (by simp [hw_ne]) =
      FreeSemigroup.ofList (w.toList ++ sqList w') (List.append_ne_nil_of_left_ne_nil hw_ne _) :=
    FreeSemigroup.toList_injective (by simp)
  have heq2 : FreeSemigroup.ofList w.toList hw_ne = w := FreeSemigroup.toList_injective (by simp)
  exact heq2 ▸ sigmaLe_trans (heq1 ▸ hsq) hdel

/-- **Lemma 7** (`\label{final}`): Every identity $\mathbf{p} \approx \mathbf{q}$ satisfying
$c(\mathbf{p}) = c(\mathbf{q})$, $R(\mathbf{p}) = R(\mathbf{q})$, and
${\xrightarrow{\mathbf{p}}} = {\xrightarrow{\mathbf{q}}}$ is syntactically derivable from
`aiAxioms ∪ Σ`. -/
theorem lemma7_derives_of_invariants [DecidableEq α]
    {p q : addIdempSemiring.Term α}
    (hvars : p.varFinset = q.varFinset) (hrare : rareLetters p = rareLetters q)
    (hprec : Precedes p = Precedes q) :
    SigmaEq p q :=
  sigmaEq_of_sigmaLe_of_sigmaLe
    (sigmaLe_of_invariants hvars.symm hrare.symm hprec.symm)
    (sigmaLe_of_invariants hvars hrare hprec)

/-! ### Theorem 1 (`\label{main}`): Soundness & Chain Completeness in $B_0$ -/

/-- **Theorem 1 (Soundness)** (`\label{main}`): Every identity in `baseAxioms = aiAxioms ∪ Σ`
is satisfied by the 4-element flat semiring $B_0$. -/
theorem theorem1_soundness_brandtB0 :
    ∀ e ∈ baseAxioms, SatisfiesEquation BrandtB0 e.2.1 e.2.2 := by
  intro e he
  rcases he with hai | hsig
  · exact satisfies_aiAxioms e (Finset.mem_coe.mp hai)
  · exact satisfies_sigmaFinEquations_brandtB0 e (Or.inr hsig)

/-- **Theorem 1 (Completeness for Chain Rare-Letter Posets)** (`\label{main}`):
Every identity $\mathbf{p} \approx \mathbf{q}$ satisfied by $B_0$ whose rare-letter poset
$(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$ is a chain is syntactically
derivable from `baseAxioms = aiAxioms ∪ Σ`. -/
theorem theorem1_derives_of_satisfies_brandtB0_of_isChain [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q)
    (hchain_p : IsChain (fun a b : RarePoset p ↦ a ≤ b) Set.univ) :
    Derives baseAxioms p q := by
  obtain ⟨hvars, hrare, hprec⟩ := lemma6_invariants_of_satisfies_brandtB0_of_isChain h hchain_p
  exact lemma7_derives_of_invariants hvars hrare hprec

end FiniteBasisProof

end Papers.arxiv_2305_17466
