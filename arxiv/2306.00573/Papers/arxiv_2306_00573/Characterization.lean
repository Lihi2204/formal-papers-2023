module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Helmut Seidl, "Checking
   in Polynomial Time whether or not a Regular Tree Language is Deterministic Top-Down",
   arXiv:2306.00573, https://arxiv.org/abs/2306.00573. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00573.Defs
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Basic.Finite.Set
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Conflict Characterization of Deterministic Top-Down Regular Tree Languages

Formalization of Section 3 (Lemmas 7, 8, 10, Claims 1–2, and Theorem 11) of
Sebastian Maneth and Helmut Seidl, *"Checking in Polynomial Time whether or not a Regular Tree
Language is Deterministic Top-Down"* (`arXiv:2306.00573`).

## Main results

* `Papers.arxiv_2306_00573.DBA.not_isDeterministicTopDown_of_hasConflict`
  (Lemma 7): if a DBA (reduced, or reduced up to trap states) has a
  conflict, then `L(A)` is not deterministic top-down.
* `Papers.arxiv_2306_00573.DBA.associatedDTA_exists_run_of_run` (Claim 1, in Lemma 8): every
  `A`-run `r` with `r(ε) ∈ Q₀` is covered pointwise by an `A'`-run starting at `Q₀`.
* `Papers.arxiv_2306_00573.DBA.language_subset_associatedDTA`
  (Lemma 8): `L(A) ⊆ L(A')` for every DBA `A`.
* `Papers.arxiv_2306_00573.DBA.associatedDTA_acceptsFrom_subset` (Claim 2, in Lemma 10): under
  completeness, reachability up to trap states, and conflict-freeness, any context-separated
  nonempty subset `Q₀` satisfies `L(A'_{Q₀}) ⊆ ⋃_{q ∈ Q₀} L(A_q)`.
* `Papers.arxiv_2306_00573.DBA.associatedDTA_language_eq`
  (Lemma 10): if a completed DBA `A` has no conflicts, then `L(A') = L(A)`.
* `Papers.arxiv_2306_00573.DBA.isDeterministicTopDown_iff_not_hasConflict`,
  `Papers.arxiv_2306_00573.DBA.complete_isDeterministicTopDown_iff_not_hasConflict`,
  `Papers.arxiv_2306_00573.DBA.isDeterministicTopDown_iff_not_reduce_complete_hasConflict`
  (Theorem 11): the language of a completed DBA is deterministic top-down iff it has no conflicts.
-/

public section

namespace Papers.arxiv_2306_00573

universe u v

namespace DBA

variable {R : RankedAlphabet.{u}} {Q : Type v}

/-! ### Lemma 7 -/

/-- **Lemma 7 (`main.tex:492-513`)**: If a DBA `A` (reduced up to trap
states, which covers both every reduced DBA and the completion of every reduced DBA) has a
conflict, then `L(A)` is not deterministic top-down. -/
theorem not_isDeterministicTopDown_of_hasConflict {A : DBA R Q}
    (hred : A.IsReducedUpToTrap) (hconf : A.HasConflict) :
    ¬ IsDeterministicTopDown A.language := by
  intro hdtd
  obtain ⟨q, q', q'', hconf'⟩ := A.hasConflict_iff.mp hconf
  obtain ⟨f, _, c, p, p', j, hδ1, hδ2, hδ3, ⟨r, hr, hrc⟩, ⟨r', hr', hr'c⟩, hnot⟩ :=
    (A.isConflict_iff q q' q'').mp hconf'
  have hp_reach : ∀ i, ∃ t, A.eval t = some (p i) := fun i =>
    (A.reachable_iff (p i)).mp (A.reachable_of_delta_evalContext_mem_final hred hδ1 hr hrc i)
  have hp'_reach : ∀ i, ∃ t, A.eval t = some (p' i) := fun i =>
    (A.reachable_iff (p' i)).mp (A.reachable_of_delta_evalContext_mem_final hred hδ2 hr' hr'c i)
  choose ts hts using hp_reach
  choose ts' hts' using hp'_reach
  have ht1 : c.plug (.node f ts) ∈ A.language := by
    rw [A.mem_language_iff]
    refine ⟨r, hr, ?_⟩
    rw [A.eval_plug, (A.eval_node_eq_some_iff f ts q).mpr ⟨p, hts, hδ1⟩, Option.bind_some, hrc]
  have ht2 : c.plug (.node f ts') ∈ A.language := by
    rw [A.mem_language_iff]
    refine ⟨r', hr', ?_⟩
    rw [A.eval_plug, (A.eval_node_eq_some_iff f ts' q').mpr ⟨p', hts', hδ2⟩, Option.bind_some, hr'c]
  have hex : c.plug (.node f (Function.update ts j (ts' j))) ∈ A.language :=
    hdtd.hasExchangeProperty.plug_exchange c f ts ts' ht1 ht2 j
  have hupd_eval : A.eval (.node f (Function.update ts j (ts' j))) = some q'' := by
    rw [A.eval_node_eq_some_iff]
    refine ⟨Function.update p j (p' j), ?_, hδ3⟩
    intro i
    by_cases hij : i = j
    · subst hij
      simp [hts']
    · simp [Function.update_of_ne hij, hts]
  obtain ⟨r'', hr'', hr''_ev⟩ := (A.mem_language_iff _).mp hex
  rw [A.eval_plug, hupd_eval, Option.bind_some] at hr''_ev
  exact hnot r'' hr'' hr''_ev

/-- Specialization of Lemma 7 to a reduced DBA. -/
theorem not_isDeterministicTopDown_of_isReduced_hasConflict {A : DBA R Q}
    (hred : A.IsReduced) (hconf : A.HasConflict) :
    ¬ IsDeterministicTopDown A.language :=
  not_isDeterministicTopDown_of_hasConflict hred.isReducedUpToTrap hconf

/-- Specialization of Lemma 7 to the completion of a reduced DBA. -/
theorem not_isDeterministicTopDown_complete_of_hasConflict {A : DBA R Q}
    (hred : A.IsReduced) (hconf : A.complete.HasConflict) :
    ¬ IsDeterministicTopDown A.complete.language :=
  not_isDeterministicTopDown_of_hasConflict hred.complete_isReducedUpToTrap hconf

/-! ### Claim 1 and Lemma 8 -/

/-- **Claim 1 (`main.tex:556-562`)**: For every tree `t`, `A`-run `r` on `t`, and subset
`Q₀ ⊆ Q` containing `r(ε)`, there exists an `A'`-run `r'` on `t` with `r'(ε) = Q₀` and
`r(u) ∈ r'(u)` for all nodes `u ∈ N(t)`. -/
theorem associatedDTA_exists_run_of_run (A : DBA R Q) (t : Tree R) {r : List ℕ → Q}
    (hr : A.IsRun t r) {Q₀ : Set Q} (hQ₀ : r [] ∈ Q₀) :
    ∃ r' : List ℕ → Set Q,
      A.associatedDTA.IsRun t r' ∧ r' [] = Q₀ ∧ ∀ u ∈ t.nodes, r u ∈ r' u := by
  induction t generalizing r Q₀ with
  | node f cs ih =>
    obtain ⟨hroot_δ, hsub_run⟩ := (A.isRun_node_iff f cs r).mp hr
    by_cases hk : R.arity f = 0
    · have hδ : A.delta f (elimZeroArity hk) = some (r []) := by
        have hfun : (fun i : Fin (R.arity f) => r [i.val]) = elimZeroArity hk := by
          funext i
          exact False.elim (Nat.not_lt_zero i.val (hk ▸ i.isLt))
        simpa [hfun] using hroot_δ
      obtain ⟨qs, hqs⟩ := (A.associatedDTA_delta_zero_iff Q₀ f hk).mpr ⟨r [], hQ₀, hδ⟩
      refine ⟨fun _ => Q₀,
        (A.associatedDTA.isRun_node_iff f cs (fun _ => Q₀)).mpr ⟨?_, ?_⟩, rfl, ?_⟩
      · have hfun : qs = fun _ => Q₀ := by
          funext i
          exact False.elim (Nat.not_lt_zero i.val (hk ▸ i.isLt))
        simpa [hfun] using hqs
      · intro i
        exact False.elim (Nat.not_lt_zero i.val (hk ▸ i.isLt))
      · intro u hu
        cases u with
        | nil => exact hQ₀
        | cons k v =>
          have hlt := (Tree.cons_mem_nodes_iff.mp hu).1
          exact False.elim (Nat.not_lt_zero k (hk ▸ hlt))
    · have hQ₀_ne : Q₀.Nonempty := ⟨r [], hQ₀⟩
      let Qs : Fin (R.arity f) → Set Q := fun i =>
        {p : Q | ∃ w : Fin (R.arity f) → Q, w i = p ∧ ∃ q ∈ Q₀, A.delta f w = some q}
      have hδ' : A.associatedDTA.delta Q₀ f = some Qs :=
        A.associatedDTA_delta_pos hQ₀_ne hk
      have hmem : ∀ i : Fin (R.arity f), r [i.val] ∈ Qs i := fun i =>
        ⟨fun l => r [l.val], rfl, r [], hQ₀, hroot_δ⟩
      have hsub : ∀ i : Fin (R.arity f),
          ∃ r'_i : List ℕ → Set Q,
            A.associatedDTA.IsRun (cs i) r'_i ∧ r'_i [] = Qs i ∧
              ∀ v ∈ (cs i).nodes, r (i.val :: v) ∈ r'_i v :=
        fun i => ih i (hsub_run i) (hmem i)
      choose r'_sub hr'_run hr'_root hr'_mem using hsub
      let r' : List ℕ → Set Q := fun u =>
        match u with
        | [] => Q₀
        | k :: v => if h : k < R.arity f then r'_sub ⟨k, h⟩ v else ∅
      refine ⟨r', (A.associatedDTA.isRun_node_iff f cs r').mpr ⟨?_, ?_⟩, rfl, ?_⟩
      · have hch : (fun i : Fin (R.arity f) => r' [i.val]) = Qs := by
          funext i
          simp [r', i.isLt, hr'_root i]
        rw [hch]
        exact hδ'
      · intro i
        have hfun : (fun v => r' (i.val :: v)) = r'_sub i := by
          funext v
          simp [r', i.isLt]
        rw [hfun]
        exact hr'_run i
      · intro u hu
        cases u with
        | nil => exact hQ₀
        | cons k v =>
          have h := Tree.cons_mem_nodes_iff.mp hu
          simpa [r', h.1] using hr'_mem ⟨k, h.1⟩ v h.2

/-- **Lemma 8 (`main.tex:544-584`)**: Let `A` be a DBA and let `A'` be
the DTA associated to `A`. Then `L(A) ⊆ L(A')`. -/
theorem language_subset_associatedDTA (A : DBA R Q) :
    A.language ⊆ A.associatedDTA.language := by
  intro t ht
  obtain ⟨q, hq, hev⟩ := (A.mem_language_iff t).mp ht
  obtain ⟨r, hr_run, hr_root⟩ := (A.eval_eq_some_iff_exists_run t q).mp hev
  obtain ⟨r', hr'_run, hr'_root, _⟩ :=
    A.associatedDTA_exists_run_of_run t hr_run (Q₀ := A.final) (hr_root ▸ hq)
  rw [DTA.mem_language_iff, associatedDTA_init]
  exact (A.associatedDTA.acceptsFrom_iff_exists_run A.final t).mpr ⟨r', hr'_run, hr'_root⟩

/-! ### Claim 2 and Lemma 10 -/

/-- Auxiliary induction filling in the coordinate-by-coordinate product step of Claim 2
(`main.tex:715`): when `k ≥ 2`, `A` is complete and conflict-free, and `Q₀` is separated by `c`,
any tuple `q` whose coordinates each occur in some `f`-transition landing in `Q₀` itself lands
in `Q₀`. -/
private theorem delta_mem_of_no_conflict {A : DBA R Q}
    (hcomp : A.IsComplete) (hnc : ¬ A.HasConflict)
    {Q₀ : Set Q} {c : Context R}
    (h1 : ∀ q ∈ Q₀, ∃ r ∈ A.final, A.evalContext q c = some r)
    (h2 : ∀ q ∉ Q₀, ∀ r ∈ A.final, A.evalContext q c ≠ some r)
    {f : R.Sym} (hk : 2 ≤ R.arity f)
    {q : Fin (R.arity f) → Q}
    (hq : ∀ i : Fin (R.arity f), ∃ p : Fin (R.arity f) → Q,
      p i = q i ∧ ∃ s ∈ Q₀, A.delta f p = some s) :
    ∃ s ∈ Q₀, A.delta f q = some s := by
  have hind : ∀ m ≤ R.arity f, ∃ u : Fin (R.arity f) → Q,
      (∀ i : Fin (R.arity f), i.val < m → u i = q i) ∧ ∃ s ∈ Q₀, A.delta f u = some s := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨p, _, s, hs, hδ⟩ := hq ⟨0, by omega⟩
      exact ⟨p, fun i hi => (Nat.not_lt_zero _ hi).elim, s, hs, hδ⟩
    | succ m ih =>
      intro hm
      obtain ⟨u, hu, s, hs, hδu⟩ := ih (Nat.le_of_succ_le hm)
      let idx : Fin (R.arity f) := ⟨m, hm⟩
      obtain ⟨p, hp_idx, s', hs', hδp⟩ := hq idx
      let u' : Fin (R.arity f) → Q := Function.update u idx (p idx)
      obtain ⟨s'', hδu'⟩ := hcomp.exists_delta f u'
      have hs'' : s'' ∈ Q₀ := by
        by_contra hnot
        exact hnc (A.hasConflict_iff.mpr ⟨s, s', s'', (A.isConflict_iff s s' s'').mpr
          ⟨f, hk, c, u, p, idx, hδu, hδp, hδu', h1 s hs, h1 s' hs', h2 s'' hnot⟩⟩)
      refine ⟨u', ?_, s'', hs'', hδu'⟩
      intro i hi
      by_cases him : i.val = m
      · have hEq : i = idx := Fin.ext him
        subst hEq
        simp [u', hp_idx]
      · have hne : i ≠ idx := fun hEq => him (congrArg Fin.val hEq)
        simp only [u', Function.update_of_ne hne]
        exact hu i (by omega)
  obtain ⟨u, hu, s, hs, hδu⟩ := hind (R.arity f) le_rfl
  have huq : u = q := funext fun i => hu i i.isLt
  exact ⟨s, hs, huq ▸ hδu⟩

/-- Evaluating a single-step context `c[f(t₁,…,x,…,tₖ)]` at state `q'` when siblings evaluate
to `w` reduces to evaluating `c` at `δ(f, w[i ↦ q'])`. -/
private theorem evalContext_comp_single {A : DBA R Q}
    (c : Context R) (f : R.Sym) (i : Fin (R.arity f))
    (w : Fin (R.arity f) → Q)
    (sibs : {j : Fin (R.arity f) // j ≠ i} → Tree R)
    (hsibs : ∀ j : {j : Fin (R.arity f) // j ≠ i}, A.eval (sibs j) = some (w j.1))
    (q' : Q) :
    A.evalContext q' (c.comp (.node f i .hole sibs)) =
      (A.delta f (Function.update w i q')).bind (fun s => A.evalContext s c) := by
  rw [A.evalContext_comp, A.evalContext_node]
  have hseq : optionSeq (fun j =>
        if h : j = i then A.evalContext q' .hole else A.eval (sibs ⟨j, h⟩)) =
      some (Function.update w i q') := by
    rw [optionSeq_eq_some_iff]
    intro j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj, hsibs ⟨j, hj⟩]
  rw [hseq, Option.bind_some]

/-- **Claim 2 (`main.tex:665-672`)**: Let `A` be a complete DBA that is reduced up to trap states
and has no conflicts. Let `Q₀ ⊆ Q` be nonempty and separated by a context `c` (meaning
`δ*(q, c) ∈ F` for all `q ∈ Q₀` and `δ*(q, c) ∉ F` for all `q ∉ Q₀`). Then every tree accepted by
`A'_{Q₀}` lies in `⋃_{q ∈ Q₀} L(A_q)`. -/
theorem associatedDTA_acceptsFrom_subset {A : DBA R Q}
    (hcomp : A.IsComplete) (hred : A.IsReducedUpToTrap) (hnc : ¬ A.HasConflict)
    {Q₀ : Set Q} (hQ₀_ne : Q₀.Nonempty) {c : Context R}
    (h1 : ∀ q ∈ Q₀, ∃ r ∈ A.final, A.evalContext q c = some r)
    (h2 : ∀ q ∉ Q₀, ∀ r ∈ A.final, A.evalContext q c ≠ some r)
    (t : Tree R) (ht : t ∈ (A.associatedDTA.withInit Q₀).language) :
    t ∈ ⋃ q ∈ Q₀, (A.withFinal {q}).language := by
  induction t generalizing Q₀ c with
  | node f cs ih =>
    rw [DTA.mem_language_iff, DTA.withInit_init, DTA.withInit_acceptsFrom,
      DTA.acceptsFrom_node_iff] at ht
    by_cases hk : R.arity f = 0
    · obtain ⟨qs, hδ', _⟩ := ht
      obtain ⟨q, hq, hδ⟩ := (A.associatedDTA_delta_zero_iff Q₀ f hk).mp ⟨qs, hδ'⟩
      refine Set.mem_iUnion₂.mpr ⟨q, hq, ?_⟩
      rw [DBA.mem_language_iff, DBA.withFinal_final]
      refine ⟨q, rfl, ?_⟩
      rw [DBA.withFinal_eval, A.eval_node_eq_some_iff]
      refine ⟨elimZeroArity hk, ?_, hδ⟩
      intro i
      exact False.elim (Nat.not_lt_zero i.val (hk ▸ i.isLt))
    · have hδ' : A.associatedDTA.delta Q₀ f =
          some (fun i =>
            {p : Q | ∃ w : Fin (R.arity f) → Q, w i = p ∧ ∃ q ∈ Q₀, A.delta f w = some q}) :=
        A.associatedDTA_delta_pos hQ₀_ne hk
      let Qs : Fin (R.arity f) → Set Q := fun i =>
        {p : Q | ∃ w : Fin (R.arity f) → Q, w i = p ∧ ∃ q ∈ Q₀, A.delta f w = some q}
      obtain ⟨qs, hqs_eq, hcs⟩ := ht
      have hqs : qs = Qs := Option.some.inj (hqs_eq.symm.trans hδ')
      subst hqs
      have hchild : ∀ i : Fin (R.arity f),
          ∃ q_i ∈ Qs i, A.eval (cs i) = some q_i := by
        intro i
        have hQi_ne : (Qs i).Nonempty := A.nonempty_of_associatedDTA_acceptsFrom (hcs i)
        have ⟨qi, w, hwi, s₀, hs₀, hδw⟩ := hQi_ne
        obtain ⟨r₀, hr₀, hr₀c⟩ := h1 s₀ hs₀
        have hw_reach : ∀ j : Fin (R.arity f), ∃ tj : Tree R, A.eval tj = some (w j) := fun j =>
          (A.reachable_iff (w j)).mp
            (A.reachable_of_delta_evalContext_mem_final hred hδw hr₀ hr₀c j)
        have hsibs_ex : ∀ j : {j : Fin (R.arity f) // j ≠ i},
            ∃ tj : Tree R, A.eval tj = some (w j.1) := fun j => hw_reach j.1
        choose sibs hsibs using hsibs_ex
        let c_i : Context R := c.comp (.node f i .hole sibs)
        have hc1 : ∀ q' ∈ Qs i, ∃ r ∈ A.final, A.evalContext q' c_i = some r := by
          rintro q' ⟨w', hw'i, s', hs', hδw'⟩
          rw [evalContext_comp_single c f i w sibs hsibs q']
          by_cases hk2 : 2 ≤ R.arity f
          · obtain ⟨s'', hδu⟩ := hcomp.exists_delta f (Function.update w i q')
            rw [hδu, Option.bind_some]
            by_contra hnot
            push Not at hnot
            have hupd : Function.update w i (w' i) = Function.update w i q' := by rw [hw'i]
            exact hnc (A.hasConflict_iff.mpr ⟨s₀, s', s'', (A.isConflict_iff s₀ s' s'').mpr
              ⟨f, hk2, c, w, w', i, hδw, hδw', hupd ▸ hδu, h1 s₀ hs₀, h1 s' hs', hnot⟩⟩)
          · have hk1 : R.arity f = 1 := by omega
            have hEq : Function.update w i q' = w' := by
              funext j
              have hji : j = i := Fin.ext (by omega)
              subst hji
              simp [hw'i]
            rw [hEq, hδw', Option.bind_some]
            exact h1 s' hs'
        have hc2 : ∀ q' ∉ Qs i, ∀ r ∈ A.final, A.evalContext q' c_i ≠ some r := by
          intro q' hnot
          rw [evalContext_comp_single c f i w sibs hsibs q']
          obtain ⟨s'', hδu⟩ := hcomp.exists_delta f (Function.update w i q')
          rw [hδu, Option.bind_some]
          have hs''_not : s'' ∉ Q₀ := by
            intro hs''_mem
            exact hnot ⟨Function.update w i q', by simp, s'', hs''_mem, hδu⟩
          exact h2 s'' hs''_not
        have hmem_i := ih i hQi_ne hc1 hc2 (by
          rw [DTA.mem_language_iff, DTA.withInit_init, DTA.withInit_acceptsFrom]; exact hcs i)
        obtain ⟨q_i, hqi_mem, hlang_i⟩ := Set.mem_iUnion₂.mp hmem_i
        obtain ⟨q_i', hqi'_eq, hev_i⟩ := (DBA.mem_language_iff _ _).mp hlang_i
        rw [DBA.withFinal_final] at hqi'_eq
        have hEq : q_i' = q_i := hqi'_eq
        rw [DBA.withFinal_eval] at hev_i
        exact ⟨q_i, hqi_mem, hEq ▸ hev_i⟩
      choose q hq_mem hq_eval using hchild
      have hroot : ∃ s ∈ Q₀, A.delta f q = some s := by
        by_cases hk2 : 2 ≤ R.arity f
        · exact delta_mem_of_no_conflict hcomp hnc h1 h2 hk2 hq_mem
        · have hk1 : R.arity f = 1 := by omega
          let i0 : Fin (R.arity f) := ⟨0, by omega⟩
          obtain ⟨w, hw0, s, hs, hδw⟩ := hq_mem i0
          have hwq : w = q := by
            funext j
            have hj0 : j = i0 := Fin.ext (by omega)
            subst hj0
            exact hw0
          exact ⟨s, hs, hwq ▸ hδw⟩
      obtain ⟨s, hs, hδq⟩ := hroot
      refine Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩
      rw [DBA.mem_language_iff, DBA.withFinal_final]
      refine ⟨s, rfl, ?_⟩
      rw [DBA.withFinal_eval]
      exact (A.eval_node_eq_some_iff f cs s).mpr ⟨q, hq_eval, hδq⟩

/-- **Lemma 10 (`main.tex:655-718`)**: Let `A` be a complete DBA (reduced
up to trap states, e.g., the completion of a reduced DBA) that has no conflicts, and let `A'` be
the associated DTA of `A`. Then `L(A') = L(A)`. -/
theorem associatedDTA_language_eq {A : DBA R Q}
    (hcomp : A.IsComplete) (hred : A.IsReducedUpToTrap) (hnc : ¬ A.HasConflict) :
    A.associatedDTA.language = A.language := by
  apply Set.Subset.antisymm _ A.language_subset_associatedDTA
  intro t ht
  by_cases hF : A.final.Nonempty
  · have hmem := A.associatedDTA_acceptsFrom_subset hcomp hred hnc hF (c := .hole)
      (fun q hq => ⟨q, hq, A.evalContext_hole q⟩)
      (fun q hq r hr heq => by
        rw [A.evalContext_hole] at heq
        exact hq ((Option.some.inj heq) ▸ hr))
      t (by
        rw [DTA.mem_language_iff, DTA.withInit_init, DTA.withInit_acceptsFrom]
        simpa [DTA.mem_language_iff, associatedDTA_init] using ht)
    obtain ⟨q, hq, hlang⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨q', hq', hev⟩ := (DBA.mem_language_iff _ _).mp hlang
    rw [DBA.withFinal_final] at hq'
    have hEq : q' = q := hq'
    rw [DBA.withFinal_eval] at hev
    rw [A.mem_language_iff]
    exact ⟨q, hq, hEq ▸ hev⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hF
    have : A.associatedDTA.acceptsFrom ∅ t := by
      simpa [DTA.mem_language_iff, associatedDTA_init, hF] using ht
    exact False.elim (A.not_associatedDTA_acceptsFrom_empty t this)

/-- Specialization of Lemma 10 to the completion of a reduced DBA. -/
theorem complete_associatedDTA_language_eq {A : DBA R Q}
    (hred : A.IsReduced) (hnc : ¬ A.complete.HasConflict) :
    A.complete.associatedDTA.language = A.complete.language :=
  associatedDTA_language_eq A.complete_isComplete hred.complete_isReducedUpToTrap hnc

/-! ### Theorem 11 (`main.tex:722-725`) -/

/-- **Theorem 11 (`main.tex:722-725`)**: The language `L(A)` of a finite complete DBA `A`
(reduced up to trap states) is deterministic top-down iff `A` has no conflicts. -/
theorem isDeterministicTopDown_iff_not_hasConflict [Finite Q] {A : DBA R Q}
    (hcomp : A.IsComplete) (hred : A.IsReducedUpToTrap) :
    IsDeterministicTopDown A.language ↔ ¬ A.HasConflict := by
  constructor
  · intro hdtd hconf
    exact not_isDeterministicTopDown_of_hasConflict hred hconf hdtd
  · intro hnc
    rw [← associatedDTA_language_eq hcomp hred hnc]
    classical
    have : Fintype Q := Fintype.ofFinite Q
    have : Finite (Set Q) := Finite.of_equiv (Q → Bool)
      { toFun := fun f => {q | f q = true}
        invFun := fun s q => decide (q ∈ s)
        left_inv := fun f => funext fun q => by simp
        right_inv := fun s => by ext q; simp }
    exact isDeterministicTopDown_of_finite A.associatedDTA

/-- **Theorem 11 (completed DBA form, `main.tex:722-725`)**: The language `L(A.complete)` of the
completion of a finite reduced DBA `A` is deterministic top-down iff `A.complete` has no
conflicts. -/
theorem complete_isDeterministicTopDown_iff_not_hasConflict [Finite Q] {A : DBA R Q}
    (hred : A.IsReduced) :
    IsDeterministicTopDown A.complete.language ↔ ¬ A.complete.HasConflict :=
  isDeterministicTopDown_iff_not_hasConflict A.complete_isComplete hred.complete_isReducedUpToTrap

/-- **Theorem 11 (general DBA form)**: For an arbitrary finite DBA `A` (neither assumed reduced
nor complete), `L(A)` is deterministic top-down iff the completion of its reduction
`A.reduce.complete` has no conflicts. -/
theorem isDeterministicTopDown_iff_not_reduce_complete_hasConflict [Finite Q] (A : DBA R Q) :
    IsDeterministicTopDown A.language ↔ ¬ A.reduce.complete.HasConflict := by
  have hL : A.reduce.complete.language = A.language := by
    rw [complete_language, reduce_language]
  rw [← hL]
  exact complete_isDeterministicTopDown_iff_not_hasConflict A.reduce_isReduced

end DBA

end Papers.arxiv_2306_00573

end
