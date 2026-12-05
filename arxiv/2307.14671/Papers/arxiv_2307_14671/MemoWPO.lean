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
public import Papers.arxiv_2307_14671.Memo

/-!
# Memoized Implementation of WPO and RPO and Soundness Proofs

This module formalizes the core memoized implementation and soundness proofs of Section 4 of
René Thiemann and Elias Wenninger, *A Verified Efficient Implementation of the Weighted Path Order*
(`arXiv:2307.14671`, lines 771–901):

* The mutually recursive functions `wpoMem` and `wpoMain` (`wpo_mem` and `wpo_main`,
  `main.tex:778–795`), keyed by pairs of numeric subterm indices in `WpoMemo`,
* Soundness Lemma `wpo_mem` (`wpoMem_spec`, `main.tex:871–877`),
* The top-level wrapper `wpoMemImpl` (`wpo_mem_impl`, `main.tex:883`) and soundness Lemma
  `wpo_mem_impl` (`wpo_eq_wpoMemImpl`, `main.tex:892`),
* The RPO specialization `rpoMem`, `rpoMemImpl`, and `rpo_eq_rpoMemImpl` (`main.tex:896–901`).

## Main definitions

* `wpoMem`, `wpoMain`: mutually recursive memoized WPO over indexed terms.
* `wpoMemImpl`: top-level memoized WPO on ordinary terms starting from the empty dictionary.
* `rpoMem`, `rpoMemImpl`: memoized RPO obtained by instantiating WPO with the trivial reduction
  pair `(false, true)`.

## Main results

* `wpoMem_eq`, `wpoMain_eq`: clean unattached defining equations matching `main.tex:778–795`.
* `wpoMem_spec` (Lemma `wpo_mem`, `main.tex:871–877`): `wpoMem` faithfully computes `wpo` on
  unindexed terms while preserving `ValidMemory`.
* `wpo_eq_wpoMemImpl` (Lemma `wpo_mem_impl`, `main.tex:892`): `wpo prec gt ge (s, t) =
  wpoMemImpl prec gt ge s t`.
* `wpoMemImpl_spec`, `rpo_eq_rpoMemImpl`, `rpoMemImpl_spec`: full end-to-end decision theorems
  against `wpoStrict`/`wpoWeak` and `rpoStrict`/`rpoWeak`.
-/

public section

namespace Papers.arxiv_2307_14671

universe u v

section MemoizedWPO

variable {F : Type u} {V : Type v} [DecidableEq F] [DecidableEq V]

mutual

/-- Memoized WPO entry point (`wpo_mem` in `arXiv:2307.14671`, lines 778–782): checks the
dictionary `d` at key `(index s, index t)` and on a miss delegates to `wpoMain` and stores the
result. -/
def wpoMem (prec : F → F → Bool) (gt ge : Term F V → Term F V → Bool) (d : WpoMemo) :
    IndexedTerm F V × IndexedTerm F V → (Bool × Bool) × WpoMemo
  | (s, t) =>
    let i := index s
    let j := index t
    match d.get? (i, j) with
    | some result => (result, d)
    | none =>
      let p := wpoMain prec gt ge d (s, t)
      (p.1, p.2.insert (i, j) p.1)
termination_by p => 2 * (p.1.size + p.2.size) + 1
decreasing_by
  omega

/-- Memoized WPO rule dispatcher (`wpo_main` in `arXiv:2307.14671`, lines 784–795): evaluates
the WPO cases using constant-time `stored` access and the higher-order memoized combinators
`existsMem`, `forallMem`, and `lexExtMem`. -/
def wpoMain (prec : F → F → Bool) (gt ge : Term F V → Term F V → Bool) (d : WpoMemo) :
    IndexedTerm F V × IndexedTerm F V → (Bool × Bool) × WpoMemo
  | (s, t) =>
    if gt (stored s) (stored t) then ((true, true), d)
    else if !ge (stored s) (stored t) then ((false, false), d)
    else
      match s with
      | .var (x, _, _) =>
        match t with
        | .var (y, _, _) => ((false, decide (x = y)), d)
        | .func _ _ => ((false, false), d)
      | .func (f, origS, iS) ss =>
        let p2a := existsMem
          (fun (u : {u // u ∈ ss}) => u)
          (fun m u => wpoMem prec gt ge m (u.1, t))
          Prod.snd d ss.attach
        if p2a.1 then ((true, true), p2a.2)
        else
          match t with
          | .var _ => ((false, false), p2a.2)
          | .func gv ts =>
            let p2bi := forallMem
              (fun (v : {v // v ∈ ts}) => v)
              (fun m v => wpoMem prec gt ge m (.func (f, origS, iS) ss, v.1))
              Prod.fst p2a.2 ts.attach
            if !p2bi.1 then ((false, false), p2bi.2)
            else if prec f gv.1 then ((true, true), p2bi.2)
            else if f == gv.1 && ss.length == ts.length then
              lexExtMem
                (fun m q => wpoMem prec gt ge m (q.1.1, q.2.1))
                p2bi.2 ss.attach ts.attach
            else ((false, false), p2bi.2)
termination_by p => 2 * (p.1.size + p.2.size)
decreasing_by
  · have hlt := Term.size_lt_of_mem_args (f := (f, origS, iS)) u.2; omega
  · have hlt := Term.size_lt_of_mem_args (f := gv) v.2; omega
  · have h1 := Term.size_lt_of_mem_args (f := (f, origS, iS)) q.1.2
    have h2 := Term.size_lt_of_mem_args (f := gv) q.2.2
    omega

end

/-- Unfolding equation for `wpoMem` matching `main.tex:779–782`. -/
theorem wpoMem_eq (prec : F → F → Bool) (gt ge : Term F V → Term F V → Bool)
    (d : WpoMemo) (s t : IndexedTerm F V) :
    wpoMem prec gt ge d (s, t) =
      let i := index s
      let j := index t
      match d.get? (i, j) with
      | some result => (result, d)
      | none =>
        let p := wpoMain prec gt ge d (s, t)
        (p.1, p.2.insert (i, j) p.1) := by
  rw [wpoMem.eq_def]
  rfl

/-- Clean unattached unfolding equation for `wpoMain` matching `main.tex:784–795`. -/
theorem wpoMain_eq (prec : F → F → Bool) (gt ge : Term F V → Term F V → Bool)
    (d : WpoMemo) (s t : IndexedTerm F V) :
    wpoMain prec gt ge d (s, t) =
      if gt (stored s) (stored t) then ((true, true), d)
      else if !ge (stored s) (stored t) then ((false, false), d)
      else
        match s with
        | .var (x, _, _) =>
          match t with
          | .var (y, _, _) => ((false, decide (x = y)), d)
          | .func _ _ => ((false, false), d)
        | .func (f, origS, iS) ss =>
          let p2a := existsMem (fun u => (u, t)) (wpoMem prec gt ge) Prod.snd d ss
          if p2a.1 then ((true, true), p2a.2)
          else
            match t with
            | .var _ => ((false, false), p2a.2)
            | .func (g, _, _) ts =>
              let p2bi := forallMem (fun v => (.func (f, origS, iS) ss, v))
                (wpoMem prec gt ge) Prod.fst p2a.2 ts
              if !p2bi.1 then ((false, false), p2bi.2)
              else if prec f g then ((true, true), p2bi.2)
              else if f == g && ss.length == ts.length then
                lexExtMem (wpoMem prec gt ge) p2bi.2 ss ts
              else ((false, false), p2bi.2) := by
  rw [wpoMain.eq_def]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · cases s with
      | var xv =>
        rcases xv with ⟨x, origS, iS⟩
        rfl
      | func fv ss =>
        rcases fv with ⟨f, origS, iS⟩
        dsimp only
        have h2a :
            existsMem (fun (u : {u // u ∈ ss}) => u)
              (fun m u => wpoMem prec gt ge m (u.1, t)) Prod.snd d ss.attach =
            existsMem (fun u => (u, t)) (wpoMem prec gt ge) Prod.snd d ss :=
          existsMem_attach (fun u => (u, t)) (wpoMem prec gt ge) Prod.snd d ss
            (fun u => u) (fun m u => wpoMem prec gt ge m (u.1, t)) (fun _ _ => rfl)
        rw [h2a]
        split
        · rfl
        · cases t with
          | var yv => rfl
          | func gv ts =>
            rcases gv with ⟨g, origT, iT⟩
            dsimp only
            have h2bi :
                forallMem (fun (v : {v // v ∈ ts}) => v)
                  (fun m v => wpoMem prec gt ge m (.func (f, origS, iS) ss, v.1))
                  Prod.fst (existsMem (fun u => (u, Term.func (g, origT, iT) ts))
                    (wpoMem prec gt ge) Prod.snd d ss).2 ts.attach =
                forallMem (fun v => (.func (f, origS, iS) ss, v))
                  (wpoMem prec gt ge) Prod.fst
                  (existsMem (fun u => (u, Term.func (g, origT, iT) ts))
                    (wpoMem prec gt ge) Prod.snd d ss).2 ts :=
              forallMem_attach (fun v => (.func (f, origS, iS) ss, v)) (wpoMem prec gt ge)
                Prod.fst _ ts (fun v => v)
                (fun m v => wpoMem prec gt ge m (.func (f, origS, iS) ss, v.1))
                (fun _ _ => rfl)
            rw [h2bi]
            split
            · rfl
            · split
              · rfl
              · split
                · exact lexExtMem_attach (wpoMem prec gt ge) _ ss ts
                    (fun m q => wpoMem prec gt ge m (q.1.1, q.2.1)) (fun _ _ _ => rfl)
                · rfl

/-- Soundness Lemma `wpo_mem` (`arXiv:2307.14671`, Section 4, lines 871–877):
given reverse-index maps `rli` and `rri` valid on all subterms of `s` and `t` respectively,
if `ri = fun (i, j) => (rli i, rri j)`, `d` is a valid memory for `wpo` under `ri`, and
`wpoMem prec gt ge d (s, t) = (result, d')`, then `result = wpo prec gt ge (unindex s, unindex t)`
and `d'` remains a valid memory for `wpo` under `ri`. -/
theorem wpoMem_spec (prec : F → F → Bool) (gt ge : Term F V → Term F V → Bool)
    {rli rri : Index → Term F V}
    {ri : Index × Index → Term F V × Term F V}
    (hri : ri = fun p => (rli p.1, rri p.2))
    {s t : IndexedTerm F V} {d d' : WpoMemo} {result : Bool × Bool}
    (hs : ∀ si, Subterm si s → rli (index si) = unindex si ∧ stored si = unindex si)
    (ht : ∀ ti, Subterm ti t → rri (index ti) = unindex ti ∧ stored ti = unindex ti)
    (hmem : ValidMemory (wpo prec gt ge) ri d)
    (heq : wpoMem prec gt ge d (s, t) = (result, d')) :
    result = wpo prec gt ge (unindex s, unindex t) ∧ ValidMemory (wpo prec gt ge) ri d' := by
  subst hri
  have hstrong : ∀ n (s t : IndexedTerm F V), s.size + t.size ≤ n →
      ∀ (d d' : WpoMemo) (result : Bool × Bool),
        (∀ si, Subterm si s → rli (index si) = unindex si ∧ stored si = unindex si) →
        (∀ ti, Subterm ti t → rri (index ti) = unindex ti ∧ stored ti = unindex ti) →
        ValidMemory (wpo prec gt ge) (fun p => (rli p.1, rri p.2)) d →
        wpoMem prec gt ge d (s, t) = (result, d') →
        result = wpo prec gt ge (unindex s, unindex t) ∧
          ValidMemory (wpo prec gt ge) (fun p => (rli p.1, rri p.2)) d' := by
    intro n
    induction n with
    | zero =>
      intro s t hle
      have := s.size_pos
      omega
    | succ k ih =>
      intro s t hle d d' result hs ht hmem heq
      have hs0 := hs s (Subterm.refl s)
      have ht0 := ht t (Subterm.refl t)
      rw [wpoMem_eq] at heq
      dsimp only at heq
      cases hget : d.get? (index s, index t) with
      | some cached =>
        simp only [hget, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hval := hmem.lookup_eq hget
        dsimp only at hval
        rw [hs0.1, ht0.1] at hval
        exact ⟨hval.symm, hmem⟩
      | none =>
        simp only [hget] at heq
        cases hmain : wpoMain prec gt ge d (s, t) with
        | mk res d₁ =>
          simp only [hmain, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          -- Prove `res = wpo prec gt ge (unindex s, unindex t) ∧ ValidMemory ... d₁`.
          have hmain_ok :
              res = wpo prec gt ge (unindex s, unindex t) ∧
                ValidMemory (wpo prec gt ge) (fun p => (rli p.1, rri p.2)) d₁ := by
            rw [wpoMain_eq, hs0.2, ht0.2] at hmain
            rw [wpo_eq]
            cases hgt : gt (unindex s) (unindex t) with
            | true =>
              simp only [hgt, ↓reduceIte, Prod.mk.injEq] at hmain ⊢
              rcases hmain with ⟨rfl, rfl⟩
              exact ⟨rfl, hmem⟩
            | false =>
              simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hmain ⊢
              cases hge : ge (unindex s) (unindex t) with
              | false =>
                simp only [hge, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hmain ⊢
                rcases hmain with ⟨rfl, rfl⟩
                exact ⟨rfl, hmem⟩
              | true =>
                simp only [hge, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmain ⊢
                cases s with
                | var xv =>
                  rcases xv with ⟨x, origS, iS⟩
                  simp only [unindex_var]
                  cases t with
                  | var yv =>
                    rcases yv with ⟨y, origT, iT⟩
                    simp only [unindex_var, Prod.mk.injEq] at hmain ⊢
                    rcases hmain with ⟨rfl, rfl⟩
                    exact ⟨rfl, hmem⟩
                  | func gv ts =>
                    rcases gv with ⟨g, origT, iT⟩
                    simp only [unindex_func, Prod.mk.injEq] at hmain ⊢
                    rcases hmain with ⟨rfl, rfl⟩
                    exact ⟨rfl, hmem⟩
                | func fv ss =>
                  rcases fv with ⟨f, origS, iS⟩
                  simp only [unindex_func]
                  dsimp only at hmain
                  cases h2a_call :
                      existsMem (fun u => (u, t)) (wpoMem prec gt ge) Prod.snd d ss with
                  | mk b2a d_2a =>
                    simp only [h2a_call] at hmain
                    have himpl2a :
                        MemoizeFun (wpoMem prec gt ge) (wpo prec gt ge)
                          (fun p : IndexedTerm F V × IndexedTerm F V => (unindex p.1, unindex p.2))
                          (fun p => (rli p.1, rri p.2))
                          ((fun u => (u, t)) '' {u | u ∈ ss}) := by
                      rw [memoizeFun_iff]
                      rintro ⟨si, ti⟩ m y m' hm hcall ⟨u, hu, heqp⟩
                      cases heqp
                      have hlt := Term.size_lt_of_mem_args (f := (f, origS, iS)) hu
                      exact ih si t (by omega) m m' y
                        (fun x hx => hs x (Subterm.step hu hx)) ht hm hcall
                    have ⟨hb2a_iff, hd_2a⟩ := existsMem_spec hmem h2a_call himpl2a
                    have hany_eq :
                        (ss.map unindex).any
                          (fun u => (wpo prec gt ge (u, unindex t)).2) = b2a := by
                      apply Bool.eq_iff_iff.mpr
                      rw [List.any_eq_true, hb2a_iff]
                      constructor
                      · rintro ⟨w, hw, hres⟩
                        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
                        exact ⟨u, hu, hres⟩
                      · rintro ⟨u, hu, hres⟩
                        exact ⟨unindex u, List.mem_map_of_mem hu, hres⟩
                    rw [hany_eq]
                    cases b2a with
                    | true =>
                      simp only [↓reduceIte, Prod.mk.injEq] at hmain ⊢
                      rcases hmain with ⟨rfl, rfl⟩
                      exact ⟨rfl, hd_2a⟩
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hmain ⊢
                      cases t with
                      | var yv =>
                        rcases yv with ⟨y, origT, iT⟩
                        simp only [unindex_var, Prod.mk.injEq] at hmain ⊢
                        rcases hmain with ⟨rfl, rfl⟩
                        exact ⟨rfl, hd_2a⟩
                      | func gv ts =>
                        rcases gv with ⟨g, origT, iT⟩
                        simp only [unindex_func]
                        dsimp only at hmain
                        cases h2bi_call :
                            forallMem (fun v => (.func (f, origS, iS) ss, v))
                              (wpoMem prec gt ge) Prod.fst d_2a ts with
                        | mk b2bi d_2bi =>
                          simp only [h2bi_call] at hmain
                          have himpl2bi :
                              MemoizeFun (wpoMem prec gt ge) (wpo prec gt ge)
                                (fun p : IndexedTerm F V × IndexedTerm F V =>
                                  (unindex p.1, unindex p.2))
                                (fun p => (rli p.1, rri p.2))
                                ((fun v => (Term.func (f, origS, iS) ss, v)) '' {v | v ∈ ts}) := by
                            rw [memoizeFun_iff]
                            rintro ⟨si, ti⟩ m y m' hm hcall ⟨v, hv, heqp⟩
                            cases heqp
                            have hlt := Term.size_lt_of_mem_args (f := (g, origT, iT)) hv
                            exact ih (.func (f, origS, iS) ss) ti (by omega) m m' y
                              hs (fun x hx => ht x (Subterm.step hv hx)) hm hcall
                          have ⟨hb2bi_iff, hd_2bi⟩ := forallMem_spec hd_2a h2bi_call himpl2bi
                          have hall_eq :
                              (ts.map unindex).all
                                (fun v => (wpo prec gt ge (.func f (ss.map unindex), v)).1) =
                                b2bi := by
                            apply Bool.eq_iff_iff.mpr
                            rw [List.all_eq_true, hb2bi_iff]
                            constructor
                            · intro h v hv
                              simpa [unindex_func] using h (unindex v) (List.mem_map_of_mem hv)
                            · intro h w hw
                              rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
                              simpa [unindex_func] using h v hv
                          rw [hall_eq]
                          cases b2bi with
                          | false =>
                            simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                              Prod.mk.injEq] at hmain ⊢
                            rcases hmain with ⟨rfl, rfl⟩
                            exact ⟨rfl, hd_2bi⟩
                          | true =>
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmain ⊢
                            cases hprec : prec f g with
                            | true =>
                              simp only [hprec, ↓reduceIte, Prod.mk.injEq] at hmain ⊢
                              rcases hmain with ⟨rfl, rfl⟩
                              exact ⟨rfl, hd_2bi⟩
                            | false =>
                              simp only [hprec, Bool.false_eq_true, ↓reduceIte] at hmain ⊢
                              simp only [List.length_map]
                              cases hcond : (f == g && ss.length == ts.length) with
                              | false =>
                                simp only [hcond, Bool.false_eq_true, ↓reduceIte,
                                  Prod.mk.injEq] at hmain ⊢
                                rcases hmain with ⟨rfl, rfl⟩
                                exact ⟨rfl, hd_2bi⟩
                              | true =>
                                simp only [hcond, ↓reduceIte] at hmain ⊢
                                have himpl_lex :
                                    MemoizeFun (wpoMem prec gt ge) (wpo prec gt ge)
                                      (fun p : IndexedTerm F V × IndexedTerm F V =>
                                        (unindex p.1, unindex p.2))
                                      (fun p => (rli p.1, rri p.2))
                                      {p | p.1 ∈ ss ∧ p.2 ∈ ts} := by
                                  rw [memoizeFun_iff]
                                  rintro ⟨si, ti⟩ m y m' hm hcall ⟨hsi, hti⟩
                                  dsimp only at hsi hti
                                  have h1 := Term.size_lt_of_mem_args (f := (f, origS, iS)) hsi
                                  have h2 := Term.size_lt_of_mem_args (f := (g, origT, iT)) hti
                                  exact ih si ti (by omega) m m' y
                                    (fun x hx => hs x (Subterm.step hsi hx))
                                    (fun x hx => ht x (Subterm.step hti hx)) hm hcall
                                have ⟨hlex_res, hd_lex⟩ := lexExtMem_spec hd_2bi hmain himpl_lex
                                refine ⟨?_, hd_lex⟩
                                rw [hlex_res, lexExt_map]
          rcases hmain_ok with ⟨hres, hd₁⟩
          refine ⟨hres, validMemory_insert hd₁ ?_⟩
          dsimp only
          rw [hs0.1, ht0.1]
          exact hres
  exact hstrong (s.size + t.size) s t le_rfl d d' result hs ht hmem heq

/-- Top-level memoized implementation of WPO on ordinary terms (`wpo_mem_impl` in
`arXiv:2307.14671`, Section 4, line 883): indexes `s` and `t` and invokes `wpoMem` starting from
the empty dictionary `Std.TreeMap.empty`. -/
def wpoMemImpl (prec : F → F → Bool) (gt ge : Term F V → Term F V → Bool)
    (s t : Term F V) : Bool × Bool :=
  (wpoMem prec gt ge Std.TreeMap.empty (indexTerm s, indexTerm t)).1

/-- Unfolding equation for `wpoMemImpl`. -/
theorem wpoMemImpl_eq (prec : F → F → Bool) (gt ge : Term F V → Term F V → Bool)
    (s t : Term F V) :
    wpoMemImpl prec gt ge s t =
      (wpoMem prec gt ge Std.TreeMap.empty (indexTerm s, indexTerm t)).1 := by rfl

/-- Soundness Lemma `wpo_mem_impl` (`arXiv:2307.14671`, Section 4, line 892):
the memoized implementation `wpoMemImpl` computes the exact same Boolean pair as `wpo`. -/
theorem wpo_eq_wpoMemImpl (prec : F → F → Bool) (gt ge : Term F V → Term F V → Bool)
    (s t : Term F V) :
    wpo prec gt ge (s, t) = wpoMemImpl prec gt ge s t := by
  obtain ⟨rli, hrli⟩ := indexTerm_spec s
  obtain ⟨rri, hrri⟩ := indexTerm_spec t
  have hmem : ValidMemory (wpo prec gt ge) (fun p => (rli p.1, rri p.2))
      (Std.TreeMap.empty : WpoMemo) :=
    validMemory_empty _ _
  have hspec := wpoMem_spec prec gt ge (rli := rli) (rri := rri) rfl hrli hrri hmem
    (Prod.mk.eta (p := wpoMem prec gt ge Std.TreeMap.empty (indexTerm s, indexTerm t))).symm
  rw [unindex_indexTerm, unindex_indexTerm] at hspec
  exact hspec.1.symm

/-- End-to-end decision theorem: `wpoMemImpl` decides `wpoStrict` and `wpoWeak`. -/
theorem wpoMemImpl_spec (prec : F → F → Bool) (gt ge : Term F V → Term F V → Bool)
    (s t : Term F V) :
    ((wpoMemImpl prec gt ge s t).1 = true ↔
      wpoStrict (fun f g => prec f g = true) (fun a b => gt a b = true)
        (fun a b => ge a b = true) s t) ∧
    ((wpoMemImpl prec gt ge s t).2 = true ↔
      wpoWeak (fun f g => prec f g = true) (fun a b => gt a b = true)
        (fun a b => ge a b = true) s t) := by
  rw [← wpo_eq_wpoMemImpl]
  exact wpo_spec prec gt ge s t

/-! ### Memoized RPO Instantiation (`main.tex:896–901`) -/

/-- Memoized RPO over indexed terms (`rpo_mem` in `arXiv:2307.14671`, Section 4, line 896),
obtained by instantiating `wpoMem` with the trivial reduction pair `(false, true)`. -/
def rpoMem (prec : F → F → Bool) (d : WpoMemo) (p : IndexedTerm F V × IndexedTerm F V) :
    (Bool × Bool) × WpoMemo :=
  wpoMem prec (fun _ _ => false) (fun _ _ => true) d p

/-- Top-level memoized RPO on ordinary terms (`rpo_mem_impl` in `arXiv:2307.14671`, Section 4,
line 896). -/
def rpoMemImpl (prec : F → F → Bool) (s t : Term F V) : Bool × Bool :=
  wpoMemImpl prec (fun _ _ => false) (fun _ _ => true) s t

/-- Soundness of `rpoMemImpl`: it computes the exact same result as `rpo`. -/
theorem rpo_eq_rpoMemImpl (prec : F → F → Bool) (s t : Term F V) :
    rpo prec (s, t) = rpoMemImpl prec s t := by
  rw [rpo_eq_wpo]
  exact wpo_eq_wpoMemImpl prec (fun _ _ => false) (fun _ _ => true) s t

/-- End-to-end decision theorem: `rpoMemImpl` decides `rpoStrict` and `rpoWeak`. -/
theorem rpoMemImpl_spec (prec : F → F → Bool) (s t : Term F V) :
    ((rpoMemImpl prec s t).1 = true ↔ rpoStrict (fun f g => prec f g = true) s t) ∧
    ((rpoMemImpl prec s t).2 = true ↔ rpoWeak (fun f g => prec f g = true) s t) := by
  rw [← rpo_eq_rpoMemImpl]
  exact rpo_spec prec s t

end MemoizedWPO

end Papers.arxiv_2307_14671
