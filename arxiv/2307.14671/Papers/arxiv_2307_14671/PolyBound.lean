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

public import Papers.arxiv_2307_14671.MemoWPO

/-!
# Polynomial Call-Count Upper Bounds for Memoized WPO and RPO

This module formalizes the complexity analysis of the memoized WPO implementation from Section 4
of René Thiemann and Elias Wenninger, *A Verified Efficient Implementation of the Weighted Path
Order* (`arXiv:2307.14671`, lines 797–802):

Starting from the empty dictionary on `(indexTerm s, indexTerm t)`, every pair of subterms
`(si, tj)` with `si ⊴ indexTerm s` and `tj ⊴ indexTerm t` is evaluated by `wpoMain` **at most
once**, leading to at most `|s| * |t|` invocations of `wpoMain` and at most `1 + 3 * |s| * |t|`
total invocations of `wpoMem`.

## Main definitions

* `TracedMemo`, `TracedMemo.empty`: instrumented state wrapping `WpoMemo` together with `mainLog`
  (exact list of pairs evaluated by `wpoMain`) and `memCalls` (total `wpoMem` calls).
* `wpoMemTrace`, `wpoMainTrace`, `wpoMemImplTrace`: call-logging instrumentation of `wpoMem` /
  `wpoMain` reusing `existsMem`, `forallMem`, and `lexExtMem`.

## Main results

* `wpoMemTrace_sim`, `wpoMemImplTrace_fst_eq`: exact simulation between `wpoMemTrace` and `wpoMem`.
* `wpoMemImpl_mainCalls_nodup`: each subterm pair is evaluated by `wpoMain` at most once.
* `wpoMemImpl_mainCalls_le`: at most `s.size * t.size` invocations of `wpoMain` (`main.tex:798`).
* `wpoMemImpl_memCalls_le`: at most `1 + 3 * s.size * t.size` total invocations of `wpoMem`.
* `rpoMemImpl_calls_le`: specialization of both polynomial bounds to `rpoMemImpl`.
-/

public section

namespace Papers.arxiv_2307_14671

universe u v

section PolynomialBound

variable {F : Type u} {V : Type v}

/-- State of the instrumented memoized WPO: wraps the exact `WpoMemo` dictionary alongside
`mainLog` (every `(si, tj)` pair evaluated by `wpoMain`) and `memCalls` (total `wpoMem` calls). -/
structure TracedMemo (F : Type u) (V : Type v) where
  /-- The underlying balanced-tree memoization dictionary. -/
  dict : WpoMemo
  /-- Exact trace of indexed-term pairs on which `wpoMain` was invoked. -/
  mainLog : List (IndexedTerm F V × IndexedTerm F V)
  /-- Total number of `wpoMem` invocations performed. -/
  memCalls : ℕ

/-- Initial empty traced state. -/
def TracedMemo.empty : TracedMemo F V :=
  { dict := Std.TreeMap.empty, mainLog := [], memCalls := 0 }

mutual

/-- Call-logging instrumentation of `wpoMem` threading `TracedMemo` through the exact same
higher-order combinators `existsMem`, `forallMem`, and `lexExtMem`. -/
def wpoMemTrace [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (st : TracedMemo F V) :
    IndexedTerm F V × IndexedTerm F V → (Bool × Bool) × TracedMemo F V
  | (s, t) =>
    let i := index s
    let j := index t
    let st₁ : TracedMemo F V := { st with memCalls := st.memCalls + 1 }
    match st₁.dict.get? (i, j) with
    | some result => (result, st₁)
    | none =>
      let p := wpoMainTrace prec gt ge st₁ (s, t)
      (p.1, { dict := p.2.dict.insert (i, j) p.1,
              mainLog := (s, t) :: p.2.mainLog,
              memCalls := p.2.memCalls })
termination_by p => 2 * (p.1.size + p.2.size) + 1
decreasing_by
  omega

/-- Call-logging instrumentation of `wpoMain`. -/
def wpoMainTrace [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (st : TracedMemo F V) :
    IndexedTerm F V × IndexedTerm F V → (Bool × Bool) × TracedMemo F V
  | (s, t) =>
    if gt (stored s) (stored t) then ((true, true), st)
    else if !ge (stored s) (stored t) then ((false, false), st)
    else
      match s with
      | .var (x, _, _) =>
        match t with
        | .var (y, _, _) => ((false, decide (x = y)), st)
        | .func _ _ => ((false, false), st)
      | .func (f, origS, iS) ss =>
        let p2a := existsMem
          (fun (u : {u // u ∈ ss}) => u)
          (fun m u => wpoMemTrace prec gt ge m (u.1, t))
          Prod.snd st ss.attach
        if p2a.1 then ((true, true), p2a.2)
        else
          match t with
          | .var _ => ((false, false), p2a.2)
          | .func gv ts =>
            let p2bi := forallMem
              (fun (v : {v // v ∈ ts}) => v)
              (fun m v => wpoMemTrace prec gt ge m (.func (f, origS, iS) ss, v.1))
              Prod.fst p2a.2 ts.attach
            if !p2bi.1 then ((false, false), p2bi.2)
            else if prec f gv.1 then ((true, true), p2bi.2)
            else if f == gv.1 && ss.length == ts.length then
              lexExtMem
                (fun m q => wpoMemTrace prec gt ge m (q.1.1, q.2.1))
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

/-- Top-level traced execution corresponding to `wpoMemImpl`. -/
def wpoMemImplTrace [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    (Bool × Bool) × TracedMemo F V :=
  wpoMemTrace prec gt ge TracedMemo.empty (indexTerm s, indexTerm t)

/-- Unfolding equation for `wpoMemTrace`. -/
private theorem wpoMemTrace_eq [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (st : TracedMemo F V) (s t : IndexedTerm F V) :
    wpoMemTrace prec gt ge st (s, t) =
      let i := index s
      let j := index t
      let st₁ : TracedMemo F V := { st with memCalls := st.memCalls + 1 }
      match st₁.dict.get? (i, j) with
      | some result => (result, st₁)
      | none =>
        let p := wpoMainTrace prec gt ge st₁ (s, t)
        (p.1, { dict := p.2.dict.insert (i, j) p.1,
                mainLog := (s, t) :: p.2.mainLog,
                memCalls := p.2.memCalls }) := by
  rw [wpoMemTrace.eq_def]

/-- Unattached unfolding equation for `wpoMainTrace`. -/
private theorem wpoMainTrace_eq [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (st : TracedMemo F V) (s t : IndexedTerm F V) :
    wpoMainTrace prec gt ge st (s, t) =
      if gt (stored s) (stored t) then ((true, true), st)
      else if !ge (stored s) (stored t) then ((false, false), st)
      else
        match s with
        | .var (x, _, _) =>
          match t with
          | .var (y, _, _) => ((false, decide (x = y)), st)
          | .func _ _ => ((false, false), st)
        | .func (f, origS, iS) ss =>
          let p2a := existsMem (fun u => (u, t)) (wpoMemTrace prec gt ge) Prod.snd st ss
          if p2a.1 then ((true, true), p2a.2)
          else
            match t with
            | .var _ => ((false, false), p2a.2)
            | .func gv ts =>
              let p2bi := forallMem (fun v => (.func (f, origS, iS) ss, v))
                (wpoMemTrace prec gt ge) Prod.fst p2a.2 ts
              if !p2bi.1 then ((false, false), p2bi.2)
              else if prec f gv.1 then ((true, true), p2bi.2)
              else if f == gv.1 && ss.length == ts.length then
                lexExtMem (wpoMemTrace prec gt ge) p2bi.2 ss ts
              else ((false, false), p2bi.2) := by
  rw [wpoMainTrace.eq_def]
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
        have h2a := existsMem_attach (fun u => (u, t)) (wpoMemTrace prec gt ge) Prod.snd st ss
          (fun u => u) (fun m u => wpoMemTrace prec gt ge m (u.1, t)) (fun _ _ => rfl)
        rw [h2a]
        split
        · rfl
        · cases t with
          | var yv => rfl
          | func gv ts =>
            dsimp only
            let st2a := (existsMem (fun u => (u, Term.func gv ts))
              (wpoMemTrace prec gt ge) Prod.snd st ss).2
            have h2bi := forallMem_attach (fun v => (.func (f, origS, iS) ss, v))
              (wpoMemTrace prec gt ge) Prod.fst st2a ts (fun v => v)
              (fun m v => wpoMemTrace prec gt ge m (.func (f, origS, iS) ss, v.1))
              (fun _ _ => rfl)
            rw [h2bi]
            split
            · rfl
            · split
              · rfl
              · split
                · let st2bi := (forallMem (fun v => (.func (f, origS, iS) ss, v))
                    (wpoMemTrace prec gt ge) Prod.fst st2a ts).2
                  exact lexExtMem_attach (wpoMemTrace prec gt ge) st2bi ss ts
                    (fun m q => wpoMemTrace prec gt ge m (q.1.1, q.2.1)) (fun _ _ _ => rfl)
                · rfl

/-- State-projection simulation for `existsMem`. -/
private theorem existsMem_proj {α β γ M₁ M₂ : Type*} (proj : M₁ → M₂)
    (f : α → β) (impl₁ : M₁ → β → γ × M₁) (impl₂ : M₂ → β → γ × M₂)
    (h : γ → Bool) (xs : List α)
    (hsim : ∀ a ∈ xs, ∀ m, (impl₁ m (f a)).1 = (impl₂ (proj m) (f a)).1 ∧
      proj (impl₁ m (f a)).2 = (impl₂ (proj m) (f a)).2)
    (m : M₁) :
    (existsMem f impl₁ h m xs).1 = (existsMem f impl₂ h (proj m) xs).1 ∧
    proj (existsMem f impl₁ h m xs).2 = (existsMem f impl₂ h (proj m) xs).2 := by
  induction xs generalizing m with
  | nil => simp
  | cons a as ih =>
    simp only [existsMem_cons]
    have ha := hsim a (List.mem_cons_self ..) m
    rw [ha.1]
    split
    · exact ⟨rfl, ha.2⟩
    · rw [← ha.2]
      exact ih (fun x hx => hsim x (List.mem_cons_of_mem _ hx)) _

/-- State-projection simulation for `forallMem`. -/
private theorem forallMem_proj {α β γ M₁ M₂ : Type*} (proj : M₁ → M₂)
    (f : α → β) (impl₁ : M₁ → β → γ × M₁) (impl₂ : M₂ → β → γ × M₂)
    (h : γ → Bool) (xs : List α)
    (hsim : ∀ a ∈ xs, ∀ m, (impl₁ m (f a)).1 = (impl₂ (proj m) (f a)).1 ∧
      proj (impl₁ m (f a)).2 = (impl₂ (proj m) (f a)).2)
    (m : M₁) :
    (forallMem f impl₁ h m xs).1 = (forallMem f impl₂ h (proj m) xs).1 ∧
    proj (forallMem f impl₁ h m xs).2 = (forallMem f impl₂ h (proj m) xs).2 := by
  induction xs generalizing m with
  | nil => simp
  | cons a as ih =>
    simp only [forallMem_cons]
    have ha := hsim a (List.mem_cons_self ..) m
    rw [ha.1]
    split
    · rw [← ha.2]
      exact ih (fun x hx => hsim x (List.mem_cons_of_mem _ hx)) _
    · exact ⟨rfl, ha.2⟩

/-- State-projection simulation for `lexExtMem`. -/
private theorem lexExtMem_proj {α β M₁ M₂ : Type*} (proj : M₁ → M₂)
    (impl₁ : M₁ → α × β → (Bool × Bool) × M₁) (impl₂ : M₂ → α × β → (Bool × Bool) × M₂)
    (ss : List α) (ts : List β)
    (hsim : ∀ s ∈ ss, ∀ t ∈ ts, ∀ m, (impl₁ m (s, t)).1 = (impl₂ (proj m) (s, t)).1 ∧
      proj (impl₁ m (s, t)).2 = (impl₂ (proj m) (s, t)).2)
    (m : M₁) :
    (lexExtMem impl₁ m ss ts).1 = (lexExtMem impl₂ (proj m) ss ts).1 ∧
    proj (lexExtMem impl₁ m ss ts).2 = (lexExtMem impl₂ (proj m) ss ts).2 := by
  induction ss generalizing ts m with
  | nil =>
    cases ts <;> simp
  | cons s ss ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      simp only [lexExtMem_cons_cons]
      have hst := hsim s (List.mem_cons_self ..) t (List.mem_cons_self ..) m
      rw [hst.1]
      split
      · exact ⟨rfl, hst.2⟩
      · split
        · rw [← hst.2]
          exact ih ts (fun a ha b hb =>
            hsim a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) _
        · exact ⟨rfl, hst.2⟩

/-- Exact simulation: `wpoMemTrace` returns the exact same Boolean pair and final dictionary as
`wpoMem`. -/
theorem wpoMemTrace_sim [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (st : TracedMemo F V) (s t : IndexedTerm F V) :
    (wpoMemTrace prec gt ge st (s, t)).1 = (wpoMem prec gt ge st.dict (s, t)).1 ∧
    (wpoMemTrace prec gt ge st (s, t)).2.dict = (wpoMem prec gt ge st.dict (s, t)).2 := by
  have hstrong : ∀ n (s t : IndexedTerm F V), s.size + t.size ≤ n → ∀ st : TracedMemo F V,
      (wpoMemTrace prec gt ge st (s, t)).1 = (wpoMem prec gt ge st.dict (s, t)).1 ∧
      (wpoMemTrace prec gt ge st (s, t)).2.dict = (wpoMem prec gt ge st.dict (s, t)).2 := by
    intro n
    induction n with
    | zero =>
      intro s t hle
      have := s.size_pos
      omega
    | succ k ih =>
      intro s t hle st
      rw [wpoMemTrace_eq, wpoMem_eq]
      dsimp only
      cases hget : st.dict.get? (index s, index t) with
      | some res => exact ⟨rfl, rfl⟩
      | none =>
        have hmain :
            (wpoMainTrace prec gt ge { st with memCalls := st.memCalls + 1 } (s, t)).1 =
              (wpoMain prec gt ge st.dict (s, t)).1 ∧
            (wpoMainTrace prec gt ge { st with memCalls := st.memCalls + 1 } (s, t)).2.dict =
              (wpoMain prec gt ge st.dict (s, t)).2 := by
          rw [wpoMainTrace_eq, wpoMain_eq]
          dsimp only
          split
          · exact ⟨rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl⟩
            · cases s with
              | var xv =>
                rcases xv with ⟨x, origS, iS⟩
                cases t <;> exact ⟨rfl, rfl⟩
              | func fv ss =>
                rcases fv with ⟨f, origS, iS⟩
                dsimp only
                have h2a := existsMem_proj (M₁ := TracedMemo F V) TracedMemo.dict
                  (fun u => (u, t)) (wpoMemTrace prec gt ge) (wpoMem prec gt ge) Prod.snd ss
                  (fun u hu m => by
                    have hlt := Term.size_lt_of_mem_args (f := (f, origS, iS)) hu
                    exact ih u t (by omega) m)
                  { st with memCalls := st.memCalls + 1 }
                dsimp only at h2a
                rw [h2a.1]
                split
                · exact ⟨rfl, h2a.2⟩
                · cases t with
                  | var yv => exact ⟨rfl, h2a.2⟩
                  | func gv ts =>
                    dsimp only
                    let st2a := (existsMem (fun u => (u, Term.func gv ts))
                      (wpoMemTrace prec gt ge) Prod.snd
                      { st with memCalls := st.memCalls + 1 } ss).2
                    have h2bi := forallMem_proj (M₁ := TracedMemo F V) TracedMemo.dict
                      (fun v => (.func (f, origS, iS) ss, v))
                      (wpoMemTrace prec gt ge) (wpoMem prec gt ge) Prod.fst ts
                      (fun v hv m => by
                        have hlt := Term.size_lt_of_mem_args (f := gv) hv
                        exact ih (.func (f, origS, iS) ss) v (by omega) m)
                      st2a
                    rw [h2a.2] at h2bi
                    rw [h2bi.1]
                    split
                    · exact ⟨rfl, h2bi.2⟩
                    · split
                      · exact ⟨rfl, h2bi.2⟩
                      · split
                        · let st2bi := (forallMem (fun v => (.func (f, origS, iS) ss, v))
                            (wpoMemTrace prec gt ge) Prod.fst st2a ts).2
                          have hlex := lexExtMem_proj (M₁ := TracedMemo F V) TracedMemo.dict
                            (wpoMemTrace prec gt ge) (wpoMem prec gt ge) ss ts
                            (fun u hu v hv m => by
                              have h1 := Term.size_lt_of_mem_args (f := (f, origS, iS)) hu
                              have h2 := Term.size_lt_of_mem_args (f := gv) hv
                              exact ih u v (by omega) m)
                            st2bi
                          rw [h2bi.2] at hlex
                          exact hlex
                        · exact ⟨rfl, h2bi.2⟩
        refine ⟨hmain.1, ?_⟩
        dsimp only
        rw [hmain.1, hmain.2]
  exact hstrong (s.size + t.size) s t le_rfl st

/-- Exact simulation at the top level: `wpoMemImplTrace` computes `wpoMemImpl`. -/
theorem wpoMemImplTrace_fst_eq [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    (wpoMemImplTrace prec gt ge s t).1 = wpoMemImpl prec gt ge s t := by
  rw [wpoMemImpl_eq]
  exact (wpoMemTrace_sim prec gt ge TracedMemo.empty (indexTerm s) (indexTerm t)).1

/-- Invariant describing the exact state transition of a traced memoized step on subterms of
`(S, T)`. -/
private def TraceStepInv (S T : IndexedTerm F V) (st st' : TracedMemo F V)
    (added : List (IndexedTerm F V × IndexedTerm F V)) (extraCalls : ℕ) : Prop :=
  (∀ k, st.dict.contains k = true → st'.dict.contains k = true) ∧
  st'.mainLog = added ++ st.mainLog ∧
  (∀ p ∈ added, Subterm p.1 S ∧ Subterm p.2 T ∧
    st.dict.contains (index p.1, index p.2) = false ∧
    st'.dict.contains (index p.1, index p.2) = true) ∧
  (∀ k, st'.dict.contains k = true → st.dict.contains k = false →
    ∃ p ∈ added, (index p.1, index p.2) = k) ∧
  (added.map fun p => (index p.1, index p.2)).Nodup ∧
  st'.memCalls ≤ st.memCalls + extraCalls +
    (added.map fun p => 2 * p.1.arity + p.2.arity).sum

/-- Trivial (zero-step) invariant. -/
private theorem traceStepInv_refl (S T : IndexedTerm F V) (st : TracedMemo F V) :
    TraceStepInv S T st st [] 0 := by
  refine ⟨fun _ h => h, rfl, (fun _ h => by cases h), ?_, List.nodup_nil, ?_⟩
  · intro k h1 h2
    rw [h1] at h2
    cases h2
  · simp

/-- Weakening `extraCalls` in `TraceStepInv`. -/
private theorem traceStepInv_mono_calls {S T : IndexedTerm F V} {st st' : TracedMemo F V}
    {added : List (IndexedTerm F V × IndexedTerm F V)} {e₁ e₂ : ℕ}
    (h : TraceStepInv S T st st' added e₁) (hle : e₁ ≤ e₂) :
    TraceStepInv S T st st' added e₂ := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, h4, h5, by omega⟩

/-- Weakening the bounding terms `(S, T)` to larger superterms `(S', T')`. -/
private theorem traceStepInv_subterm {S T S' T' : IndexedTerm F V} {st st' : TracedMemo F V}
    {added : List (IndexedTerm F V × IndexedTerm F V)} {e : ℕ}
    (h : TraceStepInv S T st st' added e) (hS : Subterm S S') (hT : Subterm T T') :
    TraceStepInv S' T' st st' added e := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, h2, fun p hp => ?_, h4, h5, h6⟩
  rcases h3 p hp with ⟨hp1, hp2, hp3, hp4⟩
  exact ⟨hp1.trans hS, hp2.trans hT, hp3, hp4⟩

/-- Sequential composition of two `TraceStepInv` transitions. -/
private theorem traceStepInv_trans {S T : IndexedTerm F V}
    {st₀ st₁ st₂ : TracedMemo F V}
    {a₁ a₂ : List (IndexedTerm F V × IndexedTerm F V)} {e₁ e₂ : ℕ}
    (h₁ : TraceStepInv S T st₀ st₁ a₁ e₁)
    (h₂ : TraceStepInv S T st₁ st₂ a₂ e₂) :
    TraceStepInv S T st₀ st₂ (a₂ ++ a₁) (e₁ + e₂) := by
  rcases h₁ with ⟨hm1, hl1, hp1, hn1, hnd1, hc1⟩
  rcases h₂ with ⟨hm2, hl2, hp2, hn2, hnd2, hc2⟩
  refine ⟨fun k hk => hm2 k (hm1 k hk), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl2, hl1, List.append_assoc]
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with hp | hp
    · rcases hp2 p hp with ⟨hs, ht, hnot1, hin2⟩
      have hnot0 : st₀.dict.contains (index p.1, index p.2) = false := by
        cases h0 : st₀.dict.contains (index p.1, index p.2) with
        | false => rfl
        | true =>
          have := hm1 _ h0
          rw [this] at hnot1
          cases hnot1
      exact ⟨hs, ht, hnot0, hin2⟩
    · rcases hp1 p hp with ⟨hs, ht, hnot0, hin1⟩
      exact ⟨hs, ht, hnot0, hm2 _ hin1⟩
  · intro k hk2 hk0
    cases hk1 : st₁.dict.contains k with
    | true =>
      obtain ⟨p, hp, hpk⟩ := hn1 k hk1 hk0
      exact ⟨p, List.mem_append_right _ hp, hpk⟩
    | false =>
      obtain ⟨p, hp, hpk⟩ := hn2 k hk2 hk1
      exact ⟨p, List.mem_append_left _ hp, hpk⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hnd2, hnd1, ?_⟩
    intro k hk2 k' hk1 hkk
    subst hkk
    rcases List.mem_map.mp hk2 with ⟨p₂, hp₂, rfl⟩
    rcases List.mem_map.mp hk1 with ⟨p₁, hp₁, hidx⟩
    have hnot1 := (hp2 p₂ hp₂).2.2.1
    have hin1 := (hp1 p₁ hp₁).2.2.2
    rw [hidx] at hin1
    rw [hin1] at hnot1
    cases hnot1
  · rw [List.map_append, List.sum_append]
    omega

/-- Core structural invariant for `wpoMemTrace` on injectively indexed subterms of `(S, T)`. -/
private theorem wpoMemTrace_stepInv [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool)
    {S T : IndexedTerm F V}
    (hSinj : ∀ u v, Subterm u S → Subterm v S → index u = index v → u = v)
    (hTinj : ∀ u v, Subterm u T → Subterm v T → index u = index v → u = v) :
    ∀ n (s t : IndexedTerm F V), s.size + t.size ≤ n →
      Subterm s S → Subterm t T → ∀ st : TracedMemo F V,
      ∃ added, TraceStepInv s t st (wpoMemTrace prec gt ge st (s, t)).2 added 1 := by
  intro n
  induction n with
  | zero =>
    intro s t hle
    have := s.size_pos
    omega
  | succ k ih =>
    intro s t hle hsS htT st
    rw [wpoMemTrace_eq]
    dsimp only
    cases hget : st.dict.get? (index s, index t) with
    | some res =>
      refine ⟨[], fun _ h => h, rfl, (fun _ h => by cases h), ?_, List.nodup_nil, ?_⟩
      · intro k' h1 h2
        rw [h1] at h2
        cases h2
      · simp
    | none =>
      have hnot_st : st.dict.contains (index s, index t) = false := by
        rw [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?, hget]
        rfl
      let st₁ : TracedMemo F V := { st with memCalls := st.memCalls + 1 }
      have hmain :
          ∃ addedM,
            TraceStepInv s t st₁ (wpoMainTrace prec gt ge st₁ (s, t)).2 addedM
              (2 * s.arity + t.arity) ∧
            (∀ p ∈ addedM, p.1.size + p.2.size < s.size + t.size) := by
        rw [wpoMainTrace_eq]
        dsimp only
        split
        · exact ⟨[], traceStepInv_mono_calls (traceStepInv_refl s t st₁) (by omega),
            fun _ h => by cases h⟩
        · split
          · exact ⟨[], traceStepInv_mono_calls (traceStepInv_refl s t st₁) (by omega),
              fun _ h => by cases h⟩
          · cases s with
            | var xv =>
              rcases xv with ⟨x, origS, iS⟩
              cases t with
              | var yv =>
                rcases yv with ⟨y, origT, iT⟩
                exact ⟨[], traceStepInv_mono_calls (traceStepInv_refl _ _ st₁) (by omega),
                  fun _ h => by cases h⟩
              | func gv ts =>
                exact ⟨[], traceStepInv_mono_calls (traceStepInv_refl _ _ st₁) (by omega),
                  fun _ h => by cases h⟩
            | func fv ss =>
              rcases fv with ⟨f, origS, iS⟩
              dsimp only
              have hstep2a : ∀ u ∈ ss, ∀ m, ∃ a,
                  TraceStepInv (.func (f, origS, iS) ss) t m
                    (wpoMemTrace prec gt ge m (u, t)).2 a 1 ∧
                  (∀ p ∈ a, p.1.size + p.2.size < (Term.func (f, origS, iS) ss).size + t.size) := by
                intro u hu m
                have hlt := Term.size_lt_of_mem_args (f := (f, origS, iS)) hu
                obtain ⟨a, ha⟩ := ih u t (by omega)
                  ((Subterm.of_mem_args hu).trans hsS) htT m
                refine ⟨a, traceStepInv_subterm ha (Subterm.of_mem_args hu) (Subterm.refl t), ?_⟩
                intro p hp
                rcases ha.2.2.1 p hp with ⟨hp1, hp2, _⟩
                have hs1 := hp1.size_le
                have hs2 := hp2.size_le
                omega
              have h2a_all :
                  ∀ (us : List (IndexedTerm F V)), (∀ u ∈ us, u ∈ ss) → ∀ m, ∃ a,
                    TraceStepInv (.func (f, origS, iS) ss) t m
                      (existsMem (fun u => (u, t)) (wpoMemTrace prec gt ge) Prod.snd m us).2
                      a us.length ∧
                    (∀ p ∈ a, p.1.size + p.2.size <
                      (Term.func (f, origS, iS) ss).size + t.size) := by
                intro us
                induction us with
                | nil =>
                  intro _ m
                  simp only [existsMem_nil, List.length_nil]
                  exact ⟨[], traceStepInv_refl _ _ m, fun _ h => by cases h⟩
                | cons u us ihus =>
                  intro hus m
                  simp only [existsMem_cons, List.length_cons]
                  obtain ⟨a₁, h₁, hsz₁⟩ := hstep2a u (hus u (List.mem_cons_self ..)) m
                  split
                  · exact ⟨a₁, traceStepInv_mono_calls h₁ (by omega), hsz₁⟩
                  · obtain ⟨a₂, h₂, hsz₂⟩ := ihus
                      (fun x hx => hus x (List.mem_cons_of_mem _ hx)) _
                    refine ⟨a₂ ++ a₁, traceStepInv_mono_calls (traceStepInv_trans h₁ h₂) (by omega),
                      ?_⟩
                    intro p hp
                    rcases List.mem_append.mp hp with hp | hp
                    · exact hsz₂ p hp
                    · exact hsz₁ p hp
              obtain ⟨a2a, h2a, hsz2a⟩ := h2a_all ss (fun _ hu => hu) st₁
              split
              · exact ⟨a2a, traceStepInv_mono_calls h2a (by simp; omega), hsz2a⟩
              · cases t with
                | var yv =>
                  exact ⟨a2a, traceStepInv_mono_calls h2a (by simp; omega), hsz2a⟩
                | func gv ts =>
                  dsimp only
                  have hstep2bi : ∀ v ∈ ts, ∀ m, ∃ a,
                      TraceStepInv (.func (f, origS, iS) ss) (.func gv ts) m
                        (wpoMemTrace prec gt ge m (.func (f, origS, iS) ss, v)).2 a 1 ∧
                      (∀ p ∈ a, p.1.size + p.2.size <
                        (Term.func (f, origS, iS) ss).size + (Term.func gv ts).size) := by
                    intro v hv m
                    have hlt := Term.size_lt_of_mem_args (f := gv) hv
                    obtain ⟨a, ha⟩ := ih (.func (f, origS, iS) ss) v (by omega)
                      hsS ((Subterm.of_mem_args hv).trans htT) m
                    refine ⟨a, traceStepInv_subterm ha (Subterm.refl _) (Subterm.of_mem_args hv),
                      ?_⟩
                    intro p hp
                    rcases ha.2.2.1 p hp with ⟨hp1, hp2, _⟩
                    have hs1 := hp1.size_le
                    have hs2 := hp2.size_le
                    omega
                  have h2bi_all :
                      ∀ (vs : List (IndexedTerm F V)), (∀ v ∈ vs, v ∈ ts) → ∀ m, ∃ a,
                        TraceStepInv (.func (f, origS, iS) ss) (.func gv ts) m
                          (forallMem (fun v => (.func (f, origS, iS) ss, v))
                            (wpoMemTrace prec gt ge) Prod.fst m vs).2 a vs.length ∧
                        (∀ p ∈ a, p.1.size + p.2.size <
                          (Term.func (f, origS, iS) ss).size + (Term.func gv ts).size) := by
                    intro vs
                    induction vs with
                    | nil =>
                      intro _ m
                      simp only [forallMem_nil, List.length_nil]
                      exact ⟨[], traceStepInv_refl _ _ m, fun _ h => by cases h⟩
                    | cons v vs ihvs =>
                      intro hvs m
                      simp only [forallMem_cons, List.length_cons]
                      obtain ⟨a₁, h₁, hsz₁⟩ := hstep2bi v (hvs v (List.mem_cons_self ..)) m
                      split
                      · obtain ⟨a₂, h₂, hsz₂⟩ := ihvs
                          (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) _
                        refine ⟨a₂ ++ a₁,
                          traceStepInv_mono_calls (traceStepInv_trans h₁ h₂) (by omega), ?_⟩
                        intro p hp
                        rcases List.mem_append.mp hp with hp | hp
                        · exact hsz₂ p hp
                        · exact hsz₁ p hp
                      · exact ⟨a₁, traceStepInv_mono_calls h₁ (by omega), hsz₁⟩
                  obtain ⟨a2bi, h2bi, hsz2bi⟩ := h2bi_all ts (fun _ hv => hv) _
                  have hcomb1 := traceStepInv_trans h2a h2bi
                  have hsz_comb1 : ∀ p ∈ a2bi ++ a2a,
                      p.1.size + p.2.size <
                        (Term.func (f, origS, iS) ss).size + (Term.func gv ts).size := by
                    intro p hp
                    rcases List.mem_append.mp hp with hp | hp
                    · exact hsz2bi p hp
                    · exact hsz2a p hp
                  split
                  · exact ⟨a2bi ++ a2a, traceStepInv_mono_calls hcomb1 (by simp; omega), hsz_comb1⟩
                  · split
                    · exact ⟨a2bi ++ a2a, traceStepInv_mono_calls hcomb1 (by simp; omega),
                        hsz_comb1⟩
                    · split
                      · have hstepLex : ∀ u ∈ ss, ∀ v ∈ ts, ∀ m, ∃ a,
                            TraceStepInv (.func (f, origS, iS) ss) (.func gv ts) m
                              (wpoMemTrace prec gt ge m (u, v)).2 a 1 ∧
                            (∀ p ∈ a, p.1.size + p.2.size <
                              (Term.func (f, origS, iS) ss).size + (Term.func gv ts).size) := by
                          intro u hu v hv m
                          have h1 := Term.size_lt_of_mem_args (f := (f, origS, iS)) hu
                          have h2 := Term.size_lt_of_mem_args (f := gv) hv
                          obtain ⟨a, ha⟩ := ih u v (by omega)
                            ((Subterm.of_mem_args hu).trans hsS)
                            ((Subterm.of_mem_args hv).trans htT) m
                          refine ⟨a, traceStepInv_subterm ha (Subterm.of_mem_args hu)
                            (Subterm.of_mem_args hv), ?_⟩
                          intro p hp
                          rcases ha.2.2.1 p hp with ⟨hp1, hp2, _⟩
                          have hs1 := hp1.size_le
                          have hs2 := hp2.size_le
                          omega
                        have hlex_all :
                            ∀ (us : List (IndexedTerm F V)) (vs : List (IndexedTerm F V)),
                              (∀ u ∈ us, u ∈ ss) → (∀ v ∈ vs, v ∈ ts) → ∀ m, ∃ a,
                                TraceStepInv (.func (f, origS, iS) ss) (.func gv ts) m
                                  (lexExtMem (wpoMemTrace prec gt ge) m us vs).2 a us.length ∧
                                (∀ p ∈ a, p.1.size + p.2.size <
                                  (Term.func (f, origS, iS) ss).size + (Term.func gv ts).size) := by
                          intro us
                          induction us with
                          | nil =>
                            intro vs _ _ m
                            cases vs with
                            | nil =>
                              simp only [lexExtMem_nil_nil, List.length_nil]
                              exact ⟨[], traceStepInv_refl _ _ m, fun _ h => by cases h⟩
                            | cons _ _ =>
                              simp only [lexExtMem_nil_cons, List.length_nil]
                              exact ⟨[], traceStepInv_refl _ _ m, fun _ h => by cases h⟩
                          | cons u us ihus =>
                            intro vs hus hvs m
                            cases vs with
                            | nil =>
                              simp only [lexExtMem_cons_nil, List.length_cons]
                              exact ⟨[], traceStepInv_mono_calls (traceStepInv_refl _ _ m)
                                (by omega), fun _ h => by cases h⟩
                            | cons v vs =>
                              simp only [lexExtMem_cons_cons, List.length_cons]
                              obtain ⟨a₁, h₁, hsz₁⟩ := hstepLex u (hus u (List.mem_cons_self ..))
                                v (hvs v (List.mem_cons_self ..)) m
                              split
                              · exact ⟨a₁, traceStepInv_mono_calls h₁ (by omega), hsz₁⟩
                              · split
                                · obtain ⟨a₂, h₂, hsz₂⟩ := ihus vs
                                    (fun x hx => hus x (List.mem_cons_of_mem _ hx))
                                    (fun y hy => hvs y (List.mem_cons_of_mem _ hy)) _
                                  refine ⟨a₂ ++ a₁, traceStepInv_mono_calls
                                    (traceStepInv_trans h₁ h₂) (by omega), ?_⟩
                                  intro p hp
                                  rcases List.mem_append.mp hp with hp | hp
                                  · exact hsz₂ p hp
                                  · exact hsz₁ p hp
                                · exact ⟨a₁, traceStepInv_mono_calls h₁ (by omega), hsz₁⟩
                        obtain ⟨alex, hlex, hszlex⟩ :=
                          hlex_all ss ts (fun _ hu => hu) (fun _ hv => hv) _
                        have hcomb2 := traceStepInv_trans hcomb1 hlex
                        refine ⟨alex ++ (a2bi ++ a2a),
                          traceStepInv_mono_calls hcomb2 (by simp; omega), ?_⟩
                        intro p hp
                        rcases List.mem_append.mp hp with hp | hp
                        · exact hszlex p hp
                        · exact hsz_comb1 p hp
                      · exact ⟨a2bi ++ a2a, traceStepInv_mono_calls hcomb1 (by simp; omega),
                          hsz_comb1⟩
      obtain ⟨addedM, ⟨hmM, hlM, hpM, hnM, hndM, hcM⟩, hszM⟩ := hmain
      have hroot_not_in : (index s, index t) ∉ addedM.map (fun p => (index p.1, index p.2)) := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨p, hp, hidx⟩
        rcases hpM p hp with ⟨hp1, hp2, _⟩
        have hidx1 : index p.1 = index s := congrArg Prod.fst hidx
        have hidx2 : index p.2 = index t := congrArg Prod.snd hidx
        have heq1 : p.1 = s := hSinj p.1 s (hp1.trans hsS) hsS hidx1
        have heq2 : p.2 = t := hTinj p.2 t (hp2.trans htT) htT hidx2
        have hlt := hszM p hp
        rw [heq1, heq2] at hlt
        omega
      refine ⟨(s, t) :: addedM, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        dsimp only
        rw [Std.TreeMap.contains_insert, hmM k hk, Bool.or_true]
      · dsimp only
        rw [hlM]
        rfl
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · refine ⟨Subterm.refl s, Subterm.refl t, hnot_st, ?_⟩
          dsimp only
          rw [Std.TreeMap.contains_insert]
          have hcmp : indexPairCmp (index s, index t) (index s, index t) = Ordering.eq :=
            Std.ReflCmp.compare_self
          simp [hcmp]
        · rcases hpM p hp with ⟨hp1, hp2, hnot0, hin1⟩
          refine ⟨hp1, hp2, hnot0, ?_⟩
          dsimp only
          rw [Std.TreeMap.contains_insert, hin1, Bool.or_true]
      · intro k hk2 hk0
        dsimp only at hk2
        rw [Std.TreeMap.contains_insert] at hk2
        cases hcmp : (indexPairCmp (index s, index t) k == Ordering.eq) with
        | true =>
          have hkeq : (index s, index t) = k :=
            Std.LawfulEqCmp.eq_of_compare (eq_of_beq hcmp)
          exact ⟨(s, t), List.mem_cons_self .., hkeq⟩
        | false =>
          simp only [hcmp, Bool.false_or] at hk2
          obtain ⟨p, hp, hpk⟩ := hnM k hk2 hk0
          exact ⟨p, List.mem_cons_of_mem _ hp, hpk⟩
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨hroot_not_in, hndM⟩
      · simp only [List.map_cons, List.sum_cons]
        dsimp only [st₁] at hcM
        omega

/-- Elementary weighted-sum bound: if `l₁` is duplicate-free and every element of `l₁` belongs to
`l₂`, then `(l₁.map w).sum ≤ (l₂.map w).sum`. -/
private theorem list_sum_map_le_of_nodup_subset {α : Type*} (w : α → ℕ)
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    (l₁.map w).sum ≤ (l₂.map w).sum := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_as⟩
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp ha
    have hsub_as : ∀ x ∈ as, x ∈ pre ++ post := by
      intro x hx
      have hmem := hsub x (List.mem_cons_of_mem _ hx)
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd hx hnotmem
      · exact Or.inr h2
    have hih := ih hnd_as hsub_as
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hih ⊢
    omega

/-- Mapping a list to constant `1` and summing equals its length. -/
private theorem list_sum_map_one {α : Type*} (l : List α) :
    (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => rfl
  | cons _ as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/-- Packaged step invariant specialized to the top-level traced call
`wpoMemImplTrace prec gt ge s t`. -/
private theorem wpoMemImplTrace_inv [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    let tr := (wpoMemImplTrace prec gt ge s t).2
    (∀ p ∈ tr.mainLog, Subterm p.1 (indexTerm s) ∧ Subterm p.2 (indexTerm t)) ∧
    (tr.mainLog.map fun p => (index p.1, index p.2)).Nodup ∧
    tr.memCalls ≤ 1 + (tr.mainLog.map fun p => 2 * p.1.arity + p.2.arity).sum := by
  obtain ⟨added, _, hlog, hp, _, hnd, hcalls⟩ := wpoMemTrace_stepInv prec gt ge
    (S := indexTerm s) (T := indexTerm t)
    (fun _ _ hu hv => subterm_eq_of_index_eq_indexTerm hu hv)
    (fun _ _ hu hv => subterm_eq_of_index_eq_indexTerm hu hv)
    ((indexTerm s).size + (indexTerm t).size) (indexTerm s) (indexTerm t) le_rfl
    (Subterm.refl _) (Subterm.refl _) TracedMemo.empty
  have hlog' : (wpoMemImplTrace prec gt ge s t).2.mainLog = added := by
    simpa [wpoMemImplTrace, TracedMemo.empty] using hlog
  have hcalls' : (wpoMemImplTrace prec gt ge s t).2.memCalls ≤
      1 + (added.map fun p => 2 * p.1.arity + p.2.arity).sum := by
    simpa [wpoMemImplTrace, TracedMemo.empty] using hcalls
  dsimp only
  rw [hlog']
  exact ⟨fun p hpm => ⟨(hp p hpm).1, (hp p hpm).2.1⟩, hnd, hcalls'⟩

/-- Every subterm pair `(si, tj)` of `(indexTerm s, indexTerm t)` is evaluated by `wpoMain`
**at most once** during `wpoMemImpl` (`arXiv:2307.14671`, Section 4, lines 797–798). -/
theorem wpoMemImpl_mainCalls_nodup [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    ((wpoMemImplTrace prec gt ge s t).2.mainLog.map fun p => (index p.1, index p.2)).Nodup ∧
    (wpoMemImplTrace prec gt ge s t).2.mainLog.Nodup := by
  obtain ⟨_, hnd, _⟩ := wpoMemImplTrace_inv prec gt ge s t
  exact ⟨hnd, List.Nodup.of_map _ hnd⟩

/-- Polynomial `wpo_main` call bound (`arXiv:2307.14671`, Section 4, lines 797–798):
computing `wpoMemImpl prec gt ge s t` performs at most `|s| × |t|` invocations of `wpoMain`. -/
theorem wpoMemImpl_mainCalls_le [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    (wpoMemImplTrace prec gt ge s t).2.mainLog.length ≤ s.size * t.size := by
  obtain ⟨hp, hnd, _⟩ := wpoMemImplTrace_inv prec gt ge s t
  set added := (wpoMemImplTrace prec gt ge s t).2.mainLog
  let grid : List (Index × Index) :=
    (List.range s.size).flatMap (fun i => (List.range t.size).map (fun j => (i, j)))
  have hsub : ∀ k ∈ added.map (fun p => (index p.1, index p.2)), k ∈ grid := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨p, hpm, rfl⟩
    rcases hp p hpm with ⟨hp1, hp2⟩
    have hi : index p.1 < s.size := index_lt_size_of_subterm_indexTerm hp1
    have hj : index p.2 < t.size := index_lt_size_of_subterm_indexTerm hp2
    simp only [grid, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨index p.1, hi, index p.2, hj, rfl⟩
  have hsum := list_sum_map_le_of_nodup_subset (fun _ : Index × Index => 1) hnd hsub
  have hlen_l1 : ((added.map (fun p => (index p.1, index p.2))).map (fun _ => 1)).sum =
      added.length := by
    rw [list_sum_map_one, List.length_map]
  have hlen_grid : (grid.map (fun _ => 1)).sum = s.size * t.size := by
    have hgen : ∀ (l : List ℕ) (b : ℕ),
        ((l.flatMap fun i => (List.range b).map fun j => (i, j)).map (fun _ => 1)).sum =
          l.length * b := by
      intro l b
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, ih]
        rw [list_sum_map_one, List.length_map, List.length_range, Nat.add_mul, Nat.one_mul,
          Nat.add_comm]
    have hg := hgen (List.range s.size) t.size
    rw [List.length_range] at hg
    exact hg
  rw [hlen_l1, hlen_grid] at hsum
  exact hsum

/-- Polynomial total `wpo_mem` call bound: computing `wpoMemImpl prec gt ge s t` performs at most
`1 + 3 * |s| * |t|` total invocations of `wpoMem` (quadratic in term sizes). -/
theorem wpoMemImpl_memCalls_le [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    (wpoMemImplTrace prec gt ge s t).2.memCalls ≤ 1 + 3 * (s.size * t.size) := by
  obtain ⟨hp, hnd, hcalls⟩ := wpoMemImplTrace_inv prec gt ge s t
  set added := (wpoMemImplTrace prec gt ge s t).2.mainLog
  have hnd_added : added.Nodup := List.Nodup.of_map _ hnd
  let allPairs : List (IndexedTerm F V × IndexedTerm F V) :=
    (subtermList (indexTerm s)).flatMap (fun u =>
      (subtermList (indexTerm t)).map (fun v => (u, v)))
  have hsub : ∀ p ∈ added, p ∈ allPairs := by
    intro p hpm
    rcases hp p hpm with ⟨hp1, hp2⟩
    simp only [allPairs, List.mem_flatMap, List.mem_map]
    exact ⟨p.1, mem_subtermList_iff.mpr hp1, p.2, mem_subtermList_iff.mpr hp2, rfl⟩
  let w : IndexedTerm F V × IndexedTerm F V → ℕ := fun p => 2 * p.1.arity + p.2.arity
  have hle_sum := list_sum_map_le_of_nodup_subset w hnd_added hsub
  have hrow : ∀ (u : IndexedTerm F V) (vs : List (IndexedTerm F V)),
      ((vs.map (fun v => (u, v))).map w).sum =
        2 * u.arity * vs.length + (vs.map Term.arity).sum := by
    intro u vs
    induction vs with
    | nil => simp
    | cons v vs ihv =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ihv]
      dsimp only [w]
      have hmul : 2 * u.arity * (vs.length + 1) = 2 * u.arity * vs.length + 2 * u.arity := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
  have hgrid_sum : ∀ (us vs : List (IndexedTerm F V)),
      ((us.flatMap (fun u => vs.map (fun v => (u, v)))).map w).sum =
        2 * (us.map Term.arity).sum * vs.length + us.length * (vs.map Term.arity).sum := by
    intro us vs
    induction us with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, hrow,
        List.map_cons, List.sum_cons, List.length_cons]
      have h1 : 2 * (u.arity + (us.map Term.arity).sum) * vs.length =
          2 * u.arity * vs.length + 2 * (us.map Term.arity).sum * vs.length := by
        rw [Nat.mul_add, Nat.add_mul]
      have h2 : (us.length + 1) * (vs.map Term.arity).sum =
          us.length * (vs.map Term.arity).sum + (vs.map Term.arity).sum := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  rw [hgrid_sum] at hle_sum
  have hs_stats := subtermList_length_and_arity_sum (indexTerm s)
  have ht_stats := subtermList_length_and_arity_sum (indexTerm t)
  have hs_sz : (indexTerm s).size = s.size := by
    rw [← size_unindex, unindex_indexTerm]
  have ht_sz : (indexTerm t).size = t.size := by
    rw [← size_unindex, unindex_indexTerm]
  have h1 : ((subtermList (indexTerm s)).map Term.arity).sum ≤ s.size := by omega
  have h2 : ((subtermList (indexTerm t)).map Term.arity).sum ≤ t.size := by omega
  have h3 : 2 * ((subtermList (indexTerm s)).map Term.arity).sum *
      (subtermList (indexTerm t)).length ≤ 2 * (s.size * t.size) := by
    rw [ht_stats.1, ht_sz, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right t.size h1)
  have h4 : (subtermList (indexTerm s)).length *
      ((subtermList (indexTerm t)).map Term.arity).sum ≤ s.size * t.size := by
    rw [hs_stats.1, hs_sz]
    exact Nat.mul_le_mul_left s.size h2
  have hcalls' : (wpoMemImplTrace prec gt ge s t).2.memCalls ≤ 1 + (added.map w).sum := hcalls
  omega

/-- Direct specialization of the polynomial call bounds to `rpoMemImpl`: on any pair `(s, t)`,
at most `|s| * |t|` invocations of `wpoMain` and at most `1 + 3 * |s| * |t|` invocations of
`wpoMem` are performed. -/
theorem rpoMemImpl_calls_le [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (s t : Term F V) :
    (wpoMemImplTrace prec (fun _ _ => false) (fun _ _ => true) s t).2.mainLog.length ≤
      s.size * t.size ∧
    (wpoMemImplTrace prec (fun _ _ => false) (fun _ _ => true) s t).2.memCalls ≤
      1 + 3 * (s.size * t.size) :=
  ⟨wpoMemImpl_mainCalls_le prec _ _ s t, wpoMemImpl_memCalls_le prec _ _ s t⟩

end PolynomialBound

end Papers.arxiv_2307_14671
