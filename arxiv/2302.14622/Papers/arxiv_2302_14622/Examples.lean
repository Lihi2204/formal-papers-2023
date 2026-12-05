module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Cruz-Filipe, Fabrizio Montesi, "Now It
   Compiles! Certified Automatic Repair of Uncompilable Protocols", arXiv:2302.14622,
   https://arxiv.org/abs/2302.14622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14622.TuringCompleteness

/-!
# Examples, Counterexamples, and Non-Vacuity Witnesses

This module formalizes all concrete choreographic examples and counterexamples from Cruz-Filipe
and Montesi, *Now It Compiles! Certified Automatic Repair of Uncompilable Protocols*
(`arXiv:2302.14622`), together with intended-domain non-vacuity witnesses for the main theorems.

## Main definitions

- `BSPid`, `bsUnprojectable`, `bsProjectable`, `bsNetwork`: buyer-seller protocol from Listings
  1–2 and Example `ex:bs-epp` (§1, §2.1, §2.2, §2.3).
- `OOEPid`, `ooeChoreography`: out-of-order parallel-orders choreography (`ex:ooe`, §2.1).
- `ThreePid`, `amendFailC`, `amendFailA`, `amendFailC'`: counterexample to the original
  Amendment Lemma (`ex:amend-fail`, §3).
- `proxyC`, `proxyA`: proxy example illustrating minimal selection insertion (§3.1).
- `delayCondC`, `delayCondA`, `delayCondC'`: minimal counterexample to the intermediate
  correspondence diagram (§3.3).

## Main results

- `bsUnprojectable_not_projectable`, `amend_bsUnprojectable`, `bsProjectable_epp_buyer`,
  `bsProjectable_epp_seller`: formal verification of the buyer-seller examples.
- `ooe_exec_in_order`, `ooe_exec_out_of_order`: out-of-order execution of `ooeChoreography`.
- `amendment_lemma_cm20_false`: formal refutation of item 3 of the Amendment Lemma of [CM20]
  (`lem:amend-wrong`, §3) using `amendFailC`.
- `amend_proxyC`, `proxyA_projectableC`: amendment of the proxy example inserts selections only
  to `q`.
- `intermediate_correspondence_false`: formal refutation of the intermediate 1-step matching
  diagram (§3.3) using `delayCondC`.
- `witness_main_theorems`: joint non-vacuity witness instantiating the main amendment, EPP, and
  Turing-completeness theorems on non-degenerate inputs.
-/

public section

namespace Papers.arxiv_2302_14622

open Cslib

/-! ## Buyer-Seller Examples (§1, §2.1, §2.2, §2.3) -/

/-- Process names for the buyer-seller examples. -/
inductive BSPid : Type where
  /-- The buyer process. -/
  | buyer
  /-- The seller process. -/
  | seller
  deriving DecidableEq, Repr

/-- Local variable names for the buyer-seller examples. -/
inductive BSVar : Type where
  /-- Variable `x` at the seller storing the received offer. -/
  | x
  /-- Variable `y` at the buyer storing the received product. -/
  | y
  deriving DecidableEq, Repr

/-- Expressions for the buyer-seller examples. -/
inductive BSExpr : Type where
  /-- The buyer's offer expression. -/
  | offer
  /-- The seller's product expression. -/
  | product
  deriving DecidableEq, Repr

/-- Boolean expressions for the buyer-seller examples. -/
inductive BSBExpr : Type where
  /-- `acceptable(x)` evaluated by the seller. -/
  | acceptableX
  deriving DecidableEq, Repr

/-- Empty procedure table for the buyer-seller examples. -/
@[expose]
def bsDefs : DefSet BSPid BSVar BSExpr BSBExpr Empty :=
  fun X => nomatch X

/-- Unprojectable buyer-seller choreography (Listing 1, `eq:bs-unprojectable`). -/
@[expose]
def bsUnprojectable : Choreography BSPid BSVar BSExpr BSBExpr Empty :=
  .com .buyer .offer .seller .x
    (.cond .seller .acceptableX
      (.com .seller .product .buyer .y .nil)
      .nil)

/-- Projectable buyer-seller choreography (Listing 2, `eq:bs-projectable`). -/
@[expose]
def bsProjectable : Choreography BSPid BSVar BSExpr BSBExpr Empty :=
  .com .buyer .offer .seller .x
    (.cond .seller .acceptableX
      (.sel .seller .buyer .left (.com .seller .product .buyer .y .nil))
      (.sel .seller .buyer .right .nil))

/-- Expected local behaviour for `buyer` in `ex:bs-epp` (§2.2). -/
@[expose]
def bsBuyerBehaviour : Behaviour BSPid BSVar BSExpr BSBExpr Empty :=
  .send .seller .offer (.branch .seller (some (.recv .seller .y .nil)) (some .nil))

/-- Expected local behaviour for `seller` in `ex:bs-epp` (§2.2). -/
@[expose]
def bsSellerBehaviour : Behaviour BSPid BSVar BSExpr BSBExpr Empty :=
  .recv .buyer .x
    (.cond .acceptableX
      (.sel .buyer .left (.send .buyer .product .nil))
      (.sel .buyer .right .nil))

/-- Both buyer-seller choreographies are well-formed (§2.1 Example). -/
theorem bsUnprojectable_wf : bsUnprojectable.WF :=
  ⟨by decide, ⟨by decide, trivial⟩, trivial⟩

/-- The projectable buyer-seller choreography is well-formed (§2.1 Example). -/
theorem bsProjectable_wf : bsProjectable.WF :=
  ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩, ⟨by decide, trivial⟩⟩

private theorem bsCond_not_projectable_buyer :
    ¬ ProjectableB bsDefs
      (.cond .seller .acceptableX (.com .seller .product .buyer .y .nil) .nil) .buyer := by
  rintro ⟨b, hb⟩
  cases hb with
  | condOther _ ha hb₀ hm =>
    cases ha with
    | recv _ ha' =>
      cases hb₀
      cases hm
    | comOther _ hq => exact hq rfl

/-- The choreography `bsUnprojectable` cannot be projected onto `buyer`
(§1, `eq:bs-unprojectable`). -/
theorem bsUnprojectable_not_projectable : ¬ ProjectableB bsDefs bsUnprojectable .buyer := by
  rintro ⟨b, hb⟩
  cases hb with
  | send hc => exact bsCond_not_projectable_buyer ⟨_, hc⟩
  | comOther hp => exact hp rfl

/-- Amending `bsUnprojectable` on `[.buyer, .seller]` yields `bsProjectable` (§1, §3.1). -/
theorem amend_bsUnprojectable :
    amend bsDefs [.buyer, .seller] bsUnprojectable = bsProjectable := by
  rw [bsUnprojectable, bsProjectable, amend_com, amend_cond, amend_com, amend_nil,
    upList_cons_of_not_projectableB (by decide) bsCond_not_projectable_buyer,
    upList_cons_self, upList_nil, addSels_cons, addSels_nil, addSels_cons, addSels_nil]

private theorem bsProjectable_bproj_buyer :
    BProj bsDefs bsProjectable .buyer bsBuyerBehaviour :=
  .send (.condOther (by decide)
    (.left (by decide) (.recv (by decide) .nil))
    (.right (by decide) .nil)
    (.branch .someNone .noneSome))

private theorem bsProjectable_bproj_seller :
    BProj bsDefs bsProjectable .seller bsSellerBehaviour :=
  .recv (by decide) (.condGuard (.pick (.send .nil)) (.pick .nil))

/-- The choreography `bsProjectable` is projectable on `[.buyer, .seller]`. -/
theorem bsProjectable_projectableC :
    ProjectableC bsDefs bsProjectable [.buyer, .seller] := by
  intro pid hpid
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpid
  rcases hpid with rfl | rfl
  · exact ⟨bsBuyerBehaviour, bsProjectable_bproj_buyer⟩
  · exact ⟨bsSellerBehaviour, bsProjectable_bproj_seller⟩

/-- The buyer-seller program built from `bsProjectable` is projectable (`ProjectableP`). -/
theorem bsProjectable_projectableP :
    ProjectableP ⟨bsDefs, bsProjectable⟩ := by
  refine ⟨fun pid _ => ?_, fun X => nomatch X⟩
  cases pid
  · exact ⟨bsBuyerBehaviour, bsProjectable_bproj_buyer⟩
  · exact ⟨bsSellerBehaviour, bsProjectable_bproj_seller⟩

/-- Endpoint projection of `bsProjectable` onto `buyer` matches `ex:bs-epp` (§2.2, §2.3). -/
theorem bsProjectable_epp_buyer :
    (epp ⟨bsDefs, bsProjectable⟩ bsProjectable_projectableP).net .buyer = bsBuyerBehaviour := by
  rw [epp_net]
  exact eppNet_eq_of_bproj bsProjectable_bproj_buyer

/-- Endpoint projection of `bsProjectable` onto `seller` matches `ex:bs-epp` (§2.2, §2.3). -/
theorem bsProjectable_epp_seller :
    (epp ⟨bsDefs, bsProjectable⟩ bsProjectable_projectableP).net .seller = bsSellerBehaviour := by
  rw [epp_net]
  exact eppNet_eq_of_bproj bsProjectable_bproj_seller

/-! ## Out-of-Order Execution Example (`ex:ooe`, `eq:ooe-example`, §2.1) -/

/-- Process names for the parallel-orders out-of-order example (`ex:ooe`). -/
inductive OOEPid : Type where
  /-- First ordering process `o`. -/
  | o
  /-- First provider process `p`. -/
  | p
  /-- Second ordering process `o'`. -/
  | o'
  /-- Second provider process `p'`. -/
  | p'
  deriving DecidableEq, Repr

/-- Local variable names for `ex:ooe`. -/
inductive OOEVar : Type where
  /-- Variable `x` at `p`. -/
  | x
  /-- Variable `y` at `p'`. -/
  | y
  deriving DecidableEq, Repr

/-- Expressions for `ex:ooe`. -/
inductive OOEExpr : Type where
  /-- First order expression `order`. -/
  | order
  /-- Second order expression `order'`. -/
  | order'
  deriving DecidableEq, Repr

/-- Empty procedure table for `ex:ooe`. -/
@[expose]
def ooeDefs : DefSet OOEPid OOEVar OOEExpr Empty Empty :=
  fun X => nomatch X

/-- Parallel-orders choreography (`eq:ooe-example`):
`o.order --> p.x; o'.order' --> p'.y; End`. -/
@[expose]
def ooeChoreography : Choreography OOEPid OOEVar OOEExpr Empty Empty :=
  .com .o .order .p .x (.com .o' .order' .p' .y .nil)

/-- In-order execution of `ooeChoreography` (§2.1, lines 441–446). -/
theorem ooe_exec_in_order {Val : Type*} (eval : OOEExpr → LocalState OOEVar Val → Val)
    (beval : Empty → LocalState OOEVar Val → Bool) (s : State OOEPid OOEVar Val) :
    let v := eval .order (s .o)
    let v' := eval .order' (s .o')
    CCMTr eval beval ⟨ooeDefs, ooeChoreography, s⟩
      [.com .o v .p, .com .o' v' .p']
      ⟨ooeDefs, .nil, (s[(OOEPid.p, OOEVar.x) := v])[(OOEPid.p', OOEVar.y) := v']⟩ := by
  intro v v'
  have h₁ : CCTr eval beval ⟨ooeDefs, ooeChoreography, s⟩ (.com .o v .p)
      ⟨ooeDefs, .com .o' .order' .p' .y .nil, s[(OOEPid.p, OOEVar.x) := v]⟩ :=
    .com ooeDefs .o .order .p .x (.com .o' .order' .p' .y .nil) s
  have ho' : (s[(OOEPid.p, OOEVar.x) := v]) .o' = s .o' :=
    state_subst_ne_pid s (by decide : OOEPid.o' ≠ .p) .x v
  have h₂ : CCTr eval beval ⟨ooeDefs, .com .o' .order' .p' .y .nil, s[(OOEPid.p, OOEVar.x) := v]⟩
      (.com .o' v' .p')
      ⟨ooeDefs, .nil, (s[(OOEPid.p, OOEVar.x) := v])[(OOEPid.p', OOEVar.y) := v']⟩ := by
    simpa [v', ho'] using CCTr.com (eval := eval) (beval := beval)
      ooeDefs .o' .order' .p' .y .nil (s[(OOEPid.p, OOEVar.x) := v])
  exact .stepL h₁ (LTS.MTr.single _ h₂)

/-- Out-of-order execution of `ooeChoreography` reaching the exact same final state
(§2.1, lines 447–452). -/
theorem ooe_exec_out_of_order {Val : Type*} (eval : OOEExpr → LocalState OOEVar Val → Val)
    (beval : Empty → LocalState OOEVar Val → Bool) (s : State OOEPid OOEVar Val) :
    let v := eval .order (s .o)
    let v' := eval .order' (s .o')
    CCMTr eval beval ⟨ooeDefs, ooeChoreography, s⟩
      [.com .o' v' .p', .com .o v .p]
      ⟨ooeDefs, .nil, (s[(OOEPid.p, OOEVar.x) := v])[(OOEPid.p', OOEVar.y) := v']⟩ := by
  intro v v'
  have hinner : CCTr eval beval ⟨ooeDefs, .com .o' .order' .p' .y .nil, s⟩ (.com .o' v' .p')
      ⟨ooeDefs, .nil, s[(OOEPid.p', OOEVar.y) := v']⟩ :=
    .com ooeDefs .o' .order' .p' .y .nil s
  have h₁ : CCTr eval beval ⟨ooeDefs, ooeChoreography, s⟩ (.com .o' v' .p')
      ⟨ooeDefs, .com .o .order .p .x .nil, s[(OOEPid.p', OOEVar.y) := v']⟩ :=
    .delayCom (by simp [inLabel_com]) (by simp [inLabel_com]) hinner
  have ho : (s[(OOEPid.p', OOEVar.y) := v']) .o = s .o :=
    state_subst_ne_pid s (by decide : OOEPid.o ≠ .p') .y v'
  have hcomm :
      (s[(OOEPid.p', OOEVar.y) := v'])[(OOEPid.p, OOEVar.x) := v] =
        (s[(OOEPid.p, OOEVar.x) := v])[(OOEPid.p', OOEVar.y) := v'] :=
    state_subst_comm s (by decide : OOEPid.p' ≠ .p) .y .x v' v
  have h₂ : CCTr eval beval ⟨ooeDefs, .com .o .order .p .x .nil, s[(OOEPid.p', OOEVar.y) := v']⟩
      (.com .o v .p)
      ⟨ooeDefs, .nil, (s[(OOEPid.p, OOEVar.x) := v])[(OOEPid.p', OOEVar.y) := v']⟩ := by
    rw [← hcomm]
    simpa [v, ho] using CCTr.com (eval := eval) (beval := beval)
      ooeDefs .o .order .p .x .nil (s[(OOEPid.p', OOEVar.y) := v'])
  exact .stepL h₁ (LTS.MTr.single _ h₂)

/-! ## Three-Process Counterexamples and Proxy Example (§3) -/

/-- Three distinct processes `p`, `q`, `r` for the Section 3 examples and counterexamples. -/
inductive ThreePid : Type where
  /-- Process `p`. -/
  | p
  /-- Process `q`. -/
  | q
  /-- Process `r`. -/
  | r
  deriving DecidableEq, Repr

/-- Local variable names `x` and `y` for Section 3 examples. -/
inductive ThreeVar : Type where
  /-- Variable `x`. -/
  | x
  /-- Variable `y`. -/
  | y
  deriving DecidableEq, Repr

/-- Expressions `e`, `e'`, `e''` for Section 3 examples. -/
inductive ThreeExpr : Type where
  /-- Expression `e`. -/
  | e
  /-- Expression `e'`. -/
  | e'
  /-- Expression `e''`. -/
  | e''
  deriving DecidableEq, Repr

/-- Boolean guard `b` for Section 3 examples. -/
inductive ThreeBExpr : Type where
  /-- Guard `b`. -/
  | b
  deriving DecidableEq, Repr

/-- Empty procedure table for Section 3 examples. -/
@[expose]
def threeDefs : DefSet ThreePid ThreeVar ThreeExpr ThreeBExpr Empty :=
  fun X => nomatch X

/-- Constant-`0` expression evaluator for Section 3 examples. -/
@[expose]
def threeEval : ThreeExpr → LocalState ThreeVar ℕ → ℕ :=
  fun _ _ => 0

/-- Constant-`true` guard evaluator for Section 3 examples. -/
@[expose]
def threeBEvalTrue : ThreeBExpr → LocalState ThreeVar ℕ → Bool :=
  fun _ _ => true

/-- Constant-`0` state for Section 3 examples. -/
@[expose]
def threeStateZero : State ThreePid ThreeVar ℕ :=
  fun _ _ => 0

/-! ### Counterexample to Item 3 of the Amendment Lemma (`ex:amend-fail`, `lem:amend-wrong`) -/

/-- Source choreography `C` in Example `ex:amend-fail` (§3, line 717):
`p.e --> q.x; If r.b Then (r.e' --> p.y; End) Else End`. -/
@[expose]
def amendFailC : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty :=
  .com .p .e .q .x (.cond .r .b (.com .r .e' .p .y .nil) .nil)

/-- Amended choreography `A` in Example `ex:amend-fail` (§3, lines 721–722):
`p.e --> q.x; If r.b Then (r --> p[left]; r.e' --> p.y; End) Else (r --> p[right]; End)`. -/
@[expose]
def amendFailA : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty :=
  .com .p .e .q .x
    (.cond .r .b
      (.sel .r .p .left (.com .r .e' .p .y .nil))
      (.sel .r .p .right .nil))

/-- Choreography `C'` reached in one step from `amendFailC` (§3, line 742):
`p.e --> q.x; r.e' --> p.y; End`. -/
@[expose]
def amendFailC' : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty :=
  .com .p .e .q .x (.com .r .e' .p .y .nil)

private theorem amendFailCond_not_proj_p :
    ¬ ProjectableB threeDefs (.cond .r .b (.com .r .e' .p .y .nil) .nil) .p := by
  rintro ⟨b, hb⟩
  cases hb with
  | condOther _ ha hb₀ hm =>
    cases ha with
    | recv _ _ => cases hb₀; cases hm
    | comOther _ hq => exact hq rfl

private theorem amendFailCond_proj_q :
    ProjectableB threeDefs (.cond .r .b (.com .r .e' .p .y .nil) .nil) .q :=
  ⟨.nil, .condOther (by decide) (.comOther (by decide) (by decide) .nil) .nil .nil⟩

/-- Amending `amendFailC` on `[.p, .q, .r]` produces `amendFailA`. -/
theorem amend_amendFailC :
    amend threeDefs [.p, .q, .r] amendFailC = amendFailA := by
  rw [amendFailC, amendFailA, amend_com, amend_cond, amend_com, amend_nil,
    upList_cons_of_not_projectableB (by decide) amendFailCond_not_proj_p,
    upList_cons_of_projectableB amendFailCond_proj_q,
    upList_cons_self, upList_nil, addSels_cons, addSels_nil, addSels_cons, addSels_nil]

/-- `amendFailC'` is already fixed by `amend` (it contains no conditionals). -/
theorem amend_amendFailC' :
    amend threeDefs [.p, .q, .r] amendFailC' = amendFailC' := by
  rw [amendFailC', amend_com, amend_com, amend_nil]

/-- `amendFailC` transitions in one step (`delayCom` + `condThen`) to `amendFailC'`. -/
theorem amendFailC_step :
    CCTr threeEval threeBEvalTrue ⟨threeDefs, amendFailC, threeStateZero⟩ (.tau .r)
      ⟨threeDefs, amendFailC', threeStateZero⟩ :=
  .delayCom (by decide) (by decide)
    (.condThen threeDefs .r .b (.com .r .e' .p .y .nil) .nil threeStateZero rfl)

/-- Reachability invariant for `amendFailA`: every configuration reachable from `amendFailA`
either still has the initial `p.e --> q.x` prefix with an unexecuted conditional or lingering
selection to `p`, or has no `p.e --> q.x` communication anywhere inside it. -/
private def AmendFailInv (c : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty) : Prop :=
  c = amendFailA ∨
  c = .com .p .e .q .x (.sel .r .p .left (.com .r .e' .p .y .nil)) ∨
  c = .com .p .e .q .x (.sel .r .p .right .nil) ∨
  c = .cond .r .b (.sel .r .p .left (.com .r .e' .p .y .nil)) (.sel .r .p .right .nil) ∨
  c = .sel .r .p .left (.com .r .e' .p .y .nil) ∨
  c = .sel .r .p .right .nil ∨
  c = .com .r .e' .p .y .nil ∨
  c = .nil

private theorem amendFailInv_step
    {c c' : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty}
    {s s' : State ThreePid ThreeVar ℕ} {t : TransitionLabel ThreePid ℕ}
    (hinv : AmendFailInv c)
    (htr : CCTr threeEval threeBEvalTrue
      ⟨amendD threeDefs [.p, .q, .r], c, s⟩ t
      ⟨amendD threeDefs [.p, .q, .r], c', s'⟩) :
    AmendFailInv c' := by
  rcases hinv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- c = amendFailA
    cases htr with
    | com => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | delayCom hp _ htr₀ =>
      cases htr₀ with
      | condThen => exact Or.inr (Or.inl rfl)
      | condElse => exact Or.inr (Or.inr (Or.inl rfl))
      | delayCond _ ha _ =>
        cases ha with
        | sel => exact False.elim (hp (Or.inr rfl))
        | delaySel _ _ hcom =>
          cases hcom with
          | com => exact False.elim (hp (Or.inr rfl))
          | delayCom _ _ hnil => cases hnil
  · -- c = p.e --> q.x; r --> p[left]; r.e' --> p.y; End
    cases htr with
    | com => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | delayCom hp _ htr₀ =>
      cases htr₀ with
      | sel => exact False.elim (hp (Or.inr rfl))
      | delaySel _ _ hcom =>
        cases hcom with
        | com => exact False.elim (hp (Or.inr rfl))
        | delayCom _ _ hnil => cases hnil
  · -- c = p.e --> q.x; r --> p[right]; End
    cases htr with
    | com => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | delayCom hp _ htr₀ =>
      cases htr₀ with
      | sel => exact False.elim (hp (Or.inr rfl))
      | delaySel _ _ hnil => cases hnil
  · -- c = If r.b Then (r --> p[left]; r.e' --> p.y; End) Else (r --> p[right]; End)
    cases htr with
    | condThen => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | condElse => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | delayCond hr ha _ =>
      cases ha with
      | sel => exact False.elim (hr (Or.inl rfl))
      | delaySel _ _ hcom =>
        cases hcom with
        | com => exact False.elim (hr (Or.inl rfl))
        | delayCom _ _ hnil => cases hnil
  · -- c = r --> p[left]; r.e' --> p.y; End
    cases htr with
    | sel => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | delaySel hr _ htr₀ =>
      cases htr₀ with
      | com => exact False.elim (hr (Or.inl rfl))
      | delayCom _ _ hnil => cases hnil
  · -- c = r --> p[right]; End
    cases htr with
    | sel => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    | delaySel _ _ hnil => cases hnil
  · -- c = r.e' --> p.y; End
    cases htr with
    | com => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    | delayCom _ _ hnil => cases hnil
  · -- c = End
    cases htr

private theorem amendFailInv_many
    {c c' : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty}
    {s s' : State ThreePid ThreeVar ℕ} {tl : List (TransitionLabel ThreePid ℕ)}
    (hinv : AmendFailInv c)
    (hm : CCMTr threeEval threeBEvalTrue
      ⟨amendD threeDefs [.p, .q, .r], c, s⟩ tl
      ⟨amendD threeDefs [.p, .q, .r], c', s'⟩) :
    AmendFailInv c' := by
  generalize h₁ : (⟨amendD threeDefs [.p, .q, .r], c, s⟩ :
    CCConfig ThreePid ThreeVar ℕ ThreeExpr ThreeBExpr Empty) = cfg₁ at hm
  generalize h₂ : (⟨amendD threeDefs [.p, .q, .r], c', s'⟩ :
    CCConfig ThreePid ThreeVar ℕ ThreeExpr ThreeBExpr Empty) = cfg₂ at hm
  induction hm generalizing c s with
  | refl => cases h₁; cases h₂; exact hinv
  | @stepL cfgA t cfgM tl' cfgB hstep _ ih =>
    cases h₁; cases h₂
    obtain ⟨DM, cM, sM⟩ := cfgM
    have hDM : DM = amendD threeDefs [.p, .q, .r] := ccTr_defs_eq hstep
    subst hDM
    exact ih (amendFailInv_step hinv hstep) rfl rfl

/-- Formal refutation of item 3 of the Amendment Lemma from [CM20] (`lem:amend-wrong`, §3):
although `amendFailC` steps in one transition to `amendFailC'` (with `ProgramWF`), its amendment
`amendFailA` cannot reach `amend threeDefs [.p, .q, .r] amendFailC'` in any number of steps. -/
theorem amendment_lemma_cm20_false :
    ProgramWF ⟨threeDefs, amendFailC⟩ ∧
    CCMTr threeEval threeBEvalTrue ⟨threeDefs, amendFailC, threeStateZero⟩ [.tau .r]
      ⟨threeDefs, amendFailC', threeStateZero⟩ ∧
    ¬ ∃ tl' s',
      CCMTr threeEval threeBEvalTrue
        ⟨amendD threeDefs [.p, .q, .r], amend threeDefs [.p, .q, .r] amendFailC, threeStateZero⟩
        tl'
        ⟨amendD threeDefs [.p, .q, .r], amend threeDefs [.p, .q, .r] amendFailC', s'⟩ := by
  refine ⟨⟨⟨by decide, ⟨by decide, trivial⟩, trivial⟩,
      rtCallWF_of_noRTCall ⟨trivial, trivial⟩, fun X _ => nomatch X⟩,
    LTS.MTr.single _ amendFailC_step, ?_⟩
  rintro ⟨tl', s', hm⟩
  rw [amend_amendFailC, amend_amendFailC'] at hm
  have hinv := amendFailInv_many (Or.inl rfl) hm
  rcases hinv with h | h | h | h | h | h | h | h <;> cases h

/-! ### Proxy Example (§3.1, lines 808–820) -/

/-- Source proxy choreography (§3.1 Example):
`If p.b Then (p.e --> q.x; q.e' --> r.y; End) Else (q.e'' --> r.y; End)`. -/
@[expose]
def proxyC : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty :=
  .cond .p .b
    (.com .p .e .q .x (.com .q .e' .r .y .nil))
    (.com .q .e'' .r .y .nil)

/-- Expected amended proxy choreography (§3.1 Example): selections are inserted only to `q`, not
to `r`. -/
@[expose]
def proxyA : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty :=
  .cond .p .b
    (.sel .p .q .left (.com .p .e .q .x (.com .q .e' .r .y .nil)))
    (.sel .p .q .right (.com .q .e'' .r .y .nil))

private theorem proxyC_not_proj_q : ¬ ProjectableB threeDefs proxyC .q := by
  rintro ⟨b, hb⟩
  cases hb with
  | condOther _ ha hb₀ hm =>
    cases ha with
    | recv _ _ =>
      cases hb₀ with
      | send _ => cases hm
      | comOther hp => exact hp rfl
    | comOther _ hq => exact hq rfl

private theorem proxyC_proj_r : ProjectableB threeDefs proxyC .r :=
  ⟨.recv .q .y .nil, .condOther (by decide)
    (.comOther (by decide) (by decide) (.recv (by decide) .nil))
    (.recv (by decide) .nil)
    (.recv .nil)⟩

/-- Amending `proxyC` on `[.p, .q, .r]` yields `proxyA` (inserting selections only to `q`). -/
theorem amend_proxyC : amend threeDefs [.p, .q, .r] proxyC = proxyA := by
  rw [proxyC, proxyA, amend_cond, amend_com, amend_com, amend_nil, amend_com, amend_nil,
    upList_cons_self, upList_cons_of_not_projectableB (by decide) proxyC_not_proj_q,
    upList_cons_of_projectableB proxyC_proj_r, upList_nil,
    addSels_cons, addSels_nil, addSels_cons, addSels_nil]

/-- `proxyA` is projectable on `[.p, .q, .r]`. -/
theorem proxyA_projectableC : ProjectableC threeDefs proxyA [.p, .q, .r] := by
  rw [← amend_proxyC]
  intro pid hpid
  obtain ⟨b, hb⟩ := amend_projectableC threeDefs [.p, .q, .r] proxyC pid hpid
  exact ⟨b, bproj_amendD_iff.1 hb⟩

/-! ### Counterexample to the Intermediate Correspondence Diagram (§3.3, lines 867–884) -/

/-- Source choreography for the minimal `delayCond` counterexample (§3.3, lines 871–872):
`If p.b Then (q.e --> r.x; q.e --> p.x; End) Else (q.e --> r.x; End)`. -/
@[expose]
def delayCondC : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty :=
  .cond .p .b
    (.com .q .e .r .x (.com .q .e .p .x .nil))
    (.com .q .e .r .x .nil)

/-- Amended choreography for the minimal `delayCond` counterexample (§3.3, lines 876–877). -/
@[expose]
def delayCondA : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty :=
  .cond .p .b
    (.sel .p .q .left (.com .q .e .r .x (.com .q .e .p .x .nil)))
    (.sel .p .q .right (.com .q .e .r .x .nil))

/-- Choreography reached in one `delayCond` step from `delayCondC` (§3.3, line 881). -/
@[expose]
def delayCondC' : Choreography ThreePid ThreeVar ThreeExpr ThreeBExpr Empty :=
  .cond .p .b (.com .q .e .p .x .nil) .nil

private theorem delayCondC_not_proj_q : ¬ ProjectableB threeDefs delayCondC .q := by
  rintro ⟨b, hb⟩
  cases hb with
  | condOther _ ha hb₀ hm =>
    cases ha with
    | send ha' =>
      cases hb₀ with
      | send hb' =>
        cases hm with
        | send hm' =>
          cases ha' with
          | send _ => cases hb'; cases hm'
          | comOther hp => exact hp rfl
      | comOther hp => exact hp rfl
    | comOther hp => exact hp rfl

private theorem delayCondC_proj_r : ProjectableB threeDefs delayCondC .r :=
  ⟨.recv .q .x .nil, .condOther (by decide)
    (.recv (by decide) (.comOther (by decide) (by decide) .nil))
    (.recv (by decide) .nil)
    (.recv .nil)⟩

/-- Amending `delayCondC` on `[.p, .q, .r]` produces `delayCondA`. -/
theorem amend_delayCondC :
    amend threeDefs [.p, .q, .r] delayCondC = delayCondA := by
  rw [delayCondC, delayCondA, amend_cond, amend_com, amend_com, amend_nil, amend_com, amend_nil,
    upList_cons_self, upList_cons_of_not_projectableB (by decide) delayCondC_not_proj_q,
    upList_cons_of_projectableB delayCondC_proj_r, upList_nil,
    addSels_cons, addSels_nil, addSels_cons, addSels_nil]

/-- `delayCondC` executes `q.e --> r.x` immediately via `delayCond`. -/
theorem delayCondC_step :
    CCTr threeEval threeBEvalTrue ⟨threeDefs, delayCondC, threeStateZero⟩ (.com .q 0 .r)
      ⟨threeDefs, delayCondC', threeStateZero[(ThreePid.r, ThreeVar.x) := 0]⟩ :=
  .delayCond (by decide)
    (.com threeDefs .q .e .r .x (.com .q .e .p .x .nil) threeStateZero)
    (.com threeDefs .q .e .r .x .nil threeStateZero)

/-- Formal refutation of the intermediate correspondence diagram (§3.3, lines 853–884):
`delayCondC` immediately performs `TL_Com q 0 r`, whereas its amendment `delayCondA` cannot
perform `TL_Com q 0 r` as its first transition. -/
theorem intermediate_correspondence_false :
    ProgramWF ⟨threeDefs, delayCondC⟩ ∧
    CCTr threeEval threeBEvalTrue ⟨threeDefs, delayCondC, threeStateZero⟩ (.com .q 0 .r)
      ⟨threeDefs, delayCondC', threeStateZero[(ThreePid.r, ThreeVar.x) := 0]⟩ ∧
    ¬ ∃ a₀ s₀,
      CCTr threeEval threeBEvalTrue
        ⟨amendD threeDefs [.p, .q, .r], amend threeDefs [.p, .q, .r] delayCondC, threeStateZero⟩
        (.com .q 0 .r)
        ⟨amendD threeDefs [.p, .q, .r], a₀, s₀⟩ := by
  refine ⟨⟨⟨⟨by decide, ⟨by decide, trivial⟩⟩, ⟨by decide, trivial⟩⟩,
      rtCallWF_of_noRTCall ⟨trivial, trivial⟩, fun X _ => nomatch X⟩,
    delayCondC_step, ?_⟩
  rintro ⟨a₀, s₀, htr⟩
  rw [amend_delayCondC] at htr
  cases htr with
  | delayCond _ ha _ =>
    cases ha with
    | delaySel _ hq _ => exact hq (Or.inl rfl)

/-! ## Non-Vacuity Witnesses for Main Theorems -/

/-- Non-trivial intended-domain partial recursive function `f(v) = v.head + 1`. -/
private def witnessSuccFn : List.Vector ℕ 1 →. ℕ :=
  fun v => Part.some (v.head + 1)

private theorem witnessSuccFn_partrec : Partrec witnessSuccFn :=
  Nat.Partrec'.to_part (Nat.Partrec'.prim Nat.Primrec'.succ)

/-- Concrete joint non-vacuity witness showing that the hypotheses and conclusions of the main
Turing completeness, amendment, and EPP theorems are simultaneously inhabited on non-degenerate
inputs (here computing `v ↦ v.head + 1` on input `41 ↦ 42`). -/
theorem witness_main_theorems :
    (∃ P : TCProgram, ProgramWF P ∧ ProjectableP P ∧
      ∃ tl s', CCMTr tcEval tcBEval ⟨P.procs, P.main, fun p _ => if p = 1 then 41 else 0⟩ tl
        ⟨P.procs, .nil, s'⟩ ∧ s' 0 .x = 42) ∧
    (∃ SP : TCSPProgram, NetworkWF SP.net ∧
      ∃ tl s', SPMTr tcEval tcBEval ⟨SP.procs, SP.net, fun p _ => if p = 1 then 41 else 0⟩ tl
        ⟨SP.procs, netZero, s'⟩ ∧ s' 0 .x = 42) := by
  let s0 : State ℕ TCVar ℕ := fun p _ => if p = 1 then 41 else 0
  let arg : List.Vector ℕ 1 := 41 ::ᵥ List.Vector.nil
  have harg : ∀ i : Fin 1, s0 ((vecOneToN 1).get i) .x = arg.get i := by
    intro i
    rcases i with ⟨val, hlt⟩
    cases val with
    | zero => rfl
    | succ _ => omega
  constructor
  · obtain ⟨P, hwf, hproj, himp⟩ := projCC_turing_complete 1 witnessSuccFn witnessSuccFn_partrec
    obtain ⟨_, ⟨tl, s', hcc, hout⟩, _⟩ := (himp s0 arg harg).1 42 (Part.mem_some _)
    exact ⟨P, hwf, hproj, tl, s', hcc, hout⟩
  · obtain ⟨SP, hwf, himp⟩ := sp_turing_complete 1 witnessSuccFn witnessSuccFn_partrec
    obtain ⟨_, ⟨tl, s', hsp, hout⟩, _⟩ := (himp s0 arg harg).1 42 (Part.mem_some _)
    exact ⟨SP, hwf, tl, s', hsp, hout⟩

end Papers.arxiv_2302_14622
