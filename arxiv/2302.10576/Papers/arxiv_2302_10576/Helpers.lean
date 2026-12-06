module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Färber, "Denotational Semantics and
   a Fast Interpreter for jq", arXiv:2302.10576, https://arxiv.org/abs/2302.10576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.HasSubstitution
public import Papers.arxiv_2302_10576.Stream
public import Papers.arxiv_2302_10576.Syntax

/-!
# Semantic Helper Operators for jq Denotational Semantics

This module defines the auxiliary stream operators from Sections 3.2 and 3.3 of Michael Färber,
*Denotational Semantics and a Fast Interpreter for jq* (`arXiv:2302.10576`), together with their
monotonicity and ω-Scott continuity properties on `LazyStream ValResult`.

## Main definitions

- `Ctx`, `emptyCtx`: variable evaluation contexts `VarName → ValResult` (supporting
  `Cslib.HasSubstitution` via `Function.update`).
- `collectArrayFuel`, `collectArrayLazy`: stream-to-array helper `[s]` (`main.tex:526-529`).
- `iteFuel`, `iteLazy`: conditional helper `ite(v, i, t, e)` (`main.tex:531-535`).
- `updateIndexFuel`, `updateIndexLazy`: single-index update helper (`main.tex:755-758`).
- `evalFoldFuel`, `evalFoldLazy`: fold helper `φ^c_v(xs, f)` (`main.tex:641-645`).

## Main results

- `ωSup_collectArrayLazy`, `ωSup_iteLazy`, `ωSup_updateIndexLazy`, `ωSup_evalFoldLazy`:
  ω-Scott continuity of all four semantic helper operators.
- `collectArrayLazy_eq_err_of_get?_err`, `collectArrayLazy_ofList_ok`: exact specification of
  array collection (`main.tex:526-529`).
- `evalFoldLazy_nil`, `evalFoldLazy_cons_reduce`, `evalFoldLazy_cons_foreach`: exact recursive
  fold equations (`main.tex:641-645`).
-/

public section

namespace Papers.arxiv_2302_10576

open OmegaCompletePartialOrder

/-- Variable evaluation context mapping variable names to value results (`main.tex:507-508`,
`608`, `612`). Contexts support `Cslib.HasSubstitution` (`Function.update`). -/
public abbrev Ctx := VarName → ValResult

/-- Default empty context mapping every unbound variable to `.err`. -/
@[expose] public def emptyCtx : Ctx := fun _ ↦ .err

/-! ### Prefix Stabilization Helper -/

/-- Any finite prefix `takePrefix k (ωSup c)` stabilizes at some finite index `N` along `c`. -/
public theorem takePrefix_ωSup_stabilizes {α : Type*} (k : ℕ) (c : Chain (LazyStream α)) :
    ∃ N, ∀ n ≥ N, LazyStream.takePrefix k (c n) = LazyStream.takePrefix k (ωSup c) := by
  induction k generalizing c with
  | zero => exact ⟨0, fun _ _ ↦ by simp⟩
  | succ k ih =>
    cases h0 : (ωSup c).get? 0 with
    | some a =>
      obtain ⟨N₁, hN₁⟩ := (LazyStream.get?_ωSup_eq_some c 0 a).mp h0
      have htail := LazyStream.tail_ωSup c
      obtain ⟨N₂, hN₂⟩ := ih (mkChain (fun n ↦ (c n).tail)
        (fun _ _ h ↦ LazyStream.tail_mono (chain_mono c h)))
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hcn0 : (c n).get? 0 = some a :=
        (chain_mono c (le_trans (le_max_left N₁ N₂) hn)).1 0 a hN₁
      have hcnt := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
      rw [mkChain_apply, ← htail] at hcnt
      rw [LazyStream.eq_cons_tail_of_get?_zero hcn0, LazyStream.eq_cons_tail_of_get?_zero h0,
        LazyStream.takePrefix_succ_cons, LazyStream.takePrefix_succ_cons, hcnt]
    | none =>
      by_cases hfin : (ωSup c).finished
      · obtain ⟨N, hN⟩ := (LazyStream.finished_ωSup c).mp hfin
        have hnil : c N = LazyStream.nil :=
          LazyStream.eq_nil_of_get?_zero_none ((LazyStream.get?_ωSup_eq_none c 0).mp h0 N) hN
        have hωnil : ωSup c = LazyStream.nil := LazyStream.eq_nil_of_get?_zero_none h0 hfin
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [LazyStream.eq_of_finished_le hN (chain_mono c hn), hnil, hωnil]
      · have hdiv : ∀ n, c n = LazyStream.div := fun n ↦
          LazyStream.eq_div_of_get?_zero_none ((LazyStream.get?_ωSup_eq_none c 0).mp h0 n)
            (fun hf ↦ hfin ((LazyStream.finished_ωSup c).mpr ⟨n, hf⟩))
        have hωdiv : ωSup c = LazyStream.div := LazyStream.eq_div_of_get?_zero_none h0 hfin
        exact ⟨0, fun n _ ↦ by rw [hdiv n, hωdiv]⟩

/-! ### Stream-to-Array Collection `[s]` (`main.tex:526-529`) -/

/-- Helper step for prepending a non-error value `v` to the result of `collectArrayFuel`. -/
@[expose] public def consArrayResult (v : Val) :
    PartialStream ValResult → PartialStream ValResult
  | .cons (.ok (.arr vs)) .nil => .singleton (.ok (.arr (v :: vs)))
  | .cons .err _ => .singleton .err
  | _ => .div

/-- `consArrayResult` is monotone. -/
public theorem consArrayResult_mono (v : Val) {r₁ r₂ : PartialStream ValResult} (h : r₁ ≤ r₂) :
    consArrayResult v r₁ ≤ consArrayResult v r₂ := by
  cases h with
  | div _ => exact PartialStream.div_le _
  | nil => exact PartialStream.div_le _
  | @cons x s t hst =>
    cases x with
    | err => exact le_refl _
    | ok w =>
      cases w with
      | bool _ | int _ => exact PartialStream.div_le _
      | arr vs =>
        cases hst with
        | div _ => exact PartialStream.div_le _
        | nil => exact le_refl _
        | cons _ => exact PartialStream.div_le _

/-- Stream-to-array helper `[s]` on `PartialStream` (`main.tex:526-529`): collects a finite
error-free stream into an array, returns the leftmost `.err` if any error occurs before
divergence, and diverges otherwise. -/
@[expose] public def collectArrayFuel : PartialStream ValResult → PartialStream ValResult
  | .div => .div
  | .nil => .singleton (.ok (.arr []))
  | .cons .err _ => .singleton .err
  | .cons (.ok v) s => consArrayResult v (collectArrayFuel s)

/-- `collectArrayFuel` is monotone with respect to prefix order. -/
public theorem collectArrayFuel_mono {s₁ s₂ : PartialStream ValResult} (h : s₁ ≤ s₂) :
    collectArrayFuel s₁ ≤ collectArrayFuel s₂ := by
  induction h with
  | div _ => exact PartialStream.div_le _
  | nil => exact le_refl _
  | @cons a _ _ _ ih =>
    cases a with
    | err => exact le_refl _
    | ok v => exact consArrayResult_mono v ih

/-- `consArrayResult` prepends `v` to a singleton array stream. -/
@[simp] public theorem consArrayResult_singleton_arr (v : Val) (vs : List Val) :
    consArrayResult v (.singleton (.ok (.arr vs))) = .singleton (.ok (.arr (v :: vs))) := rfl

/-- `consArrayResult` propagates a singleton error stream. -/
@[simp] public theorem consArrayResult_singleton_err (v : Val) :
    consArrayResult v (.singleton .err) = .singleton .err := rfl

/-- `collectArrayFuel` on `.div`. -/
@[simp] public theorem collectArrayFuel_div : collectArrayFuel .div = .div := rfl

/-- `collectArrayFuel` on `.nil`. -/
@[simp] public theorem collectArrayFuel_nil :
    collectArrayFuel .nil = .singleton (.ok (.arr [])) := rfl

/-- `collectArrayFuel` on `.cons (.ok v) s`. -/
@[simp] public theorem collectArrayFuel_cons_ok (v : Val) (s : PartialStream ValResult) :
    collectArrayFuel (.cons (.ok v) s) = consArrayResult v (collectArrayFuel s) := rfl

/-- `collectArrayFuel` on a list of non-error values yields the array singleton. -/
public theorem collectArrayFuel_ofList_ok (vs : List Val) :
    collectArrayFuel (PartialStream.ofList (vs.map ValResult.ok)) =
      .singleton (.ok (.arr vs)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

/-- `collectArrayFuel` on a stream starting with `.err` yields `.singleton .err`. -/
@[simp] public theorem collectArrayFuel_cons_err (s : PartialStream ValResult) :
    collectArrayFuel (.cons .err s) = .singleton .err := rfl

/-- Stream-to-array helper `[s]` on `LazyStream` (`main.tex:526-529`). -/
public noncomputable def collectArrayLazy (s : LazyStream ValResult) : LazyStream ValResult :=
  ωSup (mkChain (fun k ↦ LazyStream.ofPartial (collectArrayFuel (LazyStream.takePrefix k s)))
    (fun _ _ h ↦ LazyStream.ofPartial_mono (collectArrayFuel_mono
      (LazyStream.takePrefix_mono_nat h s))))

/-- `collectArrayLazy` is monotone. -/
public theorem collectArrayLazy_mono {s₁ s₂ : LazyStream ValResult} (h : s₁ ≤ s₂) :
    collectArrayLazy s₁ ≤ collectArrayLazy s₂ :=
  LazyStream.ωSup_mono_pointwise fun k ↦
    LazyStream.ofPartial_mono (collectArrayFuel_mono (LazyStream.takePrefix_mono_stream k h))

/-- `collectArrayLazy` commutes with `ofPartial`. -/
public theorem collectArrayLazy_ofPartial (ps : PartialStream ValResult) :
    collectArrayLazy (LazyStream.ofPartial ps) = LazyStream.ofPartial (collectArrayFuel ps) := by
  unfold collectArrayLazy
  exact LazyStream.ωSup_of_eventually_eq _ _ (ps.length + 1) fun n hn ↦ by
    rw [mkChain_apply, LazyStream.takePrefix_ofPartial_eq (by omega)]

/-- `collectArrayLazy` on a finite list of non-error values yields the array singleton. -/
@[simp] public theorem collectArrayLazy_ofList_ok (vs : List Val) :
    collectArrayLazy (LazyStream.ofList (vs.map ValResult.ok)) =
      LazyStream.singleton (.ok (.arr vs)) := by
  rw [← LazyStream.ofPartial_ofList, collectArrayLazy_ofPartial, collectArrayFuel_ofList_ok,
    LazyStream.ofPartial_singleton]

/-- `collectArrayLazy` on `LazyStream.nil` yields the empty array `⟨[]⟩`. -/
@[simp] public theorem collectArrayLazy_nil :
    collectArrayLazy LazyStream.nil = LazyStream.singleton (.ok (.arr [])) := by
  simpa using collectArrayLazy_ofList_ok []

/-- `collectArrayLazy` on `LazyStream.singleton (.ok v)` yields the singleton array `⟨[v]⟩`. -/
@[simp] public theorem collectArrayLazy_singleton_ok (v : Val) :
    collectArrayLazy (LazyStream.singleton (.ok v)) = LazyStream.singleton (.ok (.arr [v])) := by
  rw [← LazyStream.ofList_singleton]
  exact collectArrayLazy_ofList_ok [v]

/-- `collectArrayLazy` on a stream starting with `.err` returns `.singleton .err`. -/
@[simp] public theorem collectArrayLazy_cons_err (s : LazyStream ValResult) :
    collectArrayLazy (LazyStream.cons .err s) = LazyStream.singleton .err := by
  unfold collectArrayLazy
  exact LazyStream.ωSup_of_eventually_eq _ _ 1 fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp

/-- `collectArrayLazy` returns `.singleton .err` whenever `.err` appears at any finite index
(`main.tex:528`: leftmost error). -/
public theorem collectArrayLazy_eq_err_of_get?_err {s : LazyStream ValResult} {k : ℕ}
    (hk : s.get? k = some .err) :
    collectArrayLazy s = LazyStream.singleton .err := by
  have hpref : ∀ (n : ℕ) (t : LazyStream ValResult), t.get? n = some .err →
      collectArrayFuel (LazyStream.takePrefix (n + 1) t) = .singleton .err := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [LazyStream.eq_cons_tail_of_get?_zero ht, LazyStream.takePrefix_succ_cons]; rfl
    | succ n ih =>
      intro t ht
      obtain ⟨x, hx⟩ := LazyStream.get?_ge_stable t (Nat.zero_le (n + 1)) ht
      rw [LazyStream.eq_cons_tail_of_get?_zero hx, LazyStream.takePrefix_succ_cons]
      cases x with
      | err => rfl
      | ok v =>
        simp only [collectArrayFuel]
        have htail : t.tail.get? n = some .err := by rw [LazyStream.get?_tail]; exact ht
        rw [ih t.tail htail]; rfl
  have hle : LazyStream.singleton ValResult.err ≤ collectArrayLazy s := by
    have h1 := le_ωSup (mkChain
      (fun j ↦ LazyStream.ofPartial (collectArrayFuel (LazyStream.takePrefix j s)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (collectArrayFuel_mono
        (LazyStream.takePrefix_mono_nat h s)))) (k + 1)
    rw [mkChain_apply, hpref k s hk, LazyStream.ofPartial_singleton] at h1
    exact h1
  exact LazyStream.eq_of_finished_le (LazyStream.finished_singleton ValResult.err) hle

/-- ω-Scott continuity of `collectArrayLazy`. -/
public theorem ωSup_collectArrayLazy (c : Chain (LazyStream ValResult)) :
    collectArrayLazy (ωSup c) =
      ωSup (mkChain (fun n ↦ collectArrayLazy (c n))
        (fun _ _ h ↦ collectArrayLazy_mono (chain_mono c h))) := by
  apply le_antisymm
  · unfold collectArrayLazy
    rw [ωSup_le_iff]; intro k
    obtain ⟨N, hN⟩ := takePrefix_ωSup_stabilizes k c
    have hstep : LazyStream.ofPartial (collectArrayFuel (LazyStream.takePrefix k (ωSup c))) =
        LazyStream.ofPartial (collectArrayFuel (LazyStream.takePrefix k (c N))) := by
      rw [hN N (le_refl _)]
    rw [mkChain_apply, hstep]
    refine le_trans ?_ (le_ωSup (mkChain (fun n ↦ collectArrayLazy (c n))
      (fun _ _ h ↦ collectArrayLazy_mono (chain_mono c h))) N)
    exact le_ωSup (mkChain (fun j ↦ LazyStream.ofPartial
      (collectArrayFuel (LazyStream.takePrefix j (c N))))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (collectArrayFuel_mono
        (LazyStream.takePrefix_mono_nat h (c N))))) k
  · rw [ωSup_le_iff]; intro n
    exact collectArrayLazy_mono (le_ωSup c n)

/-! ### Conditional Helper `ite(v, i, t, e)` (`main.tex:531-535`) -/

/-- Conditional helper `ite(v, i, t, e)` on `PartialStream` (`main.tex:531-535`). -/
@[expose] public def iteFuel (v : ValResult) (i : Val)
    (t e : PartialStream ValResult) : PartialStream ValResult :=
  match v with
  | .err => .singleton .err
  | .ok u => if u = i then t else e

/-- Conditional helper `ite(v, i, t, e)` on `LazyStream` (`main.tex:531-535`). -/
public def iteLazy (v : ValResult) (i : Val)
    (t e : LazyStream ValResult) : LazyStream ValResult :=
  match v with
  | .err => LazyStream.singleton .err
  | .ok u => if u = i then t else e

/-- `iteLazy` on `.err` returns `⟨.err⟩`. -/
@[simp] public theorem iteLazy_err (i : Val) (t e : LazyStream ValResult) :
    iteLazy .err i t e = LazyStream.singleton .err := by rfl

/-- `iteLazy` on `.ok u` branches on `u = i`. -/
@[simp] public theorem iteLazy_ok (u i : Val) (t e : LazyStream ValResult) :
    iteLazy (.ok u) i t e = if u = i then t else e := by rfl

/-- `iteFuel` is monotone in `t` and `e`. -/
public theorem iteFuel_mono (v : ValResult) (i : Val) {t₁ t₂ e₁ e₂ : PartialStream ValResult}
    (ht : t₁ ≤ t₂) (he : e₁ ≤ e₂) :
    iteFuel v i t₁ e₁ ≤ iteFuel v i t₂ e₂ := by
  cases v with
  | err => exact le_refl _
  | ok u => simp only [iteFuel]; split_ifs <;> assumption

/-- `iteLazy` is monotone in `t` and `e`. -/
public theorem iteLazy_mono (v : ValResult) (i : Val) {t₁ t₂ e₁ e₂ : LazyStream ValResult}
    (ht : t₁ ≤ t₂) (he : e₁ ≤ e₂) :
    iteLazy v i t₁ e₁ ≤ iteLazy v i t₂ e₂ := by
  cases v with
  | err => exact le_refl _
  | ok u => simp only [iteLazy]; split_ifs <;> assumption

/-- `ofPartial` commutes with `iteFuel`. -/
public theorem ofPartial_iteFuel (v : ValResult) (i : Val) (t e : PartialStream ValResult) :
    LazyStream.ofPartial (iteFuel v i t e) =
      iteLazy v i (LazyStream.ofPartial t) (LazyStream.ofPartial e) := by
  cases v with
  | err => simp [iteFuel, iteLazy]
  | ok u => simp only [iteFuel, iteLazy]; split_ifs <;> rfl

/-- ω-Scott continuity of `iteLazy`. -/
public theorem ωSup_iteLazy (v : ValResult) (i : Val) (ct ce : Chain (LazyStream ValResult)) :
    iteLazy v i (ωSup ct) (ωSup ce) =
      ωSup (mkChain (fun n ↦ iteLazy v i (ct n) (ce n))
        (fun _ _ h ↦ iteLazy_mono v i (chain_mono ct h) (chain_mono ce h))) := by
  cases v with
  | err => simp [iteLazy, LazyStream.ωSup_const]
  | ok u =>
    simp only [iteLazy]
    split_ifs with h
    · exact LazyStream.ωSup_congr fun n ↦ by simp only [mkChain_apply]
    · exact LazyStream.ωSup_congr fun n ↦ by simp only [mkChain_apply]

/-! ### Single-Index Update Helper `(.[i] |= σ)|^c_v` (`main.tex:755-758`) -/

/-- Single-index array update `(.[i] |= σ)|^c_v` on `PartialStream` (`main.tex:755-758`). -/
@[expose] public def updateIndexFuel (upd : ValResult → PartialStream ValResult)
    (v idx : ValResult) : PartialStream ValResult :=
  match v, idx with
  | .ok (.arr vs), .ok (.int i) =>
    if h : 0 ≤ i ∧ i.toNat < vs.length then
      let pre := PartialStream.ofList ((vs.take i.toNat).map ValResult.ok)
      let mid := upd (.ok vs[i.toNat])
      let suf := PartialStream.ofList ((vs.drop (i.toNat + 1)).map ValResult.ok)
      collectArrayFuel (PartialStream.append pre (PartialStream.append mid suf))
    else
      .singleton .err
  | _, _ => .singleton .err

/-- Single-index array update `(.[i] |= σ)|^c_v` on `LazyStream` (`main.tex:755-758`). -/
public noncomputable def updateIndexLazy (upd : ValResult → LazyStream ValResult)
    (v idx : ValResult) : LazyStream ValResult :=
  match v, idx with
  | .ok (.arr vs), .ok (.int i) =>
    if h : 0 ≤ i ∧ i.toNat < vs.length then
      let pre := LazyStream.ofList ((vs.take i.toNat).map ValResult.ok)
      let mid := upd (.ok vs[i.toNat])
      let suf := LazyStream.ofList ((vs.drop (i.toNat + 1)).map ValResult.ok)
      collectArrayLazy (LazyStream.append pre (LazyStream.append mid suf))
    else
      LazyStream.singleton .err
  | _, _ => LazyStream.singleton .err

/-- `updateIndexLazy` on `.err` input yields `⟨.err⟩`. -/
@[simp] public theorem updateIndexLazy_err_left (upd : ValResult → LazyStream ValResult)
    (idx : ValResult) :
    updateIndexLazy upd .err idx = LazyStream.singleton .err := by rfl

/-- `updateIndexLazy` on an array and integer index (`main.tex:755-758`). -/
@[simp] public theorem updateIndexLazy_arr_int (upd : ValResult → LazyStream ValResult)
    (vs : List Val) (i : ℤ) :
    updateIndexLazy upd (.ok (.arr vs)) (.ok (.int i)) =
      if h : 0 ≤ i ∧ i.toNat < vs.length then
        collectArrayLazy (LazyStream.append
          (LazyStream.ofList ((vs.take i.toNat).map ValResult.ok))
          (LazyStream.append (upd (.ok vs[i.toNat]))
            (LazyStream.ofList ((vs.drop (i.toNat + 1)).map ValResult.ok))))
      else LazyStream.singleton .err := by rfl

/-- `updateIndexFuel` is monotone in `upd`. -/
public theorem updateIndexFuel_mono {u₁ u₂ : ValResult → PartialStream ValResult}
    (hu : ∀ x, u₁ x ≤ u₂ x) (v idx : ValResult) :
    updateIndexFuel u₁ v idx ≤ updateIndexFuel u₂ v idx := by
  cases v with
  | err => exact le_refl _
  | ok w =>
    cases w with
    | bool _ | int _ => exact le_refl _
    | arr vs =>
      cases idx with
      | err => exact le_refl _
      | ok j =>
        cases j with
        | bool _ | arr _ => exact le_refl _
        | int i =>
          simp only [updateIndexFuel]
          split_ifs with h
          · exact collectArrayFuel_mono (PartialStream.append_mono (le_refl _)
              (PartialStream.append_mono (hu _) (le_refl _)))
          · exact le_refl _

/-- `updateIndexLazy` is monotone in `upd`. -/
public theorem updateIndexLazy_mono {u₁ u₂ : ValResult → LazyStream ValResult}
    (hu : ∀ x, u₁ x ≤ u₂ x) (v idx : ValResult) :
    updateIndexLazy u₁ v idx ≤ updateIndexLazy u₂ v idx := by
  cases v with
  | err => exact le_refl _
  | ok w =>
    cases w with
    | bool _ | int _ => exact le_refl _
    | arr vs =>
      cases idx with
      | err => exact le_refl _
      | ok j =>
        cases j with
        | bool _ | arr _ => exact le_refl _
        | int i =>
          simp only [updateIndexLazy]
          split_ifs with h
          · exact collectArrayLazy_mono (LazyStream.append_mono (le_refl _)
              (LazyStream.append_mono (hu _) (le_refl _)))
          · exact le_refl _

/-- `ofPartial` commutes with `updateIndexFuel`. -/
public theorem ofPartial_updateIndexFuel (u : ValResult → PartialStream ValResult)
    (v idx : ValResult) :
    LazyStream.ofPartial (updateIndexFuel u v idx) =
      updateIndexLazy (fun x ↦ LazyStream.ofPartial (u x)) v idx := by
  cases v with
  | err => simp [updateIndexFuel, updateIndexLazy]
  | ok w =>
    cases w with
    | bool _ | int _ => simp [updateIndexFuel, updateIndexLazy]
    | arr vs =>
      cases idx with
      | err => simp [updateIndexFuel, updateIndexLazy]
      | ok j =>
        cases j with
        | bool _ | arr _ => simp [updateIndexFuel, updateIndexLazy]
        | int i =>
          simp only [updateIndexFuel, updateIndexLazy]
          split_ifs with h
          · rw [← collectArrayLazy_ofPartial, LazyStream.ofPartial_append,
              LazyStream.ofPartial_append, LazyStream.ofPartial_ofList,
              LazyStream.ofPartial_ofList]
          · simp

/-- ω-Scott continuity of `updateIndexLazy`. -/
public theorem ωSup_updateIndexLazy (u : ℕ → ValResult → LazyStream ValResult)
    (hu : ∀ x i j, i ≤ j → u i x ≤ u j x) (v idx : ValResult) :
    updateIndexLazy (fun x ↦ ωSup (mkChain (fun n ↦ u n x) (hu x))) v idx =
      ωSup (mkChain (fun n ↦ updateIndexLazy (u n) v idx)
        (fun _ _ h ↦ updateIndexLazy_mono (fun x ↦ hu x _ _ h) v idx)) := by
  cases v with
  | err => simp [updateIndexLazy, LazyStream.ωSup_const]
  | ok w =>
    cases w with
    | bool _ | int _ => simp [updateIndexLazy, LazyStream.ωSup_const]
    | arr vs =>
      cases idx with
      | err => simp [updateIndexLazy, LazyStream.ωSup_const]
      | ok j =>
        cases j with
        | bool _ | arr _ => simp [updateIndexLazy, LazyStream.ωSup_const]
        | int i =>
          simp only [updateIndexLazy]
          split_ifs with h
          · set pre := LazyStream.ofList ((vs.take i.toNat).map ValResult.ok)
            set suf := LazyStream.ofList ((vs.drop (i.toNat + 1)).map ValResult.ok)
            have h1 := LazyStream.ωSup_append
              (mkChain (fun n ↦ u n (.ok vs[i.toNat])) (hu _))
              (mkChain (fun _ ↦ suf) (fun _ _ _ ↦ le_refl _))
            rw [LazyStream.ωSup_const] at h1
            have h2 := LazyStream.ωSup_append
              (mkChain (fun _ ↦ pre) (fun _ _ _ ↦ le_refl _))
              (mkChain (fun n ↦ LazyStream.append
                (mkChain (fun j ↦ u j (.ok vs[i.toNat])) (hu _) n)
                (mkChain (fun _ ↦ suf) (fun _ _ _ ↦ le_refl _) n))
                (fun _ _ hle ↦ LazyStream.append_mono (hu _ _ _ hle) (le_refl _)))
            rw [LazyStream.ωSup_const] at h2
            rw [h1, h2, ωSup_collectArrayLazy]
            exact LazyStream.ωSup_congr fun n ↦ by simp [pre, suf]
          · simp [LazyStream.ωSup_const]

/-! ### Fold Semantics `φ^c_v(xs, f)` (`main.tex:641-645`) -/

/-- Fold helper `φ^c_v(xs, f)` on `PartialStream` (`main.tex:641-645`), with error strictness
`φ^c_⊥(xs, f) = ⟨⊥⟩` matching `main.tex:516` and `main.tex:650-658`. -/
@[expose] public def evalFoldFuel (kind : FoldKind) :
    PartialStream ValResult → ValResult →
      (ValResult → ValResult → PartialStream ValResult) → PartialStream ValResult
  | _, .err, _ => .singleton .err
  | .div, .ok _, _ => .div
  | .nil, .ok u, _ => .singleton (.ok u)
  | .cons x xt, .ok u, step =>
    let rest := (step (.ok u) x).bind (fun acc' ↦ evalFoldFuel kind xt acc' step)
    match kind with
    | .reduce => rest
    | .foreach => .cons (.ok u) rest

/-- `evalFoldFuel` is monotone in `xs` and `step`. -/
public theorem evalFoldFuel_mono (kind : FoldKind) {xs₁ xs₂ : PartialStream ValResult}
    (hxs : xs₁ ≤ xs₂) (acc : ValResult)
    {s₁ s₂ : ValResult → ValResult → PartialStream ValResult}
    (hs : ∀ a b, s₁ a b ≤ s₂ a b) :
    evalFoldFuel kind xs₁ acc s₁ ≤ evalFoldFuel kind xs₂ acc s₂ := by
  induction hxs generalizing acc with
  | div _ =>
    cases acc with
    | err => simp [evalFoldFuel]
    | ok _ => exact PartialStream.div_le _
  | nil => cases acc <;> simp [evalFoldFuel]
  | @cons x xt₁ xt₂ _ ih =>
    cases acc with
    | err => simp [evalFoldFuel]
    | ok u =>
      simp only [evalFoldFuel]
      have hbind := PartialStream.bind_mono (hs (.ok u) x) (fun acc' ↦ ih acc')
      cases kind with
      | reduce => exact hbind
      | foreach => exact PartialStream.cons_le_cons hbind

/-- Fold helper on a `PartialStream` of inputs with a `LazyStream`-valued step function. -/
public noncomputable def evalFoldPartial (kind : FoldKind) :
    PartialStream ValResult → ValResult →
      (ValResult → ValResult → LazyStream ValResult) → LazyStream ValResult
  | _, .err, _ => LazyStream.singleton .err
  | .div, .ok _, _ => LazyStream.div
  | .nil, .ok u, _ => LazyStream.singleton (.ok u)
  | .cons x xt, .ok u, step =>
    let rest := (step (.ok u) x).bind (fun acc' ↦ evalFoldPartial kind xt acc' step)
    match kind with
    | .reduce => rest
    | .foreach => LazyStream.cons (.ok u) rest

/-- `evalFoldPartial` is monotone in `xs` and `step`. -/
public theorem evalFoldPartial_mono (kind : FoldKind) {xs₁ xs₂ : PartialStream ValResult}
    (hxs : xs₁ ≤ xs₂) (acc : ValResult)
    {s₁ s₂ : ValResult → ValResult → LazyStream ValResult}
    (hs : ∀ a b, s₁ a b ≤ s₂ a b) :
    evalFoldPartial kind xs₁ acc s₁ ≤ evalFoldPartial kind xs₂ acc s₂ := by
  induction hxs generalizing acc with
  | div _ =>
    cases acc with
    | err => simp [evalFoldPartial]
    | ok _ => exact LazyStream.div_le _
  | nil => cases acc <;> simp [evalFoldPartial]
  | @cons x xt₁ xt₂ _ ih =>
    cases acc with
    | err => exact le_refl _
    | ok u =>
      simp only [evalFoldPartial]
      have hbind := LazyStream.bind_mono (hs (.ok u) x) (fun acc' ↦ ih acc')
      cases kind with
      | reduce => exact hbind
      | foreach => exact LazyStream.cons_mono hbind

/-- `ofPartial` commutes with `evalFoldFuel`. -/
public theorem ofPartial_evalFoldFuel (kind : FoldKind) (xs : PartialStream ValResult)
    (acc : ValResult) (step : ValResult → ValResult → PartialStream ValResult) :
    LazyStream.ofPartial (evalFoldFuel kind xs acc step) =
      evalFoldPartial kind xs acc (fun a b ↦ LazyStream.ofPartial (step a b)) := by
  induction xs generalizing acc with
  | div => cases acc <;> simp [evalFoldFuel, evalFoldPartial]
  | nil => cases acc <;> simp [evalFoldFuel, evalFoldPartial]
  | cons x xt ih =>
    cases acc with
    | err => simp [evalFoldFuel, evalFoldPartial]
    | ok u =>
      simp only [evalFoldFuel, evalFoldPartial]
      have hbind : LazyStream.ofPartial ((step (.ok u) x).bind
            (fun acc' ↦ evalFoldFuel kind xt acc' step)) =
          (LazyStream.ofPartial (step (.ok u) x)).bind
            (fun acc' ↦ evalFoldPartial kind xt acc'
              (fun a b ↦ LazyStream.ofPartial (step a b))) := by
        rw [LazyStream.ofPartial_bind]
        exact LazyStream.bind_congr_fun fun acc' ↦ ih acc'
      cases kind with
      | reduce => exact hbind
      | foreach => simp [hbind]

/-- Fold helper `φ^c_v(xs, f)` on `LazyStream` (`main.tex:641-645`). -/
public noncomputable def evalFoldLazy (kind : FoldKind) (xs : LazyStream ValResult)
    (acc : ValResult) (step : ValResult → ValResult → LazyStream ValResult) :
    LazyStream ValResult :=
  ωSup (mkChain (fun k ↦ evalFoldPartial kind (LazyStream.takePrefix k xs) acc step)
    (fun _ _ h ↦ evalFoldPartial_mono kind (LazyStream.takePrefix_mono_nat h xs) acc
      (fun _ _ ↦ le_refl _)))

/-- `evalFoldLazy` is monotone in `xs` and `step`. -/
public theorem evalFoldLazy_mono (kind : FoldKind) {xs₁ xs₂ : LazyStream ValResult}
    (hxs : xs₁ ≤ xs₂) (acc : ValResult)
    {s₁ s₂ : ValResult → ValResult → LazyStream ValResult}
    (hs : ∀ a b, s₁ a b ≤ s₂ a b) :
    evalFoldLazy kind xs₁ acc s₁ ≤ evalFoldLazy kind xs₂ acc s₂ :=
  LazyStream.ωSup_mono_pointwise fun k ↦
    evalFoldPartial_mono kind (LazyStream.takePrefix_mono_stream k hxs) acc hs

/-- Congruence of `evalFoldLazy` on its step function. -/
public theorem evalFoldLazy_congr_step (kind : FoldKind) (xs : LazyStream ValResult)
    (acc : ValResult) {s₁ s₂ : ValResult → ValResult → LazyStream ValResult}
    (hs : ∀ a b, s₁ a b = s₂ a b) :
    evalFoldLazy kind xs acc s₁ = evalFoldLazy kind xs acc s₂ := by
  have heq : s₁ = s₂ := funext fun a ↦ funext fun b ↦ hs a b
  exact congrArg (evalFoldLazy kind xs acc) heq

/-- `evalFoldLazy` on `.err` accumulator returns `.singleton .err`. -/
@[simp] public theorem evalFoldLazy_err (kind : FoldKind) (xs : LazyStream ValResult)
    (step : ValResult → ValResult → LazyStream ValResult) :
    evalFoldLazy kind xs .err step = LazyStream.singleton .err := by
  unfold evalFoldLazy
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun k _ ↦ by
    cases LazyStream.takePrefix k xs <;> simp [evalFoldPartial]

/-- `evalFoldLazy` on `LazyStream.div`. -/
@[simp] public theorem evalFoldLazy_div (kind : FoldKind) (u : Val)
    (step : ValResult → ValResult → LazyStream ValResult) :
    evalFoldLazy kind LazyStream.div (.ok u) step = LazyStream.div := by
  unfold evalFoldLazy
  exact LazyStream.ωSup_of_eventually_eq _ _ 1 fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [evalFoldPartial]

/-- `evalFoldLazy` on `LazyStream.nil` (`main.tex:644`). -/
@[simp] public theorem evalFoldLazy_nil (kind : FoldKind) (u : Val)
    (step : ValResult → ValResult → LazyStream ValResult) :
    evalFoldLazy kind LazyStream.nil (.ok u) step = LazyStream.singleton (.ok u) := by
  unfold evalFoldLazy
  exact LazyStream.ωSup_of_eventually_eq _ _ 1 fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [evalFoldPartial]

/-- `evalFoldLazy` on `LazyStream.cons` for `reduce` (`main.tex:642`). -/
@[simp] public theorem evalFoldLazy_cons_reduce (x : ValResult) (xt : LazyStream ValResult)
    (u : Val) (step : ValResult → ValResult → LazyStream ValResult) :
    evalFoldLazy .reduce (LazyStream.cons x xt) (.ok u) step =
      (step (.ok u) x).bind (fun acc' ↦ evalFoldLazy .reduce xt acc' step) := by
  unfold evalFoldLazy
  rw [← LazyStream.ωSup_shift]
  have hbind := LazyStream.ωSup_bind
    (mkChain (fun _ ↦ step (.ok u) x) (fun _ _ _ ↦ le_refl _))
    (fun n acc' ↦ evalFoldPartial .reduce (LazyStream.takePrefix n xt) acc' step)
    (fun acc' _ _ h ↦ evalFoldPartial_mono .reduce (LazyStream.takePrefix_mono_nat h xt) acc'
      (fun _ _ ↦ le_refl _))
  rw [LazyStream.ωSup_const] at hbind
  rw [hbind]
  exact LazyStream.ωSup_congr fun n ↦ by
    simp only [mkChain_apply, LazyStream.takePrefix_succ_cons, evalFoldPartial]

/-- `evalFoldLazy` on `LazyStream.cons` for `foreach` (`main.tex:643`). -/
@[simp] public theorem evalFoldLazy_cons_foreach (x : ValResult) (xt : LazyStream ValResult)
    (u : Val) (step : ValResult → ValResult → LazyStream ValResult) :
    evalFoldLazy .foreach (LazyStream.cons x xt) (.ok u) step =
      LazyStream.cons (.ok u)
        ((step (.ok u) x).bind (fun acc' ↦ evalFoldLazy .foreach xt acc' step)) := by
  unfold evalFoldLazy
  rw [← LazyStream.ωSup_shift]
  have hbind := LazyStream.ωSup_bind
    (mkChain (fun _ ↦ step (.ok u) x) (fun _ _ _ ↦ le_refl _))
    (fun n acc' ↦ evalFoldPartial .foreach (LazyStream.takePrefix n xt) acc' step)
    (fun acc' _ _ h ↦ evalFoldPartial_mono .foreach (LazyStream.takePrefix_mono_nat h xt) acc'
      (fun _ _ ↦ le_refl _))
  rw [LazyStream.ωSup_const] at hbind
  rw [hbind, LazyStream.cons_ωSup]
  exact LazyStream.ωSup_congr fun n ↦ by
    simp only [mkChain_apply, LazyStream.takePrefix_succ_cons, evalFoldPartial]

/-- `evalFoldLazy` on `ofPartial` equals `evalFoldPartial`. -/
public theorem evalFoldLazy_ofPartial (kind : FoldKind) (ps : PartialStream ValResult)
    (acc : ValResult) (step : ValResult → ValResult → LazyStream ValResult) :
    evalFoldLazy kind (LazyStream.ofPartial ps) acc step = evalFoldPartial kind ps acc step := by
  unfold evalFoldLazy
  exact LazyStream.ωSup_of_eventually_eq _ _ (ps.length + 1) fun n hn ↦ by
    rw [mkChain_apply, LazyStream.takePrefix_ofPartial_eq (by omega)]

private theorem evalFoldPartial_ωSup (kind : FoldKind) (ps : PartialStream ValResult)
    (acc : ValResult) (s : ℕ → ValResult → ValResult → LazyStream ValResult)
    (hs : ∀ a b i j, i ≤ j → s i a b ≤ s j a b) :
    evalFoldPartial kind ps acc (fun a b ↦ ωSup (mkChain (fun n ↦ s n a b) (hs a b))) =
      ωSup (mkChain (fun n ↦ evalFoldPartial kind ps acc (s n))
        (fun _ _ h ↦ evalFoldPartial_mono kind (le_refl _) acc (fun a b ↦ hs a b _ _ h))) := by
  induction ps generalizing acc with
  | div => cases acc <;> simp [evalFoldPartial, LazyStream.ωSup_const]
  | nil => cases acc <;> simp [evalFoldPartial, LazyStream.ωSup_const]
  | cons x xt ih =>
    cases acc with
    | err => simp [evalFoldPartial, LazyStream.ωSup_const]
    | ok u =>
      simp only [evalFoldPartial]
      have hinner : (fun acc' ↦ evalFoldPartial kind xt acc'
            (fun a b ↦ ωSup (mkChain (fun n ↦ s n a b) (hs a b)))) =
          (fun acc' ↦ ωSup (mkChain (fun n ↦ evalFoldPartial kind xt acc' (s n))
            (fun _ _ h ↦ evalFoldPartial_mono kind (le_refl _) acc' (fun a b ↦ hs a b _ _ h)))) :=
        funext ih
      rw [hinner]
      have hbind := LazyStream.ωSup_bind
        (mkChain (fun n ↦ s n (.ok u) x) (hs (.ok u) x))
        (fun n acc' ↦ evalFoldPartial kind xt acc' (s n))
        (fun acc' _ _ h ↦ evalFoldPartial_mono kind (le_refl _) acc' (fun a b ↦ hs a b _ _ h))
      rw [hbind]
      cases kind with
      | reduce => rfl
      | foreach => rw [LazyStream.cons_ωSup]; rfl

/-- ω-Scott continuity of `evalFoldLazy` in both `xs` and `step`. -/
public theorem ωSup_evalFoldLazy (kind : FoldKind) (cxs : Chain (LazyStream ValResult))
    (acc : ValResult) (s : ℕ → ValResult → ValResult → LazyStream ValResult)
    (hs : ∀ a b i j, i ≤ j → s i a b ≤ s j a b) :
    evalFoldLazy kind (ωSup cxs) acc (fun a b ↦ ωSup (mkChain (fun n ↦ s n a b) (hs a b))) =
      ωSup (mkChain (fun n ↦ evalFoldLazy kind (cxs n) acc (s n))
        (fun _ _ h ↦ evalFoldLazy_mono kind (chain_mono cxs h) acc (fun a b ↦ hs a b _ _ h))) := by
  apply le_antisymm
  · unfold evalFoldLazy
    rw [ωSup_le_iff]; intro k
    obtain ⟨N, hN⟩ := takePrefix_ωSup_stabilizes k cxs
    rw [mkChain_apply, evalFoldPartial_ωSup, ωSup_le_iff]
    intro m
    rw [mkChain_apply]
    have hmN := le_max_left m N
    have hNm := le_max_right m N
    have h1 : evalFoldPartial kind (LazyStream.takePrefix k (ωSup cxs)) acc (s m) ≤
        evalFoldPartial kind (LazyStream.takePrefix k (cxs (max m N))) acc (s (max m N)) := by
      rw [← hN (max m N) hNm]
      exact evalFoldPartial_mono kind (le_refl _) acc (fun a b ↦ hs a b _ _ hmN)
    refine le_trans h1 (le_trans ?_ (le_ωSup (mkChain
      (fun n ↦ evalFoldLazy kind (cxs n) acc (s n))
      (fun _ _ h ↦ evalFoldLazy_mono kind (chain_mono cxs h) acc
        (fun a b ↦ hs a b _ _ h))) (max m N)))
    exact le_ωSup (mkChain
      (fun j ↦ evalFoldPartial kind (LazyStream.takePrefix j (cxs (max m N))) acc (s (max m N)))
      (fun _ _ h ↦ evalFoldPartial_mono kind (LazyStream.takePrefix_mono_nat h _) acc
        (fun _ _ ↦ le_refl _))) k
  · rw [ωSup_le_iff]; intro n
    exact evalFoldLazy_mono kind (le_ωSup cxs n) acc
      (fun a b ↦ le_ωSup (mkChain (fun j ↦ s j a b) (hs a b)) n)

end Papers.arxiv_2302_10576
