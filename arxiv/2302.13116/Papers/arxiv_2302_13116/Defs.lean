module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Core Definitions for the AC⁰-Complexity of Visibly Pushdown Languages

This module introduces the foundational definitions from Section 2 of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`): visibly pushdown alphabets, well-matched words, one-turn words, contexts,
deterministic visibly pushdown automata (DVPAs), visibly counter automata ($m$-VCAs), vertically
visibly pushdown grammars, semilinear sets, (weak) length-synchronicity, quasi-counterfreeness,
intermediate VPLs, and the benchmark languages $\mathsf{EQ}$, $\mathsf{MOD}_m$, and
$\mathsf{SM}_{k,l}$.

## Main definitions

* `VPAlphabet`, `heightDelta`, `WellMatched`, `WellMatchedWord`, `IsOneTurn`
* `Context`, `contextEquiv`
* `DVPA`, `DVPA.run`, `DVPA.language`, `IsVPL`
* `VCA`, `VCA.run`, `VCA.language`
* `VertVPGrammar`, `VertVPGrammar.contexts`
* `LinearRep`, `SemilinearRep`, `IsLinearSet`, `IsSemilinearSet`
* `IsLengthSynchronousSet`, `IsWeaklyLengthSynchronousSet`, `QuasiCounterfree`, `IntermediateVPL`
* `eqLang`, `modLang`, `SMAlphabet`, `smVPAlphabet`, `smGrammar`, `smLang`, `disjointUnionLang`

## Main results

* `wellMatched_iff_heightDelta`: characterization of well-matched words via prefix height deltas
* `DVPA.mem_language_wellMatched`: every language accepted by a DVPA consists of well-matched words
* `DVPA.run_wellMatched`: stack-locality of DVPA runs on well-matched words
* `IsLengthSynchronousSet.weakly`: every length-synchronous set of contexts is weakly
  length-synchronous
* `VertVPGrammar.isOneTurnLang`: every vertically visibly pushdown grammar generates a one-turn
  language
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Benchmark binary languages and disjoint unions -/

/-- The language $\mathsf{EQ} = \{w \in \{0, 1\}^* \mid |w|_0 = |w|_1\}$. -/
def eqLang : Language Bool :=
  { w | w.count false = w.count true }

/-- The language $\mathsf{MOD}_m = \{w \in \{0, 1\}^* \mid m \mid |w|_1\}$ for $m \ge 2$. -/
def modLang (m : ℕ) : Language Bool :=
  { w | m ∣ w.count true }

/-- Tagged disjoint union $\biguplus_{i \in \iota} L_i$ of a family of languages over `α`, encoded
over `ι ⊕ α` by prefixing each word of `L i` with the tag `Sum.inl i`. -/
def disjointUnionLang {ι α : Type*} (L : ι → Language α) : Language (ι ⊕ α) :=
  { w | ∃ (i : ι) (u : List α), w = Sum.inl i :: u.map Sum.inr ∧ u ∈ L i }

@[simp]
theorem mem_eqLang {w : List Bool} : w ∈ eqLang ↔ w.count false = w.count true := Iff.rfl

@[simp]
theorem mem_modLang {m : ℕ} {w : List Bool} : w ∈ modLang m ↔ m ∣ w.count true := Iff.rfl

@[simp]
theorem mem_disjointUnionLang {ι α : Type*} {L : ι → Language α} {w : List (ι ⊕ α)} :
    w ∈ disjointUnionLang L ↔ ∃ (i : ι) (u : List α), w = Sum.inl i :: u.map Sum.inr ∧ u ∈ L i :=
  Iff.rfl

/-! ### Visibly pushdown alphabets and height delta -/

/-- The three disjoint letter kinds of a visibly pushdown alphabet. -/
inductive LetterKind : Type
  /-- A call (push) letter. -/
  | call
  /-- An internal (stack-neutral) letter. -/
  | int
  /-- A return (pop) letter. -/
  | ret
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `LetterKind`. -/
instance instFintypeLetterKind : Fintype LetterKind where
  elems := {.call, .int, .ret}
  complete x := by cases x <;> simp

/-- Dual letter kind swapping call and return while preserving internal letters. -/
@[expose] def LetterKind.dual : LetterKind → LetterKind
  | .call => .ret
  | .int => .int
  | .ret => .call

@[simp]
theorem LetterKind.dual_dual (k : LetterKind) : k.dual.dual = k := by
  cases k <;> rfl

/-- A visibly pushdown alphabet partitions an underlying alphabet `α` into pairwise disjoint sets
of call, internal, and return letters. -/
@[ext]
structure VPAlphabet (α : Type*) where
  /-- Classification of each letter into call, internal, or return. -/
  kind : α → LetterKind

namespace VPAlphabet

variable {α : Type*} (V : VPAlphabet α)

/-- Whether a letter `a` is a call letter ($a \in \Sigma_{\mathrm{call}}$). -/
@[expose] def IsCall (a : α) : Prop := V.kind a = .call

/-- Whether a letter `a` is an internal letter ($a \in \Sigma_{\mathrm{int}}$). -/
@[expose] def IsInt (a : α) : Prop := V.kind a = .int

/-- Whether a letter `a` is a return letter ($a \in \Sigma_{\mathrm{ret}}$). -/
@[expose] def IsRet (a : α) : Prop := V.kind a = .ret

/-- Decidability of `VPAlphabet.IsCall`. -/
instance instDecidablePredIsCall : DecidablePred V.IsCall :=
  fun a => inferInstanceAs (Decidable (V.kind a = .call))

/-- Decidability of `VPAlphabet.IsInt`. -/
instance instDecidablePredIsInt : DecidablePred V.IsInt :=
  fun a => inferInstanceAs (Decidable (V.kind a = .int))

/-- Decidability of `VPAlphabet.IsRet`. -/
instance instDecidablePredIsRet : DecidablePred V.IsRet :=
  fun a => inferInstanceAs (Decidable (V.kind a = .ret))

/-- Dual visibly pushdown alphabet obtained by swapping calls and returns. -/
@[expose] def dual : VPAlphabet α :=
  ⟨fun a => (V.kind a).dual⟩

@[simp]
theorem dual_dual : V.dual.dual = V := by
  ext a
  exact LetterKind.dual_dual (V.kind a)

@[simp]
theorem isCall_dual {a : α} : V.dual.IsCall a ↔ V.IsRet a := by
  unfold IsCall IsRet dual; dsimp only
  cases V.kind a <;> simp [LetterKind.dual]

@[simp]
theorem isInt_dual {a : α} : V.dual.IsInt a ↔ V.IsInt a := by
  unfold IsInt dual; dsimp only
  cases V.kind a <;> simp [LetterKind.dual]

@[simp]
theorem isRet_dual {a : α} : V.dual.IsRet a ↔ V.IsCall a := by
  unfold IsRet IsCall dual; dsimp only
  cases V.kind a <;> simp [LetterKind.dual]

/-- Single-letter height change: $+1$ for call, $0$ for internal, $-1$ for return. -/
@[expose] def letterDelta (a : α) : ℤ :=
  match V.kind a with
  | .call => 1
  | .int => 0
  | .ret => -1

theorem isCall_iff {a : α} : V.IsCall a ↔ V.kind a = .call := Iff.rfl
theorem isInt_iff {a : α} : V.IsInt a ↔ V.kind a = .int := Iff.rfl
theorem isRet_iff {a : α} : V.IsRet a ↔ V.kind a = .ret := Iff.rfl

theorem letterDelta_eq (a : α) :
    V.letterDelta a = match V.kind a with | .call => 1 | .int => 0 | .ret => -1 := rfl

@[simp]
theorem letterDelta_call {a : α} (h : V.IsCall a) : V.letterDelta a = 1 := by
  unfold letterDelta; rw [h]

@[simp]
theorem letterDelta_int {a : α} (h : V.IsInt a) : V.letterDelta a = 0 := by
  unfold letterDelta; rw [h]

@[simp]
theorem letterDelta_ret {a : α} (h : V.IsRet a) : V.letterDelta a = -1 := by
  unfold letterDelta; rw [h]

@[simp]
theorem letterDelta_dual (a : α) : V.dual.letterDelta a = -V.letterDelta a := by
  unfold letterDelta dual; dsimp only
  cases V.kind a <;> rfl

end VPAlphabet

/-- The height morphism $\Delta : \Sigma^* \to \mathbb{Z}$ given by
$\Delta(w) = |w|_{\Sigma_{\mathrm{call}}} - |w|_{\Sigma_{\mathrm{ret}}}$. -/
def heightDelta {α : Type*} (V : VPAlphabet α) : List α → ℤ
  | [] => 0
  | a :: w => V.letterDelta a + heightDelta V w

@[simp]
theorem heightDelta_nil {α : Type*} (V : VPAlphabet α) : heightDelta V [] = 0 := by
  unfold heightDelta; rfl

@[simp]
theorem heightDelta_cons {α : Type*} (V : VPAlphabet α) (a : α) (w : List α) :
    heightDelta V (a :: w) = V.letterDelta a + heightDelta V w := by rfl

theorem heightDelta_singleton {α : Type*} (V : VPAlphabet α) (a : α) :
    heightDelta V [a] = V.letterDelta a := by
  simp

@[simp]
theorem heightDelta_append {α : Type*} (V : VPAlphabet α) (u v : List α) :
    heightDelta V (u ++ v) = heightDelta V u + heightDelta V v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, add_assoc]

@[simp]
theorem heightDelta_reverse_dual {α : Type*} (V : VPAlphabet α) (w : List α) :
    heightDelta V.dual w.reverse = -heightDelta V w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

/-- The height morphism agrees with $|w|_{\Sigma_{\mathrm{call}}} - |w|_{\Sigma_{\mathrm{ret}}}$. -/
theorem heightDelta_eq_count_sub {α : Type*} (V : VPAlphabet α) (w : List α) :
    heightDelta V w =
      ((w.countP (fun a => decide (V.IsCall a)) : ℕ) : ℤ) -
      ((w.countP (fun a => decide (V.IsRet a)) : ℕ) : ℤ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [heightDelta_cons, ih]
    simp only [List.countP_cons]
    unfold VPAlphabet.letterDelta VPAlphabet.IsCall VPAlphabet.IsRet
    have hk : V.kind a = .call ∨ V.kind a = .int ∨ V.kind a = .ret := by
      cases V.kind a <;> simp
    rcases hk with h | h | h <;> simp [h] <;> omega

/-- The height change of a word is bounded above by its length. -/
theorem heightDelta_le_length {α : Type*} (V : VPAlphabet α) (w : List α) :
    heightDelta V w ≤ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [heightDelta_cons, List.length_cons]
    unfold VPAlphabet.letterDelta
    cases V.kind a <;> simp <;> omega

/-- The height change of a word is bounded below by minus its length. -/
theorem neg_length_le_heightDelta {α : Type*} (V : VPAlphabet α) (w : List α) :
    -(w.length : ℤ) ≤ heightDelta V w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [heightDelta_cons, List.length_cons]
    unfold VPAlphabet.letterDelta
    cases V.kind a <;> simp <;> omega

/-- If $\Delta(w) > 0$, then $w$ contains at least one call letter and is non-empty. -/
theorem exists_call_of_heightDelta_pos {α : Type*} {V : VPAlphabet α} {w : List α}
    (h : 0 < heightDelta V w) : ∃ a ∈ w, V.IsCall a := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases ha : V.IsCall a
    · exact ⟨a, by simp, ha⟩
    · have hle : V.letterDelta a ≤ 0 := by
        unfold VPAlphabet.letterDelta VPAlphabet.IsCall at *
        cases hka : V.kind a <;> simp_all
      have hw : 0 < heightDelta V w := by rw [heightDelta_cons] at h; omega
      obtain ⟨b, hb, hbc⟩ := ih hw
      exact ⟨b, by simp [hb], hbc⟩

/-- If $\Delta(w) < 0$, then $w$ contains at least one return letter and is non-empty. -/
theorem exists_ret_of_heightDelta_neg {α : Type*} {V : VPAlphabet α} {w : List α}
    (h : heightDelta V w < 0) : ∃ b ∈ w, V.IsRet b := by
  have h' : 0 < heightDelta V.dual w.reverse := by
    rw [heightDelta_reverse_dual]; omega
  obtain ⟨b, hb, hbc⟩ := exists_call_of_heightDelta_pos h'
  exact ⟨b, List.mem_reverse.mp hb, V.isCall_dual.mp hbc⟩

/-- The height delta changes by at most $1$ when appending a single letter. -/
theorem heightDelta_step_abs {α : Type*} (V : VPAlphabet α) (a : α) :
    -1 ≤ V.letterDelta a ∧ V.letterDelta a ≤ 1 := by
  unfold VPAlphabet.letterDelta
  cases V.kind a <;> decide

/-! ### Well-matched words ($\Sigma^\triangle$) -/

/-- The set $\Sigma^\triangle$ of well-matched words over a visibly pushdown alphabet $\Sigma$. -/
inductive WellMatched {α : Type*} (V : VPAlphabet α) : List α → Prop
  /-- The empty word is well-matched. -/
  | nil : WellMatched V []
  /-- Every internal letter is well-matched. -/
  | int {c : α} : V.IsInt c → WellMatched V [c]
  /-- Wrapping a well-matched word between a call and a return letter is well-matched. -/
  | wrap {a b : α} {w : List α} : V.IsCall a → V.IsRet b → WellMatched V w →
      WellMatched V ([a] ++ w ++ [b])
  /-- Concatenation of well-matched words is well-matched. -/
  | append {u v : List α} : WellMatched V u → WellMatched V v → WellMatched V (u ++ v)

/-- Every well-matched word has total height change $0$. -/
theorem WellMatched.heightDelta_eq_zero {α : Type*} {V : VPAlphabet α} {w : List α}
    (hw : WellMatched V w) : heightDelta V w = 0 := by
  induction hw with
  | nil => simp
  | int hc => simp [hc]
  | wrap ha hb _ ih => simp [ha, hb, ih]
  | append _ _ ih1 ih2 => simp [ih1, ih2]

/-- Every prefix of a well-matched word has non-negative height change. -/
theorem WellMatched.prefix_heightDelta_nonneg {α : Type*} {V : VPAlphabet α} {w : List α}
    (hw : WellMatched V w) : ∀ p q, w = p ++ q → 0 ≤ heightDelta V p := by
  induction hw with
  | nil =>
    intro p q hpq
    have hp : p = [] := (List.append_eq_nil_iff.mp hpq.symm).1
    simp [hp]
  | @int c hc =>
    intro p q hpq
    cases p with
    | nil => simp
    | cons x p' =>
      cases p' with
      | nil =>
        have hx : x = c := (List.cons.inj hpq.symm).1
        subst hx
        simp [hc]
      | cons y p'' =>
        have := congrArg List.length hpq
        simp at this
  | @wrap a b u ha hb hu ih =>
    intro p q hpq
    cases p with
    | nil => simp
    | cons x p' =>
      have h1 : [a] ++ u ++ [b] = a :: (u ++ [b]) := by simp
      rw [h1] at hpq
      have ⟨hxa, hrest⟩ := List.cons.inj hpq
      subst hxa
      change u ++ [b] = p' ++ q at hrest
      by_cases hq : q = []
      · subst hq
        rw [List.append_nil] at hrest
        rw [← hrest]
        simp [ha, hb, hu.heightDelta_eq_zero]
      · have hq' : ∃ q', q = q' ++ [b] := by
          have hne : q ≠ [] := hq
          refine ⟨q.dropLast, ?_⟩
          have hlast := congrArg List.getLast? hrest
          rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
            List.getLast?_append_of_ne_nil _ hne] at hlast
          have hgb : q.getLast hne = b := by
            rw [List.getLast?_eq_some_getLast hne] at hlast
            exact Option.some.inj hlast.symm
          conv_lhs => rw [← List.dropLast_append_getLast hne, hgb]
        obtain ⟨q', rfl⟩ := hq'
        have hu' : u = p' ++ q' := by
          have := hrest
          rw [← List.append_assoc] at this
          exact List.append_inj_left' this rfl
        have hp' : 0 ≤ heightDelta V p' := ih p' q' hu'
        rw [heightDelta_cons, V.letterDelta_call ha]
        omega
  | @append u v hu hv ih1 ih2 =>
    intro p q hpq
    rcases List.append_eq_append_iff.mp hpq with ⟨r, rfl, hv_eq⟩ | ⟨r, hu_eq, _⟩
    · rw [heightDelta_append, hu.heightDelta_eq_zero, zero_add]
      exact ih2 r q hv_eq
    · exact ih1 p r hu_eq

/-- Helper: strong induction showing that total height delta $0$ with non-negative prefix deltas
implies `WellMatched`. -/
private theorem wellMatched_of_heightDelta_aux {α : Type*} (V : VPAlphabet α) :
    ∀ n (w : List α), w.length = n → heightDelta V w = 0 →
      (∀ p q, w = p ++ q → 0 ≤ heightDelta V p) → WellMatched V w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen htot hpref
    cases w with
    | nil => exact .nil
    | cons a rest =>
      cases hka : V.kind a with
      | ret =>
        have hneg := hpref [a] rest rfl
        rw [heightDelta_singleton, V.letterDelta_ret hka] at hneg
        omega
      | int =>
        have hrest_tot : heightDelta V rest = 0 := by
          rw [heightDelta_cons, V.letterDelta_int hka] at htot; omega
        have hrest_pref : ∀ p q, rest = p ++ q → 0 ≤ heightDelta V p := by
          intro p q hpq
          have hp := hpref (a :: p) q (by simp [hpq])
          rw [heightDelta_cons, V.letterDelta_int hka] at hp
          omega
        have hwm : WellMatched V rest := ih rest.length (by simp [← hlen]) rest rfl hrest_tot
          hrest_pref
        have : a :: rest = [a] ++ rest := rfl
        rw [this]
        exact .append (.int hka) hwm
      | call =>
        -- Check whether some proper non-empty prefix has height delta 0
        by_cases hsplit : ∃ p q, a :: rest = p ++ q ∧ p ≠ [] ∧ q ≠ [] ∧ heightDelta V p = 0
        · obtain ⟨p, q, hpq, hpne, hqne, hptot⟩ := hsplit
          have hlen_eq : p.length + q.length = n := by
            rw [← List.length_append, ← hpq, hlen]
          have hp_lt : p.length < n := by
            have : 0 < q.length := List.length_pos_of_ne_nil hqne; omega
          have hq_lt : q.length < n := by
            have : 0 < p.length := List.length_pos_of_ne_nil hpne; omega
          have hp_pref : ∀ p₁ p₂, p = p₁ ++ p₂ → 0 ≤ heightDelta V p₁ := by
            intro p₁ p₂ h12
            exact hpref p₁ (p₂ ++ q) (by rw [hpq, h12, List.append_assoc])
          have hq_tot : heightDelta V q = 0 := by
            have := congrArg (heightDelta V) hpq
            rw [heightDelta_append, hptot, zero_add] at this
            omega
          have hq_pref : ∀ q₁ q₂, q = q₁ ++ q₂ → 0 ≤ heightDelta V q₁ := by
            intro q₁ q₂ h12
            have := hpref (p ++ q₁) q₂ (by rw [hpq, h12, List.append_assoc])
            rw [heightDelta_append, hptot, zero_add] at this
            exact this
          rw [hpq]
          exact .append (ih p.length hp_lt p rfl hptot hp_pref)
            (ih q.length hq_lt q rfl hq_tot hq_pref)
        · -- Otherwise every proper non-empty prefix has height delta ≥ 1, so `rest` ends in return
          have hrest_ne : rest ≠ [] := by
            rintro rfl
            rw [heightDelta_singleton, V.letterDelta_call hka] at htot
            omega
          have hrest_eq : rest = rest.dropLast ++ [rest.getLast hrest_ne] :=
            (List.dropLast_append_getLast hrest_ne).symm
          set u := rest.dropLast
          set b := rest.getLast hrest_ne
          have hwhole : a :: rest = [a] ++ u ++ [b] := by
            rw [hrest_eq]; simp
          have hpos : ∀ p q, u = p ++ q → 0 ≤ heightDelta V p := by
            intro p q hpq
            have hprefix : a :: rest = (a :: p) ++ (q ++ [b]) := by
              rw [hwhole, hpq]; simp [List.append_assoc]
            have hge0 := hpref (a :: p) (q ++ [b]) hprefix
            have hne0 : heightDelta V (a :: p) ≠ 0 := by
              intro h0
              exact hsplit ⟨a :: p, q ++ [b], hprefix, by simp, by simp, h0⟩
            rw [heightDelta_cons, V.letterDelta_call hka] at hge0 hne0
            omega
          have hu_nonneg : 0 ≤ heightDelta V u := hpos u [] (by simp)
          have hb_ret : V.IsRet b := by
            have htot' : 1 + heightDelta V u + V.letterDelta b = 0 := by
              rw [hwhole] at htot
              simp only [heightDelta_append, heightDelta_singleton, V.letterDelta_call hka] at htot
              omega
            unfold VPAlphabet.letterDelta at htot'
            unfold VPAlphabet.IsRet
            cases hkb : V.kind b
            · rw [hkb] at htot'; dsimp only at htot'; omega
            · rw [hkb] at htot'; dsimp only at htot'; omega
            · rfl
          have hu_tot : heightDelta V u = 0 := by
            rw [hwhole] at htot
            simp only [heightDelta_append, heightDelta_singleton, V.letterDelta_call hka,
              V.letterDelta_ret hb_ret] at htot
            omega
          have hu_lt : u.length < n := by
            have h1 := congrArg List.length hwhole
            simp only [List.length_cons, List.length_append] at h1
            have h2 : (a :: rest).length = n := hlen
            simp only [List.length_cons] at h2
            omega
          rw [hwhole]
          exact .wrap hka hb_ret (ih u.length hu_lt u rfl hu_tot hpos)

/-- Characterization of well-matched words via prefix height deltas:
$w \in \Sigma^\triangle \iff \Delta(w) = 0 \wedge \forall p, q,\; w = pq \implies \Delta(p) \ge 0$.
-/
theorem wellMatched_iff_heightDelta {α : Type*} {V : VPAlphabet α} {w : List α} :
    WellMatched V w ↔ heightDelta V w = 0 ∧ ∀ p q, w = p ++ q → 0 ≤ heightDelta V p :=
  ⟨fun hw => ⟨hw.heightDelta_eq_zero, hw.prefix_heightDelta_nonneg⟩,
   fun ⟨htot, hpref⟩ => wellMatched_of_heightDelta_aux V w.length w rfl htot hpref⟩

/-- Suffixes of well-matched words have non-positive height delta. -/
theorem WellMatched.suffix_heightDelta_nonpos {α : Type*} {V : VPAlphabet α} {w : List α}
    (hw : WellMatched V w) {p q : List α} (hpq : w = p ++ q) : heightDelta V q ≤ 0 := by
  have hp := hw.prefix_heightDelta_nonneg p q hpq
  have htot := hw.heightDelta_eq_zero
  rw [hpq, heightDelta_append] at htot
  omega

/-- Inserting a well-matched word inside another well-matched word preserves well-matchedness. -/
theorem WellMatched.insert_middle {α : Type*} {V : VPAlphabet α} {u v w : List α}
    (huv : WellMatched V (u ++ v)) (hw : WellMatched V w) :
    WellMatched V (u ++ w ++ v) := by
  rw [wellMatched_iff_heightDelta] at huv hw ⊢
  refine ⟨?_, ?_⟩
  · have htot := huv.1
    rw [heightDelta_append] at htot
    simp only [heightDelta_append, hw.1]
    omega
  · intro p q hpq
    rcases List.append_eq_append_iff.mp hpq with ⟨r, rfl, hv_eq⟩ | ⟨r, huw_eq, _⟩
    · have h1 := huv.2 (u ++ r) q (by rw [hv_eq, List.append_assoc])
      simp only [heightDelta_append, hw.1] at h1 ⊢
      omega
    · rcases List.append_eq_append_iff.mp huw_eq with ⟨s, rfl, hw_eq⟩ | ⟨s, hu_eq, _⟩
      · rw [heightDelta_append]
        have hu0 := huv.2 u v rfl
        have hs0 := hw.2 s r hw_eq
        omega
      · exact huv.2 p (s ++ v) (by rw [hu_eq, List.append_assoc])

/-- Left cancellation of well-matchedness: if `u` and `u ++ v` are well-matched, so is `v`. -/
theorem WellMatched.of_append_left {α : Type*} {V : VPAlphabet α} {u v : List α}
    (hu : WellMatched V u) (huv : WellMatched V (u ++ v)) : WellMatched V v := by
  rw [wellMatched_iff_heightDelta] at hu huv ⊢
  refine ⟨by have := huv.1; rw [heightDelta_append, hu.1] at this; omega, ?_⟩
  intro p q hpq
  have := huv.2 (u ++ p) q (by rw [hpq, List.append_assoc])
  rw [heightDelta_append, hu.1, zero_add] at this
  exact this

/-- Right cancellation of well-matchedness: if `v` and `u ++ v` are well-matched, so is `u`. -/
theorem WellMatched.of_append_right {α : Type*} {V : VPAlphabet α} {u v : List α}
    (hv : WellMatched V v) (huv : WellMatched V (u ++ v)) : WellMatched V u := by
  rw [wellMatched_iff_heightDelta] at hv huv ⊢
  refine ⟨by have := huv.1; rw [heightDelta_append, hv.1] at this; omega, ?_⟩
  intro p q hpq
  exact huv.2 p (q ++ v) (by rw [hpq, List.append_assoc])

/-- Reversal over the dual visibly pushdown alphabet preserves well-matchedness. -/
theorem WellMatched.reverse_dual {α : Type*} {V : VPAlphabet α} {w : List α}
    (hw : WellMatched V w) : WellMatched V.dual w.reverse := by
  induction hw with
  | nil => simp [WellMatched.nil]
  | int hc =>
    simpa using WellMatched.int (V := V.dual) (V.isInt_dual.mpr hc)
  | wrap ha hb _ ih =>
    simpa [List.append_assoc] using
      WellMatched.wrap (V := V.dual) (V.isCall_dual.mpr hb) (V.isRet_dual.mpr ha) ih
  | append _ _ ih1 ih2 =>
    simpa using WellMatched.append ih2 ih1

/-- Executable checker for well-matchedness tracking running stack height. -/
def checkWellMatchedAux {α : Type*} (V : VPAlphabet α) : ℤ → List α → Bool
  | h, [] => decide (h = 0)
  | h, a :: w =>
    let h' := h + V.letterDelta a
    decide (0 ≤ h') && checkWellMatchedAux V h' w

private theorem checkWellMatchedAux_eq_true_iff {α : Type*} (V : VPAlphabet α) (h : ℤ)
    (w : List α) :
    checkWellMatchedAux V h w = true ↔
      h + heightDelta V w = 0 ∧ ∀ p q, w = p ++ q → p ≠ [] → 0 ≤ h + heightDelta V p := by
  induction w generalizing h with
  | nil =>
    simp only [checkWellMatchedAux, decide_eq_true_eq, heightDelta_nil, add_zero]
    constructor
    · intro h0; refine ⟨h0, fun p q hpq hpne => ?_⟩
      exact absurd (List.append_eq_nil_iff.mp hpq.symm).1 hpne
    · exact fun h => h.1
  | cons a w ih =>
    simp only [checkWellMatchedAux, Bool.and_eq_true, decide_eq_true_eq, ih, heightDelta_cons]
    constructor
    · rintro ⟨ha, htot, hpref⟩
      refine ⟨by omega, ?_⟩
      intro p q hpq hpne
      cases p with
      | nil => exact absurd rfl hpne
      | cons x p' =>
        have ⟨hxa, hrest⟩ := List.cons.inj hpq
        subst hxa
        cases p' with
        | nil => simpa using ha
        | cons y p'' =>
          have := hpref (y :: p'') q hrest (by simp)
          rw [heightDelta_cons]; omega
    · rintro ⟨htot, hpref⟩
      refine ⟨?_, by omega, ?_⟩
      · simpa using hpref [a] w rfl (by simp)
      · intro p q hpq hpne
        have := hpref (a :: p) q (by simp [hpq]) (by simp)
        rw [heightDelta_cons] at this
        omega

/-- Decidability of `WellMatched Σ`. -/
instance instDecidablePredWellMatched {α : Type*} (V : VPAlphabet α) :
    DecidablePred (WellMatched V) := fun w =>
  if h : checkWellMatchedAux V 0 w = true then
    isTrue <| by
      rw [checkWellMatchedAux_eq_true_iff] at h
      rw [wellMatched_iff_heightDelta]
      refine ⟨by omega, fun p q hpq => ?_⟩
      by_cases hp : p = []
      · simp [hp]
      · have := h.2 p q hpq hp; omega
  else
    isFalse <| fun hw => h <| by
      rw [checkWellMatchedAux_eq_true_iff]
      rw [wellMatched_iff_heightDelta] at hw
      refine ⟨by omega, fun p q hpq _ => ?_⟩
      have := hw.2 p q hpq; omega

/-- The monoid $\Sigma^\triangle$ of well-matched words under concatenation. -/
@[ext]
structure WellMatchedWord {α : Type*} (V : VPAlphabet α) where
  /-- The underlying word. -/
  val : List α
  /-- Proof that the word is well-matched. -/
  prop : WellMatched V val

namespace WellMatchedWord

variable {α : Type*} {V : VPAlphabet α}

/-- `WellMatchedWord Σ` forms a monoid under concatenation. -/
instance instMonoid : Monoid (WellMatchedWord V) where
  one := ⟨[], .nil⟩
  mul u v := ⟨u.val ++ v.val, .append u.prop v.prop⟩
  mul_assoc a b c := WellMatchedWord.ext (List.append_assoc a.val b.val c.val)
  one_mul a := WellMatchedWord.ext (List.nil_append a.val)
  mul_one a := WellMatchedWord.ext (List.append_nil a.val)

@[simp]
theorem one_val : (1 : WellMatchedWord V).val = [] := by rfl

@[simp]
theorem mul_val (u v : WellMatchedWord V) : (u * v).val = u.val ++ v.val := by rfl

/-- Decidable equality on `WellMatchedWord V` when `[DecidableEq α]`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (WellMatchedWord V) :=
  fun u v => decidable_of_iff (u.val = v.val)
    ⟨fun h => WellMatchedWord.ext h, fun h => congrArg val h⟩

end WellMatchedWord

/-! ### One-turn well-matched words -/

/-- A well-matched word $w \in \Sigma^\triangle$ is *one-turn* if
$w \in (\Sigma \setminus \Sigma_{\mathrm{ret}})^* (\Sigma \setminus \Sigma_{\mathrm{call}})^*$. -/
def IsOneTurn {α : Type*} (V : VPAlphabet α) (w : List α) : Prop :=
  WellMatched V w ∧
    ∃ u v : List α, w = u ++ v ∧ (∀ a ∈ u, ¬ V.IsRet a) ∧ (∀ b ∈ v, ¬ V.IsCall b)

/-- A language $L \subseteq \Sigma^\triangle$ is *one-turn* if all its words are one-turn. -/
def IsOneTurnLang {α : Type*} (V : VPAlphabet α) (L : Language α) : Prop :=
  ∀ w ∈ L, IsOneTurn V w

/-! ### Contexts ($\mathrm{Con}(\Sigma)$) and syntactic context congruence ($\equiv_L$) -/

/-- A *context* over $\Sigma$ is a pair $(u, v) \in \Sigma^* \times \Sigma^*$ such that
$u v \in \Sigma^\triangle$. -/
@[ext]
structure Context {α : Type*} (V : VPAlphabet α) where
  /-- Left part $u$ of the context. -/
  left : List α
  /-- Right part $v$ of the context. -/
  right : List α
  /-- Well-matchedness of the concatenation $u v \in \Sigma^\triangle$. -/
  wellMatched : WellMatched V (left ++ right)

namespace Context

variable {α : Type*} {V : VPAlphabet α}

/-- Decidable equality on contexts when `[DecidableEq α]`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (Context V) := fun c₁ c₂ =>
  decidable_of_iff (c₁.left = c₂.left ∧ c₁.right = c₂.right)
    ⟨fun ⟨h1, h2⟩ => Context.ext h1 h2, fun h => ⟨congrArg left h, congrArg right h⟩⟩

/-- Contexts form a monoid under $(u, v) \circ (x, y) = (ux, yv)$. -/
instance instMonoid : Monoid (Context V) where
  one := ⟨[], [], .nil⟩
  mul c₁ c₂ := ⟨c₁.left ++ c₂.left, c₂.right ++ c₁.right, by
    simpa [List.append_assoc] using c₁.wellMatched.insert_middle c₂.wellMatched⟩
  mul_assoc a b c := Context.ext (List.append_assoc a.left b.left c.left)
    (List.append_assoc c.right b.right a.right).symm
  one_mul a := Context.ext (List.nil_append a.left) (List.append_nil a.right)
  mul_one a := Context.ext (List.append_nil a.left) (List.nil_append a.right)

@[simp]
theorem one_left : (1 : Context V).left = [] := by rfl

@[simp]
theorem one_right : (1 : Context V).right = [] := by rfl

@[simp]
theorem mul_left (c₁ c₂ : Context V) : (c₁ * c₂).left = c₁.left ++ c₂.left := by rfl

@[simp]
theorem mul_right (c₁ c₂ : Context V) : (c₁ * c₂).right = c₂.right ++ c₁.right := by rfl

/-- Applying a context $(u, v)$ to a well-matched word $w$ yields $u w v \in \Sigma^\triangle$. -/
def apply (c : Context V) (w : WellMatchedWord V) : WellMatchedWord V :=
  ⟨c.left ++ w.val ++ c.right, c.wellMatched.insert_middle w.prop⟩

@[simp]
theorem apply_val (c : Context V) (w : WellMatchedWord V) :
    (c.apply w).val = c.left ++ w.val ++ c.right := by
  have _ := c.left; have _ := w.val; unfold apply; rfl

@[simp]
theorem one_apply (w : WellMatchedWord V) : (1 : Context V).apply w = w := by
  have _ : (1 : Context V).left = [] := rfl
  have _ := w.val
  ext; simp

@[simp]
theorem mul_apply (c₁ c₂ : Context V) (w : WellMatchedWord V) :
    (c₁ * c₂).apply w = c₁.apply (c₂.apply w) := by
  have _ := w.val
  ext; simp [List.append_assoc]

/-- Action of the context monoid $\mathrm{Con}(\Sigma)$ on $\Sigma^\triangle$. -/
instance instMulAction : MulAction (Context V) (WellMatchedWord V) where
  smul := apply
  one_smul := one_apply
  mul_smul := mul_apply

/-- The height change $\Delta(u)$ of the left half of a context $(u, v)$. -/
def delta (c : Context V) : ℤ := heightDelta V c.left

/-- Semantic unfolding of `Context.delta` as `heightDelta V c.left`. -/
theorem delta_eq (c : Context V) : c.delta = heightDelta V c.left := by
  have _ := c.left; unfold delta; rfl

@[simp]
theorem delta_one : (1 : Context V).delta = 0 := by
  have _ : (1 : Context V).left = [] := rfl
  unfold delta; simp

@[simp]
theorem delta_mul (c₁ c₂ : Context V) : (c₁ * c₂).delta = c₁.delta + c₂.delta := by
  simp [delta]

/-- For every context $(u, v)$, $\Delta(u) \ge 0$. -/
theorem delta_nonneg (c : Context V) : 0 ≤ c.delta :=
  c.wellMatched.prefix_heightDelta_nonneg c.left c.right rfl

/-- For every context $(u, v)$, $\Delta(v) = -\Delta(u)$. -/
theorem heightDelta_right (c : Context V) : heightDelta V c.right = -c.delta := by
  have h := c.wellMatched.heightDelta_eq_zero
  rw [heightDelta_append] at h
  unfold delta; omega

/-- If a context $(u, v)$ has $\Delta(u) > 0$, then both $u$ and $v$ are non-empty. -/
theorem lengths_pos_of_delta_pos {c : Context V} (h : 0 < c.delta) :
    0 < c.left.length ∧ 0 < c.right.length := by
  have h1 : (c.left.length : ℤ) ≥ c.delta := heightDelta_le_length V c.left
  have h2 : -(c.right.length : ℤ) ≤ -c.delta := by
    rw [← c.heightDelta_right]; exact neg_length_le_heightDelta V c.right
  omega

/-- Reversing a context $(u, v)$ yields a context $(v^R, u^R)$ over the dual alphabet. -/
def dual (c : Context V) : Context V.dual where
  left := c.right.reverse
  right := c.left.reverse
  wellMatched := by
    simpa [List.reverse_append] using c.wellMatched.reverse_dual

@[simp]
theorem dual_left (c : Context V) : c.dual.left = c.right.reverse := by
  have _ := c.right; unfold dual; rfl

@[simp]
theorem dual_right (c : Context V) : c.dual.right = c.left.reverse := by
  have _ := c.left; unfold dual; rfl

@[simp]
theorem dual_delta (c : Context V) : c.dual.delta = c.delta := by
  simp [dual, delta, heightDelta_right]

end Context

/-- The syntactic context congruence $\equiv_L$ on $\mathrm{Con}(\Sigma)$ induced by a language
$L \subseteq \Sigma^\triangle$: $\sigma \equiv_L \tau$ iff
$\forall \chi \in \mathrm{Con}(\Sigma), \forall w \in \Sigma^\triangle,
(\chi \circ \sigma) w \in L \leftrightarrow (\chi \circ \tau) w \in L$. -/
@[expose] def contextEquiv {α : Type*} (V : VPAlphabet α) (L : Language α) (σ τ : Context V) :
    Prop :=
  ∀ (χ : Context V) (w : WellMatchedWord V), ((χ * σ).apply w).val ∈ L ↔ ((χ * τ).apply w).val ∈ L

theorem contextEquiv_iff {α : Type*} {V : VPAlphabet α} {L : Language α} {σ τ : Context V} :
    contextEquiv V L σ τ ↔
      ∀ (χ : Context V) (w : WellMatchedWord V),
        ((χ * σ).apply w).val ∈ L ↔ ((χ * τ).apply w).val ∈ L := by rfl

/-- `contextEquiv Σ L` is an equivalence relation on `Context Σ`. -/
theorem contextEquiv_equivalence {α : Type*} (V : VPAlphabet α) (L : Language α) :
    Equivalence (contextEquiv V L) where
  refl _ _ _ := Iff.rfl
  symm h χ w := (h χ w).symm
  trans h1 h2 χ w := (h1 χ w).trans (h2 χ w)

/-- `contextEquiv Σ L` is compatible with left multiplication in `Context Σ`. -/
theorem contextEquiv_mul_left {α : Type*} {V : VPAlphabet α} {L : Language α}
    {σ τ : Context V} (h : contextEquiv V L σ τ) (χ : Context V) :
    contextEquiv V L (χ * σ) (χ * τ) := by
  intro χ' w
  simpa [mul_assoc] using h (χ' * χ) w

/-- `contextEquiv Σ L` is compatible with right multiplication in `Context Σ`. -/
theorem contextEquiv_mul_right {α : Type*} {V : VPAlphabet α} {L : Language α}
    {σ τ : Context V} (h : contextEquiv V L σ τ) (χ : Context V) :
    contextEquiv V L (σ * χ) (τ * χ) := by
  intro χ' w
  simpa [mul_assoc, Context.mul_apply] using h χ' (χ.apply w)

/-! ### Deterministic visibly pushdown automata (DVPA) -/

/-- A deterministic visibly pushdown automaton (DVPA) over visibly pushdown alphabet `Σ`,
state set `Q`, and stack alphabet `Γ`. -/
structure DVPA {α : Type*} (V : VPAlphabet α) (Q Γ : Type*) where
  /-- Initial state $q_0 \in Q$. -/
  q0 : Q
  /-- Accepting state predicate $F \subseteq Q$. -/
  final : Q → Bool
  /-- Bottom-of-stack symbol $\bot \in \Gamma$. -/
  bot : Γ
  /-- Transition function $\delta : Q \times \Sigma \times \Gamma \to Q \times \Gamma^*$. -/
  delta : Q → α → Γ → Q × List Γ
  /-- On call letters, $\delta(q, a, \gamma) = (p, \gamma' \gamma)$ with $\gamma' \ne \bot$. -/
  call_spec : ∀ q a γ, V.IsCall a → ∃ p γ', γ' ≠ bot ∧ delta q a γ = (p, [γ', γ])
  /-- On return letters, $\delta(q, a, \gamma) = (p, \varepsilon)$. -/
  ret_spec : ∀ q a γ, V.IsRet a → ∃ p, delta q a γ = (p, [])
  /-- On internal letters, $\delta(q, a, \gamma) = (p, \gamma)$. -/
  int_spec : ∀ q a γ, V.IsInt a → ∃ p, delta q a γ = (p, [γ])

namespace DVPA

variable {α Q Γ : Type*} {V : VPAlphabet α}

/-- Extended transition function $\widehat{\delta} : Q \times \Sigma^* \times \Gamma^* \to
Q \times \Gamma^*$. -/
def run (A : DVPA V Q Γ) : Q → List α → List Γ → Q × List Γ
  | q, [], β => (q, β)
  | q, _ :: _, [] => (q, [])
  | q, a :: w, γ :: β =>
    let res := A.delta q a γ
    A.run res.1 w (res.2 ++ β)

@[simp]
theorem run_nil (A : DVPA V Q Γ) (q : Q) (β : List Γ) : A.run q [] β = (q, β) := by
  have _ := A.delta; unfold run; rfl

@[simp]
theorem run_empty_stack (A : DVPA V Q Γ) (q : Q) (w : List α) : A.run q w [] = (q, []) := by
  have _ := A.delta
  cases w <;> unfold run <;> rfl

@[simp]
theorem run_cons_cons (A : DVPA V Q Γ) (q : Q) (a : α) (w : List α) (γ : Γ) (β : List Γ) :
    A.run q (a :: w) (γ :: β) = A.run (A.delta q a γ).1 w ((A.delta q a γ).2 ++ β) := by rfl

/-- Composition of DVPA runs along word concatenation. -/
theorem run_append (A : DVPA V Q Γ) (q : Q) (u v : List α) (β : List Γ) :
    A.run q (u ++ v) β =
      let res := A.run q u β
      A.run res.1 v res.2 := by
  induction u generalizing q β with
  | nil => simp
  | cons a u ih =>
    cases β with
    | nil => simp
    | cons γ β =>
      simp only [List.cons_append, run_cons_cons]
      exact ih (A.delta q a γ).1 ((A.delta q a γ).2 ++ β)

/-- The language accepted by a DVPA:
$L(A) = \{w \in \Sigma^* \mid \widehat{\delta}(q_0, w, \bot) \in F \times \{\bot\}\}$. -/
def language (A : DVPA V Q Γ) : Language α :=
  { w | A.final (A.run A.q0 w [A.bot]).1 = true ∧ (A.run A.q0 w [A.bot]).2 = [A.bot] }

@[simp]
theorem mem_language (A : DVPA V Q Γ) {w : List α} :
    w ∈ A.language ↔
      A.final (A.run A.q0 w [A.bot]).1 = true ∧ (A.run A.q0 w [A.bot]).2 = [A.bot] := by rfl

/-- Stack height invariance: if a run from non-empty stack `β` never empties the stack, the final
stack length equals `β.length + heightDelta Σ w` and every prefix has `β.length + Δ(p) ≥ 1`. -/
theorem run_nonempty_stack_spec (A : DVPA V Q Γ) (q : Q) (w : List α) (β : List Γ)
    (hβ : β ≠ []) (hfin : (A.run q w β).2 ≠ []) :
    ((A.run q w β).2.length : ℤ) = (β.length : ℤ) + heightDelta V w ∧
      ∀ p r, w = p ++ r → 1 ≤ (β.length : ℤ) + heightDelta V p := by
  induction w generalizing q β with
  | nil =>
    refine ⟨by simp, fun p r hpr => ?_⟩
    have hp : p = [] := (List.append_eq_nil_iff.mp hpr.symm).1
    have hpos : 0 < β.length := List.length_pos_of_ne_nil hβ
    simp [hp]; omega
  | cons a w ih =>
    cases β with
    | nil => exact absurd rfl hβ
    | cons γ β' =>
      rw [run_cons_cons] at hfin ⊢
      have hstack_ne : (A.delta q a γ).2 ++ β' ≠ [] := by
        intro hemp
        rw [hemp, run_empty_stack] at hfin
        exact hfin rfl
      have hstep : (((A.delta q a γ).2 ++ β').length : ℤ) =
          ((γ :: β').length : ℤ) + V.letterDelta a := by
        cases hka : V.kind a with
        | call =>
          obtain ⟨p, γ', _, hδ⟩ := A.call_spec q a γ hka
          rw [hδ, V.letterDelta_call hka]; simp
        | int =>
          obtain ⟨p, hδ⟩ := A.int_spec q a γ hka
          rw [hδ, V.letterDelta_int hka]; simp
        | ret =>
          obtain ⟨p, hδ⟩ := A.ret_spec q a γ hka
          rw [hδ, V.letterDelta_ret hka]; simp
      obtain ⟨hlen, hpref⟩ := ih (A.delta q a γ).1 ((A.delta q a γ).2 ++ β') hstack_ne hfin
      refine ⟨by rw [hlen, hstep, heightDelta_cons]; omega, ?_⟩
      intro p r hpr
      cases p with
      | nil => simp
      | cons x p' =>
        have ⟨hxa, hrest⟩ := List.cons.inj hpr
        subst hxa
        have h1 := hpref p' r hrest
        rw [hstep] at h1
        rw [heightDelta_cons]; omega

/-- Every word accepted by a DVPA is well-matched ($L(A) \subseteq \Sigma^\triangle$). -/
theorem mem_language_wellMatched (A : DVPA V Q Γ) {w : List α} (hw : w ∈ A.language) :
    WellMatched V w := by
  have hstack := hw.2
  have hne : (A.run A.q0 w [A.bot]).2 ≠ [] := by rw [hstack]; simp
  obtain ⟨hlen, hpref⟩ := A.run_nonempty_stack_spec A.q0 w [A.bot] (by simp) hne
  rw [hstack] at hlen
  simp only [List.length_singleton, Nat.cast_one] at hlen hpref
  rw [wellMatched_iff_heightDelta]
  refine ⟨by omega, fun p r hpr => ?_⟩
  have := hpref p r hpr
  omega

/-- Stack-locality on well-matched words: running a DVPA on a well-matched word `w` starting from
`γ :: β` ends in `(q', γ :: β)` where `q'` depends only on `(q, w, γ)` and is independent of `β`. -/
theorem run_wellMatched (A : DVPA V Q Γ) {w : List α} (hw : WellMatched V w) :
    ∀ (q : Q) (γ : Γ) (β : List Γ),
      A.run q w (γ :: β) = ((A.run q w [γ]).1, γ :: β) := by
  induction hw with
  | nil =>
    intro q γ β; simp
  | @int c hc =>
    intro q γ β
    obtain ⟨p, hδ⟩ := A.int_spec q c γ hc
    simp [hδ]
  | @wrap a b u ha hb hu ih =>
    intro q γ β
    obtain ⟨p, γ', _, hδa⟩ := A.call_spec q a γ ha
    have h1 : ([a] ++ u ++ [b]) = a :: (u ++ [b]) := by simp
    rw [h1, run_cons_cons, run_cons_cons, hδa]
    simp only [List.cons_append, List.nil_append]
    rw [run_append, run_append]
    rw [ih p γ' (γ :: β), ih p γ' [γ]]
    set q₁ := (A.run p u [γ']).1
    obtain ⟨p₂, hδb⟩ := A.ret_spec q₁ b γ' hb
    simp [hδb]
  | @append u v hu hv ih1 ih2 =>
    intro q γ β
    rw [run_append, run_append, ih1 q γ β, ih1 q γ []]
    exact ih2 (A.run q u [γ]).1 γ β

/-- Running a DVPA on a well-matched word from `[γ]` preserves the singleton stack `[γ]`. -/
theorem run_wellMatched_singleton (A : DVPA V Q Γ) {w : List α} (hw : WellMatched V w)
    (q : Q) (γ : Γ) : (A.run q w [γ]).2 = [γ] := by
  have := A.run_wellMatched hw q γ []
  exact congrArg Prod.snd this

end DVPA

/-- A language $L \subseteq \Sigma^*$ is a *visibly pushdown language* (VPL) if it is accepted by
some finite deterministic visibly pushdown automaton. -/
@[expose] def IsVPL {α : Type*} (V : VPAlphabet α) (L : Language α) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (A : DVPA V Q Γ), A.language = L

/-- Every visibly pushdown language consists of well-matched words. -/
theorem IsVPL.wellMatched {α : Type*} {V : VPAlphabet α} {L : Language α} (hL : IsVPL V L)
    {w : List α} (hw : w ∈ L) : WellMatched V w := by
  obtain ⟨_, _, _, _, _, _, A, rfl⟩ := hL
  exact A.mem_language_wellMatched hw

/-! ### Visibly counter automata ($m$-VCA) -/

/-- A visibly counter automaton with threshold $m$ ($m$-VCA) over a visibly pushdown alphabet
$\Sigma$: $A = (Q, \Sigma, q_0, F, \delta_0, \dots, \delta_m)$. -/
structure VCA {α : Type*} (V : VPAlphabet α) (m : ℕ) (Q : Type*) where
  /-- Initial state $q_0 \in Q$. -/
  q0 : Q
  /-- Accepting state predicate $F \subseteq Q$. -/
  final : Q → Bool
  /-- Threshold-indexed transition functions $\delta_0, \dots, \delta_m : Q \times \Sigma \to Q$. -/
  delta : Fin (m + 1) → Q → α → Q

namespace VCA

variable {α Q : Type*} {V : VPAlphabet α} {m : ℕ}

/-- Clamped counter index $\min(n, m) \in \mathrm{Fin}(m + 1)$. -/
@[expose] def clamp (m n : ℕ) : Fin (m + 1) :=
  ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩

/-- One-step configuration transition $(q, n) \xrightarrow{a}_A (q', n')$. -/
@[expose] def step (A : VCA V m Q) (q : Q) (n : ℕ) (a : α) : Option (Q × ℕ) :=
  let q' := A.delta (clamp m n) q a
  match V.kind a with
  | .call => some (q', n + 1)
  | .int => some (q', n)
  | .ret =>
    match n with
    | 0 => none
    | n' + 1 => some (q', n')

/-- Extended run of an $m$-VCA starting from configuration `(q, n)`. -/
@[expose] def run (A : VCA V m Q) : Q → ℕ → List α → Option (Q × ℕ)
  | q, n, [] => some (q, n)
  | q, n, a :: w =>
    match A.step q n a with
    | none => none
    | some (q', n') => A.run q' n' w

@[simp]
theorem run_nil (A : VCA V m Q) (q : Q) (n : ℕ) : A.run q n [] = some (q, n) := by
  have _ := A.delta; unfold run; rfl

@[simp]
theorem clamp_val (m n : ℕ) : (clamp m n).val = min n m := rfl

theorem step_call (A : VCA V m Q) (q : Q) (n : ℕ) {a : α} (ha : V.IsCall a) :
    A.step q n a = some (A.delta (clamp m n) q a, n + 1) := by
  have _ := A.delta; unfold step; rw [ha]

theorem step_int (A : VCA V m Q) (q : Q) (n : ℕ) {a : α} (ha : V.IsInt a) :
    A.step q n a = some (A.delta (clamp m n) q a, n) := by
  have _ := A.delta; unfold step; rw [ha]

theorem step_ret_zero (A : VCA V m Q) (q : Q) {a : α} (ha : V.IsRet a) :
    A.step q 0 a = none := by
  have _ := A.delta; unfold step; rw [ha]

theorem step_ret_succ (A : VCA V m Q) (q : Q) (n : ℕ) {a : α} (ha : V.IsRet a) :
    A.step q (n + 1) a = some (A.delta (clamp m (n + 1)) q a, n) := by
  have _ := A.delta; unfold step; rw [ha]

theorem run_cons (A : VCA V m Q) (q : Q) (n : ℕ) (a : α) (w : List α) :
    A.run q n (a :: w) = (A.step q n a).bind (fun p => A.run p.1 p.2 w) := by
  cases h : A.step q n a <;> simp [run, h]

/-- Composition of $m$-VCA runs along word concatenation. -/
theorem run_append (A : VCA V m Q) (q : Q) (n : ℕ) (u v : List α) :
    A.run q n (u ++ v) = (A.run q n u).bind (fun p => A.run p.1 p.2 v) := by
  induction u generalizing q n with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, run]
    cases h : A.step q n a with
    | none => simp
    | some p => exact ih p.1 p.2

/-- The language (of well-matched words) accepted by an $m$-VCA:
$L(A) = \{w \in \Sigma^\triangle \mid \exists q \in F,\; (q_0, 0) \xrightarrow{w}_A (q, 0)\}$. -/
def language (A : VCA V m Q) : Language α :=
  { w | WellMatched V w ∧ ∃ q : Q, A.final q = true ∧ A.run A.q0 0 w = some (q, 0) }

@[simp]
theorem mem_language (A : VCA V m Q) {w : List α} :
    w ∈ A.language ↔
      WellMatched V w ∧ ∃ q : Q, A.final q = true ∧ A.run A.q0 0 w = some (q, 0) := by rfl

end VCA

/-! ### Vertically visibly pushdown grammars -/

/-- A word lies in $(\Sigma_{\mathrm{int}}^* \Sigma_{\mathrm{call}} \Sigma_{\mathrm{int}}^*)^+$
iff it contains no return letters and at least one call letter. -/
@[expose] def IsPureCallWord {α : Type*} (V : VPAlphabet α) (u : List α) : Prop :=
  (∀ a ∈ u, ¬ V.IsRet a) ∧ ∃ a ∈ u, V.IsCall a

/-- A word lies in $(\Sigma_{\mathrm{int}}^* \Sigma_{\mathrm{ret}} \Sigma_{\mathrm{int}}^*)^+$
iff it contains no call letters and at least one return letter. -/
@[expose] def IsPureRetWord {α : Type*} (V : VPAlphabet α) (v : List α) : Prop :=
  (∀ b ∈ v, ¬ V.IsCall b) ∧ ∃ b ∈ v, V.IsRet b

/-- Pure-call words have strictly positive height delta. -/
theorem IsPureCallWord.heightDelta_pos {α : Type*} {V : VPAlphabet α} {u : List α}
    (hu : IsPureCallWord V u) : 0 < heightDelta V u := by
  rcases hu with ⟨hnoret, a0, ha0, hcall⟩
  induction u with
  | nil => simp at ha0
  | cons a u ih =>
    rw [heightDelta_cons]
    have hge0 : ∀ x ∈ a :: u, 0 ≤ V.letterDelta x := by
      intro x hx
      have hnr := hnoret x hx
      unfold VPAlphabet.letterDelta VPAlphabet.IsRet at *
      cases hx' : V.kind x <;> simp_all
    have hrest_nonneg : ∀ l : List α, (∀ x ∈ l, 0 ≤ V.letterDelta x) → 0 ≤ heightDelta V l := by
      intro l hl
      induction l with
      | nil => simp
      | cons x l ihl =>
        rw [heightDelta_cons]
        have hx := hl x (by simp)
        have hl' := ihl (fun y hy => hl y (by simp [hy]))
        omega
    rcases List.mem_cons.mp ha0 with rfl | hmem
    · rw [V.letterDelta_call hcall]
      have := hrest_nonneg u (fun y hy => hge0 y (by simp [hy]))
      omega
    · have ha_ge := hge0 a (by simp)
      have ih' := ih (fun y hy => hnoret y (by simp [hy])) hmem
      omega

/-- Pure-return words have strictly negative height delta. -/
theorem IsPureRetWord.heightDelta_neg {α : Type*} {V : VPAlphabet α} {v : List α}
    (hv : IsPureRetWord V v) : heightDelta V v < 0 := by
  have hcall : IsPureCallWord V.dual v.reverse := by
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [VPAlphabet.isRet_dual]
      exact hv.1 a (List.mem_reverse.mp ha)
    · obtain ⟨b, hb, hret⟩ := hv.2
      exact ⟨b, List.mem_reverse.mpr hb, V.isCall_dual.mpr hret⟩
  have hpos := hcall.heightDelta_pos
  rw [heightDelta_reverse_dual] at hpos
  omega

/-- A vertically visibly pushdown grammar over a visibly pushdown alphabet $\Sigma$:
a finite context-free grammar with $S \to \varepsilon$ and every other production of the form
$T \to u T' v$ where $u v \in \Sigma^\triangle$,
$u \in (\Sigma_{\mathrm{int}}^* \Sigma_{\mathrm{call}} \Sigma_{\mathrm{int}}^*)^+$, and
$v \in (\Sigma_{\mathrm{int}}^* \Sigma_{\mathrm{ret}} \Sigma_{\mathrm{int}}^*)^+$. -/
structure VertVPGrammar {α : Type*} (V : VPAlphabet α) where
  /-- The underlying context-free grammar. -/
  cfg : ContextFreeGrammar α
  /-- Finiteness of the nonterminal alphabet. -/
  ntFintype : Fintype cfg.NT
  /-- Decidable equality on nonterminals. -/
  ntDecidableEq : DecidableEq cfg.NT
  /-- The start symbol has the empty production $S \to \varepsilon$. -/
  initial_eps : ⟨cfg.initial, []⟩ ∈ cfg.rules
  /-- Every non-epsilon production has the vertical visibly pushdown form $T \to u T' v$. -/
  rules_spec : ∀ r ∈ cfg.rules,
    r = ⟨cfg.initial, []⟩ ∨
      ∃ (u v : List α) (T' : cfg.NT),
        r.output = u.map Symbol.terminal ++ [Symbol.nonterminal T'] ++ v.map Symbol.terminal ∧
        WellMatched V (u ++ v) ∧
        IsPureCallWord V u ∧
        IsPureRetWord V v

namespace VertVPGrammar

variable {α : Type*} {V : VPAlphabet α}

/-- The set of contexts $\mathcal{R}(G) = \{(u, v) \in \mathrm{Con}(\Sigma) \mid
S \Rightarrow_G^* u S v\}$ derived by a vertically visibly pushdown grammar. -/
@[expose] def contexts (G : VertVPGrammar V) : Set (Context V) :=
  { c | G.cfg.Derives [Symbol.nonterminal G.cfg.initial]
    (c.left.map Symbol.terminal ++ [Symbol.nonterminal G.cfg.initial] ++
      c.right.map Symbol.terminal) }

/-- The language $L(G)$ generated by a vertically visibly pushdown grammar. -/
@[expose] def language (G : VertVPGrammar V) : Language α :=
  G.cfg.language

/-- Helper: in a sentential form with a unique nonterminal surrounded by terminals, any split
around a nonterminal must isolate that exact nonterminal. -/
private theorem split_unique_nonterminal {α N : Type*} {v : List α} {T' T'' : N} :
    ∀ {p q : List (Symbol α N)} {u : List α},
      p ++ [Symbol.nonterminal T''] ++ q =
        u.map Symbol.terminal ++ [Symbol.nonterminal T'] ++ v.map Symbol.terminal →
      p = u.map Symbol.terminal ∧ T'' = T' ∧ q = v.map Symbol.terminal
  | [], q, [], h => by
    simp only [List.nil_append, List.map_nil, List.singleton_append, List.cons.injEq,
      Symbol.nonterminal.injEq] at h
    exact ⟨rfl, h.1, h.2⟩
  | [], q, a :: u, h => by simp at h
  | s :: p, q, [], h => by
    simp only [List.cons_append, List.map_nil, List.nil_append, List.cons.injEq] at h
    exfalso
    have hmem : Symbol.nonterminal T'' ∈ v.map Symbol.terminal := by
      rw [← h.2]; simp
    simp at hmem
  | s :: p, q, a :: u, h => by
    simp only [List.cons_append, List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    obtain ⟨hp, hT, hq⟩ := split_unique_nonterminal hrest
    exact ⟨by simp [hp], hT, hq⟩

/-- Sentential form invariant for vertically visibly pushdown grammars: every derivation from
a single nonterminal yields either a one-turn well-matched terminal string or a string of the form
`u T' v` with `u v` well-matched, `u` return-free, and `v` call-free. -/
theorem derives_invariant (G : VertVPGrammar V) {T : G.cfg.NT}
    {s : List (Symbol α G.cfg.NT)} (h : G.cfg.Derives [Symbol.nonterminal T] s) :
    (∃ w : List α, s = w.map Symbol.terminal ∧ IsOneTurn V w) ∨
      ∃ (u v : List α) (T' : G.cfg.NT),
        s = u.map Symbol.terminal ++ [Symbol.nonterminal T'] ++ v.map Symbol.terminal ∧
        WellMatched V (u ++ v) ∧
        (∀ a ∈ u, ¬ V.IsRet a) ∧
        (∀ b ∈ v, ¬ V.IsCall b) := by
  induction h with
  | refl =>
    right
    exact ⟨[], [], T, by simp, .nil, by simp, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨r, hr, hrw⟩ := hbc
    rw [ContextFreeRule.rewrites_iff] at hrw
    obtain ⟨p, q, hbpq, rfl⟩ := hrw
    rcases ih with ⟨w, hw, _⟩ | ⟨u, v, T', huv, hwm, hu, hv⟩
    · exfalso
      have hmem : Symbol.nonterminal r.input ∈ w.map Symbol.terminal := by
        rw [← hw, hbpq]; simp
      simp at hmem
    · obtain ⟨rfl, _, rfl⟩ := split_unique_nonterminal (hbpq.symm.trans huv)
      rcases G.rules_spec r hr with rfl | ⟨u', v', T'', hout, hwm', hu', hv'⟩
      · left
        refine ⟨u ++ v, by simp, hwm, u, v, rfl, hu, hv⟩
      · right
        refine ⟨u ++ u', v' ++ v, T'', by rw [hout]; simp [List.append_assoc],
          by simpa [List.append_assoc] using hwm.insert_middle hwm',
          fun a ha => (List.mem_append.mp ha).elim (hu a) (hu'.1 a),
          fun b hb => (List.mem_append.mp hb).elim (hv'.1 b) (hv b)⟩

/-- Remark `remark simple grammar` (Section 2.2): every language generated by a vertically
visibly pushdown grammar is one-turn (and in particular consists of well-matched words). -/
theorem isOneTurnLang (G : VertVPGrammar V) : IsOneTurnLang V G.language := by
  intro w hw
  rcases G.derives_invariant hw with ⟨w', hw', hot⟩ | ⟨u, v, T', huv, _, _, _⟩
  · have hweq : w = w' := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hw'
    exact hweq ▸ hot
  · exfalso
    have hmem : Symbol.nonterminal T' ∈ w.map Symbol.terminal := by
      rw [huv]; simp
    simp at hmem

end VertVPGrammar

/-! ### Semilinear sets -/

/-- Explicit representation of a linear subset $\vec{y} + \sum_{i=1}^k \mathbb{N} \vec{x}_i
\subseteq \mathbb{N}^d$. -/
structure LinearRep (d : ℕ) where
  /-- Base vector $\vec{y} \in \mathbb{N}^d$. -/
  base : Fin d → ℕ
  /-- Finite list of period vectors $\vec{x}_1, \dots, \vec{x}_k \in \mathbb{N}^d$. -/
  periods : List (Fin d → ℕ)

/-- Explicit representation of a semilinear subset of $\mathbb{N}^d$ as a finite list of
linear-set representations. -/
abbrev SemilinearRep (d : ℕ) := List (LinearRep d)

/-- Weighted sum $\sum_i c_i \vec{x}_i$ of period vectors in $\mathbb{N}^d$. -/
@[expose] def linearComb {d : ℕ} : List (Fin d → ℕ) → List ℕ → (Fin d → ℕ)
  | [], _ => fun _ => 0
  | _, [] => fun _ => 0
  | p :: ps, c :: cs => fun j => c * p j + linearComb ps cs j

@[simp] theorem linearComb_nil_left {d : ℕ} (cs : List ℕ) :
    linearComb (d := d) [] cs = fun _ => 0 := rfl
@[simp] theorem linearComb_nil_right {d : ℕ} (ps : List (Fin d → ℕ)) :
    linearComb ps [] = fun _ => 0 := by cases ps <;> rfl
@[simp] theorem linearComb_cons {d : ℕ} (p : Fin d → ℕ) (ps : List (Fin d → ℕ)) (c : ℕ)
    (cs : List ℕ) (j : Fin d) :
    linearComb (p :: ps) (c :: cs) j = c * p j + linearComb ps cs j := rfl

/-- The subset of $\mathbb{N}^d$ denoted by a `LinearRep d`. -/
@[expose] def LinearRep.toSet {d : ℕ} (L : LinearRep d) : Set (Fin d → ℕ) :=
  { v | ∃ cs : List ℕ, cs.length = L.periods.length ∧
      v = fun j => L.base j + linearComb L.periods cs j }

theorem mem_linearRep_toSet {d : ℕ} {L : LinearRep d} {v : Fin d → ℕ} :
    v ∈ L.toSet ↔ ∃ cs : List ℕ, cs.length = L.periods.length ∧
      v = fun j => L.base j + linearComb L.periods cs j := Iff.rfl

/-- The subset of $\mathbb{N}^d$ denoted by a `SemilinearRep d`. -/
@[expose] def SemilinearRep.toSet {d : ℕ} (S : SemilinearRep d) : Set (Fin d → ℕ) :=
  { v | ∃ L ∈ S, v ∈ L.toSet }

theorem mem_semilinearRep_toSet {d : ℕ} {S : SemilinearRep d} {v : Fin d → ℕ} :
    v ∈ S.toSet ↔ ∃ L ∈ S, v ∈ L.toSet := Iff.rfl

/-- A subset $X \subseteq \mathbb{N}^d$ is *linear* if it equals `L.toSet` for some
`LinearRep d`. -/
@[expose] def IsLinearSet {d : ℕ} (X : Set (Fin d → ℕ)) : Prop :=
  ∃ L : LinearRep d, L.toSet = X

/-- A subset $X \subseteq \mathbb{N}^d$ is *semilinear* if it is a finite union of linear sets. -/
@[expose] def IsSemilinearSet {d : ℕ} (X : Set (Fin d → ℕ)) : Prop :=
  ∃ S : SemilinearRep d, S.toSet = X

/-! ### (Weak) length-synchronicity, quasi-counterfreeness, and intermediate VPLs -/

/-- Definition `def synchronicity` (item 1): a set of contexts $\mathcal{R} \subseteq
\mathrm{Con}(\Sigma)$ is *length-synchronous* if $|u| / |v| = |u'| / |v'|$ (equivalently
$|u| \cdot |v'| = |u'| \cdot |v|$) for all $(u, v), (u', v') \in \mathcal{R}$ with
$\Delta(u), \Delta(u') > 0$. -/
@[expose] def IsLengthSynchronousSet {α : Type*} {V : VPAlphabet α} (R : Set (Context V)) : Prop :=
  ∀ c₁ ∈ R, ∀ c₂ ∈ R, 0 < c₁.delta → 0 < c₂.delta →
    c₁.left.length * c₂.right.length = c₂.left.length * c₁.right.length

/-- Equivalence of `IsLengthSynchronousSet` with the rational quotient formulation
$|u| / |v| = |u'| / |v'|$ in $\mathbb{Q}$. -/
theorem isLengthSynchronousSet_iff_rat {α : Type*} {V : VPAlphabet α} {R : Set (Context V)} :
    IsLengthSynchronousSet R ↔
      ∀ c₁ ∈ R, ∀ c₂ ∈ R, 0 < c₁.delta → 0 < c₂.delta →
        (c₁.left.length : ℚ) / (c₁.right.length : ℚ) =
        (c₂.left.length : ℚ) / (c₂.right.length : ℚ) := by
  constructor
  · intro h c₁ h1 c₂ h2 hd1 hd2
    have hv1 : (c₁.right.length : ℚ) ≠ 0 := by
      have := (c₁.lengths_pos_of_delta_pos hd1).2; positivity
    have hv2 : (c₂.right.length : ℚ) ≠ 0 := by
      have := (c₂.lengths_pos_of_delta_pos hd2).2; positivity
    rw [div_eq_div_iff hv1 hv2]
    exact_mod_cast h c₁ h1 c₂ h2 hd1 hd2
  · intro h c₁ h1 c₂ h2 hd1 hd2
    have hq := h c₁ h1 c₂ h2 hd1 hd2
    have hv1 : (c₁.right.length : ℚ) ≠ 0 := by
      have := (c₁.lengths_pos_of_delta_pos hd1).2; positivity
    have hv2 : (c₂.right.length : ℚ) ≠ 0 := by
      have := (c₂.lengths_pos_of_delta_pos hd2).2; positivity
    rw [div_eq_div_iff hv1 hv2] at hq
    exact_mod_cast hq

/-- Definition `def synchronicity` (item 2): a set of contexts $\mathcal{R} \subseteq
\mathrm{Con}(\Sigma)$ is *weakly length-synchronous* if for all $(u, v), (u', v') \in \mathcal{R}$
with $\Delta(u), \Delta(u') > 0$, $u = u' \implies |v| = |v'|$ and $v = v' \implies |u| = |u'|$. -/
@[expose] def IsWeaklyLengthSynchronousSet {α : Type*} {V : VPAlphabet α}
    (R : Set (Context V)) : Prop :=
  ∀ c₁ ∈ R, ∀ c₂ ∈ R, 0 < c₁.delta → 0 < c₂.delta →
    (c₁.left = c₂.left → c₁.right.length = c₂.right.length) ∧
    (c₁.right = c₂.right → c₁.left.length = c₂.left.length)

/-- Every length-synchronous set of contexts is weakly length-synchronous. -/
theorem IsLengthSynchronousSet.weakly {α : Type*} {V : VPAlphabet α} {R : Set (Context V)}
    (h : IsLengthSynchronousSet R) : IsWeaklyLengthSynchronousSet R := by
  intro c₁ h1 c₂ h2 hd1 hd2
  have heq := h c₁ h1 c₂ h2 hd1 hd2
  have ⟨hu1, hv1⟩ := c₁.lengths_pos_of_delta_pos hd1
  have ⟨hu2, hv2⟩ := c₂.lengths_pos_of_delta_pos hd2
  constructor
  · intro hleft
    rw [hleft] at heq
    have hmul : c₂.left.length * c₂.right.length = c₂.left.length * c₁.right.length := heq
    exact (Nat.mul_left_cancel hu2 hmul).symm
  · intro hright
    rw [hright] at heq
    exact Nat.mul_right_cancel hv2 heq

/-- Definition `def vertically`: a VPL $L \subseteq \Sigma^\triangle$ is *quasi-counterfree* if
for every context $\sigma = (u, v) \in \mathrm{Con}(\Sigma)$, either $\sigma^n \equiv_L
\sigma^{n+1}$ for some $n \in \mathbb{N}$, or no context $\tau \in \Sigma^{|u|} \times
\Sigma^{|v|} \cap \mathrm{Con}(\Sigma)$ satisfies $\tau \equiv_L \sigma^2$. -/
@[expose] def QuasiCounterfree {α : Type*} (V : VPAlphabet α) (L : Language α) : Prop :=
  ∀ σ : Context V,
    (∃ n : ℕ, contextEquiv V L (σ ^ n) (σ ^ (n + 1))) ∨
    ∀ τ : Context V, τ.left.length = σ.left.length → τ.right.length = σ.right.length →
      ¬ contextEquiv V L τ (σ * σ)

theorem quasiCounterfree_iff {α : Type*} {V : VPAlphabet α} {L : Language α} :
    QuasiCounterfree V L ↔
      ∀ σ : Context V,
        (∃ n : ℕ, contextEquiv V L (σ ^ n) (σ ^ (n + 1))) ∨
        ∀ τ : Context V, τ.left.length = σ.left.length → τ.right.length = σ.right.length →
          ¬ contextEquiv V L τ (σ * σ) := Iff.rfl

/-- Definition `def intermediate`: a VPL $L$ is *intermediate* if it is quasi-counterfree and
$L = L(G)$ for some vertically visibly pushdown grammar $G$ whose context set $\mathcal{R}(G)$
is weakly length-synchronous but not length-synchronous. -/
@[expose] def IntermediateVPL {α : Type*} (V : VPAlphabet α) (L : Language α) : Prop :=
  IsVPL V L ∧ QuasiCounterfree V L ∧
    ∃ G : VertVPGrammar V,
      G.language = L ∧
      IsWeaklyLengthSynchronousSet G.contexts ∧
      ¬ IsLengthSynchronousSet G.contexts

/-! ### Example `example SM`: the benchmark intermediate VPLs $\mathsf{SM}_{k,l}$ -/

/-- The four-letter visibly pushdown alphabet of $\mathsf{SM}_{k,l}$:
$\Sigma_{\mathrm{call}} = \{a\}$, $\Sigma_{\mathrm{int}} = \{c\}$,
$\Sigma_{\mathrm{ret}} = \{b_1, b_2\}$. -/
inductive SMAlphabet : Type
  /-- The call letter $a$. -/
  | a
  /-- The internal letter $c$. -/
  | c
  /-- The first return letter $b_1$. -/
  | b1
  /-- The second return letter $b_2$. -/
  | b2
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `SMAlphabet`. -/
instance instFintypeSMAlphabet : Fintype SMAlphabet where
  elems := {.a, .c, .b1, .b2}
  complete x := by cases x <;> simp

/-- The visibly pushdown alphabet structure on `SMAlphabet`. -/
@[expose] def smVPAlphabet : VPAlphabet SMAlphabet where
  kind
    | .a => .call
    | .c => .int
    | .b1 => .ret
    | .b2 => .ret

@[simp] theorem smVPAlphabet_kind_a : smVPAlphabet.kind .a = .call := rfl
@[simp] theorem smVPAlphabet_kind_c : smVPAlphabet.kind .c = .int := rfl
@[simp] theorem smVPAlphabet_kind_b1 : smVPAlphabet.kind .b1 = .ret := rfl
@[simp] theorem smVPAlphabet_kind_b2 : smVPAlphabet.kind .b2 = .ret := rfl

/-- The vertically visibly pushdown grammar
$S \to a c^{k-1} S b_1 \mid a c^{l-1} S b_2 \mid \varepsilon$ (intended for $k, l \ge 1$). -/
@[expose] def smGrammar (k l : ℕ) : VertVPGrammar smVPAlphabet where
  cfg := {
    NT := Unit
    initial := ()
    rules := {
      ⟨(), []⟩,
      ⟨(), (SMAlphabet.a :: List.replicate (k - 1) SMAlphabet.c).map Symbol.terminal ++
        [Symbol.nonterminal ()] ++ [Symbol.terminal SMAlphabet.b1]⟩,
      ⟨(), (SMAlphabet.a :: List.replicate (l - 1) SMAlphabet.c).map Symbol.terminal ++
        [Symbol.nonterminal ()] ++ [Symbol.terminal SMAlphabet.b2]⟩
    }
  }
  ntFintype := inferInstance
  ntDecidableEq := inferInstance
  initial_eps := by simp
  rules_spec := by
    intro r hr
    have hwm_rep : ∀ m : ℕ, WellMatched smVPAlphabet (List.replicate m SMAlphabet.c) := by
      intro m
      induction m with
      | zero => exact .nil
      | succ m ih =>
        rw [List.replicate_succ]
        exact .append (@WellMatched.int _ smVPAlphabet SMAlphabet.c rfl) ih
    have hmem_rep : ∀ m x, x ∈ List.replicate m SMAlphabet.c → x = SMAlphabet.c := by
      intro m x hx; exact (List.mem_replicate.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inl rfl
    · right
      refine ⟨SMAlphabet.a :: List.replicate (k - 1) SMAlphabet.c, [SMAlphabet.b1], (), rfl, ?_,
        ?_, ?_⟩
      · simpa using @WellMatched.wrap _ smVPAlphabet SMAlphabet.a SMAlphabet.b1 _
          rfl rfl (hwm_rep (k - 1))
      · refine ⟨fun x hx => ?_, SMAlphabet.a, by simp, rfl⟩
        rcases List.mem_cons.mp hx with rfl | h'
        · decide
        · rw [hmem_rep (k - 1) x h']; decide
      · exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide,
          SMAlphabet.b1, by simp, rfl⟩
    · right
      refine ⟨SMAlphabet.a :: List.replicate (l - 1) SMAlphabet.c, [SMAlphabet.b2], (), rfl, ?_,
        ?_, ?_⟩
      · simpa using @WellMatched.wrap _ smVPAlphabet SMAlphabet.a SMAlphabet.b2 _
          rfl rfl (hwm_rep (l - 1))
      · refine ⟨fun x hx => ?_, SMAlphabet.a, by simp, rfl⟩
        rcases List.mem_cons.mp hx with rfl | h'
        · decide
        · rw [hmem_rep (l - 1) x h']; decide
      · exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide,
          SMAlphabet.b2, by simp, rfl⟩

/-- The language $\mathsf{SM}_{k,l}$ generated by `smGrammar k l` (intended for $k, l \ge 1$). -/
@[expose] def smLang (k l : ℕ) : Language SMAlphabet :=
  (smGrammar k l).language

@[simp] theorem smGrammar_initial (k l : ℕ) : (smGrammar k l).cfg.initial = () := rfl

theorem smGrammar_mem_rules_iff (k l : ℕ) (r : ContextFreeRule SMAlphabet Unit) :
    r ∈ (smGrammar k l).cfg.rules ↔
      r = ⟨(), []⟩ ∨
      r = ⟨(), (SMAlphabet.a :: List.replicate (k - 1) SMAlphabet.c).map Symbol.terminal ++
        [Symbol.nonterminal ()] ++ [Symbol.terminal SMAlphabet.b1]⟩ ∨
      r = ⟨(), (SMAlphabet.a :: List.replicate (l - 1) SMAlphabet.c).map Symbol.terminal ++
        [Symbol.nonterminal ()] ++ [Symbol.terminal SMAlphabet.b2]⟩ :=
  Finset.mem_insert.trans
    (or_congr_right (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)))

end Papers.arxiv_2302_13116
