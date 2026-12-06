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

public import Papers.arxiv_2302_13116.ExtAlgebra
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Ext-Algebra Recognition, Syntactic Ext-Algebras, and DVPA Equivalence

This module continues Section 3 of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown
Languages"* (Göller & Grosshans, `arXiv:2302.13116`): sharp injectivity of `extFn` and
Proposition `ptn:Freeness_Ext-algebras` for `extMon` (with counterexamples for the unary internal
edge case and for omitting multiplication preservation), congruences and quotients
(Lemma `lem:Ext_algebras_congruence_quotient`), syntactic $\mathrm{Ext}$-algebras and language
recognition (Lemmas `lem:Division_and_recognisability`, `lem:Surjective_recognition`,
`lem:Factorization_surjective_recognition`, Proposition `prop:syntactic:recognizes`), and the
effective equivalence between DVPAs and finite $\mathrm{Ext}$-algebras (Theorem `thm:vpl:ext`).

## Main definitions

* `IsNonUnaryInternal`, `LeftZeroOne`, `unaryIntAlphabet`
* `ExtCongruence`, `ExtCongruence.quotient`, `SyntacticR`, `syntacticExtAlgebra`, `syntacticHom`
* `RecognizesVia`, `Recognizes`, `RecognizesExtMon`
* `DVPAFuncMonoid`, `dvpaExtAlgebra`, `dvpaExtHom`, `extAlgebraToDVPA`

## Main results

* `extFn_injective_iff`, `freeness_extMon`
* `freeness_false_unary_int`, `division_recognizes_false_unary_int`,
  `freeness_without_mul_axiom_nonunique`
* `ExtCongruence.quotHom_surjective`, `contextEquiv_iff_syntacticHom_eq`
* `Recognizes.of_divides`, `RecognizesVia.surjective_subExtAlgebra`,
  `RecognizesVia.iff_factors_syntactic`, `recognizes_iff_syntactic_divides`
* `isVPL_iff_recognizedByFiniteExtAlgebra`, `finite_syntacticR_of_isVPL`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Sharp injectivity of `extFn` and counterexamples on unary internal alphabets -/

/-- A visibly pushdown alphabet $\Sigma$ is *non-unary-internal* if it does not consist of a
single internal letter with no matching call-return pairs (equivalently, $\Sigma^\triangle$ is
not isomorphic to $(\mathbb{N}, +, 0)$). -/
def IsNonUnaryInternal {α : Type*} (V : VPAlphabet α) : Prop :=
  ¬ (∃ c : α, V.IsInt c ∧ (∀ x : α, V.IsInt x → x = c) ∧
    ((∀ a : α, ¬ V.IsCall a) ∨ (∀ b : α, ¬ V.IsRet b)))

/-- Helper: if $w s = s w$ for all $w \in \Sigma^\triangle$ with $s \ne \varepsilon$, then
$\Sigma$ is unary-internal. -/
private theorem not_isNonUnaryInternal_of_comm_all {α : Type*} {V : VPAlphabet α}
    {s : List α} (hs : s ≠ []) (hcomm : ∀ w : WellMatchedWord V, w.val ++ s = s ++ w.val)
    (hnonempty_wm : ∃ w : WellMatchedWord V, w.val ≠ []) :
    ¬ IsNonUnaryInternal V := by
  intro hnon
  -- Helper: if `x` commutes with `s` and `y` commutes with `s`, compare first letters
  have hfirst_eq : ∀ u v : List α, u ≠ [] → v ≠ [] →
      u ++ s = s ++ u → v ++ s = s ++ v → u.head? = v.head? := by
    intro u v hu hv hus hvs
    have hu_head : u.head? = s.head? := by
      have h1 := congrArg List.head? hus
      rw [List.head?_append_of_ne_nil _ hu, List.head?_append_of_ne_nil _ hs] at h1
      exact h1
    have hv_head : v.head? = s.head? := by
      have h1 := congrArg List.head? hvs
      rw [List.head?_append_of_ne_nil _ hv, List.head?_append_of_ne_nil _ hs] at h1
      exact h1
    exact hu_head.trans hv_head.symm
  -- No call-return pair can exist: `a b` and `a a b b` both commute with `s`, impossible!
  have hno_cr : (∀ a : α, ¬ V.IsCall a) ∨ (∀ b : α, ¬ V.IsRet b) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hboth
    have hab : WellMatched V [a, b] := by simpa using WellMatched.wrap ha hb .nil
    have hab_ne : ([a, b] : List α) ≠ [] := by simp
    have hcomm_ab : [a, b] ++ s = s ++ [a, b] := hcomm ⟨[a, b], hab⟩
    have haabb : WellMatched V [a, a, b, b] := by simpa using WellMatched.wrap ha hb hab
    have hcomm_aabb : [a, a, b, b] ++ s = s ++ [a, a, b, b] := hcomm ⟨[a, a, b, b], haabb⟩
    -- Check the 2nd letter of `s`: from `[a, b] ++ s = s ++ [a, b]` and `[a, a, b, b] ++ s = ...`
    cases s with
    | nil => exact hs rfl
    | cons x₁ s₁ =>
      cases s₁ with
      | nil =>
        have h1 := List.cons.inj hcomm_ab
        have h2 := List.cons.inj h1.2
        have hba : b = a := h2.1
        rw [hba] at hb
        rw [VPAlphabet.isCall_iff] at ha
        rw [VPAlphabet.isRet_iff] at hb
        rw [ha] at hb; cases hb
      | cons x₂ s₂ =>
        have h1 := List.cons.inj hcomm_ab
        have h2 := List.cons.inj h1.2
        have h3 := List.cons.inj hcomm_aabb
        have h4 := List.cons.inj h3.2
        have hba : b = a := h2.1.trans h4.1.symm
        rw [hba] at hb
        rw [VPAlphabet.isCall_iff] at ha
        rw [VPAlphabet.isRet_iff] at hb
        rw [ha] at hb; cases hb
  -- Since `w ≠ []` exists and there is no call-return pair, `w` starts with an internal letter `c`
  obtain ⟨w, hwne⟩ := hnonempty_wm
  cases hw_val : w.val with
  | nil => exact hwne hw_val
  | cons c rest =>
    have hc_int : V.IsInt c := by
      cases hkc : V.kind c with
      | int => exact hkc
      | ret =>
        have := w.prop.prefix_heightDelta_nonneg [c] rest (by rw [hw_val]; rfl)
        rw [heightDelta_singleton, V.letterDelta_ret hkc] at this; omega
      | call =>
        exfalso
        rcases hno_cr with hnocall | hnoret
        · exact hnocall c hkc
        · -- Every well-matched word starting with a call must contain a return!
          have htot := w.prop.heightDelta_eq_zero
          rw [hw_val, heightDelta_cons, V.letterDelta_call hkc] at htot
          have hneg : heightDelta V rest < 0 := by omega
          obtain ⟨b, _, hbret⟩ := exists_ret_of_heightDelta_neg hneg
          exact hnoret b hbret
    -- Every internal letter `x` must equal `c` because `[x]` and `[c]` both commute with `s`
    have hall : ∀ x : α, V.IsInt x → x = c := by
      intro x hx
      have hhead := hfirst_eq [x] [c] (by simp) (by simp) (hcomm ⟨[x], .int hx⟩)
        (hcomm ⟨[c], .int hc_int⟩)
      simpa using hhead
    exact hnon ⟨c, hc_int, hall, hno_cr⟩

/-- Sharp characterization of when $\mathrm{ext} : \mathrm{Con}(\Sigma) \to
\mathrm{ExtMon}(\Sigma^\triangle)$ is injective: iff $\Sigma$ is non-unary-internal. -/
theorem extFn_injective_iff {α : Type*} {V : VPAlphabet α} :
    Function.Injective (extFn (V := V)) ↔ IsNonUnaryInternal V := by
  constructor
  · intro hinj ⟨c, hc, hall, hno_cr⟩
    have hwm_all_c : ∀ w : List α, WellMatched V w → ∀ x ∈ w, x = c := by
      intro w hw x hx
      cases hkx : V.kind x with
      | int => exact hall x hkx
      | call =>
        exfalso
        rcases hno_cr with hnoc | hnor
        · exact hnoc x hkx
        · obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
          have h1 := hw.prefix_heightDelta_nonneg p (x :: q) rfl
          have htot := hw.heightDelta_eq_zero
          rw [heightDelta_append, heightDelta_cons, V.letterDelta_call hkx] at htot
          obtain ⟨b, _, hbret⟩ := exists_ret_of_heightDelta_neg (show heightDelta V q < 0 by omega)
          exact hnor b hbret
      | ret =>
        exfalso
        rcases hno_cr with hnoc | hnor
        · obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
          have h1 := hw.prefix_heightDelta_nonneg (p ++ [x]) q (by simp)
          rw [heightDelta_append, heightDelta_singleton, V.letterDelta_ret hkx] at h1
          have hpos : 0 < heightDelta V p := by omega
          obtain ⟨a, _, hacall⟩ := exists_call_of_heightDelta_pos hpos
          exact hnoc a hacall
        · exact hnor x hkx
    have heq_fn :
        extFn (Context.ofLeft ⟨[c], .int hc⟩) = extFn (Context.ofRight ⟨[c], .int hc⟩) := by
      funext w
      apply WellMatchedWord.ext
      rw [extFn_apply, extFn_apply, Context.apply_val, Context.apply_val]
      simp only [Context.ofLeft_left, Context.ofLeft_right, Context.ofRight_left,
        Context.ofRight_right, List.append_nil, List.nil_append, List.singleton_append]
      have hrep : w.val = List.replicate w.val.length c :=
        List.eq_replicate_iff.mpr ⟨rfl, hwm_all_c w.val w.prop⟩
      rw [hrep]
      exact (List.replicate_succ (a := c) (n := w.val.length)).symm.trans
        (List.replicate_succ' (a := c) (n := w.val.length))
    have hctx := hinj heq_fn
    have := congrArg Context.left hctx
    simp at this
  · intro hnon c₁ c₂ heq
    have hpt : ∀ w : WellMatchedWord V, c₁.left ++ w.val ++ c₁.right =
        c₂.left ++ w.val ++ c₂.right := fun w => by
      simpa [Context.apply_val] using congrArg WellMatchedWord.val (congrFun heq w)
    have h1 : c₁.left ++ c₁.right = c₂.left ++ c₂.right := by simpa using hpt 1
    by_cases hwm_triv : ∀ w : WellMatchedWord V, w.val = []
    · have hc1 : c₁.left ++ c₁.right = [] := hwm_triv ⟨c₁.left ++ c₁.right, c₁.wellMatched⟩
      have hc2 : c₂.left ++ c₂.right = [] := hwm_triv ⟨c₂.left ++ c₂.right, c₂.wellMatched⟩
      have ⟨hl1, hr1⟩ := List.append_eq_nil_iff.mp hc1
      have ⟨hl2, hr2⟩ := List.append_eq_nil_iff.mp hc2
      exact Context.ext (hl1.trans hl2.symm) (hr1.trans hr2.symm)
    · push Not at hwm_triv
      have hlen : c₁.left.length = c₂.left.length := by
        by_contra hne
        have hno_lt : ∀ d₁ d₂ : Context V,
            (∀ w : WellMatchedWord V,
              d₁.left ++ w.val ++ d₁.right = d₂.left ++ w.val ++ d₂.right) →
            d₁.left.length < d₂.left.length → False := by
          intro d₁ d₂ hd hlt
          have hbase : d₁.left ++ d₁.right = d₂.left ++ d₂.right := by simpa using hd 1
          rcases List.append_eq_append_iff.mp hbase with ⟨s, hs1, hs2⟩ | ⟨s, hs1, _⟩
          · have hsne : s ≠ [] := by
              intro h; rw [h, List.append_nil] at hs1; have := congrArg List.length hs1; omega
            have hcomm : ∀ w : WellMatchedWord V, w.val ++ s = s ++ w.val := by
              intro w
              have hw := hd w
              rw [hs1, hs2] at hw
              simp only [List.append_assoc] at hw
              have hw1 := List.append_cancel_left hw
              have hw2 : (w.val ++ s) ++ d₂.right = (s ++ w.val) ++ d₂.right := by
                simpa [List.append_assoc] using hw1
              exact List.append_cancel_right hw2
            exact not_isNonUnaryInternal_of_comm_all hsne hcomm hwm_triv hnon
          · have hlen := congrArg List.length hs1
            simp only [List.length_append] at hlen; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hno_lt c₁ c₂ hpt hlt
        · exact hno_lt c₂ c₁ (fun w => (hpt w).symm) hgt
      have ⟨hl, hr⟩ := List.append_inj h1 hlen
      exact Context.ext hl hr

/-- Sharp Proposition `ptn:Freeness_Ext-algebras` for
$(\Sigma^\triangle, \mathrm{ExtMon}(\Sigma^\triangle))$: under the exact condition
`IsNonUnaryInternal Σ`, every assignment on $\Sigma_{\mathrm{int}}$ and
$\Sigma_{\mathrm{call}} \times \Sigma_{\mathrm{ret}}$ extends uniquely to an
`ExtAlgHom (extMon Σ) E`. -/
theorem freeness_extMon {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (hnon : IsNonUnaryInternal V)
    (φ₀ : { c : α // V.IsInt c } → R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O) :
    ∃! f : ExtAlgHom (extMon V) E,
      (∀ c (hc : V.IsInt c), f.toFunR ⟨[c], .int hc⟩ = φ₀ ⟨c, hc⟩) ∧
      (∀ a b (ha : V.IsCall a) (hb : V.IsRet b),
        f.toFunO ⟨extFn (Context.ofCallRet ha hb), Context.ofCallRet ha hb, rfl⟩ =
          ψ₀ ⟨a, ha⟩ ⟨b, hb⟩) := by
  have hinj : Function.Injective (extFn (V := V)) := extFn_injective_iff.mpr hnon
  let f₀ := freeExtHomOfGenerators (E := E) φ₀ ψ₀
  -- Define `toFunO` on `(extMon Σ).O = range (extFnHom Σ)` via `Classical.choose`
  let invO : (extMon V).O → Context V := fun e => Classical.choose e.2
  have hinvO_spec : ∀ e : (extMon V).O, extFn (invO e) = e.1 :=
    fun e => Classical.choose_spec e.2
  have hinvO_ext : ∀ c : Context V, invO ⟨extFn c, c, rfl⟩ = c := fun c =>
    hinj (hinvO_spec ⟨extFn c, c, rfl⟩)
  let f : ExtAlgHom (extMon V) E := {
    toFunR := f₀.toFunR
    toFunO := {
      toFun := fun e => f₀.toFunO (invO e)
      map_one' := by
        have : invO 1 = 1 := hinj (by
          rw [hinvO_spec]; exact funext fun w => (Context.one_apply w).symm)
        rw [this, map_one]
      map_mul' := fun e₁ e₂ => by
        have : invO (e₁ * e₂) = invO e₁ * invO e₂ := hinj (by
          rw [hinvO_spec]
          change e₁.1 ∘ e₂.1 = extFn (invO e₁ * invO e₂)
          rw [← hinvO_spec e₁, ← hinvO_spec e₂]
          exact funext fun w => (Context.mul_apply _ _ w).symm)
        rw [this, map_mul]
    }
    map_apply := fun e w => by
      change (f₀.toFunO (invO e)).1 (f₀.toFunR w) = f₀.toFunR (e.1 w)
      rw [f₀.map_apply]
      congr 1
      exact congrFun (hinvO_spec e) w
    map_leftMul := fun w => by
      have : invO ((extMon V).leftMulElem w) = Context.ofLeft w := hinj (by
        rw [hinvO_spec]; exact funext fun x => (Context.ofLeft_apply w x).symm)
      change f₀.toFunO (invO ((extMon V).leftMulElem w)) = E.leftMulElem (f₀.toFunR w)
      rw [this, f₀.map_leftMul]
    map_rightMul := fun w => by
      have : invO ((extMon V).rightMulElem w) = Context.ofRight w := hinj (by
        rw [hinvO_spec]; exact funext fun x => (Context.ofRight_apply w x).symm)
      change f₀.toFunO (invO ((extMon V).rightMulElem w)) = E.rightMulElem (f₀.toFunR w)
      rw [this, f₀.map_rightMul]
  }
  refine ⟨f, ⟨fun c hc => freeExtHomOfGenerators_int φ₀ ψ₀ c hc, fun a b ha hb => ?_⟩, ?_⟩
  · change f₀.toFunO (invO ⟨extFn (Context.ofCallRet ha hb), Context.ofCallRet ha hb, rfl⟩) =
      ψ₀ ⟨a, ha⟩ ⟨b, hb⟩
    rw [hinvO_ext, freeExtHomOfGenerators_callRet]
  · rintro g ⟨hg_int, hg_cr⟩
    have hfg : FreeExtHom.ofExtAlgHom g = f₀ := freeExtHom_unique _ _
      (fun c hc => (hg_int c hc).trans (freeExtHomOfGenerators_int φ₀ ψ₀ c hc).symm)
      (fun a b ha hb => (hg_cr a b ha hb).trans
        (freeExtHomOfGenerators_callRet φ₀ ψ₀ a b ha hb).symm)
    have hR : g.toFunR = f.toFunR := congrArg FreeExtHom.toFunR hfg
    have hO : g.toFunO = f.toFunO := by
      ext e : 1
      rcases e with ⟨fn, c, rfl⟩
      have h1 : g.toFunO ((extFnHom V).mrangeRestrict c) = f₀.toFunO c :=
        congrArg (fun h => h.toFunO c) hfg
      change g.toFunO ((extFnHom V).mrangeRestrict c) = f₀.toFunO (invO ⟨extFn c, c, rfl⟩)
      rw [hinvO_ext]
      exact h1
    rcases g with ⟨gR, gO, _, _, _⟩
    dsimp only at hR hO
    subst hR; subst hO; rfl

/-- Three-element monoid $S = \{1, x, y\}$ (2-element left-zero semigroup with identity adjoined),
used to disprove naive freeness and division-recognizability for unary internal alphabets. -/
inductive LeftZeroOne : Type
  /-- Identity element $1$. -/
  | one
  /-- First left-zero element $x$. -/
  | x
  /-- Second left-zero element $y$. -/
  | y
  deriving DecidableEq, Repr

/-- Monoid structure on `LeftZeroOne`: `1 * z = z * 1 = z`, and `u * v = u` for `u, v ∈ {x, y}`. -/
instance instMonoidLeftZeroOne : Monoid LeftZeroOne where
  one := .one
  mul
    | .one, z => z
    | z, .one => z
    | .x, _ => .x
    | .y, _ => .y
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl

/-- Unary internal visibly pushdown alphabet $\Sigma = \Sigma_{\mathrm{int}} = \{()\}$. -/
@[expose] def unaryIntAlphabet : VPAlphabet Unit := ⟨fun _ => .int⟩

/-- Unary-internal counterexample to `ptn:Freeness_Ext-algebras` (`longversion.tex:1137`):
over the unary internal alphabet $\Sigma = \{c\}$ ($\Sigma_{\mathrm{call}} = \Sigma_{\mathrm{ret}}
= \emptyset$), no `ExtAlgHom (extMon Σ) (ExtAlgebra.full LeftZeroOne)` can send $c \mapsto x$,
because $\lambda_c = \rho_c$ in $\mathrm{ExtMon}(\Sigma^\triangle)$ forces $\lambda_x = \rho_x$,
contradicting $x \cdot y = x \ne y = y \cdot x$. -/
theorem freeness_false_unary_int :
    ¬ ∃ f : ExtAlgHom (extMon unaryIntAlphabet) (ExtAlgebra.full LeftZeroOne),
      f.toFunR ⟨[()], .int rfl⟩ = .x := by
  rintro ⟨f, hfx⟩
  have heq : (extMon unaryIntAlphabet).leftMulElem ⟨[()], .int rfl⟩ =
      (extMon unaryIntAlphabet).rightMulElem ⟨[()], .int rfl⟩ := by
    apply Subtype.ext
    funext w
    apply WellMatchedWord.ext
    change () :: w.val = w.val ++ [()]
    have hrep : w.val = List.replicate w.val.length () :=
      List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩
    rw [hrep]
    exact (List.replicate_succ (a := ()) (n := w.val.length)).symm.trans
      (List.replicate_succ' (a := ()) (n := w.val.length))
  have hmul : (ExtAlgebra.full LeftZeroOne).leftMulElem (f.toFunR ⟨[()], .int rfl⟩) =
      (ExtAlgebra.full LeftZeroOne).rightMulElem (f.toFunR ⟨[()], .int rfl⟩) := by
    rw [← f.map_leftMul, ← f.map_rightMul, heq]
  rw [hfx] at hmul
  have hy := congrArg (fun e : (ExtAlgebra.full LeftZeroOne).O => e.1 LeftZeroOne.y) hmul
  cases hy

/-- Unary-internal counterexample to `lem:Division_and_recognisability` (`longversion.tex:1619`)
and `prop:syntactic:recognizes` (`longversion.tex:1916`) for the literal function submonoid
$\mathrm{ExtMon}(\Sigma^\triangle)$ on $\Sigma = \Sigma_{\mathrm{int}} = \{()\}$:
the sub-$\mathrm{Ext}$-algebra $R = \{1, x\} \le S = \{1, x, y\}$ recognizes $\{()\}^+$ via
`ExtAlgHom (extMon unaryIntAlphabet)`, yet $(S, S^S)$ cannot recognize $\{()\}^+$. -/
theorem division_recognizes_false_unary_int :
    let K : SubExtAlgebra (ExtAlgebra.full LeftZeroOne) := {
      carrierR := {
        carrier := {LeftZeroOne.one, LeftZeroOne.x}
        one_mem' := Or.inl rfl
        mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [HMul.hMul, Mul.mul]
      }
      carrierO := {
        carrier := { e : (ExtAlgebra.full LeftZeroOne).O |
          ∀ r : LeftZeroOne, r = .one ∨ r = .x → e.1 r = .one ∨ e.1 r = .x }
        one_mem' := fun _ h => h
        mul_mem' := fun hf hg r hr => hf _ (hg r hr)
      }
      closed := fun _ he _ hr => he _ hr
      leftMul_mem := by
        rintro r (rfl | rfl)
        · exact ⟨⟨leftMul .one, trivial⟩, fun _ h => h, fun _ _ => rfl⟩
        · exact ⟨⟨leftMul .x, trivial⟩, fun _ h => by rcases h with rfl | rfl <;> right <;> rfl,
            fun _ _ => rfl⟩
      rightMul_mem := by
        rintro r (rfl | rfl)
        · exact ⟨⟨rightMul .one, trivial⟩,
            fun z hz => by rcases hz with rfl | rfl <;> simp [HMul.hMul, Mul.mul],
            fun _ _ => rfl⟩
        · exact ⟨⟨rightMul .x, trivial⟩, fun _ h => by rcases h with rfl | rfl <;> right <;> rfl,
            fun _ _ => rfl⟩
    }
    let L : Language Unit := { w | w ≠ [] }
    (∃ (f : ExtAlgHom (extMon unaryIntAlphabet) K.toExtAlgebra) (F : Set K.carrierR),
      ∀ w : WellMatchedWord unaryIntAlphabet, w.val ∈ L ↔ f.toFunR w ∈ F) ∧
    ¬ (∃ (f : ExtAlgHom (extMon unaryIntAlphabet) (ExtAlgebra.full LeftZeroOne))
        (F : Set LeftZeroOne),
      ∀ w : WellMatchedWord unaryIntAlphabet, w.val ∈ L ↔ f.toFunR w ∈ F) := by
  intro K L
  constructor
  · -- Construct the morphism into `K.toExtAlgebra` (commutative 2-element monoid)
    let xK : K.carrierR := ⟨.x, Or.inr rfl⟩
    have hxK_mul : ∀ r : K.carrierR, xK * r = xK ∧ r * xK = xK := by
      rintro ⟨r, rfl | rfl⟩ <;> constructor <;> rfl
    let φ : WellMatchedWord unaryIntAlphabet →* K.carrierR := {
      toFun := fun w => if w.val = [] then 1 else xK
      map_one' := rfl
      map_mul' := fun u v => by
        by_cases hu : u.val = [] <;> by_cases hv : v.val = [] <;>
          simp [hu, hv, hxK_mul]
    }
    have hval1 : ∀ d : Context unaryIntAlphabet,
        ((extFnHom unaryIntAlphabet d) 1).val = d.left ++ d.right := fun d => by
      rw [show (extFnHom unaryIntAlphabet d) 1 = d.apply 1 from rfl,
        Context.apply_val, WellMatchedWord.one_val, List.append_nil]
    have hval2 : ∀ d₁ d₂ : Context unaryIntAlphabet,
        ((extFnHom unaryIntAlphabet d₁) ((extFnHom unaryIntAlphabet d₂) 1)).val =
          d₁.left ++ d₂.left ++ d₂.right ++ d₁.right := fun d₁ d₂ => by
      rw [show (extFnHom unaryIntAlphabet d₁) ((extFnHom unaryIntAlphabet d₂) 1) =
        d₁.apply (d₂.apply 1) from rfl, Context.apply_val, Context.apply_val,
        WellMatchedWord.one_val, List.append_nil]
      simp [List.append_assoc]
    let ψ : (extMon unaryIntAlphabet).O →* K.toExtAlgebra.O := {
      toFun := fun e => K.toExtAlgebra.leftMulElem (φ (e.1 1))
      map_one' := by
        have h1 : ((1 : (extMon unaryIntAlphabet).O).1 1).val = [] := rfl
        change K.toExtAlgebra.leftMulElem (if ((1 : (extMon unaryIntAlphabet).O).1 1).val = []
          then 1 else xK) = 1
        rw [h1]; simp
      map_mul' := fun e₁ e₂ => by
        rcases e₁ with ⟨fn₁, c₁, rfl⟩
        rcases e₂ with ⟨fn₂, c₂, rfl⟩
        have hcomp : φ ((extFnHom unaryIntAlphabet c₁) ((extFnHom unaryIntAlphabet c₂) 1)) =
            φ (extFnHom unaryIntAlphabet c₁ 1) * φ (extFnHom unaryIntAlphabet c₂ 1) := by
          change (if ((extFnHom unaryIntAlphabet c₁) ((extFnHom unaryIntAlphabet c₂) 1)).val = []
            then 1 else xK) =
            (if ((extFnHom unaryIntAlphabet c₁) 1).val = [] then 1 else xK) *
            (if ((extFnHom unaryIntAlphabet c₂) 1).val = [] then 1 else xK)
          rw [hval2, hval1, hval1]
          by_cases h1l : c₁.left = [] <;> by_cases h1r : c₁.right = [] <;>
            by_cases h2l : c₂.left = [] <;> by_cases h2r : c₂.right = [] <;>
            simp [h1l, h1r, h2l, h2r, hxK_mul]
        change K.toExtAlgebra.leftMulElem
            (φ ((extFnHom unaryIntAlphabet c₁) ((extFnHom unaryIntAlphabet c₂) 1))) =
          K.toExtAlgebra.leftMulElem (φ (extFnHom unaryIntAlphabet c₁ 1)) *
          K.toExtAlgebra.leftMulElem (φ (extFnHom unaryIntAlphabet c₂ 1))
        rw [hcomp, K.toExtAlgebra.leftMulElem_mul]
    }
    let f : ExtAlgHom (extMon unaryIntAlphabet) K.toExtAlgebra := {
      toFunR := φ
      toFunO := ψ
      map_apply := fun e w => by
        rcases e with ⟨_, c, rfl⟩
        change (if ((extFnHom unaryIntAlphabet c) 1).val = [] then 1 else xK) *
          (if w.val = [] then 1 else xK) =
          (if (c.apply w).val = [] then 1 else xK)
        rw [hval1, Context.apply_val]
        by_cases h1l : c.left = [] <;> by_cases h1r : c.right = [] <;>
          by_cases hw : w.val = [] <;> simp [h1l, h1r, hw, hxK_mul]
      map_leftMul := fun w => by
        change K.toExtAlgebra.leftMulElem (φ (w * 1)) = K.toExtAlgebra.leftMulElem (φ w)
        simp
      map_rightMul := fun w => by
        change K.toExtAlgebra.leftMulElem (φ (1 * w)) = K.toExtAlgebra.rightMulElem (φ w)
        rw [one_mul]
        apply Subtype.ext
        funext r
        rcases r with ⟨r, rfl | rfl⟩ <;> by_cases hw : w.val = []
        · simp [φ, hw, xK]
        · simp only [φ, hw, ↓reduceIte, ExtAlgebra.leftMulElem_apply,
            ExtAlgebra.rightMulElem_apply, MonoidHom.coe_mk, OneHom.coe_mk, xK]
          exact Subtype.ext rfl
        · simp [φ, hw, xK]
        · simp [φ, hw, xK]
    }
    refine ⟨f, {xK}, fun w => ?_⟩
    change w.val ≠ [] ↔ (if w.val = [] then (1 : K.carrierR) else xK) = xK
    by_cases hw : w.val = []
    · simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte, false_iff]
      intro h; have := congrArg Subtype.val h; cases this
    · simp [hw]
  · rintro ⟨f, F, hF⟩
    have heq : (extMon unaryIntAlphabet).leftMulElem ⟨[()], .int rfl⟩ =
        (extMon unaryIntAlphabet).rightMulElem ⟨[()], .int rfl⟩ := by
      apply Subtype.ext
      funext w
      apply WellMatchedWord.ext
      change () :: w.val = w.val ++ [()]
      have hrep : w.val = List.replicate w.val.length () :=
        List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩
      rw [hrep]
      exact (List.replicate_succ (a := ()) (n := w.val.length)).symm.trans
        (List.replicate_succ' (a := ()) (n := w.val.length))
    have hmul : (ExtAlgebra.full LeftZeroOne).leftMulElem (f.toFunR ⟨[()], .int rfl⟩) =
        (ExtAlgebra.full LeftZeroOne).rightMulElem (f.toFunR ⟨[()], .int rfl⟩) := by
      rw [← f.map_leftMul, ← f.map_rightMul, heq]
    have hfc1 : f.toFunR ⟨[()], .int rfl⟩ = .one := by
      cases hval : f.toFunR ⟨[()], .int rfl⟩ with
      | one => rfl
      | x =>
        rw [hval] at hmul
        have hy := congrArg (fun e : (ExtAlgebra.full LeftZeroOne).O => e.1 LeftZeroOne.y) hmul
        cases hy
      | y =>
        rw [hval] at hmul
        have hx := congrArg (fun e : (ExtAlgebra.full LeftZeroOne).O => e.1 LeftZeroOne.x) hmul
        cases hx
    have h1 := (hF ⟨[], .nil⟩).mpr
    have h2 : f.toFunR ⟨[()], .int rfl⟩ ∈ F :=
      (hF ⟨[()], .int rfl⟩).mp (List.cons_ne_nil () [])
    have h3 : (1 : LeftZeroOne) ∈ F := by
      change LeftZeroOne.one ∈ F
      rwa [← hfc1]
    have h4 : f.toFunR ⟨[], .nil⟩ ∈ F := by
      have : (⟨[], .nil⟩ : WellMatchedWord unaryIntAlphabet) = 1 := rfl
      rwa [this, map_one]
    exact h1 h4 rfl

/-- Remark (Section 3.2, `longversion.tex:1334`): omitting the left/right multiplication
preservation axiom from `ExtAlgHom` destroys uniqueness in `ptn:Freeness_Ext-algebras`.
Constructed over $\Gamma = (\{a\}, \emptyset, \{b\})$ and the 2-element meet-semilattice `Bool`
with `O = {id, const false, const true}`. -/
theorem freeness_without_mul_axiom_nonunique :
    let V : VPAlphabet Bool := ⟨fun b => if b then .call else .ret⟩
    let R := Bool -- monoid under `&&` (`1 = true`, `0 = false`)
    let instM : Monoid R := {
      one := true
      mul := and
      mul_assoc := Bool.and_assoc
      one_mul := Bool.true_and
      mul_one := Bool.and_true
    }
    let E : ExtAlgebra R := {
      O := {
        carrier := { id, fun _ => false, fun _ => true }
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro f g (rfl | rfl | rfl) (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
      }
      leftMul_mem := by
        rintro (_ | _)
        · exact Or.inr (Or.inl (by funext x; cases x <;> rfl))
        · exact Or.inl (by funext x; cases x <;> rfl)
      rightMul_mem := by
        rintro (_ | _)
        · exact Or.inr (Or.inl (by funext x; cases x <;> rfl))
        · exact Or.inl (by funext x; cases x <;> rfl)
    }
    ∃ (φ : WellMatchedWord V →* R) (ψ₁ ψ₂ : Context V →* E.O),
      ψ₁ ≠ ψ₂ ∧
      (∀ c w, (ψ₁ c).1 (φ w) = φ (c.apply w)) ∧
      (∀ c w, (ψ₂ c).1 (φ w) = φ (c.apply w)) ∧
      ψ₁ (Context.ofCallRet (V := V) (a := true) (b := false) rfl rfl) = 1 ∧
      ψ₂ (Context.ofCallRet (V := V) (a := true) (b := false) rfl rfl) = 1 := by
  intro V R instM E
  let φ : WellMatchedWord V →* R :=
    { toFun := fun _ => true, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let cTrue : E.O := ⟨fun _ => true, Or.inr (Or.inr rfl)⟩
  let ψ₁ : Context V →* E.O :=
    { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let isPureAB : Context V → Prop := fun c =>
    (∀ x ∈ c.left, x = true) ∧ (∀ y ∈ c.right, y = false)
  let _ : DecidablePred isPureAB := fun c => inferInstanceAs (Decidable (_ ∧ _))
  let ψ₂ : Context V →* E.O := {
    toFun := fun c => if isPureAB c then 1 else cTrue
    map_one' := by simp [isPureAB]
    map_mul' := fun c₁ c₂ => by
      by_cases h1 : isPureAB c₁ <;> by_cases h2 : isPureAB c₂
      · have h12 : isPureAB (c₁ * c₂) := by
          refine ⟨fun x hx => ?_, fun y hy => ?_⟩
          · exact (List.mem_append.mp hx).elim (h1.1 x) (h2.1 x)
          · exact (List.mem_append.mp hy).elim (h2.2 y) (h1.2 y)
        simp [h1, h2, h12]
      · have h12 : ¬ isPureAB (c₁ * c₂) := by
          intro h; apply h2
          exact ⟨fun x hx => h.1 x (List.mem_append_right _ hx),
            fun y hy => h.2 y (List.mem_append_left _ hy)⟩
        simp [h1, h2, h12]
      · have h12 : ¬ isPureAB (c₁ * c₂) := by
          intro h; apply h1
          exact ⟨fun x hx => h.1 x (List.mem_append_left _ hx),
            fun y hy => h.2 y (List.mem_append_right _ hy)⟩
        simp [h1, h2, h12]
      · have h12 : ¬ isPureAB (c₁ * c₂) := by
          intro h; apply h1
          exact ⟨fun x hx => h.1 x (List.mem_append_left _ hx),
            fun y hy => h.2 y (List.mem_append_right _ hy)⟩
        simp only [h1, h2, h12, ↓reduceIte]
        exact Subtype.ext (funext fun _ => rfl)
  }
  refine ⟨φ, ψ₁, ψ₂, ?_, fun _ _ => rfl, ?_, rfl, ?_⟩
  · intro heq
    let c₀ : Context V := Context.ofLeft ⟨[true, false], by
      simpa using @WellMatched.wrap _ V true false [] rfl rfl .nil⟩
    have h0 := congrArg (fun f => (f c₀).1 false) heq
    have hnot : ¬ isPureAB c₀ := by
      intro h; exact Bool.false_ne_true (h.1 false (by simp [c₀]))
    simp only [ψ₁, ψ₂, MonoidHom.coe_mk, OneHom.coe_mk, hnot, ↓reduceIte, cTrue] at h0
    cases h0
  · intro c w
    by_cases h : isPureAB c
    · simp only [ψ₂, MonoidHom.coe_mk, OneHom.coe_mk, h, ↓reduceIte, φ]; rfl
    · simp only [ψ₂, MonoidHom.coe_mk, OneHom.coe_mk, h, ↓reduceIte, φ, cTrue]
  · have ha : V.IsCall true := rfl
    have hb : V.IsRet false := rfl
    have hp : isPureAB (Context.ofCallRet ha hb) := by
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · rw [Context.ofCallRet_left] at hx; simpa using hx
      · rw [Context.ofCallRet_right] at hy; simpa using hy
    change (if isPureAB (Context.ofCallRet ha hb) then (1 : E.O) else cTrue) = 1
    simp [hp]

/-! ### Congruences, quotients, and syntactic Ext-algebra -/

/-- Predicate stating that a `Setoid R` is an $\mathrm{Ext}$-congruence on $(R, O)$: every $e \in O$
preserves the equivalence relation ($x \sim y \implies e(x) \sim e(y)$). -/
@[expose] def ExtCongruence {R : Type*} [Monoid R] (E : ExtAlgebra R) (s : Setoid R) : Prop :=
  ∀ (e : E.O) {x y : R}, s.r x y → s.r (e.1 x) (e.1 y)

namespace ExtCongruence

variable {R : Type*} [Monoid R] {E : ExtAlgebra R} {s : Setoid R}

/-- Congruence compatibility with monoid multiplication on $R$. -/
theorem mul_compat (c : ExtCongruence E s) {x₁ x₂ y₁ y₂ : R} (hx : s.r x₁ x₂) (hy : s.r y₁ y₂) :
    s.r (x₁ * y₁) (x₂ * y₂) :=
  s.iseqv.trans (c (E.rightMulElem y₁) hx) (c (E.leftMulElem x₂) hy)

/-- The quotient carrier type $R / {\sim}$. -/
@[expose] def QuotType (_c : ExtCongruence E s) := Quotient s

/-- The quotient monoid structure on $R / {\sim}$. -/
instance instMonoidQuotType (c : ExtCongruence E s) : Monoid c.QuotType where
  one := Quotient.mk s 1
  mul := Quotient.lift₂ (fun x y => Quotient.mk s (x * y))
    (fun _ _ _ _ hx hy => Quotient.sound (c.mul_compat hx hy))
  mul_assoc a b d := Quotient.inductionOn₃ a b d (fun x y z =>
    congrArg (Quotient.mk s) (mul_assoc x y z))
  one_mul a := Quotient.inductionOn a (fun x =>
    congrArg (Quotient.mk s) (one_mul x))
  mul_one a := Quotient.inductionOn a (fun x =>
    congrArg (Quotient.mk s) (mul_one x))

/-- Lift an operator $e \in O$ to an endomorphism of $R / {\sim}$. -/
def liftOp (c : ExtCongruence E s) (e : E.O) : Function.End c.QuotType :=
  Quotient.lift (fun x => Quotient.mk s (e.1 x))
    (fun _ _ hxy => Quotient.sound (c e hxy))

/-- Lemma `lem:Ext_algebras_congruence_quotient` (structure): the quotient $\mathrm{Ext}$-algebra
$(R, O) / {\sim} = (R / {\sim}, O')$. -/
def quotient (c : ExtCongruence E s) : ExtAlgebra c.QuotType where
  O := {
    carrier := { e' | ∃ e : E.O, c.liftOp e = e' }
    one_mem' := ⟨1, by funext q; exact Quotient.inductionOn q (fun _ => rfl)⟩
    mul_mem' := by
      rintro f₁ f₂ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
      exact ⟨e₁ * e₂, by funext q; exact Quotient.inductionOn q (fun _ => rfl)⟩
  }
  leftMul_mem q := Quotient.inductionOn q fun r =>
    ⟨E.leftMulElem r, by funext q'; exact Quotient.inductionOn q' (fun _ => rfl)⟩
  rightMul_mem q := Quotient.inductionOn q fun r =>
    ⟨E.rightMulElem r, by funext q'; exact Quotient.inductionOn q' (fun _ => rfl)⟩

/-- Lemma `lem:Ext_algebras_congruence_quotient` (morphism): the canonical quotient morphism
$(R, O) \to (R, O) / {\sim}$. -/
def quotHom (c : ExtCongruence E s) : ExtAlgHom E c.quotient where
  toFunR := {
    toFun := Quotient.mk s
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  toFunO := {
    toFun := fun e => ⟨c.liftOp e, ⟨e, rfl⟩⟩
    map_one' := Subtype.ext (funext fun q => Quotient.inductionOn q fun _ => rfl)
    map_mul' := fun _ _ => Subtype.ext (funext fun q => Quotient.inductionOn q fun _ => rfl)
  }
  map_apply _ _ := rfl
  map_leftMul _ := Subtype.ext (funext fun q => Quotient.inductionOn q fun _ => rfl)
  map_rightMul _ := Subtype.ext (funext fun q => Quotient.inductionOn q fun _ => rfl)

/-- Lemma `lem:Ext_algebras_congruence_quotient` (surjectivity): `quotHom` is surjective on both
components. -/
theorem quotHom_surjective (c : ExtCongruence E s) : c.quotHom.Surjective :=
  ⟨Quotient.exists_rep, fun ⟨_, e, he⟩ => ⟨e, Subtype.ext he⟩⟩

end ExtCongruence

/-- The syntactic `Setoid` $\sim_L$ on $\Sigma^\triangle$ for a language
$L \subseteq \Sigma^\triangle$: $u \sim_L v \iff \forall c \in \mathrm{Con}(\Sigma),\;
c \cdot u \in L \leftrightarrow c \cdot v \in L$. -/
@[expose] def syntacticSetoid {α : Type*} (V : VPAlphabet α) (L : Language α) :
    Setoid (WellMatchedWord V) where
  r u v := ∀ c : Context V, (c.apply u).val ∈ L ↔ (c.apply v).val ∈ L
  iseqv := {
    refl := fun _ _ => Iff.rfl
    symm := fun h c => (h c).symm
    trans := fun h1 h2 c => (h1 c).trans (h2 c)
  }

/-- Definition `def syntactic`: the syntactic relation $\sim_L$ is an `ExtCongruence` on
`extMon V`. -/
theorem syntacticCongruence {α : Type*} (V : VPAlphabet α) (L : Language α) :
    ExtCongruence (extMon V) (syntacticSetoid V L) := by
  rintro ⟨_, c₀, rfl⟩ x y hxy c
  have h1 : (c.apply ((extFnHom V c₀) x)).val = ((c * c₀).apply x).val :=
    congrArg WellMatchedWord.val (Context.mul_apply c c₀ x).symm
  have h2 : (c.apply ((extFnHom V c₀) y)).val = ((c * c₀).apply y).val :=
    congrArg WellMatchedWord.val (Context.mul_apply c c₀ y).symm
  rw [h1, h2]
  exact hxy (c * c₀)

/-- The syntactic monoid carrier $R_L = \Sigma^\triangle / {\sim_L}$. -/
abbrev SyntacticR {α : Type*} (V : VPAlphabet α) (L : Language α) :=
  (syntacticCongruence V L).QuotType

/-- The syntactic $\mathrm{Ext}$-algebra $(R_L, O_L)$ of $L \subseteq \Sigma^\triangle$. -/
def syntacticExtAlgebra {α : Type*} (V : VPAlphabet α) (L : Language α) :
    ExtAlgebra (SyntacticR V L) :=
  (syntacticCongruence V L).quotient

/-- The syntactic morphism $(\varphi_L, \psi_L) : (\Sigma^\triangle, \mathrm{Con}(\Sigma)) \to
(R_L, O_L)$ as a `FreeExtHom`. -/
def syntacticHom {α : Type*} (V : VPAlphabet α) (L : Language α) :
    FreeExtHom V (syntacticExtAlgebra V L) :=
  FreeExtHom.ofExtAlgHom (syntacticCongruence V L).quotHom

/-- The syntactic morphism $(\varphi_L, \psi_L)$ is surjective on both $R_L$ and $O_L$. -/
theorem syntacticHom_surjective {α : Type*} (V : VPAlphabet α) (L : Language α) :
    (syntacticHom V L).Surjective := by
  refine ⟨Quotient.exists_rep, ?_⟩
  rintro ⟨fn, ⟨_, c, rfl⟩, rfl⟩
  exact ⟨c, rfl⟩

/-- The syntactic context congruence $\equiv_L$ coincides with the kernel of $\psi_L$:
$\sigma \equiv_L \tau \iff \psi_L(\sigma) = \psi_L(\tau)$. -/
theorem contextEquiv_iff_syntacticHom_eq {α : Type*} {V : VPAlphabet α} {L : Language α}
    {σ τ : Context V} :
    contextEquiv V L σ τ ↔ (syntacticHom V L).toFunO σ = (syntacticHom V L).toFunO τ := by
  constructor
  · intro h
    apply Subtype.ext
    funext q
    refine Quotient.inductionOn q fun w => Quotient.sound ?_
    intro χ
    change (χ.apply (σ.apply w)).val ∈ L ↔ (χ.apply (τ.apply w)).val ∈ L
    simpa only [Context.mul_apply] using h χ w
  · intro h χ w
    have hq := congrArg (fun e : (syntacticExtAlgebra V L).O =>
      e.1 (Quotient.mk (syntacticSetoid V L) w)) h
    have hrel := Quotient.exact hq χ
    change (χ.apply (σ.apply w)).val ∈ L ↔ (χ.apply (τ.apply w)).val ∈ L at hrel
    simpa only [Context.mul_apply] using hrel

/-! ### Language recognition and Lemmas `lem:Division_and_recognisability` through
`prop:syntactic:recognizes` -/

/-- A language $L \subseteq \Sigma^\triangle$ is recognized by $(R, O)$ via a morphism
`f : FreeExtHom Σ E` if $L \subseteq \Sigma^\triangle$ and $L = \varphi^{-1}(F)$ for some
$F \subseteq R$. -/
@[expose] def RecognizesVia {α R : Type*} [Monoid R] {V : VPAlphabet α}
    (E : ExtAlgebra R) (f : FreeExtHom V E) (L : Language α) : Prop :=
  (∀ w ∈ L, WellMatched V w) ∧ ∃ F : Set R, ∀ w : WellMatchedWord V, w.val ∈ L ↔ f.toFunR w ∈ F

/-- A language $L \subseteq \Sigma^\triangle$ is recognized by an $\mathrm{Ext}$-algebra $(R, O)$
if there exists a `FreeExtHom Σ E` recognizing $L$. -/
@[expose] def Recognizes {α R : Type*} [Monoid R] (V : VPAlphabet α)
    (E : ExtAlgebra R) (L : Language α) : Prop :=
  ∃ f : FreeExtHom V E, RecognizesVia E f L

/-- Recognition via the literal `ExtAlgHom (extMon Σ) E` (coincides with `Recognizes` under
`IsNonUnaryInternal Σ`). -/
@[expose] def RecognizesExtMon {α R : Type*} [Monoid R] (V : VPAlphabet α)
    (E : ExtAlgebra R) (L : Language α) : Prop :=
  ∃ f : ExtAlgHom (extMon V) E, RecognizesVia E (FreeExtHom.ofExtAlgHom f) L

/-- Under `IsNonUnaryInternal Σ`, `RecognizesExtMon` and `Recognizes` are equivalent. -/
theorem recognizesExtMon_iff_recognizes {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} {L : Language α} (hnon : IsNonUnaryInternal V) :
    RecognizesExtMon V E L ↔ Recognizes V E L := by
  constructor
  · rintro ⟨f, hf⟩; exact ⟨FreeExtHom.ofExtAlgHom f, hf⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, ⟨hg_int, hg_cr⟩, _⟩ := freeness_extMon (E := E) hnon
      (fun c => f.toFunR ⟨[c.1], .int c.2⟩) (fun a b => f.toFunO (Context.ofCallRet a.2 b.2))
    have hgf : FreeExtHom.ofExtAlgHom g = f := freeExtHom_unique _ _ hg_int hg_cr
    exact ⟨g, hgf.symm ▸ hf⟩

/-- The syntactic $\mathrm{Ext}$-algebra recognizes $L$ via `syntacticHom Σ L`. -/
theorem syntacticHom_recognizes {α : Type*} {V : VPAlphabet α} {L : Language α}
    (hL : ∀ w ∈ L, WellMatched V w) :
    RecognizesVia (syntacticExtAlgebra V L) (syntacticHom V L) L := by
  refine ⟨hL, (syntacticHom V L).toFunR '' { w | w.val ∈ L }, fun w => ?_⟩
  constructor
  · intro hw; exact ⟨w, hw, rfl⟩
  · rintro ⟨u, hu, heq⟩
    have hrel := Quotient.exact heq 1
    rw [Context.one_apply, Context.one_apply] at hrel
    exact hrel.mp hu

/-- Lemma `lem:Division_and_recognisability`: if $(R, O)$ divides $(S, P)$, then every language
recognized by $(R, O)$ is also recognized by $(S, P)$. -/
theorem Recognizes.of_divides {α R S : Type*} [Monoid R] [Monoid S] {V : VPAlphabet α}
    {E₁ : ExtAlgebra R} {E₂ : ExtAlgebra S} {L : Language α}
    (hdiv : Divides E₁ E₂) (hrec : Recognizes V E₁ L) : Recognizes V E₂ L := by
  obtain ⟨K, g, hg_surj⟩ := hdiv
  obtain ⟨f, hLwm, F, hF⟩ := hrec
  -- Lift generators across surjective `g : K.toExtAlgebra → E₁` and embed `K` into `E₂`
  let φ₀ : { c : α // V.IsInt c } → S := fun c =>
    (Classical.choose (hg_surj.1 (f.toFunR ⟨[c.1], .int c.2⟩))).1
  let ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E₂.O := fun a b =>
    (Classical.choose (Classical.choose (hg_surj.2 (f.toFunO (Context.ofCallRet a.2 b.2)))).2).1
  -- Build lifted morphism into `K.toExtAlgebra` first, then track inclusion into `E₂`
  let fK : FreeExtHom V K.toExtAlgebra := freeExtHomOfGenerators
    (fun c => Classical.choose (hg_surj.1 (f.toFunR ⟨[c.1], .int c.2⟩)))
    (fun a b => Classical.choose (hg_surj.2 (f.toFunO (Context.ofCallRet a.2 b.2))))
  have hgfK : fK.compExt g = f := by
    apply freeExtHom_unique
    · intro c hc
      change g.toFunR (fK.toFunR ⟨[c], .int hc⟩) = f.toFunR ⟨[c], .int hc⟩
      rw [freeExtHomOfGenerators_int _ _ c hc]
      exact Classical.choose_spec (hg_surj.1 _)
    · intro a b ha hb
      change g.toFunO (fK.toFunO (Context.ofCallRet ha hb)) = f.toFunO (Context.ofCallRet ha hb)
      rw [freeExtHomOfGenerators_callRet _ _ a b ha hb]
      exact Classical.choose_spec (hg_surj.2 _)
  let fS : FreeExtHom V E₂ := freeExtHomOfGenerators φ₀ ψ₀
  have hfS_eq : ∀ w : WellMatchedWord V, fS.toFunR w = (fK.toFunR w).1 := by
    intro w
    rcases w with ⟨val, prop⟩
    induction prop with
    | nil => exact (map_one fS.toFunR).trans (congrArg Subtype.val (map_one fK.toFunR)).symm
    | int hc =>
      rw [freeExtHomOfGenerators_int _ _ _ hc, freeExtHomOfGenerators_int _ _ _ hc]
    | @wrap a b u ha hb hu ih =>
      have hw : (⟨[a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord V) =
          (Context.ofCallRet ha hb).apply ⟨u, hu⟩ :=
        WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩).symm
      rw [hw, ← fS.map_apply, ← fK.map_apply, freeExtHomOfGenerators_callRet _ _ a b ha hb,
        freeExtHomOfGenerators_callRet _ _ a b ha hb, ih]
      let eK := Classical.choose (hg_surj.2 (f.toFunO (Context.ofCallRet ha hb)))
      have heK := Classical.choose_spec eK.2
      exact congrArg (fun fn : Function.End K.carrierR => (fn (fK.toFunR ⟨u, hu⟩)).1) heK
    | @append u v hu hv ih1 ih2 =>
      have hw : (⟨u ++ v, .append hu hv⟩ : WellMatchedWord V) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
      rw [hw, map_mul, map_mul, ih1, ih2]; rfl
  refine ⟨fS, hLwm, { s : S | ∃ r : K.carrierR, r.1 = s ∧ g.toFunR r ∈ F }, fun w => ?_⟩
  rw [hF w]
  have hgw : g.toFunR (fK.toFunR w) = f.toFunR w := by
    simpa using congrArg (fun h => h.toFunR w) hgfK
  constructor
  · intro hw; exact ⟨fK.toFunR w, (hfS_eq w).symm, hgw.symm ▸ hw⟩
  · rintro ⟨r, hr, hgr⟩
    have hr_eq : r = fK.toFunR w := Subtype.ext (hr.trans (hfS_eq w))
    rw [← hgw, ← hr_eq]; exact hgr

/-- Lemma `lem:Surjective_recognition`: the image $(\varphi(\Sigma^\triangle),
\psi(\mathrm{Con}(\Sigma))|_{\varphi(\Sigma^\triangle)})$ of a morphism recognizing $L$ is a
sub-$\mathrm{Ext}$-algebra recognizing $L$ via a surjective morphism. -/
def imageSubExtAlgebra {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) : SubExtAlgebra E where
  carrierR := MonoidHom.mrange f.toFunR
  carrierO := MonoidHom.mrange f.toFunO
  closed := by
    rintro _ ⟨c, rfl⟩ _ ⟨w, rfl⟩
    exact ⟨c.apply w, (f.map_apply c w).symm⟩
  leftMul_mem := by
    rintro _ ⟨w, rfl⟩
    refine ⟨f.toFunO (Context.ofLeft w), ⟨Context.ofLeft w, rfl⟩, fun x _ => ?_⟩
    rw [f.map_leftMul]; rfl
  rightMul_mem := by
    rintro _ ⟨w, rfl⟩
    refine ⟨f.toFunO (Context.ofRight w), ⟨Context.ofRight w, rfl⟩, fun x _ => ?_⟩
    rw [f.map_rightMul]; rfl

/-- The corestriction of `f : FreeExtHom Σ E` to its image sub-$\mathrm{Ext}$-algebra. -/
def FreeExtHom.corestrictImage {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) : FreeExtHom V (imageSubExtAlgebra f).toExtAlgebra where
  toFunR := f.toFunR.mrangeRestrict
  toFunO := {
    toFun := fun c => ⟨(imageSubExtAlgebra f).restrict ⟨f.toFunO c, c, rfl⟩,
      ⟨⟨f.toFunO c, c, rfl⟩, rfl⟩⟩
    map_one' := Subtype.ext (funext fun r => Subtype.ext (by
      change (f.toFunO 1).1 r.1 = r.1
      rw [map_one]; rfl))
    map_mul' := fun c₁ c₂ => Subtype.ext (funext fun r => Subtype.ext (by
      change (f.toFunO (c₁ * c₂)).1 r.1 = (f.toFunO c₁).1 ((f.toFunO c₂).1 r.1)
      rw [map_mul]; rfl))
  }
  map_apply c w := Subtype.ext (f.map_apply c w)
  map_leftMul w := Subtype.ext (funext fun r => Subtype.ext (by
    change (f.toFunO (Context.ofLeft w)).1 r.1 = f.toFunR w * r.1
    rw [f.map_leftMul]; rfl))
  map_rightMul w := Subtype.ext (funext fun r => Subtype.ext (by
    change (f.toFunO (Context.ofRight w)).1 r.1 = r.1 * f.toFunR w
    rw [f.map_rightMul]; rfl))

/-- Lemma `lem:Surjective_recognition`: `f.corestrictImage` is surjective and recognizes `L`. -/
theorem RecognizesVia.surjective_subExtAlgebra {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} {f : FreeExtHom V E} {L : Language α} (hrec : RecognizesVia E f L) :
    f.corestrictImage.Surjective ∧
      RecognizesVia (imageSubExtAlgebra f).toExtAlgebra f.corestrictImage L := by
  refine ⟨⟨?_, ?_⟩, hrec.1, ?_⟩
  · rintro ⟨_, w, rfl⟩; exact ⟨w, by unfold FreeExtHom.corestrictImage; rfl⟩
  · rintro ⟨_, ⟨⟨_, c, rfl⟩, rfl⟩⟩; exact ⟨c, by unfold FreeExtHom.corestrictImage; rfl⟩
  · obtain ⟨F, hF⟩ := hrec.2
    exact ⟨{ r | r.1 ∈ F }, fun w => by unfold FreeExtHom.corestrictImage; exact hF w⟩

/-- Lemma `lem:Factorization_surjective_recognition`: for a surjective morphism `f`, `(R, O)`
recognizes `L` via `f` iff the syntactic morphism factors through `f` via a surjective
`ExtAlgHom`. -/
theorem RecognizesVia.iff_factors_syntactic {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} {f : FreeExtHom V E} {L : Language α}
    (hLwm : ∀ w ∈ L, WellMatched V w) (hsurj : f.Surjective) :
    RecognizesVia E f L ↔
      ∃ g : ExtAlgHom E (syntacticExtAlgebra V L),
        g.Surjective ∧ f.compExt g = syntacticHom V L := by
  constructor
  · rintro ⟨_, F, hF⟩
    have hR_compat : ∀ w₁ w₂ : WellMatchedWord V, f.toFunR w₁ = f.toFunR w₂ →
        (syntacticHom V L).toFunR w₁ = (syntacticHom V L).toFunR w₂ := by
      intro w₁ w₂ h12
      apply Quotient.sound
      intro c
      rw [hF, hF, ← f.map_apply, ← f.map_apply, h12]
    have hO_compat : ∀ c₁ c₂ : Context V, f.toFunO c₁ = f.toFunO c₂ →
        (syntacticHom V L).toFunO c₁ = (syntacticHom V L).toFunO c₂ := by
      intro c₁ c₂ h12
      rw [← contextEquiv_iff_syntacticHom_eq]
      intro χ w
      rw [hF, hF, ← f.map_apply, ← f.map_apply, map_mul, map_mul, h12]
    let αR : R →* SyntacticR V L := {
      toFun := fun r => (syntacticHom V L).toFunR (Classical.choose (hsurj.1 r))
      map_one' := by
        have h := hR_compat (Classical.choose (hsurj.1 1)) 1
          ((Classical.choose_spec (hsurj.1 1)).trans (map_one f.toFunR).symm)
        exact h.trans (map_one _)
      map_mul' := fun r₁ r₂ => by
        let w₁ := Classical.choose (hsurj.1 r₁)
        let w₂ := Classical.choose (hsurj.1 r₂)
        let w₁₂ := Classical.choose (hsurj.1 (r₁ * r₂))
        have hw₁ : f.toFunR w₁ = r₁ := Classical.choose_spec (hsurj.1 r₁)
        have hw₂ : f.toFunR w₂ = r₂ := Classical.choose_spec (hsurj.1 r₂)
        have hw₁₂ : f.toFunR w₁₂ = r₁ * r₂ := Classical.choose_spec (hsurj.1 (r₁ * r₂))
        have h := hR_compat w₁₂ (w₁ * w₂) (by rw [hw₁₂, map_mul, hw₁, hw₂])
        exact h.trans (map_mul _ _ _)
    }
    have hαR : ∀ w : WellMatchedWord V, αR (f.toFunR w) = (syntacticHom V L).toFunR w := fun w =>
      hR_compat _ w (Classical.choose_spec (hsurj.1 (f.toFunR w)))
    let βO : E.O →* (syntacticExtAlgebra V L).O := {
      toFun := fun e => (syntacticHom V L).toFunO (Classical.choose (hsurj.2 e))
      map_one' := by
        have h := hO_compat (Classical.choose (hsurj.2 1)) 1
          ((Classical.choose_spec (hsurj.2 1)).trans (map_one f.toFunO).symm)
        exact h.trans (map_one _)
      map_mul' := fun e₁ e₂ => by
        let c₁ := Classical.choose (hsurj.2 e₁)
        let c₂ := Classical.choose (hsurj.2 e₂)
        let c₁₂ := Classical.choose (hsurj.2 (e₁ * e₂))
        have hc₁ : f.toFunO c₁ = e₁ := Classical.choose_spec (hsurj.2 e₁)
        have hc₂ : f.toFunO c₂ = e₂ := Classical.choose_spec (hsurj.2 e₂)
        have hc₁₂ : f.toFunO c₁₂ = e₁ * e₂ := Classical.choose_spec (hsurj.2 (e₁ * e₂))
        have h := hO_compat c₁₂ (c₁ * c₂) (by rw [hc₁₂, map_mul, hc₁, hc₂])
        exact h.trans (map_mul _ _ _)
    }
    have hβO : ∀ c : Context V, βO (f.toFunO c) = (syntacticHom V L).toFunO c := fun c =>
      hO_compat _ c (Classical.choose_spec (hsurj.2 (f.toFunO c)))
    let g : ExtAlgHom E (syntacticExtAlgebra V L) := {
      toFunR := αR
      toFunO := βO
      map_apply := fun e r => by
        obtain ⟨c, rfl⟩ := hsurj.2 e
        obtain ⟨w, rfl⟩ := hsurj.1 r
        rw [hβO, hαR, f.map_apply, hαR, (syntacticHom V L).map_apply]
      map_leftMul := fun r => by
        obtain ⟨w, rfl⟩ := hsurj.1 r
        rw [← f.map_leftMul, hβO, hαR, (syntacticHom V L).map_leftMul]
      map_rightMul := fun r => by
        obtain ⟨w, rfl⟩ := hsurj.1 r
        rw [← f.map_rightMul, hβO, hαR, (syntacticHom V L).map_rightMul]
    }
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · intro q
      obtain ⟨w, rfl⟩ := (syntacticHom_surjective V L).1 q
      exact ⟨f.toFunR w, hαR w⟩
    · intro e'
      obtain ⟨c, rfl⟩ := (syntacticHom_surjective V L).2 e'
      exact ⟨f.toFunO c, hβO c⟩
    · cases hs : syntacticHom V L
      have h1 : (FreeExtHom.compExt g f).toFunR = (syntacticHom V L).toFunR := by
        ext w; exact hαR w
      have h2 : (FreeExtHom.compExt g f).toFunO = (syntacticHom V L).toFunO := by
        ext c : 1; exact hβO c
      rw [hs] at h1 h2
      cases hc : FreeExtHom.compExt g f
      rw [hc] at h1 h2
      dsimp only at h1 h2
      congr
  · rintro ⟨g, _, hfg⟩
    obtain ⟨_, F_L, hFL⟩ := syntacticHom_recognizes hLwm
    refine ⟨hLwm, g.toFunR ⁻¹' F_L, fun w => ?_⟩
    rw [hFL w, ← hfg]; rfl

/-- Proposition `prop:syntactic:recognizes`: an $\mathrm{Ext}$-algebra $(R, O)$ recognizes
$L \subseteq \Sigma^\triangle$ iff the syntactic $\mathrm{Ext}$-algebra $(R_L, O_L)$ divides
$(R, O)$. -/
theorem recognizes_iff_syntactic_divides {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} {L : Language α} (hLwm : ∀ w ∈ L, WellMatched V w) :
    Recognizes V E L ↔ Divides (syntacticExtAlgebra V L) E := by
  constructor
  · rintro ⟨f, hrec⟩
    obtain ⟨hsurj, hrec_im⟩ := hrec.surjective_subExtAlgebra
    obtain ⟨g, hgsurj, _⟩ := (RecognizesVia.iff_factors_syntactic hLwm hsurj).mp hrec_im
    exact ⟨imageSubExtAlgebra f, g, hgsurj⟩
  · intro hdiv
    exact Recognizes.of_divides hdiv ⟨syntacticHom V L, syntacticHom_recognizes hLwm⟩

/-! ### Theorem `thm:vpl:ext`: effective equivalence between DVPAs and finite Ext-algebras -/

/-- The transition summary monoid $Q^{Q \times \Gamma}$ of a DVPA with multiplication
$(f * g)(q, \gamma) = g(f(q, \gamma), \gamma)$ (`longversion.tex:1995`). -/
@[ext]
structure DVPAFuncMonoid (Q Γ : Type*) where
  /-- State transition function $(q, \gamma) \mapsto q'$. -/
  run : Q → Γ → Q

/-- `DecidableEq` instance on `DVPAFuncMonoid Q Γ`. -/
instance instDecidableEqDVPAFuncMonoid {Q Γ : Type*} [Fintype Q] [Fintype Γ] [DecidableEq Q] :
    DecidableEq (DVPAFuncMonoid Q Γ) := fun f g =>
  decidable_of_iff (f.run = g.run) ⟨fun h => DVPAFuncMonoid.ext h, congrArg DVPAFuncMonoid.run⟩

/-- `Fintype` instance on `DVPAFuncMonoid Q Γ`. -/
instance instFintypeDVPAFuncMonoid {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] :
    Fintype (DVPAFuncMonoid Q Γ) :=
  Fintype.ofEquiv (Q → Γ → Q)
    { toFun := DVPAFuncMonoid.mk
      invFun := DVPAFuncMonoid.run
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Monoid structure on `DVPAFuncMonoid Q Γ`. -/
instance instMonoidDVPAFuncMonoid {Q Γ : Type*} : Monoid (DVPAFuncMonoid Q Γ) where
  one := ⟨fun q _ => q⟩
  mul f g := ⟨fun q γ => g.run (f.run q γ) γ⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- The finite $\mathrm{Ext}$-algebra $(Q^{Q \times \Gamma}, R^R)$ associated to a DVPA `A`. -/
@[expose] def dvpaExtAlgebra {α Q Γ : Type*} {V : VPAlphabet α} (_ : DVPA V Q Γ) :
    ExtAlgebra (DVPAFuncMonoid Q Γ) :=
  ExtAlgebra.full (DVPAFuncMonoid Q Γ)

/-- The computable `FreeExtHom` from $(\Sigma^\triangle, \mathrm{Con}(\Sigma))$ to
`dvpaExtAlgebra A`. -/
def dvpaExtHom {α Q Γ : Type*} {V : VPAlphabet α} (A : DVPA V Q Γ) :
    FreeExtHom V (dvpaExtAlgebra A) :=
  freeExtHomOfGenerators
    (fun c => ⟨fun q γ => (A.run q [c.1] [γ]).1⟩)
    (fun a b => ⟨fun f => ⟨fun q γ =>
      let res := A.delta q a.1 γ
      match res.2 with
      | γ' :: _ => (A.delta (f.run res.1 γ') b.1 γ').1
      | [] => res.1⟩, trivial⟩)

/-- Accepting predicate on `DVPAFuncMonoid Q Γ` for a DVPA `A`. -/
def dvpaAcceptSet {α Q Γ : Type*} {V : VPAlphabet α} (A : DVPA V Q Γ) :
    Set (DVPAFuncMonoid Q Γ) :=
  { f | A.final (f.run A.q0 A.bot) = true }

/-- On every well-matched word `w`, `dvpaExtHom A` computes the exact state-transition summary
$f_w(q, \gamma) = \pi_Q(\widehat{\delta}(q, w, \gamma))$. -/
theorem dvpaExtHom_apply {α Q Γ : Type*} {V : VPAlphabet α} (A : DVPA V Q Γ)
    (w : WellMatchedWord V) :
    (dvpaExtHom A).toFunR w = ⟨fun q γ => (A.run q w.val [γ]).1⟩ := by
  rcases w with ⟨val, prop⟩
  induction prop with
  | nil =>
    rw [show (⟨[], .nil⟩ : WellMatchedWord V) = 1 from rfl, map_one]
    ext q γ; simp [DVPA.run_nil]; rfl
  | int hc =>
    exact freeExtHomOfGenerators_int _ _ _ hc
  | @wrap a b u ha hb hu ih =>
    have hw : (⟨[a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord V) =
        (Context.ofCallRet ha hb).apply ⟨u, hu⟩ :=
      WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩).symm
    conv_lhs => rw [hw, ← (dvpaExtHom A).map_apply, ih]
    unfold dvpaExtHom
    rw [freeExtHomOfGenerators_callRet _ _ a b ha hb]
    ext q γ
    obtain ⟨p, γ', _, hδa⟩ := A.call_spec q a γ ha
    have hrun1 : A.run q ([a] ++ u ++ [b]) [γ] =
        A.run (A.run p u [γ']).1 [b] [γ', γ] := by
      have h1 : [a] ++ u ++ [b] = a :: (u ++ [b]) := by simp
      rw [h1, DVPA.run_cons_cons, hδa, List.append_nil, DVPA.run_append,
        A.run_wellMatched hu p γ' [γ]]
    obtain ⟨p₂, hδb⟩ := A.ret_spec (A.run p u [γ']).1 b γ' hb
    change (match (A.delta q a γ).2 with
      | γ' :: _ => (A.delta (A.run (A.delta q a γ).1 u [γ']).1 b γ').1
      | [] => (A.delta q a γ).1) = (A.run q ([a] ++ u ++ [b]) [γ]).1
    rw [hrun1, DVPA.run_cons_cons, hδb]
    simp [hδa, hδb]
  | @append u v hu hv ih1 ih2 =>
    have hw : (⟨u ++ v, .append hu hv⟩ : WellMatchedWord V) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
    rw [hw, map_mul, ih1, ih2]
    ext q γ
    change (A.run (A.run q u [γ]).1 v [γ]).1 = (A.run q (u ++ v) [γ]).1
    rw [DVPA.run_append]
    dsimp only
    rw [A.run_wellMatched_singleton hu q γ]

/-- Theorem `thm:vpl:ext` (left-to-right, effective): `dvpaExtAlgebra A` recognizes `A.language`
via `dvpaExtHom A`. -/
theorem dvpaExtHom_recognizes {α Q Γ : Type*} {V : VPAlphabet α} (A : DVPA V Q Γ) :
    RecognizesVia (dvpaExtAlgebra A) (dvpaExtHom A) A.language := by
  refine ⟨fun _ hw => A.mem_language_wellMatched hw, dvpaAcceptSet A, fun w => ?_⟩
  rw [dvpaExtHom_apply, DVPA.mem_language, dvpaAcceptSet]
  simp only [Set.mem_ofPred_eq, A.run_wellMatched_singleton w.prop A.q0 A.bot, and_true]

/-- Theorem `thm:vpl:ext` (right-to-left, effective): given a finite $\mathrm{Ext}$-algebra
$(R, O)$, a morphism `f : FreeExtHom Σ E`, and an accepting predicate `F : R → Bool`, construct a
DVPA over states `R` and stack alphabet `Option (R × α)` recognizing `f.toFunR ⁻¹' {r | F r}`. -/
def extAlgebraToDVPA {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) (F : R → Bool) :
    DVPA V R (Option (R × α)) where
  q0 := 1
  final := F
  bot := none
  delta := fun r a γ =>
    match hka : V.kind a with
    | .call => (1, [some (r, a), γ])
    | .int => (r * f.toFunR ⟨[a], .int hka⟩, [γ])
    | .ret =>
      match γ with
      | none => (r, [])
      | some (s, b) =>
        match hkb : V.kind b with
        | .call => (s * (f.toFunO (Context.ofCallRet hkb hka)).1 r, [])
        | _ => (r, [])
  call_spec := fun r a γ ha => by
    refine ⟨1, some (r, a), Option.some_ne_none _, ?_⟩
    split <;> first | rfl | (rename_i h; rw [ha] at h; cases h)
  ret_spec := fun r a γ ha => by
    cases γ with
    | none =>
      refine ⟨r, ?_⟩
      split <;> first | rfl | (rename_i h; rw [ha] at h; cases h)
    | some p =>
      rcases p with ⟨s, b⟩
      cases hkb : V.kind b with
      | call =>
        refine ⟨s * (f.toFunO (Context.ofCallRet hkb ha)).1 r, ?_⟩
        split
        · rename_i h; rw [ha] at h; cases h
        · rename_i h; rw [ha] at h; cases h
        · dsimp only
          split
          · rfl
          · rename_i _ h; rw [hkb] at h; exact absurd rfl h
      | int =>
        refine ⟨r, ?_⟩
        split
        · rename_i h; rw [ha] at h; cases h
        · rename_i h; rw [ha] at h; cases h
        · dsimp only
          split
          · rename_i _ h; rw [hkb] at h; cases h
          · rfl
      | ret =>
        refine ⟨r, ?_⟩
        split
        · rename_i h; rw [ha] at h; cases h
        · rename_i h; rw [ha] at h; cases h
        · dsimp only
          split
          · rename_i _ h; rw [hkb] at h; cases h
          · rfl
  int_spec := fun r a γ ha => by
    refine ⟨r * f.toFunR ⟨[a], .int ha⟩, ?_⟩
    split <;> first | rfl | (rename_i h; rw [ha] at h; cases h)

/-- Run invariant of `extAlgebraToDVPA`: on any well-matched word $w \in \Sigma^\triangle$ and
non-empty stack `σ`, $\widehat{\delta}(r, w, \sigma) = (r \cdot \varphi(w), \sigma)$. -/
theorem extAlgebraToDVPA_run {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) (F : R → Bool) {w : List α} (hw : WellMatched V w) :
    ∀ (r : R) (γ : Option (R × α)) (β : List (Option (R × α))),
      (extAlgebraToDVPA f F).run r w (γ :: β) = (r * f.toFunR ⟨w, hw⟩, γ :: β) := by
  induction hw with
  | nil =>
    intro r γ β
    rw [show (⟨[], .nil⟩ : WellMatchedWord V) = 1 from rfl, map_one, mul_one]
    simp
  | @int c hc =>
    intro r γ β
    have hδ : (extAlgebraToDVPA f F).delta r c γ = (r * f.toFunR ⟨[c], .int hc⟩, [γ]) := by
      unfold extAlgebraToDVPA; dsimp only
      split <;> first | rfl | (rename_i h; rw [hc] at h; cases h)
    rw [DVPA.run_cons_cons, hδ, List.singleton_append, DVPA.run_nil]
  | @wrap a b u ha hb hu ih =>
    intro r γ β
    have h1 : [a] ++ u ++ [b] = a :: (u ++ [b]) := by simp
    conv_lhs => rw [h1]
    rw [DVPA.run_cons_cons]
    have hδa : (extAlgebraToDVPA f F).delta r a γ = (1, [some (r, a), γ]) := by
      unfold extAlgebraToDVPA; dsimp only
      split <;> first | rfl | (rename_i h; rw [ha] at h; cases h)
    rw [hδa, List.cons_append, List.singleton_append, DVPA.run_append, ih 1 (some (r, a)) (γ :: β),
      one_mul, DVPA.run_cons_cons]
    have hδb : (extAlgebraToDVPA f F).delta (f.toFunR ⟨u, hu⟩) b (some (r, a)) =
        (r * (f.toFunO (Context.ofCallRet ha hb)).1 (f.toFunR ⟨u, hu⟩), []) := by
      unfold extAlgebraToDVPA; dsimp only
      split
      · rename_i h; rw [hb] at h; cases h
      · rename_i h; rw [hb] at h; cases h
      · split
        · rfl
        · rename_i _ h; rw [ha] at h; exact absurd rfl h
    rw [hδb, List.nil_append, DVPA.run_nil, f.map_apply]
    have hcr : (Context.ofCallRet ha hb).apply ⟨u, hu⟩ = ⟨[a] ++ u ++ [b], .wrap ha hb hu⟩ :=
      WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩)
    rw [hcr]
  | @append u v hu hv ih1 ih2 =>
    intro r γ β
    rw [DVPA.run_append, ih1 r γ β, ih2 (r * f.toFunR ⟨u, hu⟩) γ β]
    have hmul : (⟨u ++ v, .append hu hv⟩ : WellMatchedWord V) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
    rw [hmul, map_mul, mul_assoc]

/-- The language accepted by `extAlgebraToDVPA f F` is `{w ∈ Σ^\triangle | F (φ w) = true}`. -/
theorem extAlgebraToDVPA_language {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) (F : R → Bool) :
    (extAlgebraToDVPA f F).language =
      { w | ∃ hw : WellMatched V w, F (f.toFunR ⟨w, hw⟩) = true } := by
  have hq0 : (extAlgebraToDVPA f F).q0 = 1 := by unfold extAlgebraToDVPA; rfl
  have hbot : (extAlgebraToDVPA f F).bot = none := by unfold extAlgebraToDVPA; rfl
  have hfin : (extAlgebraToDVPA f F).final = F := by unfold extAlgebraToDVPA; rfl
  ext w
  constructor
  · intro hw
    have hwm := (extAlgebraToDVPA f F).mem_language_wellMatched hw
    refine ⟨hwm, ?_⟩
    have hrun := extAlgebraToDVPA_run f F hwm 1 none []
    rw [DVPA.mem_language, hq0, hbot, hfin, hrun, one_mul] at hw
    exact hw.1
  · rintro ⟨hwm, hF⟩
    rw [DVPA.mem_language, hq0, hbot, hfin]
    have hrun := extAlgebraToDVPA_run f F hwm 1 none []
    rw [hrun, one_mul]
    exact ⟨hF, rfl⟩

/-- Theorem `thm:vpl:ext`: a language $L \subseteq \Sigma^\triangle$ over a finite visibly
pushdown alphabet $\Sigma$ is a VPL iff it is recognized by a finite $\mathrm{Ext}$-algebra. -/
theorem isVPL_iff_recognizedByFiniteExtAlgebra {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α} :
    IsVPL V L ↔
      ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (_ : DecidableEq R) (E : ExtAlgebra R),
        Recognizes V E L := by
  have : Fintype α := Fintype.ofFinite α
  classical
  constructor
  · rintro ⟨Q, Γ, _, _, _, _, A, rfl⟩
    exact ⟨DVPAFuncMonoid Q Γ, inferInstance, inferInstance, inferInstance,
      dvpaExtAlgebra A, dvpaExtHom A, dvpaExtHom_recognizes A⟩
  · rintro ⟨R, _, _, _, E, f, hLwm, F, hF⟩
    let Fb : R → Bool := fun r => decide (r ∈ F)
    refine ⟨R, Option (R × α), inferInstance, inferInstance, inferInstance, inferInstance,
      extAlgebraToDVPA f Fb, ?_⟩
    rw [extAlgebraToDVPA_language]
    ext w
    constructor
    · rintro ⟨hwm, hmem⟩
      exact (hF ⟨w, hwm⟩).mpr (of_decide_eq_true hmem)
    · intro hw
      exact ⟨hLwm w hw, decide_eq_true ((hF ⟨w, hLwm w hw⟩).mp hw)⟩

/-- Corollary of `thm:vpl:ext` and `prop:syntactic:recognizes`: every VPL has a finite syntactic
$\mathrm{Ext}$-algebra $(R_L, O_L)$. -/
theorem finite_syntacticR_of_isVPL {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α} (hL : IsVPL V L) :
    Finite (SyntacticR V L) ∧ Finite (syntacticExtAlgebra V L).O := by
  obtain ⟨R, _, _, _, E, hrec⟩ := isVPL_iff_recognizedByFiniteExtAlgebra.mp hL
  obtain ⟨K, g, hgsurj⟩ :=
    (recognizes_iff_syntactic_divides (fun _ hw => hL.wellMatched hw)).mp hrec
  have hfinK : Finite K.carrierR := Subtype.finite
  have hfinR : Finite (SyntacticR V L) := Finite.of_surjective g.toFunR hgsurj.1
  have : Fintype (SyntacticR V L) := Fintype.ofFinite _
  classical
  have : Fintype (Function.End (SyntacticR V L)) :=
    Fintype.ofEquiv (SyntacticR V L → SyntacticR V L) (Equiv.refl _)
  exact ⟨hfinR, Subtype.finite⟩

end Papers.arxiv_2302_13116
