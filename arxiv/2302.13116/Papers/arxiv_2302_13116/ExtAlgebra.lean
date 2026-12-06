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

public import Papers.arxiv_2302_13116.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Ext-Algebras and Their Correspondence to Visibly Pushdown Languages

This module formalizes Section 3 of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown
Languages"* (Göller & Grosshans, `arXiv:2302.13116`): $\mathrm{Ext}$-algebras, morphisms,
sub-$\mathrm{Ext}$-algebras, quotients, division, stair factorizations of contexts
(Lemma `lemma ext`), freeness of the context $\mathrm{Ext}$-algebra
(Proposition `ptn:Freeness_Ext-algebras`, together with the sharp injectivity condition on
$\mathrm{ExtMon}(\Sigma^\triangle)$ and counterexamples for the unary internal edge case and
for omitting the multiplication-preservation axiom), congruences and quotients
(Lemma `lem:Ext_algebras_congruence_quotient`), syntactic $\mathrm{Ext}$-algebras
(Lemmas `lem:Division_and_recognisability`, `lem:Surjective_recognition`,
`lem:Factorization_surjective_recognition`, Proposition `prop:syntactic:recognizes`),
and the effective equivalence between DVPAs and finite $\mathrm{Ext}$-algebras
(Theorem `thm:vpl:ext`).

## Main definitions

* `leftMul`, `rightMul`, `ExtAlgebra`, `ExtAlgHom`, `SubExtAlgebra`, `IsQuotient`, `Divides`
* `StairFactorization`, `stairFactor`
* `extFn`, `extMon`, `FreeExtHom`, `freeExtHomOfGenerators`, `IsNonUnaryInternal`
* `ExtCongruence`, `ExtCongruence.quotient`, `SyntacticExtAlgebra`, `syntacticHom`
* `RecognizesVia`, `Recognizes`, `RecognizesViaExtMon`, `RecognizesExtMon`
* `dvpaToExtAlgebra`, `extAlgebraToDVPA`

## Main results

* `stairFactor_spec`, `stairFactorization_unique`: Lemma `lemma ext`
* `freeExtHom_unique`, `extFn_injective_iff`, `freeness_extMon`:
  Proposition `ptn:Freeness_Ext-algebras`
* `freeness_false_unary_int`, `division_recognizes_false_unary_int`: counterexamples when
  $\Sigma = \Sigma_{\mathrm{int}} = \{c\}$ and $\mathrm{ExtMon}(\Sigma^\triangle)$ is taken as
  a function submonoid
* `freeness_without_mul_axiom_nonunique`: Remark on necessity of left/right multiplication
  preservation in morphisms
* `ExtCongruence.quotient_surjective`: Lemma `lem:Ext_algebras_congruence_quotient`
* `Recognizes.of_divides`, `RecognizesVia.surjective_subExtAlgebra`,
  `RecognizesVia.iff_factors_syntactic`, `recognizes_iff_syntactic_divides`:
  Lemmas `lem:Division_and_recognisability`, `lem:Surjective_recognition`,
  `lem:Factorization_surjective_recognition`, Proposition `prop:syntactic:recognizes`
* `isVPL_iff_recognizedByFiniteExtAlgebra`: Theorem `thm:vpl:ext`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Ext-algebras, morphisms, sub-Ext-algebras, quotients, and division -/

/-- Left multiplication map $\lambda_r(x) = r \cdot x$ as an endomorphism of `R`. -/
@[expose] def leftMul {R : Type*} [Mul R] (r : R) : Function.End R := fun x => r * x

@[simp] theorem leftMul_apply {R : Type*} [Mul R] (r x : R) : leftMul r x = r * x := rfl

/-- Right multiplication map $\rho_r(x) = x \cdot r$ as an endomorphism of `R`. -/
@[expose] def rightMul {R : Type*} [Mul R] (r : R) : Function.End R := fun x => x * r

@[simp] theorem rightMul_apply {R : Type*} [Mul R] (r x : R) : rightMul r x = x * r := rfl

/-- An $\mathrm{Ext}$-algebra $(R, O, \cdot, \circ)$ consists of a monoid $R$ and a submonoid
$O \le (R^R, \circ)$ containing all left and right multiplication maps $\lambda_r, \rho_r$. -/
structure ExtAlgebra (R : Type*) [Monoid R] where
  /-- The submonoid $O \le (R^R, \circ)$ of context maps. -/
  O : Submonoid (Function.End R)
  /-- Closure under left multiplication maps $\lambda_r$. -/
  leftMul_mem : ∀ r : R, leftMul r ∈ O
  /-- Closure under right multiplication maps $\rho_r$. -/
  rightMul_mem : ∀ r : R, rightMul r ∈ O

namespace ExtAlgebra

variable {R : Type*} [Monoid R]

/-- Left multiplication $\lambda_r$ viewed as an element of `E.O`. -/
@[expose] def leftMulElem (E : ExtAlgebra R) (r : R) : E.O :=
  ⟨leftMul r, E.leftMul_mem r⟩

/-- Right multiplication $\rho_r$ viewed as an element of `E.O`. -/
@[expose] def rightMulElem (E : ExtAlgebra R) (r : R) : E.O :=
  ⟨rightMul r, E.rightMul_mem r⟩

@[simp]
theorem leftMulElem_apply (E : ExtAlgebra R) (r x : R) : (E.leftMulElem r).1 x = r * x := rfl

@[simp]
theorem rightMulElem_apply (E : ExtAlgebra R) (r x : R) : (E.rightMulElem r).1 x = x * r := rfl

@[simp]
theorem leftMulElem_one (E : ExtAlgebra R) : E.leftMulElem 1 = 1 := by
  have _ := E.leftMul_mem 1
  exact Subtype.ext (funext fun x => one_mul x)

@[simp]
theorem rightMulElem_one (E : ExtAlgebra R) : E.rightMulElem 1 = 1 := by
  have _ := E.rightMul_mem 1
  exact Subtype.ext (funext fun x => mul_one x)

theorem leftMulElem_mul (E : ExtAlgebra R) (r s : R) :
    E.leftMulElem (r * s) = E.leftMulElem r * E.leftMulElem s := by
  have _ := E.O
  exact Subtype.ext (funext fun x => mul_assoc r s x)

theorem rightMulElem_mul (E : ExtAlgebra R) (r s : R) :
    E.rightMulElem (r * s) = E.rightMulElem s * E.rightMulElem r := by
  have _ := E.O
  exact Subtype.ext (funext fun x => (mul_assoc x r s).symm)

theorem leftMulElem_comm_rightMulElem (E : ExtAlgebra R) (r s : R) :
    E.leftMulElem r * E.rightMulElem s = E.rightMulElem s * E.leftMulElem r := by
  have _ := E.O
  exact Subtype.ext (funext fun x => (mul_assoc r x s).symm)

end ExtAlgebra

/-- The full $\mathrm{Ext}$-algebra $(R, R^R)$ over any monoid `R`. -/
@[expose] def ExtAlgebra.full (R : Type*) [Monoid R] : ExtAlgebra R where
  O := ⊤
  leftMul_mem _ := trivial
  rightMul_mem _ := trivial

/-- Definition `def morphism`: an $\mathrm{Ext}$-algebra morphism
$(\varphi, \psi) : (R, O) \to (S, P)$. -/
structure ExtAlgHom {R S : Type*} [Monoid R] [Monoid S]
    (E₁ : ExtAlgebra R) (E₂ : ExtAlgebra S) where
  /-- The underlying monoid morphism $\varphi : R \to S$. -/
  toFunR : R →* S
  /-- The underlying monoid morphism $\psi : O \to P$. -/
  toFunO : E₁.O →* E₂.O
  /-- Action equivariance: $\psi(e)(\varphi(r)) = \varphi(e(r))$. -/
  map_apply : ∀ (e : E₁.O) (r : R), (toFunO e).1 (toFunR r) = toFunR (e.1 r)
  /-- Compatibility with left multiplications: $\psi(\lambda_r) = \lambda_{\varphi(r)}$. -/
  map_leftMul : ∀ r : R, toFunO (E₁.leftMulElem r) = E₂.leftMulElem (toFunR r)
  /-- Compatibility with right multiplications: $\psi(\rho_r) = \rho_{\varphi(r)}$. -/
  map_rightMul : ∀ r : R, toFunO (E₁.rightMulElem r) = E₂.rightMulElem (toFunR r)

namespace ExtAlgHom

variable {R S T : Type*} [Monoid R] [Monoid S] [Monoid T]
  {E₁ : ExtAlgebra R} {E₂ : ExtAlgebra S} {E₃ : ExtAlgebra T}

/-- Remark (Section 3.2): $\varphi$ is completely determined by $\psi$ via
$\varphi(r) = \psi(\lambda_r)(1_S)$. -/
theorem toFunR_eq_apply_one (f : ExtAlgHom E₁ E₂) (r : R) :
    f.toFunR r = (f.toFunO (E₁.leftMulElem r)).1 1 := by
  rw [f.map_leftMul]; simp

/-- Identity $\mathrm{Ext}$-algebra morphism. -/
def id (E : ExtAlgebra R) : ExtAlgHom E E where
  toFunR := MonoidHom.id R
  toFunO := MonoidHom.id E.O
  map_apply _ _ := rfl
  map_leftMul _ := rfl
  map_rightMul _ := rfl

/-- Composition of $\mathrm{Ext}$-algebra morphisms. -/
def comp (g : ExtAlgHom E₂ E₃) (f : ExtAlgHom E₁ E₂) : ExtAlgHom E₁ E₃ where
  toFunR := g.toFunR.comp f.toFunR
  toFunO := g.toFunO.comp f.toFunO
  map_apply e r := by
    change (g.toFunO (f.toFunO e)).1 (g.toFunR (f.toFunR r)) = g.toFunR (f.toFunR (e.1 r))
    rw [g.map_apply, f.map_apply]
  map_leftMul r := by
    change g.toFunO (f.toFunO (E₁.leftMulElem r)) = E₃.leftMulElem (g.toFunR (f.toFunR r))
    rw [f.map_leftMul, g.map_leftMul]
  map_rightMul r := by
    change g.toFunO (f.toFunO (E₁.rightMulElem r)) = E₃.rightMulElem (g.toFunR (f.toFunR r))
    rw [f.map_rightMul, g.map_rightMul]

/-- Surjectivity of an $\mathrm{Ext}$-algebra morphism (both components surjective). -/
@[expose] def Surjective (f : ExtAlgHom E₁ E₂) : Prop :=
  Function.Surjective f.toFunR ∧ Function.Surjective f.toFunO

/-- Bijectivity of an $\mathrm{Ext}$-algebra morphism (both components bijective). -/
@[expose] def Bijective (f : ExtAlgHom E₁ E₂) : Prop :=
  Function.Bijective f.toFunR ∧ Function.Bijective f.toFunO

end ExtAlgHom

/-- A sub-$\mathrm{Ext}$-algebra $(R', O'|_{R'})$ of $(S, P)$: a submonoid $R' \le S$ and a
submonoid $O' \le P$ preserving $R'$ whose restrictions contain all left and right multiplications
by elements of $R'$. -/
structure SubExtAlgebra {S : Type*} [Monoid S] (E : ExtAlgebra S) where
  /-- Submonoid $R' \le S$. -/
  carrierR : Submonoid S
  /-- Submonoid $O' \le E.O$ of context maps preserving $R'$. -/
  carrierO : Submonoid E.O
  /-- Every $e \in O'$ maps $R'$ into $R'$. -/
  closed : ∀ e ∈ carrierO, ∀ r ∈ carrierR, e.1 r ∈ carrierR
  /-- Restrictions of $O'$ contain $\lambda_r$ for all $r \in R'$. -/
  leftMul_mem : ∀ r ∈ carrierR, ∃ e ∈ carrierO, ∀ x ∈ carrierR, e.1 x = r * x
  /-- Restrictions of $O'$ contain $\rho_r$ for all $r \in R'$. -/
  rightMul_mem : ∀ r ∈ carrierR, ∃ e ∈ carrierO, ∀ x ∈ carrierR, e.1 x = x * r

namespace SubExtAlgebra

variable {S : Type*} [Monoid S] {E : ExtAlgebra S}

/-- Restrict an element of `K.carrierO` to an endomorphism of `K.carrierR`. -/
@[expose] def restrict (K : SubExtAlgebra E) (e : K.carrierO) : Function.End K.carrierR :=
  fun r => ⟨e.1.1 r.1, K.closed e.1 e.2 r.1 r.2⟩

/-- The induced $\mathrm{Ext}$-algebra structure on $(R', O'|_{R'})$. -/
@[expose] def toExtAlgebra (K : SubExtAlgebra E) : ExtAlgebra K.carrierR where
  O := {
    carrier := { f : Function.End K.carrierR | ∃ e : K.carrierO, K.restrict e = f }
    one_mem' := ⟨1, funext fun _ => rfl⟩
    mul_mem' := by
      rintro f₁ f₂ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
      exact ⟨e₁ * e₂, funext fun _ => rfl⟩
  }
  leftMul_mem r := by
    obtain ⟨e, he, hmul⟩ := K.leftMul_mem r.1 r.2
    exact ⟨⟨e, he⟩, funext fun x => Subtype.ext (hmul x.1 x.2)⟩
  rightMul_mem r := by
    obtain ⟨e, he, hmul⟩ := K.rightMul_mem r.1 r.2
    exact ⟨⟨e, he⟩, funext fun x => Subtype.ext (hmul x.1 x.2)⟩

end SubExtAlgebra

/-- $(R, O)$ is a *quotient* of $(S, P)$ whenever there exists a surjective $\mathrm{Ext}$-algebra
morphism from $(S, P)$ to $(R, O)$. -/
@[expose] def IsQuotient {R S : Type*} [Monoid R] [Monoid S]
    (E₁ : ExtAlgebra R) (E₂ : ExtAlgebra S) : Prop :=
  ∃ f : ExtAlgHom E₂ E₁, f.Surjective

/-- $(R, O)$ *divides* $(S, P)$ whenever $(R, O)$ is a quotient of a sub-$\mathrm{Ext}$-algebra
of $(S, P)$. -/
@[expose] def Divides {R S : Type*} [Monoid R] [Monoid S]
    (E₁ : ExtAlgebra R) (E₂ : ExtAlgebra S) : Prop :=
  ∃ K : SubExtAlgebra E₂, IsQuotient E₁ K.toExtAlgebra

/-! ### Stair factorizations of contexts (Lemma `lemma ext`) -/

namespace Context

variable {α : Type*} {V : VPAlphabet α}

/-- Context $(w, \varepsilon)$ corresponding to left multiplication by $w \in \Sigma^\triangle$. -/
@[expose] def ofLeft (w : WellMatchedWord V) : Context V :=
  ⟨w.val, [], by simpa using w.prop⟩

@[simp] theorem ofLeft_left (w : WellMatchedWord V) : (ofLeft w).left = w.val := rfl
@[simp] theorem ofLeft_right (w : WellMatchedWord V) : (ofLeft w).right = [] := rfl

/-- Context $(\varepsilon, w)$ corresponding to right multiplication by $w \in \Sigma^\triangle$. -/
@[expose] def ofRight (w : WellMatchedWord V) : Context V :=
  ⟨[], w.val, by simpa using w.prop⟩

@[simp] theorem ofRight_left (w : WellMatchedWord V) : (ofRight w).left = [] := rfl
@[simp] theorem ofRight_right (w : WellMatchedWord V) : (ofRight w).right = w.val := rfl

/-- Context $(x, y)$ from a pair of well-matched words $x, y \in \Sigma^\triangle$. -/
@[expose] def ofPair (x y : WellMatchedWord V) : Context V :=
  ⟨x.val, y.val, .append x.prop y.prop⟩

@[simp] theorem ofPair_left (x y : WellMatchedWord V) : (ofPair x y).left = x.val := rfl
@[simp] theorem ofPair_right (x y : WellMatchedWord V) : (ofPair x y).right = y.val := rfl

/-- Context $(a, b)$ from a call letter $a$ and a return letter $b$. -/
@[expose] def ofCallRet {a b : α} (ha : V.IsCall a) (hb : V.IsRet b) : Context V :=
  ⟨[a], [b], by simpa using WellMatched.wrap ha hb .nil⟩

@[simp] theorem ofCallRet_left {a b : α} (ha : V.IsCall a) (hb : V.IsRet b) :
    (ofCallRet ha hb).left = [a] := rfl
@[simp] theorem ofCallRet_right {a b : α} (ha : V.IsCall a) (hb : V.IsRet b) :
    (ofCallRet ha hb).right = [b] := rfl

@[simp]
theorem ofLeft_apply (w x : WellMatchedWord V) : (ofLeft w).apply x = w * x := by
  ext; simp [ofLeft]

@[simp]
theorem ofRight_apply (w x : WellMatchedWord V) : (ofRight w).apply x = x * w := by
  ext; simp [ofRight]

theorem ofPair_eq_mul (x y : WellMatchedWord V) : ofPair x y = ofLeft x * ofRight y := by
  ext <;> simp [ofPair, ofLeft, ofRight]

theorem ofCallRet_apply {a b : α} (ha : V.IsCall a) (hb : V.IsRet b) (w : WellMatchedWord V) :
    ((ofCallRet ha hb).apply w).val = [a] ++ w.val ++ [b] := by
  simp [Context.apply_val, ofCallRet]

end Context

/-- A stair factorization
$\mathrm{ext}_{x_1, y_1} \circ \mathrm{ext}_{a_1, b_1} \circ \cdots \circ
\mathrm{ext}_{a_{h-1}, b_{h-1}} \circ \mathrm{ext}_{x_h, y_h}$
with $x_i, y_i \in \Sigma^\triangle$, $a_i \in \Sigma_{\mathrm{call}}$, and
$b_i \in \Sigma_{\mathrm{ret}}$. -/
inductive StairFactorization {α : Type*} (V : VPAlphabet α) : Type _
  /-- Base stair $(x, y)$ of height $h = 1$. -/
  | base (x y : WellMatchedWord V) : StairFactorization V
  /-- Step stair $(x, y) \circ (a, b) \circ \pi$ of height $1 + h(\pi)$. -/
  | step (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a) (hb : V.IsRet b)
      (rest : StairFactorization V) : StairFactorization V

namespace StairFactorization

variable {α : Type*} {V : VPAlphabet α}

/-- The height $h \ge 1$ of a stair factorization (equals $\Delta(u) + 1$). -/
@[expose] def height : StairFactorization V → ℕ
  | base _ _ => 1
  | step _ _ _ _ _ _ rest => 1 + rest.height

@[simp] theorem height_base (x y : WellMatchedWord V) : (base x y).height = 1 := rfl
@[simp] theorem height_step (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a) (hb : V.IsRet b)
    (rest : StairFactorization V) : (step x y a b ha hb rest).height = 1 + rest.height := rfl

/-- The context $(u, v) \in \mathrm{Con}(\Sigma)$ represented by a stair factorization. -/
@[expose] def toContext : StairFactorization V → Context V
  | base x y => Context.ofPair x y
  | step x y _ _ ha hb rest => Context.ofPair x y * Context.ofCallRet ha hb * rest.toContext

@[simp] theorem toContext_base (x y : WellMatchedWord V) :
    (base x y).toContext = Context.ofPair x y := rfl
@[simp] theorem toContext_step (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a)
    (hb : V.IsRet b) (rest : StairFactorization V) :
    (step x y a b ha hb rest).toContext =
      Context.ofPair x y * Context.ofCallRet ha hb * rest.toContext := rfl

/-- The height satisfies $\Delta(u) = h - 1$, i.e. $h = \Delta(u) + 1$. -/
theorem delta_toContext (s : StairFactorization V) :
    s.toContext.delta = (s.height : ℤ) - 1 := by
  induction s with
  | base x y =>
    simp [toContext, height, Context.delta_eq, Context.ofPair, x.prop.heightDelta_eq_zero]
  | step x y a b ha hb rest ih =>
    rw [toContext, height, Context.delta_mul, Context.delta_mul, ih,
      Context.delta_eq, Context.delta_eq]
    simp only [Context.ofPair, Context.ofCallRet, x.prop.heightDelta_eq_zero,
      heightDelta_singleton, V.letterDelta_call ha]
    push_cast
    omega

/-- Composition of two stair factorizations, yielding the stair factorization of their product
context. -/
def compose : StairFactorization V → StairFactorization V → StairFactorization V
  | base x y, base x' y' => base (x * x') (y' * y)
  | base x y, step x' y' a b ha hb rest => step (x * x') (y' * y) a b ha hb rest
  | step x y a b ha hb rest, s₂ => step x y a b ha hb (rest.compose s₂)

/-- Composing stair factorizations corresponds to composing their contexts. -/
theorem toContext_compose (s₁ s₂ : StairFactorization V) :
    (s₁.compose s₂).toContext = s₁.toContext * s₂.toContext := by
  induction s₁ with
  | base x y =>
    cases s₂ with
    | base x' y' =>
      ext <;> simp [compose, toContext, Context.ofPair]
    | step x' y' a b ha hb rest =>
      ext <;> simp [compose, toContext, Context.ofPair, Context.ofCallRet, List.append_assoc]
  | step x y a b ha hb rest ih =>
    simp [compose, toContext, ih, mul_assoc]

end StairFactorization

/-- Helper: decompose a word `u` having non-negative prefix deltas and $\Delta(u) > 0$ at its
maximal well-matched prefix $x$, yielding $u = x a u'$ with $x \in \Sigma^\triangle$,
$a \in \Sigma_{\mathrm{call}}$, $\Delta(u') = \Delta(u) - 1$, and all prefixes of $u'$ having
non-negative height delta. -/
private def splitMaxWellMatchedPrefix {α : Type*} (V : VPAlphabet α) (u : List α)
    (hpref : ∀ p q, u = p ++ q → 0 ≤ heightDelta V p) (hpos : 0 < heightDelta V u) :
    { t : WellMatchedWord V × α × List α //
      V.IsCall t.2.1 ∧
      u = t.1.val ++ [t.2.1] ++ t.2.2 ∧
      heightDelta V t.2.2 = heightDelta V u - 1 ∧
      ∀ p q, t.2.2 = p ++ q → 0 ≤ heightDelta V p } := by
  let S : Finset ℕ := (Finset.range (u.length + 1)).filter
    (fun k => heightDelta V (u.take k) = 0)
  have h0S : 0 ∈ S := by simp [S]
  let k : ℕ := S.max' ⟨0, h0S⟩
  have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hkle : k ≤ u.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkS).1)
  have hk0 : heightDelta V (u.take k) = 0 := (Finset.mem_filter.mp hkS).2
  have hklt : k < u.length := by
    by_contra hge
    have hkeq : k = u.length := by omega
    rw [hkeq, List.take_length] at hk0
    omega
  have hgt : ∀ j, k < j → j ≤ u.length → 1 ≤ heightDelta V (u.take j) := by
    intro j hkj hjle
    have hge0 : 0 ≤ heightDelta V (u.take j) :=
      hpref (u.take j) (u.drop j) (List.take_append_drop j u).symm
    have hne0 : heightDelta V (u.take j) ≠ 0 := by
      intro h0
      have hjS : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), h0⟩
      have := Finset.le_max' S j hjS
      omega
    omega
  let x : List α := u.take k
  let a : α := u[k]'hklt
  let u' : List α := u.drop (k + 1)
  have hsplit : u = x ++ [a] ++ u' := by
    have h1 : u.take (k + 1) = x ++ [a] := by
      rw [List.take_succ_eq_append_getElem hklt]
    rw [← h1, List.take_append_drop]
  have hwm_x : WellMatched V x := by
    rw [wellMatched_iff_heightDelta]
    refine ⟨hk0, fun p q hpq => ?_⟩
    exact hpref p (q ++ ([a] ++ u')) (by rw [hsplit, hpq]; simp [List.append_assoc])
  have ha_call : V.IsCall a := by
    have h1 := hgt (k + 1) (Nat.lt_succ_self k) hklt
    have htake : u.take (k + 1) = x ++ [a] := List.take_succ_eq_append_getElem hklt
    rw [htake, heightDelta_append, hk0, zero_add, heightDelta_singleton] at h1
    rw [VPAlphabet.letterDelta_eq] at h1
    rw [VPAlphabet.isCall_iff]
    cases hka : V.kind a
    · rfl
    · rw [hka] at h1; dsimp only at h1; omega
    · rw [hka] at h1; dsimp only at h1; omega
  have hu'_delta : heightDelta V u' = heightDelta V u - 1 := by
    have := congrArg (heightDelta V) hsplit
    rw [heightDelta_append, heightDelta_append, hk0, heightDelta_singleton,
      V.letterDelta_call ha_call] at this
    omega
  have hu'_pref : ∀ p q, u' = p ++ q → 0 ≤ heightDelta V p := by
    intro p q hpq
    have hj_le : k + 1 + p.length ≤ u.length := by
      have hlen := congrArg List.length hsplit
      have hlen_x : x.length = k := List.length_take_of_le (le_of_lt hklt)
      have hlen_u' : u'.length = p.length + q.length := by rw [hpq, List.length_append]
      simp only [List.length_append, List.length_singleton, hlen_x] at hlen
      omega
    have htake_eq : u.take (k + 1 + p.length) = x ++ [a] ++ p := by
      have h1 : u = (x ++ [a] ++ p) ++ q := by rw [hsplit, hpq]; simp [List.append_assoc]
      have hlen_lhs : (x ++ [a] ++ p).length = k + 1 + p.length := by
        simp [x, List.length_take_of_le (le_of_lt hklt)]; omega
      conv_lhs => rw [h1, ← hlen_lhs]
      exact List.take_left
    have hge1 := hgt (k + 1 + p.length) (by omega) hj_le
    rw [htake_eq, heightDelta_append, heightDelta_append, hk0, heightDelta_singleton,
      V.letterDelta_call ha_call] at hge1
    omega
  exact ⟨(⟨x, hwm_x⟩, a, u'), ha_call, hsplit, hu'_delta, hu'_pref⟩

/-- Compute the unique stair factorization of any context `c : Context Σ` by recursion on
`c.delta.toNat`. -/
def stairFactorAux {α : Type*} (V : VPAlphabet α) :
    ∀ (d : ℕ) (c : Context V), c.delta = d →
      { s : StairFactorization V // s.toContext = c }
  | 0, c, hd => by
    have hu_wm : WellMatched V c.left := by
      rw [wellMatched_iff_heightDelta]
      refine ⟨by rw [← Context.delta_eq]; exact_mod_cast hd, fun p q hpq => ?_⟩
      exact c.wellMatched.prefix_heightDelta_nonneg p (q ++ c.right)
        (by rw [hpq, List.append_assoc])
    have hv_wm : WellMatched V c.right := hu_wm.of_append_left c.wellMatched
    exact ⟨.base ⟨c.left, hu_wm⟩ ⟨c.right, hv_wm⟩, by ext <;> rfl⟩
  | d + 1, c, hd => by
    have hpos : 0 < heightDelta V c.left := by
      rw [← Context.delta_eq]; omega
    have hpref_u : ∀ p q, c.left = p ++ q → 0 ≤ heightDelta V p := fun p q hpq =>
      c.wellMatched.prefix_heightDelta_nonneg p (q ++ c.right) (by rw [hpq, List.append_assoc])
    obtain ⟨⟨x, a, u'⟩, ha, hu_eq, hu'_delta, hu'_pref⟩ :=
      splitMaxWellMatchedPrefix V c.left hpref_u hpos
    have hpos_dual : 0 < heightDelta V.dual c.dual.left := by
      rw [← Context.delta_eq, c.dual_delta]; omega
    have hpref_v : ∀ p q, c.dual.left = p ++ q → 0 ≤ heightDelta V.dual p := fun p q hpq =>
      c.dual.wellMatched.prefix_heightDelta_nonneg p (q ++ c.dual.right)
        (by rw [hpq, List.append_assoc])
    obtain ⟨⟨yRev, b, v'Rev⟩, hbDual, hv_dual_eq, hv'_dual_delta, hv'_dual_pref⟩ :=
      splitMaxWellMatchedPrefix V.dual c.dual.left hpref_v hpos_dual
    let y : WellMatchedWord V := ⟨yRev.val.reverse, by
      simpa [VPAlphabet.dual_dual] using yRev.prop.reverse_dual⟩
    let v' : List α := v'Rev.reverse
    have hb : V.IsRet b := V.isCall_dual.mp hbDual
    have hv_eq : c.right = v' ++ [b] ++ y.val := by
      have h1 := congrArg List.reverse hv_dual_eq
      simp only [Context.dual_left, List.reverse_reverse, List.reverse_append,
        List.reverse_singleton, List.append_assoc] at h1
      simpa [v', y, List.append_assoc] using h1
    have hv'_delta : heightDelta V v' = -(d : ℤ) := by
      have h1 := heightDelta_reverse_dual V v'
      have hrev : v'.reverse = v'Rev := List.reverse_reverse v'Rev
      rw [hrev] at h1
      change heightDelta V.dual v'Rev = heightDelta V.dual c.dual.left - 1 at hv'_dual_delta
      have h2 := c.dual_delta
      rw [Context.delta_eq, Context.delta_eq] at h2
      rw [Context.delta_eq] at hd
      omega
    have hv'_suff : ∀ p q, v' = p ++ q → heightDelta V q ≤ 0 := by
      intro p q hpq
      have hrev : v'Rev = q.reverse ++ p.reverse := by
        have := congrArg List.reverse hpq
        simpa [v', List.reverse_append] using this
      have h0 := hv'_dual_pref q.reverse p.reverse hrev
      rw [heightDelta_reverse_dual] at h0
      omega
    have hu'v'_wm : WellMatched V (u' ++ v') := by
      rw [wellMatched_iff_heightDelta]
      refine ⟨?_, ?_⟩
      · rw [heightDelta_append, hu'_delta, hv'_delta, ← Context.delta_eq]; omega
      · intro p q hpq
        rcases List.append_eq_append_iff.mp hpq with ⟨r, rfl, hv_eq'⟩ | ⟨r, hu_eq', _⟩
        · have htot : heightDelta V (u' ++ r) + heightDelta V q = 0 := by
            rw [← heightDelta_append, List.append_assoc, ← hv_eq', heightDelta_append,
              hu'_delta, hv'_delta, ← Context.delta_eq]
            omega
          have hq := hv'_suff r q hv_eq'
          omega
        · exact hu'_pref p r hu_eq'
    let c' : Context V := ⟨u', v', hu'v'_wm⟩
    have hc'_d : c'.delta = d := by
      rw [Context.delta_eq]; change heightDelta V u' = d
      rw [hu'_delta, ← Context.delta_eq]; omega
    obtain ⟨rest, hrest⟩ := stairFactorAux V d c' hc'_d
    refine ⟨.step x y a b ha hb rest, ?_⟩
    ext
    · simp [StairFactorization.toContext, Context.ofPair, Context.ofCallRet, hrest, c', hu_eq,
        List.append_assoc]
    · simp [StairFactorization.toContext, Context.ofPair, Context.ofCallRet, hrest, c', hv_eq,
        List.append_assoc]

/-- Computable stair factorization function `Context Σ → StairFactorization Σ`. -/
def stairFactor {α : Type*} {V : VPAlphabet α} (c : Context V) : StairFactorization V :=
  (stairFactorAux V c.delta.toNat c (by have := c.delta_nonneg; omega)).1

/-- Lemma `lemma ext` (existence): `stairFactor c` is a valid stair factorization of `c`. -/
@[simp]
theorem stairFactor_toContext {α : Type*} {V : VPAlphabet α} (c : Context V) :
    (stairFactor c).toContext = c :=
  (stairFactorAux V c.delta.toNat c (by have := c.delta_nonneg; omega)).2

/-- Lemma `lemma ext` (uniqueness): two stair factorizations representing the same context are
equal. -/
theorem stairFactorization_unique {α : Type*} {V : VPAlphabet α}
    {s₁ s₂ : StairFactorization V} (h : s₁.toContext = s₂.toContext) : s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | base x₁ y₁ =>
    cases s₂ with
    | base x₂ y₂ =>
      have hl : x₁.val = x₂.val := congrArg Context.left h
      have hr : y₁.val = y₂.val := congrArg Context.right h
      have hx : x₁ = x₂ := WellMatchedWord.ext hl
      have hy : y₁ = y₂ := WellMatchedWord.ext hr
      subst hx; subst hy; rfl
    | step x₂ y₂ a₂ b₂ ha₂ hb₂ rest₂ =>
      exfalso
      have hd := congrArg Context.delta h
      rw [StairFactorization.delta_toContext, StairFactorization.delta_toContext] at hd
      simp [StairFactorization.height] at hd
      have hpos : 1 ≤ rest₂.height := by cases rest₂ <;> simp [StairFactorization.height]
      omega
  | step x₁ y₁ a₁ b₁ ha₁ hb₁ rest₁ ih =>
    cases s₂ with
    | base x₂ y₂ =>
      exfalso
      have hd := congrArg Context.delta h
      rw [StairFactorization.delta_toContext, StairFactorization.delta_toContext] at hd
      simp [StairFactorization.height] at hd
      have hpos : 1 ≤ rest₁.height := by cases rest₁ <;> simp [StairFactorization.height]
      omega
    | step x₂ y₂ a₂ b₂ ha₂ hb₂ rest₂ =>
      have hl : x₁.val ++ [a₁] ++ rest₁.toContext.left =
          x₂.val ++ [a₂] ++ rest₂.toContext.left := by
        simpa [StairFactorization.toContext, Context.ofPair, Context.ofCallRet,
          List.append_assoc] using congrArg Context.left h
      have hr : rest₁.toContext.right ++ [b₁] ++ y₁.val =
          rest₂.toContext.right ++ [b₂] ++ y₂.val := by
        simpa [StairFactorization.toContext, Context.ofPair, Context.ofCallRet,
          List.append_assoc] using congrArg Context.right h
      -- No well-matched prefix can strictly contain another followed by a call letter
      have hlen_x : x₁.val.length = x₂.val.length := by
        by_contra hne
        have hno_lt : ∀ (w₁ w₂ : WellMatchedWord V) (c₁ : α) (hc₁ : V.IsCall c₁)
            (r₁ r₂ : Context V) (c₂ : α),
            w₁.val ++ [c₁] ++ r₁.left = w₂.val ++ [c₂] ++ r₂.left →
            w₁.val.length < w₂.val.length → False := by
          intro w₁ w₂ c₁ hc₁ r₁ r₂ c₂ heq hlt
          have heq' : w₁.val ++ (c₁ :: r₁.left) = w₂.val ++ (c₂ :: r₂.left) := by
            simpa [List.append_assoc] using heq
          rcases List.append_eq_append_iff.mp heq' with ⟨t, ht1, ht2⟩ | ⟨t, ht1, _⟩
          · cases t with
            | nil =>
              have hlen := congrArg List.length ht1
              simp only [List.append_nil] at hlen; omega
            | cons z t' =>
              have ⟨hzc, ht'⟩ := List.cons.inj ht2
              subst hzc
              change r₁.left = t' ++ (c₂ :: r₂.left) at ht'
              have hwm_ct : WellMatched V (c₁ :: t') := w₁.prop.of_append_left (ht1 ▸ w₂.prop)
              have hct0 : heightDelta V (c₁ :: t') = 0 := hwm_ct.heightDelta_eq_zero
              rw [heightDelta_cons, V.letterDelta_call hc₁] at hct0
              have ht'_pref : 0 ≤ heightDelta V t' :=
                r₁.wellMatched.prefix_heightDelta_nonneg t' ((c₂ :: r₂.left) ++ r₁.right)
                  (by rw [← List.append_assoc, ← ht'])
              omega
          · have hlen := congrArg List.length ht1
            simp only [List.length_append] at hlen; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hno_lt x₁ x₂ a₁ ha₁ rest₁.toContext rest₂.toContext a₂ hl hlt
        · exact hno_lt x₂ x₁ a₂ ha₂ rest₂.toContext rest₁.toContext a₁ hl.symm hgt
      have hx_eq : x₁ = x₂ := by
        have hl' : x₁.val ++ (a₁ :: rest₁.toContext.left) =
            x₂.val ++ (a₂ :: rest₂.toContext.left) := by simpa [List.append_assoc] using hl
        exact WellMatchedWord.ext (List.append_inj hl' hlen_x).1
      have ha_rest_l : a₁ = a₂ ∧ rest₁.toContext.left = rest₂.toContext.left := by
        have hl' : x₁.val ++ (a₁ :: rest₁.toContext.left) =
            x₂.val ++ (a₂ :: rest₂.toContext.left) := by simpa [List.append_assoc] using hl
        exact List.cons.inj (List.append_inj hl' hlen_x).2
      -- Dual argument on the right suffixes
      have hr_rev : y₁.val.reverse ++ [b₁] ++ rest₁.toContext.right.reverse =
          y₂.val.reverse ++ [b₂] ++ rest₂.toContext.right.reverse := by
        have := congrArg List.reverse hr
        simpa [List.reverse_append, List.append_assoc] using this
      have hlen_y : y₁.val.length = y₂.val.length := by
        by_contra hne
        have hno_lt_r : ∀ (w₁ w₂ : WellMatchedWord V) (c₁ : α) (hc₁ : V.IsRet c₁)
            (r₁ r₂ : Context V) (c₂ : α),
            w₁.val.reverse ++ [c₁] ++ r₁.right.reverse =
              w₂.val.reverse ++ [c₂] ++ r₂.right.reverse →
            w₁.val.length < w₂.val.length → False := by
          intro w₁ w₂ c₁ hc₁ r₁ r₂ c₂ heq hlt
          have heq' : w₁.val.reverse ++ (c₁ :: r₁.right.reverse) =
              w₂.val.reverse ++ (c₂ :: r₂.right.reverse) := by
            simpa [List.append_assoc] using heq
          rcases List.append_eq_append_iff.mp heq' with ⟨t, ht1, ht2⟩ | ⟨t, ht1, _⟩
          · cases t with
            | nil =>
              have hlen := congrArg List.length ht1
              simp only [List.append_nil, List.length_reverse] at hlen; omega
            | cons z t' =>
              have ⟨hzc, ht'⟩ := List.cons.inj ht2
              subst hzc
              change r₁.right.reverse = t' ++ (c₂ :: r₂.right.reverse) at ht'
              have hwm_ct : WellMatched V.dual (c₁ :: t') :=
                w₁.prop.reverse_dual.of_append_left (ht1 ▸ w₂.prop.reverse_dual)
              have hct0 : heightDelta V.dual (c₁ :: t') = 0 := hwm_ct.heightDelta_eq_zero
              rw [heightDelta_cons, V.dual.letterDelta_call (V.isCall_dual.mpr hc₁)] at hct0
              have ht'_pref : 0 ≤ heightDelta V.dual t' :=
                r₁.dual.wellMatched.prefix_heightDelta_nonneg t'
                  ((c₂ :: r₂.right.reverse) ++ r₁.dual.right)
                  (by rw [← List.append_assoc, Context.dual_left, ← ht'])
              omega
          · have hlen := congrArg List.length ht1
            simp only [List.length_append, List.length_reverse] at hlen; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hno_lt_r y₁ y₂ b₁ hb₁ rest₁.toContext rest₂.toContext b₂ hr_rev hlt
        · exact hno_lt_r y₂ y₁ b₂ hb₂ rest₂.toContext rest₁.toContext b₁ hr_rev.symm hgt
      have hy_eq : y₁ = y₂ := by
        have hr' : y₁.val.reverse ++ (b₁ :: rest₁.toContext.right.reverse) =
            y₂.val.reverse ++ (b₂ :: rest₂.toContext.right.reverse) := by
          simpa [List.append_assoc] using hr_rev
        have hrev_eq := (List.append_inj hr' (by simp [hlen_y])).1
        exact WellMatchedWord.ext (List.reverse_injective hrev_eq)
      have hb_rest_r : b₁ = b₂ ∧ rest₁.toContext.right = rest₂.toContext.right := by
        have hr' : y₁.val.reverse ++ (b₁ :: rest₁.toContext.right.reverse) =
            y₂.val.reverse ++ (b₂ :: rest₂.toContext.right.reverse) := by
          simpa [List.append_assoc] using hr_rev
        have ⟨hb, hrr⟩ := List.cons.inj (List.append_inj hr' (by simp [hlen_y])).2
        exact ⟨hb, List.reverse_injective hrr⟩
      have hrest_ctx : rest₁.toContext = rest₂.toContext :=
        Context.ext ha_rest_l.2 hb_rest_r.2
      have hrest_eq : rest₁ = rest₂ := ih hrest_ctx
      subst hx_eq; subst hy_eq; rcases ha_rest_l with ⟨rfl, _⟩; rcases hb_rest_r with ⟨rfl, _⟩
      subst hrest_eq
      rfl

/-- `stairFactor` is a homomorphism with respect to `StairFactorization.compose`. -/
theorem stairFactor_mul {α : Type*} {V : VPAlphabet α} (c₁ c₂ : Context V) :
    stairFactor (c₁ * c₂) = (stairFactor c₁).compose (stairFactor c₂) := by
  apply stairFactorization_unique
  rw [stairFactor_toContext, StairFactorization.toContext_compose,
    stairFactor_toContext, stairFactor_toContext]

/-! ### Free Ext-algebra morphisms and Proposition `ptn:Freeness_Ext-algebras` -/

/-- The function $\mathrm{ext}_{u, v} : \Sigma^\triangle \to \Sigma^\triangle$ sending
$w \mapsto u w v$. -/
@[expose] def extFn {α : Type*} {V : VPAlphabet α} (c : Context V) :
    Function.End (WellMatchedWord V) :=
  fun w => c.apply w

@[simp] theorem extFn_apply {α : Type*} {V : VPAlphabet α} (c : Context V)
    (w : WellMatchedWord V) : extFn c w = c.apply w := rfl

/-- The monoid homomorphism $\mathrm{Con}(\Sigma) \to (\Sigma^\triangle)^{\Sigma^\triangle}$
sending $(u, v) \mapsto \mathrm{ext}_{u, v}$. -/
@[expose] def extFnHom {α : Type*} (V : VPAlphabet α) :
    Context V →* Function.End (WellMatchedWord V) where
  toFun := extFn
  map_one' := funext fun w => Context.one_apply w
  map_mul' c₁ c₂ := funext fun w => Context.mul_apply c₁ c₂ w

/-- The $\mathrm{Ext}$-algebra $(\Sigma^\triangle, \mathrm{ExtMon}(\Sigma^\triangle))$
as defined in Section 3.2. -/
@[expose] def extMon {α : Type*} (V : VPAlphabet α) : ExtAlgebra (WellMatchedWord V) where
  O := MonoidHom.mrange (extFnHom V)
  leftMul_mem w := ⟨Context.ofLeft w, funext fun x => Context.ofLeft_apply w x⟩
  rightMul_mem w := ⟨Context.ofRight w, funext fun x => Context.ofRight_apply w x⟩

/-- A morphism from the free context algebra $(\Sigma^\triangle, \mathrm{Con}(\Sigma))$ into an
$\mathrm{Ext}$-algebra $(R, O)$. This agrees canonically with `ExtAlgHom (extMon Σ) E` whenever
$\mathrm{ext} : \mathrm{Con}(\Sigma) \to \mathrm{ExtMon}(\Sigma^\triangle)$ is injective
(`IsNonUnaryInternal Σ`), and remains free without restriction even on unary internal alphabets. -/
structure FreeExtHom {α R : Type*} [Monoid R] (V : VPAlphabet α) (E : ExtAlgebra R) where
  /-- The underlying monoid morphism $\varphi : \Sigma^\triangle \to R$. -/
  toFunR : WellMatchedWord V →* R
  /-- The underlying monoid morphism $\psi : \mathrm{Con}(\Sigma) \to O$. -/
  toFunO : Context V →* E.O
  /-- Action equivariance: $\psi(c)(\varphi(w)) = \varphi(c \cdot w)$. -/
  map_apply : ∀ (c : Context V) (w : WellMatchedWord V),
    (toFunO c).1 (toFunR w) = toFunR (c.apply w)
  /-- Left multiplication preservation: $\psi(w, \varepsilon) = \lambda_{\varphi(w)}$. -/
  map_leftMul : ∀ w : WellMatchedWord V,
    toFunO (Context.ofLeft w) = E.leftMulElem (toFunR w)
  /-- Right multiplication preservation: $\psi(\varepsilon, w) = \rho_{\varphi(w)}$. -/
  map_rightMul : ∀ w : WellMatchedWord V,
    toFunO (Context.ofRight w) = E.rightMulElem (toFunR w)

namespace FreeExtHom

variable {α R S : Type*} [Monoid R] [Monoid S] {V : VPAlphabet α}
  {E₁ : ExtAlgebra R} {E₂ : ExtAlgebra S}

/-- Post-composition of a `FreeExtHom` with an `ExtAlgHom`. -/
@[expose] def compExt (g : ExtAlgHom E₁ E₂) (f : FreeExtHom V E₁) : FreeExtHom V E₂ where
  toFunR := g.toFunR.comp f.toFunR
  toFunO := g.toFunO.comp f.toFunO
  map_apply c w := by
    change (g.toFunO (f.toFunO c)).1 (g.toFunR (f.toFunR w)) = g.toFunR (f.toFunR (c.apply w))
    rw [g.map_apply, f.map_apply]
  map_leftMul w := by
    change g.toFunO (f.toFunO (Context.ofLeft w)) = E₂.leftMulElem (g.toFunR (f.toFunR w))
    rw [f.map_leftMul, g.map_leftMul]
  map_rightMul w := by
    change g.toFunO (f.toFunO (Context.ofRight w)) = E₂.rightMulElem (g.toFunR (f.toFunR w))
    rw [f.map_rightMul, g.map_rightMul]

@[simp] theorem compExt_toFunR (g : ExtAlgHom E₁ E₂) (f : FreeExtHom V E₁)
    (w : WellMatchedWord V) : (compExt g f).toFunR w = g.toFunR (f.toFunR w) := rfl

@[simp] theorem compExt_toFunO (g : ExtAlgHom E₁ E₂) (f : FreeExtHom V E₁)
    (c : Context V) : (compExt g f).toFunO c = g.toFunO (f.toFunO c) := rfl

/-- Convert an `ExtAlgHom (extMon Σ) E` into a `FreeExtHom Σ E` by precomposing with `extFnHom`. -/
@[expose] def ofExtAlgHom (f : ExtAlgHom (extMon V) E₁) : FreeExtHom V E₁ where
  toFunR := f.toFunR
  toFunO := f.toFunO.comp (extFnHom V).mrangeRestrict
  map_apply c w := f.map_apply ⟨extFn c, c, rfl⟩ w
  map_leftMul w := by
    have h : (extFnHom V).mrangeRestrict (Context.ofLeft w) = (extMon V).leftMulElem w :=
      Subtype.ext (funext fun x => Context.ofLeft_apply w x)
    change f.toFunO ((extFnHom V).mrangeRestrict (Context.ofLeft w)) = E₁.leftMulElem (f.toFunR w)
    rw [h, f.map_leftMul]
  map_rightMul w := by
    have h : (extFnHom V).mrangeRestrict (Context.ofRight w) = (extMon V).rightMulElem w :=
      Subtype.ext (funext fun x => Context.ofRight_apply w x)
    change f.toFunO ((extFnHom V).mrangeRestrict (Context.ofRight w)) = E₁.rightMulElem (f.toFunR w)
    rw [h, f.map_rightMul]

/-- Surjectivity of a `FreeExtHom` (both components surjective). -/
@[expose] def Surjective (f : FreeExtHom V E₁) : Prop :=
  Function.Surjective f.toFunR ∧ Function.Surjective f.toFunO

end FreeExtHom

/-- Helper: decompose a non-empty well-matched word starting with a call letter `a` at its minimal
non-empty well-matched prefix `[a] ++ inner ++ [b]`. -/
private def splitFirstMatchedCall {α : Type*} (V : VPAlphabet α) (a : α) (rest : List α)
    (ha : V.IsCall a) (hwm : WellMatched V (a :: rest)) :
    { t : List α × α × List α //
      V.IsRet t.2.1 ∧
      WellMatched V t.1 ∧
      WellMatched V t.2.2 ∧
      a :: rest = [a] ++ t.1 ++ [t.2.1] ++ t.2.2 ∧
      ∀ p q, [a] ++ t.1 = p ++ q → p ≠ [] → 0 < heightDelta V p } := by
  let w := a :: rest
  let S : Finset ℕ := (Finset.Icc 1 w.length).filter (fun k => heightDelta V (w.take k) = 0)
  have hmem_len : w.length ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by simp [w], le_refl _⟩, ?_⟩
    rw [List.take_length]; exact hwm.heightDelta_eq_zero
  let k : ℕ := S.min' ⟨w.length, hmem_len⟩
  have hkS : k ∈ S := Finset.min'_mem S ⟨w.length, hmem_len⟩
  have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1
  have hk0 : heightDelta V (w.take k) = 0 := (Finset.mem_filter.mp hkS).2
  have hmin : ∀ j, 1 ≤ j → j < k → 0 < heightDelta V (w.take j) := by
    intro j hj1 hjk
    have hge0 : 0 ≤ heightDelta V (w.take j) :=
      hwm.prefix_heightDelta_nonneg (w.take j) (w.drop j) (List.take_append_drop j w).symm
    have hne0 : heightDelta V (w.take j) ≠ 0 := by
      intro h0
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, h0⟩
      have := Finset.min'_le S j hjS
      omega
    omega
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    rw [hk1] at hk0
    have htake1 : w.take 1 = [a] := rfl
    rw [htake1, heightDelta_singleton, V.letterDelta_call ha] at hk0
    omega
  let pref := w.take k
  let tail := w.drop k
  have hpref_len : pref.length = k := List.length_take_of_le hk_icc.2
  have hpref_ne : pref ≠ [] := by intro h; rw [h] at hpref_len; simp at hpref_len; omega
  have hpref_wm : WellMatched V pref := by
    rw [wellMatched_iff_heightDelta]
    refine ⟨hk0, fun p q hpq => ?_⟩
    exact hwm.prefix_heightDelta_nonneg p (q ++ tail)
      (by rw [← List.append_assoc, ← hpq]; exact (List.take_append_drop k w).symm)
  have htail_wm : WellMatched V tail :=
    hpref_wm.of_append_left (by rwa [List.take_append_drop])
  let b := pref.getLast hpref_ne
  let prefInit := pref.dropLast
  have hpref_eq : pref = prefInit ++ [b] := (List.dropLast_append_getLast hpref_ne).symm
  have hprefInit_ne : prefInit ≠ [] := by
    intro h
    have := congrArg List.length hpref_eq
    rw [h, hpref_len] at this; simp at this; omega
  have hprefInit_head : prefInit.head hprefInit_ne = a := by
    have h1 := congrArg (fun l => l[0]?) hpref_eq
    have h0_l : pref[0]? = some a := by
      rw [List.getElem?_eq_getElem (by omega), List.getElem_take]; rfl
    have h0_r : (prefInit ++ [b])[0]? = some (prefInit.head hprefInit_ne) := by
      rw [List.getElem?_append_left (List.length_pos_of_ne_nil hprefInit_ne),
        List.getElem?_eq_getElem (List.length_pos_of_ne_nil hprefInit_ne),
        List.head_eq_getElem_zero]
    rw [h0_l, h0_r] at h1
    exact (Option.some.inj h1).symm
  let inner := prefInit.tail
  have hprefInit_eq : prefInit = [a] ++ inner := by
    simpa [inner, hprefInit_head] using (List.cons_head_tail hprefInit_ne).symm
  have hpref_decomp : pref = [a] ++ inner ++ [b] := by
    rw [hpref_eq, hprefInit_eq]
  have hwhole : a :: rest = [a] ++ inner ++ [b] ++ tail := by
    rw [← hpref_decomp]; exact (List.take_append_drop k w).symm
  have hinner_pos : ∀ p q, [a] ++ inner = p ++ q → p ≠ [] → 0 < heightDelta V p := by
    intro p q hpq hpne
    have hp_len_ge1 : 1 ≤ p.length := List.length_pos_of_ne_nil hpne
    have hprefInit_len : prefInit.length = k - 1 := by
      rw [List.length_dropLast, hpref_len]
    have hp_len_lt : p.length < k := by
      have := congrArg List.length (hprefInit_eq.trans hpq)
      rw [hprefInit_len, List.length_append] at this
      omega
    have htake_p : w.take p.length = p := by
      have hw_eq : w = p ++ (q ++ [b] ++ tail) := by
        change a :: rest = _
        rw [hwhole, hpq]; simp [List.append_assoc]
      conv_lhs => rw [hw_eq]
      exact List.take_left
    rw [← htake_p]
    exact hmin p.length hp_len_ge1 hp_len_lt
  have hinner_pref : ∀ p q, inner = p ++ q → 0 ≤ heightDelta V p := by
    intro p q hpq
    have h := hinner_pos (a :: p) q (by simp [hpq]) (by simp)
    rw [heightDelta_cons, V.letterDelta_call ha] at h
    omega
  have hinner_nonneg : 0 ≤ heightDelta V inner := hinner_pref inner [] (by simp)
  have htot_pref : 1 + heightDelta V inner + V.letterDelta b = 0 := by
    change heightDelta V pref = 0 at hk0
    rw [hpref_decomp, heightDelta_append, heightDelta_append, heightDelta_singleton,
      heightDelta_singleton, V.letterDelta_call ha] at hk0
    omega
  have hb_ret : V.IsRet b := by
    rw [VPAlphabet.letterDelta_eq] at htot_pref
    rw [VPAlphabet.isRet_iff]
    cases hkb : V.kind b
    · rw [hkb] at htot_pref; dsimp only at htot_pref; omega
    · rw [hkb] at htot_pref; dsimp only at htot_pref; omega
    · rfl
  have hinner_tot : heightDelta V inner = 0 := by
    rw [V.letterDelta_ret hb_ret] at htot_pref; omega
  have hinner_wm : WellMatched V inner :=
    wellMatched_iff_heightDelta.mpr ⟨hinner_tot, hinner_pref⟩
  exact ⟨(inner, b, tail), hb_ret, hinner_wm, htail_wm, hwhole, hinner_pos⟩

/-- Recursive evaluation of well-matched words from generators `φ₀` on $\Sigma_{\mathrm{int}}$ and
`ψ₀` on $\Sigma_{\mathrm{call}} \times \Sigma_{\mathrm{ret}}$. -/
private def evalFreeR {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (φ₀ : { c : α // V.IsInt c } → R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O) :
    ∀ (w : List α), WellMatched V w → R
  | [], _ => 1
  | a :: rest, hwm =>
    match hka : V.kind a with
    | .int => φ₀ ⟨a, hka⟩ * evalFreeR φ₀ ψ₀ rest ((WellMatched.int hka).of_append_left hwm)
    | .ret =>
      absurd (hwm.prefix_heightDelta_nonneg [a] rest rfl) (by
        rw [heightDelta_singleton, V.letterDelta_ret hka]; omega)
    | .call =>
      let ⟨⟨inner, b, tail⟩, hb, hinner_wm, htail_wm, hwhole, _⟩ :=
        splitFirstMatchedCall V a rest hka hwm
      (ψ₀ ⟨a, hka⟩ ⟨b, hb⟩).1 (evalFreeR φ₀ ψ₀ inner hinner_wm) *
        evalFreeR φ₀ ψ₀ tail htail_wm
termination_by w => w.length
decreasing_by
  · simp
  · have hlen := congrArg List.length hwhole
    simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢; omega
  · have hlen := congrArg List.length hwhole
    simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢; omega

private theorem evalFreeR_nil {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (φ₀ : { c : α // V.IsInt c } → R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O) :
    evalFreeR (E := E) φ₀ ψ₀ [] .nil = 1 := by
  unfold evalFreeR; rfl

private theorem evalFreeR_int_cons {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (φ₀ : { c : α // V.IsInt c } → R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O)
    {c : α} (hc : V.IsInt c) {rest : List α} (hrest : WellMatched V rest) :
    evalFreeR (E := E) φ₀ ψ₀ (c :: rest) (.append (.int hc) hrest) =
      φ₀ ⟨c, hc⟩ * evalFreeR (E := E) φ₀ ψ₀ rest hrest := by
  rw [evalFreeR]
  have hkc : V.kind c = .int := hc
  split
  · rename_i hka; simp only [hkc] at hka; rfl
  · rename_i hka; rw [hkc] at hka; cases hka
  · rename_i hka; rw [hkc] at hka; cases hka

/-- Helper: if `w = [a] ++ inner ++ [b] ++ tail` where `inner`, `tail` are well-matched,
`a` is call, `b` is ret, and every nonempty prefix of `[a] ++ inner` has positive height delta,
then `splitFirstMatchedCall` recovers `(inner, b, tail)` uniquely. -/
private theorem splitFirstMatchedCall_eq {α : Type*} {V : VPAlphabet α}
    {a b : α} {inner tail : List α} (ha : V.IsCall a) (hb : V.IsRet b)
    (hinner : WellMatched V inner) (_htail : WellMatched V tail)
    (hpos : ∀ p q, [a] ++ inner = p ++ q → p ≠ [] → 0 < heightDelta V p)
    (hwm : WellMatched V (a :: (inner ++ [b] ++ tail))) :
    (splitFirstMatchedCall V a (inner ++ [b] ++ tail) ha hwm).1 = (inner, b, tail) := by
  obtain ⟨⟨inner', b', tail'⟩, hb', hinner', htail', hwhole', hpos'⟩ :=
    splitFirstMatchedCall V a (inner ++ [b] ++ tail) ha hwm
  dsimp only
  have heq : ([a] ++ inner ++ [b]) ++ tail = ([a] ++ inner' ++ [b']) ++ tail' := by
    simpa [List.append_assoc] using hwhole'
  have hlen : ([a] ++ inner ++ [b]).length = ([a] ++ inner' ++ [b']).length := by
    by_contra hne
    have hno : ∀ (x₁ x₂ t₁ t₂ : List α) (c₁ c₂ : α),
        WellMatched V x₁ → V.IsRet c₁ →
        (∀ p q, [a] ++ x₂ = p ++ q → p ≠ [] → 0 < heightDelta V p) →
        ([a] ++ x₁ ++ [c₁]) ++ t₁ = ([a] ++ x₂ ++ [c₂]) ++ t₂ →
        ([a] ++ x₁ ++ [c₁]).length < ([a] ++ x₂ ++ [c₂]).length → False := by
      intro x₁ x₂ t₁ t₂ c₁ c₂ hx₁ hc₁ hp₂ h12 hlt
      rcases List.append_eq_append_iff.mp h12 with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
      · have hsne : s ≠ [] := by
          intro h
          rw [h, List.append_nil] at hs
          have hlen := congrArg List.length hs
          omega
        have hs_last : ∃ s', s = s' ++ [c₂] := by
          refine ⟨s.dropLast, ?_⟩
          have hl := congrArg List.getLast? hs
          rw [List.getLast?_append_of_ne_nil _ hsne,
            List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at hl
          have hgs : s.getLast hsne = c₂ := by
            rw [List.getLast?_eq_some_getLast hsne] at hl
            exact Option.some.inj hl.symm
          conv_lhs => rw [← List.dropLast_append_getLast hsne, hgs]
        obtain ⟨s', rfl⟩ := hs_last
        have hpref2 : [a] ++ x₂ = ([a] ++ x₁ ++ [c₁]) ++ s' := by
          rw [← List.append_assoc] at hs
          exact List.append_inj_left' hs rfl
        have hgt0 := hp₂ ([a] ++ x₁ ++ [c₁]) s' hpref2 (by simp)
        have h0 : heightDelta V ([a] ++ x₁ ++ [c₁]) = 0 :=
          (WellMatched.wrap ha hc₁ hx₁).heightDelta_eq_zero
        omega
      · have hlen := congrArg List.length hs
        simp only [List.length_append, List.length_singleton] at hlen hlt; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno inner inner' tail tail' b b' hinner hb hpos' heq hlt
    · exact hno inner' inner tail' tail b' b hinner' hb' hpos heq.symm hgt
  have ⟨hpref, htail_eq⟩ := List.append_inj heq hlen
  have hpref' : (a :: inner) ++ [b] = (a :: inner') ++ [b'] := by simpa using hpref
  have ⟨hain, hb_eq⟩ := List.append_inj hpref' (by simp at hlen; simp; omega)
  have ⟨_, hinner_eq⟩ := List.cons.inj hain
  have hb_eq' : b = b' := (List.cons.inj hb_eq).1
  exact Prod.ext hinner_eq.symm (Prod.ext hb_eq'.symm htail_eq.symm)

private theorem evalFreeR_call_block {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R}
    (φ₀ : { c : α // V.IsInt c } → R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O)
    {a b : α} {inner tail : List α} (ha : V.IsCall a) (hb : V.IsRet b)
    (hinner : WellMatched V inner) (htail : WellMatched V tail)
    (hpos : ∀ p q, [a] ++ inner = p ++ q → p ≠ [] → 0 < heightDelta V p) :
    evalFreeR (E := E) φ₀ ψ₀ (a :: (inner ++ [b] ++ tail))
        (by simpa [List.append_assoc] using WellMatched.append (.wrap ha hb hinner) htail) =
      (ψ₀ ⟨a, ha⟩ ⟨b, hb⟩).1 (evalFreeR (E := E) φ₀ ψ₀ inner hinner) *
        evalFreeR (E := E) φ₀ ψ₀ tail htail := by
  rw [evalFreeR]
  have hka : V.kind a = .call := ha
  split
  · rename_i h; rw [hka] at h; cases h
  · rename_i h; rw [hka] at h; cases h
  · rename_i h
    have hsp := splitFirstMatchedCall_eq ha hb hinner htail hpos
      (by simpa [List.append_assoc] using WellMatched.append (.wrap ha hb hinner) htail)
    generalize hcall : splitFirstMatchedCall V a (inner ++ [b] ++ tail) h _ = res at hsp ⊢
    rcases res with ⟨⟨inner', b', tail'⟩, hb', hinner', htail', _, _⟩
    dsimp only at hsp ⊢
    rcases Prod.mk.inj hsp with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    rfl

private theorem evalFreeR_append {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (φ₀ : { c : α // V.IsInt c } → R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O) :
    ∀ (n : ℕ) (u v : List α), u.length = n →
      ∀ (hu : WellMatched V u) (hv : WellMatched V v),
      evalFreeR (E := E) φ₀ ψ₀ (u ++ v) (.append hu hv) =
        evalFreeR (E := E) φ₀ ψ₀ u hu * evalFreeR (E := E) φ₀ ψ₀ v hv := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hlen hu hv
    cases u with
    | nil => simp [evalFreeR_nil]
    | cons a rest =>
      cases hka : V.kind a with
      | ret =>
        exfalso
        have := hu.prefix_heightDelta_nonneg [a] rest rfl
        rw [heightDelta_singleton, V.letterDelta_ret hka] at this
        omega
      | int =>
        have hrest : WellMatched V rest := (WellMatched.int hka).of_append_left hu
        have hlt : rest.length < n := by simp at hlen; omega
        have h1 : (a :: rest) ++ v = a :: (rest ++ v) := rfl
        have h2 := evalFreeR_int_cons (E := E) φ₀ ψ₀ hka (.append hrest hv)
        have h3 := evalFreeR_int_cons (E := E) φ₀ ψ₀ hka hrest
        rw [show evalFreeR (E := E) φ₀ ψ₀ ((a :: rest) ++ v) (.append hu hv) =
            evalFreeR (E := E) φ₀ ψ₀ (a :: (rest ++ v)) (.append (.int hka) (.append hrest hv))
            from rfl, h2, ih rest.length hlt rest v rfl hrest hv, ← mul_assoc]
        congr 1
        exact h3.symm
      | call =>
        obtain ⟨⟨inner, b, tail⟩, hb, hinner, htail, hwhole, hpos⟩ :=
          splitFirstMatchedCall V a rest hka hu
        have hrest_eq : rest = inner ++ [b] ++ tail := by
          simpa [List.append_assoc] using hwhole
        subst hrest_eq
        have hlt : tail.length < n := by
          have := congrArg List.length hwhole; simp at this hlen; omega
        have h_lhs : (a :: (inner ++ [b] ++ tail)) ++ v = a :: (inner ++ [b] ++ (tail ++ v)) := by
          simp [List.append_assoc]
        have h1 := evalFreeR_call_block (E := E) φ₀ ψ₀ hka hb hinner (.append htail hv) hpos
        have h2 := evalFreeR_call_block (E := E) φ₀ ψ₀ hka hb hinner htail hpos
        have hcast : evalFreeR (E := E) φ₀ ψ₀ ((a :: (inner ++ [b] ++ tail)) ++ v) (.append hu hv) =
            evalFreeR (E := E) φ₀ ψ₀ (a :: (inner ++ [b] ++ (tail ++ v)))
              (by simpa [List.append_assoc] using
                WellMatched.append (.wrap hka hb hinner) (.append htail hv)) := by
          congr 1
        rw [hcast, h1, ih tail.length hlt tail v rfl htail hv, ← mul_assoc]
        congr 1
        exact h2.symm

private theorem evalFreeR_wrap {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (φ₀ : { c : α // V.IsInt c } → R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O)
    {a b : α} {w : List α} (ha : V.IsCall a) (hb : V.IsRet b) (hw : WellMatched V w) :
    evalFreeR (E := E) φ₀ ψ₀ ([a] ++ w ++ [b]) (.wrap ha hb hw) =
      (ψ₀ ⟨a, ha⟩ ⟨b, hb⟩).1 (evalFreeR (E := E) φ₀ ψ₀ w hw) := by
  have hpos : ∀ p q, [a] ++ w = p ++ q → p ≠ [] → 0 < heightDelta V p := by
    intro p q hpq hpne
    cases p with
    | nil => exact absurd rfl hpne
    | cons x p' =>
      have h1 : a :: w = x :: (p' ++ q) := by simpa using hpq
      have ⟨hxa, hrest⟩ := List.cons.inj h1
      subst hxa
      have hp' := hw.prefix_heightDelta_nonneg p' q hrest
      rw [heightDelta_cons, V.letterDelta_call ha]
      omega
  have h1 := evalFreeR_call_block (E := E) φ₀ ψ₀ ha hb hw .nil hpos
  simpa [evalFreeR_nil] using h1

/-- Evaluate a `StairFactorization` into `E.O` using `φ` on well-matched words and `ψ₀` on
call-return pairs. -/
private def evalStair {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (φ : WellMatchedWord V →* R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O) :
    StairFactorization V → E.O
  | .base x y => E.leftMulElem (φ x) * E.rightMulElem (φ y)
  | .step x y a b ha hb rest =>
    E.leftMulElem (φ x) * E.rightMulElem (φ y) * ψ₀ ⟨a, ha⟩ ⟨b, hb⟩ * evalStair φ ψ₀ rest

private theorem evalStair_compose {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (φ : WellMatchedWord V →* R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O)
    (s₁ s₂ : StairFactorization V) :
    evalStair φ ψ₀ (s₁.compose s₂) = evalStair φ ψ₀ s₁ * evalStair φ ψ₀ s₂ := by
  induction s₁ with
  | base x y =>
    cases s₂ with
    | base x' y' =>
      simp only [StairFactorization.compose, evalStair, map_mul,
        E.leftMulElem_mul, E.rightMulElem_mul]
      calc E.leftMulElem (φ x) * E.leftMulElem (φ x') *
              (E.rightMulElem (φ y) * E.rightMulElem (φ y'))
          = E.leftMulElem (φ x) * (E.leftMulElem (φ x') * E.rightMulElem (φ y)) *
              E.rightMulElem (φ y') := by simp only [mul_assoc]
        _ = E.leftMulElem (φ x) * (E.rightMulElem (φ y) * E.leftMulElem (φ x')) *
              E.rightMulElem (φ y') := by rw [E.leftMulElem_comm_rightMulElem]
        _ = E.leftMulElem (φ x) * E.rightMulElem (φ y) *
              (E.leftMulElem (φ x') * E.rightMulElem (φ y')) := by simp only [mul_assoc]
    | step x' y' a b ha hb rest =>
      simp only [StairFactorization.compose, evalStair, map_mul,
        E.leftMulElem_mul, E.rightMulElem_mul]
      calc E.leftMulElem (φ x) * E.leftMulElem (φ x') *
              (E.rightMulElem (φ y) * E.rightMulElem (φ y')) *
              ψ₀ ⟨a, ha⟩ ⟨b, hb⟩ * evalStair φ ψ₀ rest
          = E.leftMulElem (φ x) * (E.leftMulElem (φ x') * E.rightMulElem (φ y)) *
              E.rightMulElem (φ y') * ψ₀ ⟨a, ha⟩ ⟨b, hb⟩ * evalStair φ ψ₀ rest := by
            simp only [mul_assoc]
        _ = E.leftMulElem (φ x) * (E.rightMulElem (φ y) * E.leftMulElem (φ x')) *
              E.rightMulElem (φ y') * ψ₀ ⟨a, ha⟩ ⟨b, hb⟩ * evalStair φ ψ₀ rest := by
            rw [E.leftMulElem_comm_rightMulElem]
        _ = E.leftMulElem (φ x) * E.rightMulElem (φ y) *
              (E.leftMulElem (φ x') * E.rightMulElem (φ y') *
                ψ₀ ⟨a, ha⟩ ⟨b, hb⟩ * evalStair φ ψ₀ rest) := by simp only [mul_assoc]
  | step x y a b ha hb rest ih =>
    simp [StairFactorization.compose, evalStair, ih, mul_assoc]

/-- Proposition `ptn:Freeness_Ext-algebras` (existence, unconditional for all $\Sigma$ via
`FreeExtHom`): given $\varphi_0 : \Sigma_{\mathrm{int}} \to R$ and
$\psi_0 : \Sigma_{\mathrm{call}} \times \Sigma_{\mathrm{ret}} \to O$, construct the unique
`FreeExtHom Σ E` extending $(\varphi_0, \psi_0)$. -/
def freeExtHomOfGenerators {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (φ₀ : { c : α // V.IsInt c } → R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O) :
    FreeExtHom V E :=
  let φ : WellMatchedWord V →* R := {
    toFun := fun w => evalFreeR (E := E) φ₀ ψ₀ w.val w.prop
    map_one' := evalFreeR_nil (E := E) φ₀ ψ₀
    map_mul' := fun u v =>
      evalFreeR_append (E := E) φ₀ ψ₀ u.val.length u.val v.val rfl u.prop v.prop
  }
  {
    toFunR := φ
    toFunO := {
      toFun := fun c => evalStair φ ψ₀ (stairFactor c)
      map_one' := by
        have h1 : stairFactor (1 : Context V) = .base 1 1 :=
          stairFactorization_unique (by rw [stairFactor_toContext]; ext <;> rfl)
        rw [h1]; simp [evalStair]
      map_mul' := fun c₁ c₂ => by
        rw [stairFactor_mul, evalStair_compose]
    }
    map_apply := fun c w => by
      change (evalStair φ ψ₀ (stairFactor c)).1 (φ w) = φ (c.apply w)
      have hmain : ∀ s : StairFactorization V,
          (evalStair φ ψ₀ s).1 (φ w) = φ (s.toContext.apply w) := by
        intro s
        induction s with
        | base x y =>
          have hctx : (StairFactorization.base x y).toContext.apply w = x * w * y := by
            ext; simp [StairFactorization.toContext, Context.ofPair]
          rw [hctx, map_mul, map_mul]
          change φ x * (φ w * φ y) = φ x * φ w * φ y
          rw [mul_assoc]
        | step x y a b ha hb rest ih =>
          have hctx : (StairFactorization.step x y a b ha hb rest).toContext.apply w =
              x * (Context.ofCallRet ha hb).apply (rest.toContext.apply w) * y := by
            ext
            simp [StairFactorization.toContext, Context.ofPair, Context.ofCallRet,
              List.append_assoc]
          have hwrap : φ ((Context.ofCallRet ha hb).apply (rest.toContext.apply w)) =
              (ψ₀ ⟨a, ha⟩ ⟨b, hb⟩).1 (φ (rest.toContext.apply w)) := by
            have heq : (Context.ofCallRet ha hb).apply (rest.toContext.apply w) =
                ⟨[a] ++ (rest.toContext.apply w).val ++ [b],
                  .wrap ha hb (rest.toContext.apply w).prop⟩ :=
              WellMatchedWord.ext (Context.ofCallRet_apply ha hb _)
            rw [heq]
            exact evalFreeR_wrap (E := E) φ₀ ψ₀ ha hb (rest.toContext.apply w).prop
          rw [hctx, map_mul, map_mul, hwrap, ← ih]
          change φ x * ((ψ₀ ⟨a, ha⟩ ⟨b, hb⟩).1 ((evalStair φ ψ₀ rest).1 (φ w)) * φ y) =
            φ x * (ψ₀ ⟨a, ha⟩ ⟨b, hb⟩).1 ((evalStair φ ψ₀ rest).1 (φ w)) * φ y
          rw [mul_assoc]
      simpa [stairFactor_toContext] using hmain (stairFactor c)
    map_leftMul := fun w => by
      have h1 : stairFactor (Context.ofLeft w) = .base w 1 :=
        stairFactorization_unique (by
          rw [stairFactor_toContext]
          ext <;> simp [StairFactorization.toContext, Context.ofPair, Context.ofLeft])
      change evalStair φ ψ₀ (stairFactor (Context.ofLeft w)) = E.leftMulElem (φ w)
      rw [h1]; simp [evalStair]
    map_rightMul := fun w => by
      have h1 : stairFactor (Context.ofRight w) = .base 1 w :=
        stairFactorization_unique (by
          rw [stairFactor_toContext]
          ext <;> simp [StairFactorization.toContext, Context.ofPair, Context.ofRight])
      change evalStair φ ψ₀ (stairFactor (Context.ofRight w)) = E.rightMulElem (φ w)
      rw [h1]; simp [evalStair]
  }

@[simp]
theorem freeExtHomOfGenerators_int {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (φ₀ : { c : α // V.IsInt c } → R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O)
    (c : α) (hc : V.IsInt c) :
    (freeExtHomOfGenerators φ₀ ψ₀).toFunR ⟨[c], .int hc⟩ = φ₀ ⟨c, hc⟩ := by
  unfold freeExtHomOfGenerators
  simpa [evalFreeR_nil] using evalFreeR_int_cons (E := E) φ₀ ψ₀ hc .nil

@[simp]
theorem freeExtHomOfGenerators_callRet {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R}
    (φ₀ : { c : α // V.IsInt c } → R)
    (ψ₀ : { a : α // V.IsCall a } → { b : α // V.IsRet b } → E.O)
    (a b : α) (ha : V.IsCall a) (hb : V.IsRet b) :
    (freeExtHomOfGenerators φ₀ ψ₀).toFunO (Context.ofCallRet ha hb) = ψ₀ ⟨a, ha⟩ ⟨b, hb⟩ := by
  unfold freeExtHomOfGenerators
  have h1 : stairFactor (Context.ofCallRet ha hb) = .step 1 1 a b ha hb (.base 1 1) :=
    stairFactorization_unique (by
      rw [stairFactor_toContext]; ext <;>
        simp [StairFactorization.toContext, Context.ofPair, Context.ofCallRet])
  change evalStair _ ψ₀ (stairFactor (Context.ofCallRet ha hb)) = ψ₀ ⟨a, ha⟩ ⟨b, hb⟩
  rw [h1]; simp [evalStair, evalFreeR_nil]

/-- Proposition `ptn:Freeness_Ext-algebras` (uniqueness for `FreeExtHom`): two `FreeExtHom`s
agreeing on internal letters and single call-return pairs are equal. -/
theorem freeExtHom_unique {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f g : FreeExtHom V E)
    (hint : ∀ c (hc : V.IsInt c), f.toFunR ⟨[c], .int hc⟩ = g.toFunR ⟨[c], .int hc⟩)
    (hcr : ∀ a b (ha : V.IsCall a) (hb : V.IsRet b),
      f.toFunO (Context.ofCallRet ha hb) = g.toFunO (Context.ofCallRet ha hb)) :
    f = g := by
  have hR : f.toFunR = g.toFunR := by
    ext w
    rcases w with ⟨val, prop⟩
    induction prop with
    | nil => exact (map_one f.toFunR).trans (map_one g.toFunR).symm
    | int hc => exact hint _ hc
    | @wrap a b u ha hb hu ih =>
      have hw : (⟨[a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord V) =
          (Context.ofCallRet ha hb).apply ⟨u, hu⟩ :=
        WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩).symm
      rw [hw, ← f.map_apply, ← g.map_apply, hcr a b ha hb, ih]
    | @append u v hu hv ih1 ih2 =>
      have hw : (⟨u ++ v, .append hu hv⟩ : WellMatchedWord V) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
      rw [hw, map_mul, map_mul, ih1, ih2]
  have hO : f.toFunO = g.toFunO := by
    ext c : 1
    have hs : ∀ s : StairFactorization V, f.toFunO s.toContext = g.toFunO s.toContext := by
      intro s
      induction s with
      | base x y =>
        rw [StairFactorization.toContext, Context.ofPair_eq_mul, map_mul, map_mul,
          f.map_leftMul, g.map_leftMul, f.map_rightMul, g.map_rightMul, hR]
      | step x y a b ha hb rest ih =>
        rw [StairFactorization.toContext, Context.ofPair_eq_mul, map_mul, map_mul, map_mul,
          map_mul, map_mul, map_mul, f.map_leftMul, g.map_leftMul, f.map_rightMul,
          g.map_rightMul, hR, hcr a b ha hb, ih]
    simpa [stairFactor_toContext] using hs (stairFactor c)
  cases f; cases g; simp_all

end Papers.arxiv_2302_13116
