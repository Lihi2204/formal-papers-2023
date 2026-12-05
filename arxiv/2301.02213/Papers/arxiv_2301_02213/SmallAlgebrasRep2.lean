module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.PointAlgebra

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Representations of Small Algebras ($\mathbf{W}_{6,4}$, $\mathbf{W}_{6,5}$, $\mathbf{W}_{6,6}$,
$\mathbf{S}_6$)

Formalization of the second part of Section 6 (`main.tex:933-938`, Figure 2) of Peter Jipsen and
Jaš Šemrl, *Representable and diagonally representable weakening relation algebras*
(`arXiv:2301.02213v1`), establishing explicit representations (and non-diagonal representability)
for $\mathbf{W}_{6,4}$, $\mathbf{W}_{6,5}$, $\mathbf{W}_{6,6}$, and $\mathbf{S}_6$, together with
the weakening-closure counterexample `main_tex_933_formula_not_weakening`.

## Main declarations

- `main_tex_933_formula_not_weakening`: witness that the unclosed relation formula in
  `main.tex:933` is not a weakening relation.
- `algW64_isRepresentable`, `algW64_not_isRepresentableDiagonal`,
  `algW65_isRepresentable`, `algW65_not_isRepresentableDiagonal`,
  `algW66_isRepresentable`, `algW66_not_isRepresentableDiagonal`,
  `algS6_isRepresentable`, `algS6_not_isRepresentableDiagonal`: representations of the remaining
  algebras in Figure 2 (`main.tex:933-938`).

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 6:
- Representations of $\mathbf{W}_{6,4}, \mathbf{W}_{6,5}, \mathbf{W}_{6,6}, \mathbf{S}_6$
  (`main.tex:933-938`): `algW64_isRepresentable` through `algS6_not_isRepresentableDiagonal` and
  `main_tex_933_formula_not_weakening`.

## Formalization notes

- `main.tex:933` states that on $X = (\{0\} \times \mathbb{Q}) \cup (\{1\} \times \mathbb{Q})$
  ordered by $(i, p) \le (j, q) \iff p < q \text{ or } (p = q \text{ and } i = j)$, the element
  $a \in \mathbf{W}_{6,4}$ maps to $\{((i, p), (i, q)) \mid i = 0, 1,\, p < q\}$. That subset is
  not closed under two-sided composition with ${\le}$ (since $((0, 0), (0, 1))$ belongs to it and
  $(0, 1) \le (1, 2)$, whereas $((0, 0), (1, 2))$ does not; see
  `main_tex_933_formula_not_weakening`). Its weakening closure $\{((i, p), (j, q)) \mid p < q\}$
  yields the faithful representation `algW64_isRepresentable` (and similarly $\{((i, p), (j, q))
  \mid p < q\}$ on $\{0, 1, 2\} \times \mathbb{Q}$ in `main.tex:935` gives
  `algW65_isRepresentable`).

## Standard axioms

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### Representations of $\mathbf{W}_{6,4}$, $\mathbf{W}_{6,5}$, $\mathbf{W}_{6,6}$,
$\mathbf{S}_6$ (`main.tex:933-938`) -/

section SmallAlgebrasRepresentationsPart2

/-- Rational fiber poset `(ι × ℚ)` ordered by `(i, p) ≤ (j, q) ↔ p < q ∨ (p = q ∧ i = j)`
(`main.tex:933, 935`). -/
@[ext]
structure FiberRatPoset (ι : Type) : Type where
  /-- Fiber index. -/
  fiber : ι
  /-- Rational coordinate. -/
  val : ℚ
  deriving DecidableEq

instance {ι : Type} : PartialOrder (FiberRatPoset ι) where
  le u v := u.val < v.val ∨ (u.val = v.val ∧ u.fiber = v.fiber)
  le_refl _ := Or.inr ⟨rfl, rfl⟩
  le_trans u v w huv hvw := by
    rcases huv with hlt1 | ⟨heq1, hf1⟩ <;> rcases hvw with hlt2 | ⟨heq2, hf2⟩
    · exact Or.inl (lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
    · exact Or.inl (heq1.symm ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, hf1.trans hf2⟩
  le_antisymm u v huv hvu := by
    rcases huv with hlt1 | ⟨heq1, hf1⟩ <;> rcases hvu with hlt2 | ⟨heq2, _⟩
    · exact False.elim (lt_asymm hlt1 hlt2)
    · exact False.elim (ne_of_lt hlt1 heq2.symm)
    · exact False.elim (ne_of_lt hlt2 heq1.symm)
    · cases u
      cases v
      simp_all

/-- Literal relation `{((i, p), (i, q)) | i ∈ Bool, p < q}` printed in `main.tex:933`. -/
@[expose] def mainTex933LiteralRel : Set (FiberRatPoset Bool × FiberRatPoset Bool) :=
  {p | p.1.fiber = p.2.fiber ∧ p.1.val < p.2.val}

/-- Erratum witness for `main.tex:933`: on $X = (\{0\} \times \mathbb{Q}) \cup
(\{1\} \times \mathbb{Q})$ ordered by $(i, p) \le (j, q) \iff p < q \text{ or }
(p = q \text{ and } i = j)$, the literal relation $\{((i, p), (i, q)) \mid i \in \{0, 1\},\,
p < q\}$ printed in `main.tex:933` is not closed under two-sided composition with ${\le}$. -/
theorem main_tex_933_formula_not_weakening :
    ¬ IsWeakeningRelation mainTex933LiteralRel := by
  intro hw
  have h1 : (⟨false, 0⟩ : FiberRatPoset Bool) ≤ ⟨false, 0⟩ := le_rfl
  have h2 : ((⟨false, 0⟩, ⟨false, 1⟩) :
      FiberRatPoset Bool × FiberRatPoset Bool) ∈ mainTex933LiteralRel := ⟨rfl, by norm_num⟩
  have h3 : (⟨false, 1⟩ : FiberRatPoset Bool) ≤ ⟨true, 2⟩ := Or.inl (by norm_num)
  have hmem := (isWeakeningRelation_def mainTex933LiteralRel).mp hw h1 h2 h3
  simp [mainTex933LiteralRel] at hmem

private def fiberStrictLt {ι : Type} : WeakeningRel (FiberRatPoset ι) where
  carrier := {p : FiberRatPoset ι × FiberRatPoset ι | p.1.val < p.2.val}
  isWeakening := (isWeakeningRelation_def _).mpr fun u' u v v' hu'u huv hvv' ↦ by
    have h1 : u'.val ≤ u.val := by rcases hu'u with h | ⟨h, _⟩ <;> linarith
    have h2 : v.val ≤ v'.val := by rcases hvv' with h | ⟨h, _⟩ <;> linarith
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le huv h2)

private lemma mem_fiberStrictLt {ι : Type} (p : FiberRatPoset ι × FiberRatPoset ι) :
    p ∈ (fiberStrictLt : WeakeningRel (FiberRatPoset ι)) ↔ p.1.val < p.2.val := Iff.rfl

private def algW64ToFiberFun : AlgW64 → WeakeningRel (FiberRatPoset Bool)
  | .bot => ⊥
  | .a => fiberStrictLt
  | .one => 1
  | .zero => ~(1 : WeakeningRel (FiberRatPoset Bool))
  | .tildeA => ~fiberStrictLt
  | .top => ⊤

private lemma mem_algW64ToFiberFun_iff (x : AlgW64) (u v : FiberRatPoset Bool) :
    (u, v) ∈ algW64ToFiberFun x ↔
      match x with
      | .bot => False
      | .a => u.val < v.val
      | .one => u.val < v.val ∨ (u.val = v.val ∧ u.fiber = v.fiber)
      | .zero => u.val < v.val ∨ (u.val = v.val ∧ u.fiber ≠ v.fiber)
      | .tildeA => u.val ≤ v.val
      | .top => True := by
  cases x
  · exact WeakeningRel.mem_bot (u, v)
  · exact mem_fiberStrictLt (u, v)
  · exact WeakeningRel.mem_one (u, v)
  · rw [algW64ToFiberFun, WeakeningRel.mem_tilde, WeakeningRel.mem_one]
    change ¬ (v.val < u.val ∨ (v.val = u.val ∧ v.fiber = u.fiber)) ↔ _
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · simp [hlt, hlt.not_gt, hlt.ne, hlt.ne']
    · simp [heq, eq_comm]
    · simp [hgt, hgt.not_gt, hgt.ne, hgt.ne']
  · rw [algW64ToFiberFun, WeakeningRel.mem_tilde, mem_fiberStrictLt]
    exact not_lt
  · exact WeakeningRel.mem_top (u, v)

private lemma algW64_inf_val (x y : AlgW64) :
    x ⊓ y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .top, z | z, .top => z
      | .a, _ | _, .a => .a
      | .one, .one => .one
      | .one, .zero | .zero, .one => .a
      | .one, .tildeA | .tildeA, .one => .one
      | .zero, .zero => .zero
      | .zero, .tildeA | .tildeA, .zero => .zero
      | .tildeA, .tildeA => .tildeA := by
  cases x <;> cases y <;> decide

private lemma algW64_sup_val (x y : AlgW64) :
    x ⊔ y = match x, y with
      | .top, _ | _, .top => .top
      | .bot, z | z, .bot => z
      | .tildeA, _ | _, .tildeA => .tildeA
      | .one, .one => .one
      | .one, .zero | .zero, .one => .tildeA
      | .one, .a | .a, .one => .one
      | .zero, .zero => .zero
      | .zero, .a | .a, .zero => .zero
      | .a, .a => .a := by
  cases x <;> cases y <;> decide

private lemma algW64_tilde_val (x : AlgW64) :
    ~x = match x with
      | .bot => .top
      | .a => .tildeA
      | .one => .zero
      | .zero => .one
      | .tildeA => .a
      | .top => .bot := by
  cases x <;> decide

private lemma algW64_mul_val (x y : AlgW64) :
    x * y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .one, z | z, .one => z
      | .a, .a | .a, .zero | .zero, .a | .a, .tildeA | .tildeA, .a => .a
      | .zero, .zero => .one
      | .zero, .tildeA | .tildeA, .zero | .tildeA, .tildeA => .tildeA
      | .top, _ | _, .top => .top := by
  cases x <;> cases y <;> decide

private def algW64HomFiber : Hom AlgW64 (WeakeningRel (FiberRatPoset Bool)) where
  toFun := algW64ToFiberFun
  map_inf' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW64ToFiberFun (x ⊓ y) ↔
      (u, v) ∈ algW64ToFiberFun x ⊓ algW64ToFiberFun y
    rw [WeakeningRel.mem_inf, algW64_inf_val]
    simp only [mem_algW64ToFiberFun_iff]
    rcases u with ⟨fu, pu⟩
    rcases v with ⟨fv, pv⟩
    rcases lt_trichotomy pu pv with hlt | rfl | hgt
    · cases fu <;> cases fv <;> cases x <;> cases y <;> simp [hlt, hlt.le, hlt.ne]
    · cases fu <;> cases fv <;> cases x <;> cases y <;> simp
    · cases fu <;> cases fv <;> cases x <;> cases y <;> simp [hgt.not_gt, hgt.not_ge, hgt.ne']
  map_sup' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW64ToFiberFun (x ⊔ y) ↔
      (u, v) ∈ algW64ToFiberFun x ⊔ algW64ToFiberFun y
    rw [WeakeningRel.mem_sup, algW64_sup_val]
    simp only [mem_algW64ToFiberFun_iff]
    rcases u with ⟨fu, pu⟩
    rcases v with ⟨fv, pv⟩
    rcases lt_trichotomy pu pv with hlt | rfl | hgt
    · cases fu <;> cases fv <;> cases x <;> cases y <;> simp [hlt, hlt.le, hlt.ne]
    · cases fu <;> cases fv <;> cases x <;> cases y <;> simp
    · cases fu <;> cases fv <;> cases x <;> cases y <;> simp [hgt.not_gt, hgt.not_ge, hgt.ne']
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW64ToFiberFun (x * y) ↔
      (u, v) ∈ algW64ToFiberFun x * algW64ToFiberFun y
    rw [WeakeningRel.mem_mul, algW64_mul_val]
    simp only [mem_algW64ToFiberFun_iff]
    rcases u with ⟨fu, pu⟩
    rcases v with ⟨fv, pv⟩
    constructor
    · intro hxy
      cases x <;> cases y
      case bot.bot | bot.a | bot.one | bot.zero | bot.tildeA | bot.top
      | a.bot | one.bot | zero.bot | tildeA.bot | top.bot =>
        exact False.elim hxy
      case one.a | one.one | one.zero | one.tildeA | one.top =>
        exact ⟨⟨fu, pu⟩, Or.inr ⟨rfl, rfl⟩, hxy⟩
      case a.one | zero.one | tildeA.one | top.one =>
        exact ⟨⟨fv, pv⟩, hxy, Or.inr ⟨rfl, rfl⟩⟩
      case a.a =>
        exact ⟨⟨fu, (pu + pv) / 2⟩, by linarith, by linarith⟩
      case a.zero =>
        exact ⟨⟨fu, (pu + pv) / 2⟩, by linarith, Or.inl (by linarith)⟩
      case zero.a =>
        exact ⟨⟨fu, (pu + pv) / 2⟩, Or.inl (by linarith), by linarith⟩
      case a.tildeA | tildeA.a =>
        exact ⟨⟨fu, (pu + pv) / 2⟩, by linarith, by linarith⟩
      case zero.zero =>
        rcases hxy with hlt | ⟨rfl, hfib⟩
        · exact ⟨⟨!fu, (pu + pv) / 2⟩, Or.inl (by linarith), Or.inl (by linarith)⟩
        · subst hfib
          exact ⟨⟨!fu, pu⟩, Or.inr ⟨rfl, by simp⟩, Or.inr ⟨rfl, by simp⟩⟩
      case zero.tildeA =>
        rcases lt_or_eq_of_le hxy with hlt | rfl
        · exact ⟨⟨!fu, (pu + pv) / 2⟩, Or.inl (by linarith), by linarith⟩
        · exact ⟨⟨!fu, pu⟩, Or.inr ⟨rfl, by simp⟩, le_rfl⟩
      case tildeA.zero =>
        rcases lt_or_eq_of_le hxy with hlt | rfl
        · exact ⟨⟨!fv, (pu + pv) / 2⟩, by linarith, Or.inl (by linarith)⟩
        · exact ⟨⟨!fv, pu⟩, le_rfl, Or.inr ⟨rfl, by simp⟩⟩
      case tildeA.tildeA =>
        exact ⟨⟨fu, pu⟩, le_rfl, hxy⟩
      case a.top | tildeA.top =>
        exact ⟨⟨fu, pu + 1⟩, by linarith, trivial⟩
      case zero.top =>
        exact ⟨⟨!fu, pu⟩, Or.inr ⟨rfl, by simp⟩, trivial⟩
      case top.a | top.tildeA =>
        exact ⟨⟨fv, pv - 1⟩, trivial, by linarith⟩
      case top.zero =>
        exact ⟨⟨!fv, pv⟩, trivial, Or.inr ⟨rfl, by simp⟩⟩
      case top.top =>
        exact ⟨⟨fu, pu⟩, trivial, trivial⟩
    · rintro ⟨⟨fz, pz⟩, hxz, hzy⟩
      cases x <;> cases y
      case bot.bot | bot.a | bot.one | bot.zero | bot.tildeA | bot.top
      | a.bot | one.bot | zero.bot | tildeA.bot | top.bot =>
        first | exact False.elim hxz | exact False.elim hzy
      case one.a =>
        rcases hxz with h1 | ⟨rfl, _⟩
        · exact lt_trans h1 hzy
        · exact hzy
      case a.one =>
        rcases hzy with h2 | ⟨rfl, _⟩
        · exact lt_trans hxz h2
        · exact hxz
      case one.one =>
        rcases hxz with h1 | ⟨rfl, rfl⟩ <;> rcases hzy with h2 | ⟨rfl, rfl⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, rfl⟩
      case one.zero =>
        rcases hxz with h1 | ⟨hp1, hf1⟩
        · rcases hzy with h2 | ⟨hp2, _⟩
          · exact Or.inl (lt_trans h1 h2)
          · exact Or.inl (hp2 ▸ h1)
        · rcases hzy with h2 | ⟨hp2, hf2⟩
          · exact Or.inl (hp1.symm ▸ h2)
          · exact Or.inr ⟨hp1.trans hp2, fun h ↦ hf2 (hf1.symm.trans h)⟩
      case zero.one =>
        rcases hzy with h2 | ⟨hp2, hf2⟩
        · rcases hxz with h1 | ⟨hp1, _⟩
          · exact Or.inl (lt_trans h1 h2)
          · exact Or.inl (hp1.symm ▸ h2)
        · rcases hxz with h1 | ⟨hp1, hf1⟩
          · exact Or.inl (hp2 ▸ h1)
          · exact Or.inr ⟨hp1.trans hp2, fun h ↦ hf1 (h.trans hf2.symm)⟩
      case one.tildeA =>
        rcases hxz with h1 | ⟨rfl, _⟩
        · exact le_of_lt (lt_of_lt_of_le h1 hzy)
        · exact hzy
      case tildeA.one =>
        rcases hzy with h2 | ⟨rfl, _⟩
        · exact le_of_lt (lt_of_le_of_lt hxz h2)
        · exact hxz
      case a.a =>
        linarith
      case a.zero =>
        rcases hzy with h2 | ⟨rfl, _⟩ <;> linarith
      case zero.a =>
        rcases hxz with h1 | ⟨rfl, _⟩ <;> linarith
      case a.tildeA | tildeA.a =>
        linarith
      case zero.zero =>
        rcases hxz with h1 | ⟨rfl, hf1⟩ <;> rcases hzy with h2 | ⟨rfl, hf2⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl h1
        · exact Or.inl h2
        · have hfib : fu = fv := by cases fu <;> cases fv <;> cases fz <;> simp_all
          exact Or.inr ⟨rfl, hfib⟩
      case zero.tildeA =>
        rcases hxz with h1 | ⟨rfl, _⟩ <;> linarith
      case tildeA.zero =>
        rcases hzy with h2 | ⟨rfl, _⟩ <;> linarith
      case tildeA.tildeA =>
        linarith
      case one.top | a.top | zero.top | tildeA.top | top.one | top.a | top.zero | top.tildeA
      | top.top =>
        trivial
  map_one' := rfl
  map_tilde' x := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW64ToFiberFun (~x) ↔ (u, v) ∈ ~(algW64ToFiberFun x)
    rw [WeakeningRel.mem_tilde, algW64_tilde_val]
    simp only [mem_algW64ToFiberFun_iff]
    rcases u with ⟨fu, pu⟩
    rcases v with ⟨fv, pv⟩
    rcases lt_trichotomy pu pv with hlt | rfl | hgt
    · cases fu <;> cases fv <;> cases x <;> simp [hlt, hlt.le, hlt.ne, hlt.ne']
    · cases fu <;> cases fv <;> cases x <;> simp
    · cases fu <;> cases fv <;> cases x <;> simp [hgt.not_gt, hgt.not_ge, hgt.ne, hgt.ne']

/-- $\mathbf{W}_{6,4}$ is representable over $(\{0, 1\} \times \mathbb{Q}, \le)$
(`main.tex:933`). -/
theorem algW64_isRepresentable : IsRepresentable AlgW64 := by
  refine ⟨FiberRatPoset Bool, inferInstance, algW64HomFiber, ?_, ?_⟩
  · intro x y h
    have h00 : (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW64ToFiberFun x ↔
        (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW64ToFiberFun y := by
      change (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW64HomFiber x ↔
        (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW64HomFiber y
      rw [h]
    have h01 : (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW64ToFiberFun x ↔
        (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW64ToFiberFun y := by
      change (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW64HomFiber x ↔
        (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW64HomFiber y
      rw [h]
    have hlt : (⟨false, 0⟩, ⟨false, 1⟩) ∈ algW64ToFiberFun x ↔
        (⟨false, 0⟩, ⟨false, 1⟩) ∈ algW64ToFiberFun y := by
      change (⟨false, 0⟩, ⟨false, 1⟩) ∈ algW64HomFiber x ↔
        (⟨false, 0⟩, ⟨false, 1⟩) ∈ algW64HomFiber y
      rw [h]
    have hgt : (⟨false, 1⟩, ⟨false, 0⟩) ∈ algW64ToFiberFun x ↔
        (⟨false, 1⟩, ⟨false, 0⟩) ∈ algW64ToFiberFun y := by
      change (⟨false, 1⟩, ⟨false, 0⟩) ∈ algW64HomFiber x ↔
        (⟨false, 1⟩, ⟨false, 0⟩) ∈ algW64HomFiber y
      rw [h]
    simp only [mem_algW64ToFiberFun_iff] at h00 h01 hlt hgt
    norm_num at h00 h01 hlt hgt
    revert h00 h01 hlt hgt
    cases x <;> cases y <;> decide
  · rw [algW64HomFiber.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- $\mathbf{W}_{6,4}$ is not diagonal ($1 \cdot 0 = a \ne \bot$). -/
theorem algW64_not_isDiagonal : ¬ IsDiagonal AlgW64 := by
  rw [isDiagonal_iff]
  decide

/-- $\mathbf{W}_{6,4}$ is not diagonally representable. -/
theorem algW64_not_isRepresentableDiagonal : ¬ IsRepresentableDiagonal AlgW64 :=
  fun h ↦ algW64_not_isDiagonal ((isRepresentableDiagonal_iff).mp h).2

private def thirdFin3 (i j : Fin 3) : Fin 3 :=
  match i, j with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 1
  | 1, 0 => 2
  | 1, 1 => 0
  | 1, 2 => 0
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 0

private lemma thirdFin3_ne (i j : Fin 3) : i ≠ thirdFin3 i j ∧ thirdFin3 i j ≠ j := by
  revert i j
  decide

private def algW65ToFiberFun : AlgW65 → WeakeningRel (FiberRatPoset (Fin 3))
  | .bot => ⊥
  | .a => fiberStrictLt
  | .one => 1
  | .zero => ~(1 : WeakeningRel (FiberRatPoset (Fin 3)))
  | .tildeA => ~fiberStrictLt
  | .top => ⊤

private lemma mem_algW65ToFiberFun_iff (x : AlgW65) (u v : FiberRatPoset (Fin 3)) :
    (u, v) ∈ algW65ToFiberFun x ↔
      match x with
      | .bot => False
      | .a => u.val < v.val
      | .one => u.val < v.val ∨ (u.val = v.val ∧ u.fiber = v.fiber)
      | .zero => u.val < v.val ∨ (u.val = v.val ∧ u.fiber ≠ v.fiber)
      | .tildeA => u.val ≤ v.val
      | .top => True := by
  cases x
  · exact WeakeningRel.mem_bot (u, v)
  · exact mem_fiberStrictLt (u, v)
  · exact WeakeningRel.mem_one (u, v)
  · rw [algW65ToFiberFun, WeakeningRel.mem_tilde, WeakeningRel.mem_one]
    change ¬ (v.val < u.val ∨ (v.val = u.val ∧ v.fiber = u.fiber)) ↔ _
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · simp [hlt, hlt.not_gt, hlt.ne, hlt.ne']
    · simp [heq, eq_comm]
    · simp [hgt, hgt.not_gt, hgt.ne, hgt.ne']
  · rw [algW65ToFiberFun, WeakeningRel.mem_tilde, mem_fiberStrictLt]
    exact not_lt
  · exact WeakeningRel.mem_top (u, v)

private lemma algW65_inf_val (x y : AlgW65) :
    x ⊓ y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .top, z | z, .top => z
      | .a, _ | _, .a => .a
      | .one, .one => .one
      | .one, .zero | .zero, .one => .a
      | .one, .tildeA | .tildeA, .one => .one
      | .zero, .zero => .zero
      | .zero, .tildeA | .tildeA, .zero => .zero
      | .tildeA, .tildeA => .tildeA := by
  cases x <;> cases y <;> decide

private lemma algW65_sup_val (x y : AlgW65) :
    x ⊔ y = match x, y with
      | .top, _ | _, .top => .top
      | .bot, z | z, .bot => z
      | .tildeA, _ | _, .tildeA => .tildeA
      | .one, .one => .one
      | .one, .zero | .zero, .one => .tildeA
      | .one, .a | .a, .one => .one
      | .zero, .zero => .zero
      | .zero, .a | .a, .zero => .zero
      | .a, .a => .a := by
  cases x <;> cases y <;> decide

private lemma algW65_tilde_val (x : AlgW65) :
    ~x = match x with
      | .bot => .top
      | .a => .tildeA
      | .one => .zero
      | .zero => .one
      | .tildeA => .a
      | .top => .bot := by
  cases x <;> decide

private lemma algW65_mul_val (x y : AlgW65) :
    x * y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .one, z | z, .one => z
      | .a, .a | .a, .zero | .zero, .a | .a, .tildeA | .tildeA, .a => .a
      | .zero, .zero | .zero, .tildeA | .tildeA, .zero | .tildeA, .tildeA => .tildeA
      | .top, _ | _, .top => .top := by
  cases x <;> cases y <;> decide

private def algW65HomFiber : Hom AlgW65 (WeakeningRel (FiberRatPoset (Fin 3))) where
  toFun := algW65ToFiberFun
  map_inf' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW65ToFiberFun (x ⊓ y) ↔
      (u, v) ∈ algW65ToFiberFun x ⊓ algW65ToFiberFun y
    rw [WeakeningRel.mem_inf, algW65_inf_val]
    simp only [mem_algW65ToFiberFun_iff]
    by_cases hfib : u.fiber = v.fiber <;>
      rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · cases x <;> cases y <;> simp [hfib, hlt, hlt.le, hlt.ne]
    · cases x <;> cases y <;> simp [hfib, heq]
    · cases x <;> cases y <;> simp [hfib, hgt.not_gt, hgt.not_ge, hgt.ne']
    · cases x <;> cases y <;> simp [hfib, hlt, hlt.le, hlt.ne]
    · cases x <;> cases y <;> simp [hfib, heq]
    · cases x <;> cases y <;> simp [hfib, hgt.not_gt, hgt.not_ge, hgt.ne']
  map_sup' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW65ToFiberFun (x ⊔ y) ↔
      (u, v) ∈ algW65ToFiberFun x ⊔ algW65ToFiberFun y
    rw [WeakeningRel.mem_sup, algW65_sup_val]
    simp only [mem_algW65ToFiberFun_iff]
    by_cases hfib : u.fiber = v.fiber <;>
      rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · cases x <;> cases y <;> simp [hfib, hlt, hlt.le, hlt.ne]
    · cases x <;> cases y <;> simp [hfib, heq]
    · cases x <;> cases y <;> simp [hfib, hgt.not_gt, hgt.not_ge, hgt.ne']
    · cases x <;> cases y <;> simp [hfib, hlt, hlt.le, hlt.ne]
    · cases x <;> cases y <;> simp [hfib, heq]
    · cases x <;> cases y <;> simp [hfib, hgt.not_gt, hgt.not_ge, hgt.ne']
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW65ToFiberFun (x * y) ↔
      (u, v) ∈ algW65ToFiberFun x * algW65ToFiberFun y
    rw [WeakeningRel.mem_mul, algW65_mul_val]
    simp only [mem_algW65ToFiberFun_iff]
    rcases u with ⟨fu, pu⟩
    rcases v with ⟨fv, pv⟩
    obtain ⟨hk1, hk2⟩ := thirdFin3_ne fu fv
    constructor
    · intro hxy
      cases x <;> cases y
      case bot.bot | bot.a | bot.one | bot.zero | bot.tildeA | bot.top
      | a.bot | one.bot | zero.bot | tildeA.bot | top.bot =>
        exact False.elim hxy
      case one.a | one.one | one.zero | one.tildeA | one.top =>
        exact ⟨⟨fu, pu⟩, Or.inr ⟨rfl, rfl⟩, hxy⟩
      case a.one | zero.one | tildeA.one | top.one =>
        exact ⟨⟨fv, pv⟩, hxy, Or.inr ⟨rfl, rfl⟩⟩
      case a.a =>
        exact ⟨⟨fu, (pu + pv) / 2⟩, by linarith, by linarith⟩
      case a.zero =>
        exact ⟨⟨fu, (pu + pv) / 2⟩, by linarith, Or.inl (by linarith)⟩
      case zero.a =>
        exact ⟨⟨fu, (pu + pv) / 2⟩, Or.inl (by linarith), by linarith⟩
      case a.tildeA | tildeA.a =>
        exact ⟨⟨fu, (pu + pv) / 2⟩, by linarith, by linarith⟩
      case zero.zero =>
        rcases lt_or_eq_of_le hxy with hlt | rfl
        · exact ⟨⟨thirdFin3 fu fv, (pu + pv) / 2⟩,
            Or.inl (by linarith), Or.inl (by linarith)⟩
        · exact ⟨⟨thirdFin3 fu fv, pu⟩, Or.inr ⟨rfl, hk1⟩, Or.inr ⟨rfl, hk2⟩⟩
      case zero.tildeA =>
        rcases lt_or_eq_of_le hxy with hlt | rfl
        · exact ⟨⟨thirdFin3 fu fv, (pu + pv) / 2⟩, Or.inl (by linarith), by linarith⟩
        · exact ⟨⟨thirdFin3 fu fv, pu⟩, Or.inr ⟨rfl, hk1⟩, le_rfl⟩
      case tildeA.zero =>
        rcases lt_or_eq_of_le hxy with hlt | rfl
        · exact ⟨⟨thirdFin3 fu fv, (pu + pv) / 2⟩, by linarith, Or.inl (by linarith)⟩
        · exact ⟨⟨thirdFin3 fu fv, pu⟩, le_rfl, Or.inr ⟨rfl, hk2⟩⟩
      case tildeA.tildeA =>
        exact ⟨⟨fu, pu⟩, le_rfl, hxy⟩
      case a.top | tildeA.top =>
        exact ⟨⟨fu, pu + 1⟩, by linarith, trivial⟩
      case zero.top =>
        exact ⟨⟨thirdFin3 fu fv, pu⟩, Or.inr ⟨rfl, hk1⟩, trivial⟩
      case top.a | top.tildeA =>
        exact ⟨⟨fv, pv - 1⟩, trivial, by linarith⟩
      case top.zero =>
        exact ⟨⟨thirdFin3 fu fv, pv⟩, trivial, Or.inr ⟨rfl, hk2⟩⟩
      case top.top =>
        exact ⟨⟨fu, pu⟩, trivial, trivial⟩
    · rintro ⟨⟨fz, pz⟩, hxz, hzy⟩
      cases x <;> cases y
      case bot.bot | bot.a | bot.one | bot.zero | bot.tildeA | bot.top
      | a.bot | one.bot | zero.bot | tildeA.bot | top.bot =>
        first | exact False.elim hxz | exact False.elim hzy
      case one.a =>
        rcases hxz with h1 | ⟨rfl, _⟩
        · exact lt_trans h1 hzy
        · exact hzy
      case a.one =>
        rcases hzy with h2 | ⟨rfl, _⟩
        · exact lt_trans hxz h2
        · exact hxz
      case one.one =>
        rcases hxz with h1 | ⟨rfl, rfl⟩ <;> rcases hzy with h2 | ⟨rfl, rfl⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, rfl⟩
      case one.zero =>
        rcases hxz with h1 | ⟨hp1, hf1⟩
        · rcases hzy with h2 | ⟨hp2, _⟩
          · exact Or.inl (lt_trans h1 h2)
          · exact Or.inl (hp2 ▸ h1)
        · rcases hzy with h2 | ⟨hp2, hf2⟩
          · exact Or.inl (hp1.symm ▸ h2)
          · exact Or.inr ⟨hp1.trans hp2, fun h ↦ hf2 (hf1.symm.trans h)⟩
      case zero.one =>
        rcases hzy with h2 | ⟨hp2, hf2⟩
        · rcases hxz with h1 | ⟨hp1, _⟩
          · exact Or.inl (lt_trans h1 h2)
          · exact Or.inl (hp1.symm ▸ h2)
        · rcases hxz with h1 | ⟨hp1, hf1⟩
          · exact Or.inl (hp2 ▸ h1)
          · exact Or.inr ⟨hp1.trans hp2, fun h ↦ hf1 (h.trans hf2.symm)⟩
      case one.tildeA =>
        rcases hxz with h1 | ⟨rfl, _⟩
        · exact le_of_lt (lt_of_lt_of_le h1 hzy)
        · exact hzy
      case tildeA.one =>
        rcases hzy with h2 | ⟨rfl, _⟩
        · exact le_of_lt (lt_of_le_of_lt hxz h2)
        · exact hxz
      case a.a =>
        linarith
      case a.zero =>
        rcases hzy with h2 | ⟨rfl, _⟩ <;> linarith
      case zero.a =>
        rcases hxz with h1 | ⟨rfl, _⟩ <;> linarith
      case a.tildeA | tildeA.a =>
        linarith
      case zero.zero =>
        rcases hxz with h1 | ⟨rfl, _⟩ <;> rcases hzy with h2 | ⟨rfl, _⟩ <;> linarith
      case zero.tildeA =>
        rcases hxz with h1 | ⟨rfl, _⟩ <;> linarith
      case tildeA.zero =>
        rcases hzy with h2 | ⟨rfl, _⟩ <;> linarith
      case tildeA.tildeA =>
        linarith
      case one.top | a.top | zero.top | tildeA.top | top.one | top.a | top.zero | top.tildeA
      | top.top =>
        trivial
  map_one' := rfl
  map_tilde' x := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW65ToFiberFun (~x) ↔ (u, v) ∈ ~(algW65ToFiberFun x)
    rw [WeakeningRel.mem_tilde, algW65_tilde_val]
    simp only [mem_algW65ToFiberFun_iff]
    by_cases hfib : u.fiber = v.fiber <;>
      rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · cases x <;> simp [hfib, hlt, hlt.le, hlt.ne, hlt.ne']
    · cases x <;> simp [hfib, heq]
    · cases x <;> simp [hfib, hgt.not_gt, hgt.not_ge, hgt.ne, hgt.ne']
    · cases x <;> simp [hfib, hlt, hlt.le, hlt.ne, hlt.ne']
    · cases x <;> simp [hfib, heq, eq_comm]
    · cases x <;> simp [hfib, hgt.not_gt, hgt.not_ge, hgt.ne, hgt.ne']

/-- $\mathbf{W}_{6,5}$ is representable over $(\{0, 1, 2\} \times \mathbb{Q}, \le)$
(`main.tex:935`). -/
theorem algW65_isRepresentable : IsRepresentable AlgW65 := by
  refine ⟨FiberRatPoset (Fin 3), inferInstance, algW65HomFiber, ?_, ?_⟩
  · intro x y h
    have h00 : (⟨0, 0⟩, ⟨0, 0⟩) ∈ algW65ToFiberFun x ↔
        (⟨0, 0⟩, ⟨0, 0⟩) ∈ algW65ToFiberFun y := by
      change (⟨0, 0⟩, ⟨0, 0⟩) ∈ algW65HomFiber x ↔ (⟨0, 0⟩, ⟨0, 0⟩) ∈ algW65HomFiber y
      rw [h]
    have h01 : (⟨0, 0⟩, ⟨1, 0⟩) ∈ algW65ToFiberFun x ↔
        (⟨0, 0⟩, ⟨1, 0⟩) ∈ algW65ToFiberFun y := by
      change (⟨0, 0⟩, ⟨1, 0⟩) ∈ algW65HomFiber x ↔ (⟨0, 0⟩, ⟨1, 0⟩) ∈ algW65HomFiber y
      rw [h]
    have hlt : (⟨0, 0⟩, ⟨0, 1⟩) ∈ algW65ToFiberFun x ↔
        (⟨0, 0⟩, ⟨0, 1⟩) ∈ algW65ToFiberFun y := by
      change (⟨0, 0⟩, ⟨0, 1⟩) ∈ algW65HomFiber x ↔ (⟨0, 0⟩, ⟨0, 1⟩) ∈ algW65HomFiber y
      rw [h]
    have hgt : (⟨0, 1⟩, ⟨0, 0⟩) ∈ algW65ToFiberFun x ↔
        (⟨0, 1⟩, ⟨0, 0⟩) ∈ algW65ToFiberFun y := by
      change (⟨0, 1⟩, ⟨0, 0⟩) ∈ algW65HomFiber x ↔ (⟨0, 1⟩, ⟨0, 0⟩) ∈ algW65HomFiber y
      rw [h]
    simp only [mem_algW65ToFiberFun_iff] at h00 h01 hlt hgt
    norm_num at h00 h01 hlt hgt
    revert h00 h01 hlt hgt
    cases x <;> cases y <;> decide
  · rw [algW65HomFiber.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- $\mathbf{W}_{6,5}$ is not diagonal ($1 \cdot 0 = a \ne \bot$). -/
theorem algW65_not_isDiagonal : ¬ IsDiagonal AlgW65 := by
  rw [isDiagonal_iff]
  decide

/-- $\mathbf{W}_{6,5}$ is not diagonally representable. -/
theorem algW65_not_isRepresentableDiagonal : ¬ IsRepresentableDiagonal AlgW65 :=
  fun h ↦ algW65_not_isDiagonal ((isRepresentableDiagonal_iff).mp h).2

/-! #### $\mathbf{W}_{6,6}$ (`main.tex:937`) -/

private structure DisjointBoolRat : Type where
  side : Bool
  val : ℚ
  deriving DecidableEq

private instance : PartialOrder DisjointBoolRat where
  le u v := u.side = v.side ∧ u.val ≤ v.val
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, le_trans h1.2 h2.2⟩
  le_antisymm u v h1 h2 := by
    cases u
    cases v
    simp only [DisjointBoolRat.mk.injEq]
    exact ⟨h1.1, le_antisymm h1.2 h2.2⟩

private def w66A : WeakeningRel DisjointBoolRat where
  carrier := {p : DisjointBoolRat × DisjointBoolRat | p.1.side = p.2.side ∧ p.1.val < p.2.val}
  isWeakening := (isWeakeningRelation_def _).mpr fun _ _ _ _ hu'u huv hvv' ↦
    ⟨hu'u.1.trans (huv.1.trans hvv'.1), lt_of_le_of_lt hu'u.2 (lt_of_lt_of_le huv.2 hvv'.2)⟩

private lemma mem_w66A (p : DisjointBoolRat × DisjointBoolRat) :
    p ∈ w66A ↔ p.1.side = p.2.side ∧ p.1.val < p.2.val := Iff.rfl

private def algW66ToPosetFun : AlgW66 → WeakeningRel DisjointBoolRat
  | .bot => ⊥
  | .a => w66A
  | .one => 1
  | .zero => ~(1 : WeakeningRel DisjointBoolRat)
  | .tildeA => ~w66A
  | .top => ⊤

private lemma mem_algW66ToPosetFun_iff (x : AlgW66) (u v : DisjointBoolRat) :
    (u, v) ∈ algW66ToPosetFun x ↔
      match x with
      | .bot => False
      | .a => u.side = v.side ∧ u.val < v.val
      | .one => u.side = v.side ∧ u.val ≤ v.val
      | .zero => u.side ≠ v.side ∨ u.val < v.val
      | .tildeA => u.side ≠ v.side ∨ u.val ≤ v.val
      | .top => True := by
  cases x
  · exact WeakeningRel.mem_bot (u, v)
  · exact mem_w66A (u, v)
  · exact WeakeningRel.mem_one (u, v)
  · rw [algW66ToPosetFun, WeakeningRel.mem_tilde, WeakeningRel.mem_one]
    change ¬ (v.side = u.side ∧ v.val ≤ u.val) ↔ _
    by_cases hs : u.side = v.side <;> simp_all [eq_comm]
  · rw [algW66ToPosetFun, WeakeningRel.mem_tilde, mem_w66A]
    change ¬ (v.side = u.side ∧ v.val < u.val) ↔ _
    by_cases hs : u.side = v.side <;> simp_all [eq_comm]
  · exact WeakeningRel.mem_top (u, v)

private lemma algW66_inf_val (x y : AlgW66) :
    x ⊓ y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .top, z | z, .top => z
      | .a, _ | _, .a => .a
      | .one, .one => .one
      | .one, .zero | .zero, .one => .a
      | .one, .tildeA | .tildeA, .one => .one
      | .zero, .zero => .zero
      | .zero, .tildeA | .tildeA, .zero => .zero
      | .tildeA, .tildeA => .tildeA := by
  cases x <;> cases y <;> decide

private lemma algW66_sup_val (x y : AlgW66) :
    x ⊔ y = match x, y with
      | .top, _ | _, .top => .top
      | .bot, z | z, .bot => z
      | .tildeA, _ | _, .tildeA => .tildeA
      | .one, .one => .one
      | .one, .zero | .zero, .one => .tildeA
      | .one, .a | .a, .one => .one
      | .zero, .zero => .zero
      | .zero, .a | .a, .zero => .zero
      | .a, .a => .a := by
  cases x <;> cases y <;> decide

private lemma algW66_tilde_val (x : AlgW66) :
    ~x = match x with
      | .bot => .top
      | .a => .tildeA
      | .one => .zero
      | .zero => .one
      | .tildeA => .a
      | .top => .bot := by
  cases x <;> decide

private lemma algW66_mul_val (x y : AlgW66) :
    x * y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .one, z | z, .one => z
      | .a, .a => .a
      | .a, .zero | .zero, .a | .a, .tildeA | .tildeA, .a => .zero
      | .zero, .zero | .zero, .tildeA | .tildeA, .zero | .tildeA, .tildeA
      | .top, _ | _, .top => .top := by
  cases x <;> cases y <;> decide

private def algW66HomPoset : Hom AlgW66 (WeakeningRel DisjointBoolRat) where
  toFun := algW66ToPosetFun
  map_inf' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW66ToPosetFun (x ⊓ y) ↔
      (u, v) ∈ algW66ToPosetFun x ⊓ algW66ToPosetFun y
    rw [WeakeningRel.mem_inf, algW66_inf_val]
    simp only [mem_algW66ToPosetFun_iff]
    rcases u with ⟨su, pu⟩
    rcases v with ⟨sv, pv⟩
    rcases lt_trichotomy pu pv with hlt | rfl | hgt
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp [hlt, hlt.le]
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp [hgt.not_gt, hgt.not_ge]
  map_sup' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW66ToPosetFun (x ⊔ y) ↔
      (u, v) ∈ algW66ToPosetFun x ⊔ algW66ToPosetFun y
    rw [WeakeningRel.mem_sup, algW66_sup_val]
    simp only [mem_algW66ToPosetFun_iff]
    rcases u with ⟨su, pu⟩
    rcases v with ⟨sv, pv⟩
    rcases lt_trichotomy pu pv with hlt | rfl | hgt
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp [hlt, hlt.le]
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp [hgt.not_gt, hgt.not_ge]
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW66ToPosetFun (x * y) ↔
      (u, v) ∈ algW66ToPosetFun x * algW66ToPosetFun y
    rw [WeakeningRel.mem_mul, algW66_mul_val]
    simp only [mem_algW66ToPosetFun_iff]
    rcases u with ⟨su, pu⟩
    rcases v with ⟨sv, pv⟩
    constructor
    · intro hxy
      cases x <;> cases y
      case bot.bot | bot.a | bot.one | bot.zero | bot.tildeA | bot.top
      | a.bot | one.bot | zero.bot | tildeA.bot | top.bot =>
        exact False.elim hxy
      case one.a | one.one | one.zero | one.tildeA =>
        exact ⟨⟨su, pu⟩, ⟨rfl, le_rfl⟩, hxy⟩
      case one.top =>
        exact ⟨⟨su, pu⟩, ⟨rfl, le_rfl⟩, trivial⟩
      case a.one | zero.one | tildeA.one =>
        exact ⟨⟨sv, pv⟩, hxy, ⟨rfl, le_rfl⟩⟩
      case top.one =>
        exact ⟨⟨sv, pv⟩, trivial, ⟨rfl, le_rfl⟩⟩
      case a.a =>
        exact ⟨⟨su, (pu + pv) / 2⟩, ⟨rfl, by linarith [hxy.2]⟩, ⟨hxy.1, by linarith [hxy.2]⟩⟩
      case a.zero =>
        rcases hxy with hne | hlt
        · exact ⟨⟨su, pu + 1⟩, ⟨rfl, by linarith⟩, Or.inl hne⟩
        · by_cases hs : su = sv
          · subst hs
            exact ⟨⟨su, (pu + pv) / 2⟩, ⟨rfl, by linarith⟩, Or.inr (by linarith)⟩
          · exact ⟨⟨su, pu + 1⟩, ⟨rfl, by linarith⟩, Or.inl hs⟩
      case zero.a =>
        rcases hxy with hne | hlt
        · exact ⟨⟨sv, pv - 1⟩, Or.inl hne, ⟨rfl, by linarith⟩⟩
        · by_cases hs : su = sv
          · subst hs
            exact ⟨⟨su, (pu + pv) / 2⟩, Or.inr (by linarith), ⟨rfl, by linarith⟩⟩
          · exact ⟨⟨sv, pv - 1⟩, Or.inl hs, ⟨rfl, by linarith⟩⟩
      case a.tildeA =>
        rcases hxy with hne | hle
        · exact ⟨⟨su, pu + 1⟩, ⟨rfl, by linarith⟩, Or.inl hne⟩
        · by_cases hs : su = sv
          · subst hs
            exact ⟨⟨su, (pu + pv) / 2⟩, ⟨rfl, by linarith⟩, Or.inr (by linarith)⟩
          · exact ⟨⟨su, pu + 1⟩, ⟨rfl, by linarith⟩, Or.inl hs⟩
      case tildeA.a =>
        rcases hxy with hne | hle
        · exact ⟨⟨sv, pv - 1⟩, Or.inl hne, ⟨rfl, by linarith⟩⟩
        · by_cases hs : su = sv
          · subst hs
            exact ⟨⟨su, (pu + pv) / 2⟩, Or.inr (by linarith), ⟨rfl, by linarith⟩⟩
          · exact ⟨⟨sv, pv - 1⟩, Or.inl hs, ⟨rfl, by linarith⟩⟩
      case zero.zero | zero.tildeA | tildeA.zero | tildeA.tildeA =>
        exact ⟨⟨!su, pv - 1⟩, Or.inl (by cases su <;> simp), Or.inr (by linarith)⟩
      case top.zero | top.tildeA =>
        exact ⟨⟨su, pv - 1⟩, trivial, Or.inr (by linarith)⟩
      case a.top =>
        exact ⟨⟨su, pu + 1⟩, ⟨rfl, by linarith⟩, trivial⟩
      case tildeA.top =>
        exact ⟨⟨su, pu + 1⟩, Or.inr (by linarith), trivial⟩
      case zero.top =>
        exact ⟨⟨su, pu + 1⟩, Or.inr (by linarith), trivial⟩
      case top.top =>
        exact ⟨⟨su, pu⟩, trivial, trivial⟩
      case top.a =>
        exact ⟨⟨sv, pv - 1⟩, trivial, ⟨rfl, by linarith⟩⟩
    · rintro ⟨⟨sz, pz⟩, hxz, hzy⟩
      cases x <;> cases y
      case bot.bot | bot.a | bot.one | bot.zero | bot.tildeA | bot.top
      | a.bot | one.bot | zero.bot | tildeA.bot | top.bot =>
        first | exact False.elim hxz | exact False.elim hzy
      case one.a =>
        exact ⟨hxz.1.trans hzy.1, lt_of_le_of_lt hxz.2 hzy.2⟩
      case a.one =>
        exact ⟨hxz.1.trans hzy.1, lt_of_lt_of_le hxz.2 hzy.2⟩
      case one.one =>
        exact ⟨hxz.1.trans hzy.1, le_trans hxz.2 hzy.2⟩
      case one.zero | one.tildeA =>
        rcases hzy with h2 | h2'
        · exact Or.inl (fun h ↦ h2 (hxz.1.symm.trans h))
        · exact Or.inr (by linarith [hxz.2])
      case zero.one | tildeA.one =>
        rcases hxz with h1 | h1'
        · exact Or.inl (fun h ↦ h1 (h.trans hzy.1.symm))
        · exact Or.inr (by linarith [hzy.2])
      case a.a =>
        exact ⟨hxz.1.trans hzy.1, lt_trans hxz.2 hzy.2⟩
      case a.zero =>
        rcases hzy with h2 | h2'
        · exact Or.inl (fun h ↦ h2 (hxz.1.symm.trans h))
        · exact Or.inr (lt_trans hxz.2 h2')
      case a.tildeA =>
        rcases hzy with h2 | h2'
        · exact Or.inl (fun h ↦ h2 (hxz.1.symm.trans h))
        · exact Or.inr (lt_of_lt_of_le hxz.2 h2')
      case zero.a =>
        rcases hxz with h1 | h1'
        · exact Or.inl (fun h ↦ h1 (h.trans hzy.1.symm))
        · exact Or.inr (lt_trans h1' hzy.2)
      case tildeA.a =>
        rcases hxz with h1 | h1'
        · exact Or.inl (fun h ↦ h1 (h.trans hzy.1.symm))
        · exact Or.inr (lt_of_le_of_lt h1' hzy.2)
      case zero.zero | zero.tildeA | tildeA.zero | tildeA.tildeA | a.top | one.top | zero.top
      | tildeA.top | top.a | top.one | top.zero | top.tildeA | top.top =>
        trivial
  map_one' := rfl
  map_tilde' x := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW66ToPosetFun (~x) ↔ (u, v) ∈ ~(algW66ToPosetFun x)
    rw [WeakeningRel.mem_tilde, algW66_tilde_val]
    simp only [mem_algW66ToPosetFun_iff]
    rcases u with ⟨su, pu⟩
    rcases v with ⟨sv, pv⟩
    rcases lt_trichotomy pu pv with hlt | rfl | hgt
    · cases su <;> cases sv <;> cases x <;> simp [hlt, hlt.le]
    · cases su <;> cases sv <;> cases x <;> simp
    · cases su <;> cases sv <;> cases x <;> simp [hgt.not_gt, hgt.not_ge]

/-- $\mathbf{W}_{6,6}$ is representable over two disjoint copies of $(\mathbb{Q}, \le)$
(`main.tex:937`). -/
theorem algW66_isRepresentable : IsRepresentable AlgW66 := by
  refine ⟨DisjointBoolRat, inferInstance, algW66HomPoset, ?_, ?_⟩
  · intro x y h
    have h00 : (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW66ToPosetFun x ↔
        (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW66ToPosetFun y := by
      change (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW66HomPoset x ↔
        (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW66HomPoset y
      rw [h]
    have h01 : (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW66ToPosetFun x ↔
        (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW66ToPosetFun y := by
      change (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW66HomPoset x ↔
        (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW66HomPoset y
      rw [h]
    have hlt : (⟨false, 0⟩, ⟨false, 1⟩) ∈ algW66ToPosetFun x ↔
        (⟨false, 0⟩, ⟨false, 1⟩) ∈ algW66ToPosetFun y := by
      change (⟨false, 0⟩, ⟨false, 1⟩) ∈ algW66HomPoset x ↔
        (⟨false, 0⟩, ⟨false, 1⟩) ∈ algW66HomPoset y
      rw [h]
    have hgt : (⟨false, 1⟩, ⟨false, 0⟩) ∈ algW66ToPosetFun x ↔
        (⟨false, 1⟩, ⟨false, 0⟩) ∈ algW66ToPosetFun y := by
      change (⟨false, 1⟩, ⟨false, 0⟩) ∈ algW66HomPoset x ↔
        (⟨false, 1⟩, ⟨false, 0⟩) ∈ algW66HomPoset y
      rw [h]
    simp only [mem_algW66ToPosetFun_iff] at h00 h01 hlt hgt
    norm_num at h00 h01 hlt hgt
    revert h00 h01 hlt hgt
    cases x <;> cases y <;> decide
  · rw [algW66HomPoset.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- $\mathbf{W}_{6,6}$ is not diagonal ($1 \cdot 0 = a \ne \bot$). -/
theorem algW66_not_isDiagonal : ¬ IsDiagonal AlgW66 := by
  rw [isDiagonal_iff]
  decide

/-- $\mathbf{W}_{6,6}$ is not diagonally representable. -/
theorem algW66_not_isRepresentableDiagonal : ¬ IsRepresentableDiagonal AlgW66 :=
  fun h ↦ algW66_not_isDiagonal ((isRepresentableDiagonal_iff).mp h).2

/-! #### $\mathbf{S}_6$ via Isomorphism with `SugiharaEven 2` (`main.tex:908-916`) -/

private def algS6ToSugiharaEven2Fun : AlgS6 → SugiharaEven 2
  | .bot => ⟨-3, by omega, by omega, by omega⟩
  | .a => ⟨-2, by omega, by omega, by omega⟩
  | .zero => ⟨-1, by omega, by omega, by omega⟩
  | .one => ⟨1, by omega, by omega, by omega⟩
  | .tildeA => ⟨2, by omega, by omega, by omega⟩
  | .top => ⟨3, by omega, by omega, by omega⟩

private def sugiharaEven2ToAlgS6Fun (x : SugiharaEven 2) : AlgS6 :=
  if x.val ≤ -3 then .bot
  else if x.val = -2 then .a
  else if x.val = -1 then .zero
  else if x.val = 1 then .one
  else if x.val = 2 then .tildeA
  else .top

private def algS6ToSugiharaEven2 : Hom AlgS6 (SugiharaEven 2) where
  toFun := algS6ToSugiharaEven2Fun
  map_inf' x y := by
    ext
    cases x <;> cases y <;> decide
  map_sup' x y := by
    ext
    cases x <;> cases y <;> decide
  map_bot' := by
    ext
    decide
  map_top' := by
    ext
    decide
  map_mul' x y := by
    ext
    cases x <;> cases y <;> decide
  map_one' := by
    ext
    decide
  map_tilde' x := by
    ext
    cases x <;> decide

private lemma sugiharaEven2_val_cases (x : SugiharaEven 2) :
    x.val = -3 ∨ x.val = -2 ∨ x.val = -1 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by
  have hlo := x.lower
  have hhi := x.upper
  have hnz := x.ne_zero
  omega

private def sugiharaEven2ToAlgS6 : Hom (SugiharaEven 2) AlgS6 where
  toFun := sugiharaEven2ToAlgS6Fun
  map_inf' x y := by
    rcases sugiharaEven2_val_cases x with hx | hx | hx | hx | hx | hx <;>
      rcases sugiharaEven2_val_cases y with hy | hy | hy | hy | hy | hy <;>
      · simp only [sugiharaEven2ToAlgS6Fun, SugiharaEven.val_inf, hx, hy]
        decide
  map_sup' x y := by
    rcases sugiharaEven2_val_cases x with hx | hx | hx | hx | hx | hx <;>
      rcases sugiharaEven2_val_cases y with hy | hy | hy | hy | hy | hy <;>
      · simp only [sugiharaEven2ToAlgS6Fun, SugiharaEven.val_sup, hx, hy]
        decide
  map_bot' := by
    simp only [sugiharaEven2ToAlgS6Fun, SugiharaEven.val_bot]
    decide
  map_top' := by
    simp only [sugiharaEven2ToAlgS6Fun, SugiharaEven.val_top]
    decide
  map_mul' x y := by
    rcases sugiharaEven2_val_cases x with hx | hx | hx | hx | hx | hx <;>
      rcases sugiharaEven2_val_cases y with hy | hy | hy | hy | hy | hy <;>
      · simp only [sugiharaEven2ToAlgS6Fun, SugiharaEven.val_mul, sugiharaMul_def, hx, hy]
        decide
  map_one' := by
    simp only [sugiharaEven2ToAlgS6Fun, SugiharaEven.val_one]
    decide
  map_tilde' x := by
    rcases sugiharaEven2_val_cases x with hx | hx | hx | hx | hx | hx <;>
      · simp only [sugiharaEven2ToAlgS6Fun, SugiharaEven.val_tilde, hx]
        decide

/-- $\mathbf{S}_6$ (`AlgS6`) is representable over lexicographic $\mathbb{Q}^2$ via its
isomorphism with `SugiharaEven 2` (`main.tex:689, 908-916`). -/
theorem algS6_isRepresentable : IsRepresentable AlgS6 :=
  isRepresentable_of_equiv algS6ToSugiharaEven2 sugiharaEven2ToAlgS6
    (fun x ↦ by cases x <;> decide) (sugiharaEven_isRepresentable 2)

/-- $\mathbf{S}_6$ (`AlgS6`) is not diagonal ($1 \cdot 0 = 0 \ne \bot$). -/
theorem algS6_not_isDiagonal : ¬ IsDiagonal AlgS6 := by
  rw [isDiagonal_iff]
  decide

/-- $\mathbf{S}_6$ (`AlgS6`) is not diagonally representable. -/
theorem algS6_not_isRepresentableDiagonal : ¬ IsRepresentableDiagonal AlgS6 :=
  fun h ↦ algS6_not_isDiagonal ((isRepresentableDiagonal_iff).mp h).2

end SmallAlgebrasRepresentationsPart2

end Papers.arxiv_2301_02213
