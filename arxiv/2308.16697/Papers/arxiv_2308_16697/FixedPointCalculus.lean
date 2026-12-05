module

public import Mathlib.Order.FixedPoints

/-!
# Complete-Lattice Fixed-Point Calculus Helpers

Lightweight complete-lattice least and greatest fixed-point combinators (`Order.lfp`, `Order.gfp`,
`Order.fix`) and their standard Knaster--Tarski rules, defined directly over raw endofunctions
`F : α → α` so they are definitionally compatible with Mathlib's `OrderHom.lfp` and `OrderHom.gfp`.
-/

@[expose] public section

namespace Order

/-- Fixed-point polarity tag: least (`mu`) or greatest (`nu`). -/
inductive FixKind : Type
  | mu
  | nu
  deriving DecidableEq, Repr

variable {α : Type*} [CompleteLattice α]

/-- Least fixed point of an endofunction `F : α → α` on a complete lattice. -/
def lfp (F : α → α) : α :=
  sInf {a | F a ≤ a}

/-- Greatest fixed point of an endofunction `F : α → α` on a complete lattice. -/
def gfp (F : α → α) : α :=
  sSup {a | a ≤ F a}

/-- Uniform fixed-point combinator dispatching on `FixKind`. -/
def fix : FixKind → (α → α) → α
  | .mu, F => lfp F
  | .nu, F => gfp F

@[simp] lemma fix_mu (F : α → α) : fix .mu F = lfp F := rfl
@[simp] lemma fix_nu (F : α → α) : fix .nu F = gfp F := rfl

lemma lfp_le {F : α → α} {a : α} (h : F a ≤ a) : lfp F ≤ a :=
  sInf_le h

lemma le_lfp {F : α → α} {a : α} (h : ∀ b, F b ≤ b → a ≤ b) : a ≤ lfp F :=
  le_sInf h

lemma le_gfp {F : α → α} {a : α} (h : a ≤ F a) : a ≤ gfp F :=
  le_sSup h

lemma gfp_le {F : α → α} {a : α} (h : ∀ b, b ≤ F b → b ≤ a) : gfp F ≤ a :=
  sSup_le h

lemma apply_lfp {F : α → α} (hF : Monotone F) : F (lfp F) = lfp F :=
  OrderHom.map_lfp ⟨F, hF⟩

lemma apply_gfp {F : α → α} (hF : Monotone F) : F (gfp F) = gfp F :=
  OrderHom.map_gfp ⟨F, hF⟩

lemma lfp_mono {F G : α → α} (h : ∀ a, F a ≤ G a) : lfp F ≤ lfp G :=
  le_sInf fun b hb ↦ sInf_le ((h b).trans hb)

lemma gfp_mono {F G : α → α} (h : ∀ a, F a ≤ G a) : gfp F ≤ gfp G :=
  sSup_le fun b hb ↦ le_sSup (hb.trans (h b))

end Order
