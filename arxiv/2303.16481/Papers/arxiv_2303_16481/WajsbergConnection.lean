module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quantum-Wajsberg
   algebras", arXiv:2303.16481, https://arxiv.org/abs/2303.16481. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16481/README.md.
-/

public import Papers.arxiv_2303_16481.Defs

/-!
# Connections Between Quantum-Wajsberg Algebras, Wajsberg Algebras, and Quantum B-Algebras

This module formalizes Section 4 (*Connections with Wajsberg algebras*, lines 786–1018) of Lavinia
Corina Ciungu, *Quantum-Wajsberg algebras* (`arXiv:2303.16481`,
`main.tex`) inside `namespace Papers.arxiv_2303_16481`, reusing
`wSup`, `wInf`, `wLeQ` from `Papers.arxiv_2303_16481.Defs` and upstream equivalences from
`PaperLib.Logic.QuantumAlgebra.{BCKAlgebra,WajsbergEquivalence}`.

## Source correspondence

- `\label{cqbe-10}` (Def. 4.1) & `\label{qbe-130}` (Rem. 4.2): recalled in `Defs.lean` and
  `Preliminaries.lean`.
- `\label{cqbe-20}` (Prop. 4.3) & `\label{cqbe-30}` (Cor. 4.4): `wajsberg_toInvolutiveBEAlgebra`,
  `wInf_comm`, `wLeQ_of_wLe`, `wajsberg_wLe_trans`, `wLeQ_iff_wLe`.
- `\label{cqbe-60}` (Prop. 4.5): `wImp_wSup_left` (1), `wInf_wSup_self` (2), `wSup_wSup_right` (3),
  `wInf_left_comm_right` (4), `wImp_wInf_wInf_self` (5), `wInf_wImp_wNeg` (6), `wImp_wImp_wInf` (7),
  `wImp_wInf_right` (8), `wNeg_wImp_wInf_self` (9), `wInf_wInf_self` (10), `wInf_wLeQ_right` and
  `right_wLeQ_wSup` (11), `wInf_wInf_wInf` (12).
- `\label{cqbe-70}` (Thm. 4.6): `qw_isSupComm_iff_imp_cup_and_leQ_cup`,
  `qw_isSupComm_iff_forall_imp_cup_and_leQ_cup`.
- `\label{cqbe-90}` (Prop. 4.7): `wImp_wLeQ_of_wLeQ_right`, `wImp_wLeQ_of_wLeQ_left`,
  `wNeg_wLeQ_wNeg` (1), `wLeQ_wInf` (2), `wSup_wLeQ` (3), `wSup_wLeQ_wSup_right` and
  `wInf_wLeQ_wInf_right` (4).
- `\label{cqbe-100}` (Prop. 4.8): `wImp_wInf`.
- `\label{cqbe-110}` (Prop. 4.9): recalled in `Preliminaries.lean` (`wajsberg_toQW`).
- `\label{cqbe-120}` (Thm. 4.10): `qw_isSupComm_iff_le_imp_leQ`,
  `qw_toWajsbergAlgebraOfLeImpLeQ`, `qw_exists_wajsbergAlgebra_iff_le_imp_leQ`.
- `\label{cqbe-40}` (Prop. 4.11) & `\label{cqbe-40-10}` (Cor. 4.12):
  `wajsberg_toIntegralQuantumBAlgebra`, `qw_toIntegralQuantumBAlgebraOfIsSelfDistributive`, and
  unitality/commutativity theorems.
- `\label{cqbe-50}` (Ex. 4.13): `FiveElemWajsberg`, `FiveElemWajsberg.le_imp_leQ_witness`,
  `prodQuantumWajsbergAlgebra`, `prod_isSelfDistributive`, `bool_prod_bool_isSelfDistributive`,
  `bool_prod_bool_incomparable_and_comm_quantumB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16481

/-! ### Derived Lattice Operations, Quantum Order, and Identities in Wajsberg Algebras -/

section DerivedCalculus

open WajsbergAlgebra

/-- Prop. 4.3(1): every Wajsberg algebra induces an involutive BE algebra. -/
@[expose, instance_reducible]
def wajsberg_toInvolutiveBEAlgebra (X : Type*) [WajsbergAlgebra X] : InvolutiveBEAlgebra X :=
  WajsbergAlgebra.toInvolutiveBEAlgebra X

variable {X : Type*} [WajsbergAlgebra X]

/-- Reflexivity $x \le x$ for the Wajsberg order `wLe`. -/
@[scoped simp] theorem wLe_refl (x : X) : wLe x x := (wLe_def x x).2 (wImp_self x)

/-- De Morgan expression $x \wedge y = \neg(\neg x \vee \neg y)$ in a Wajsberg algebra. -/
theorem wInf_eq_wNeg_wSup_wNeg (x y : X) : wInf x y = wNeg (wSup (wNeg x) (wNeg y)) := by
  rw [wInf_def, wSup_def]
/-- Dual De Morgan expression $x \vee y = \neg(\neg x \wedge \neg y)$ in a Wajsberg algebra. -/
theorem wSup_eq_wNeg_wInf_wNeg (x y : X) : wSup x y = wNeg (wInf (wNeg x) (wNeg y)) := by
  rw [wInf_eq_wNeg_wSup_wNeg, wNeg_wNeg, wNeg_wNeg, wNeg_wNeg]
/-- Negation of a meet: $\neg(x \wedge y) = \neg x \vee \neg y$. -/
theorem wNeg_wInf (x y : X) : wNeg (wInf x y) = wSup (wNeg x) (wNeg y) := by
  rw [wInf_eq_wNeg_wSup_wNeg, wNeg_wNeg]
/-- Negation of a join: $\neg(x \vee y) = \neg x \wedge \neg y$. -/
theorem wNeg_wSup (x y : X) : wNeg (wSup x y) = wInf (wNeg x) (wNeg y) := by
  rw [wSup_eq_wNeg_wInf_wNeg, wNeg_wNeg]

variable (X) in
@[scoped simp] theorem wajsberg_toInvolutiveBEAlgebra_cup (x y : X) :
    @BEAlgebra.cup X (WajsbergAlgebra.toInvolutiveBEAlgebra X).toBEAlgebra x y = wSup x y := by
  rw [@BEAlgebra.cup_def X (WajsbergAlgebra.toInvolutiveBEAlgebra X).toBEAlgebra, wSup_def]; rfl
variable (X) in
@[scoped simp] theorem wajsberg_toInvolutiveBEAlgebra_cap (x y : X) :
    @InvolutiveBEAlgebra.cap X (WajsbergAlgebra.toInvolutiveBEAlgebra X) x y = wInf x y := by
  rw [@InvolutiveBEAlgebra.cap_def X (WajsbergAlgebra.toInvolutiveBEAlgebra X),
    toInvolutiveBEAlgebra_bCompl, toInvolutiveBEAlgebra_bCompl, toInvolutiveBEAlgebra_bCompl,
    toInvolutiveBEAlgebra_imp, toInvolutiveBEAlgebra_imp, ← wInf_def]
variable (X) in
@[scoped simp] theorem wajsberg_toInvolutiveBEAlgebra_leQ (x y : X) :
    @InvolutiveBEAlgebra.leQ X (WajsbergAlgebra.toInvolutiveBEAlgebra X) x y ↔ wLeQ x y := by
  rw [@InvolutiveBEAlgebra.leQ_iff X (WajsbergAlgebra.toInvolutiveBEAlgebra X),
    wajsberg_toInvolutiveBEAlgebra_cap, ← wLeQ_iff]

/-- Commutativity of `wSup` in any Wajsberg algebra: $x \vee y = y \vee x$. -/
theorem wSup_comm (x y : X) : wSup x y = wSup y x := by
  rw [wSup_def, wSup_def]; exact wImp_comm_sup x y
/-- Prop. 4.3(2): commutativity of `wInf`: $x \wedge y = y \wedge x$. -/
theorem wInf_comm (x y : X) : wInf x y = wInf y x := by
  rw [wInf_def, wImp_comm_sup, ← wInf_def]
/-- Idempotence of `wSup`: $x \vee x = x$. -/
@[simp, grind =] theorem wSup_self (x : X) : wSup x x = x := by
  rw [wSup_def, wImp_self, one_wImp]
/-- Idempotence of `wInf`: $x \wedge x = x$. -/
@[simp, grind =] theorem wInf_self (x : X) : wInf x x = x := by
  rw [wInf_eq_wNeg_wSup_wNeg, wSup_self, wNeg_wNeg]
/-- Prop. 4.3(3): in a Wajsberg algebra, $x \le y$ implies $x \le_Q y$. -/
theorem wLeQ_of_wLe {x y : X} (h : wLe x y) : wLeQ x y := by
  rw [wLeQ_iff, wInf_comm, wInf_def, wNeg_wImp_wNeg y x, (wLe_def x y).1 h, one_wImp, wNeg_wNeg]
/-- Prop. 4.3(4): transitivity of `wLe` in a Wajsberg algebra. -/
theorem wajsberg_wLe_trans {x y z : X} (hxy : wLe x y) (hyz : wLe y z) : wLe x z :=
  wLe_trans hxy hyz
/-- Cor. 4.4: equivalence $\le_Q \iff \le$ in any Wajsberg algebra. -/
theorem wLeQ_iff_wLe (x y : X) : wLeQ x y ↔ wLe x y :=
  ⟨fun h ↦ (toInvolutiveBEAlgebra_le X x y).1 <|
    @InvolutiveBEAlgebra.le_of_leQ X (WajsbergAlgebra.toInvolutiveBEAlgebra X) x y
      ((wajsberg_toInvolutiveBEAlgebra_leQ X x y).2 h),
    wLeQ_of_wLe⟩
/-- Contraposition of `wLe`: $\neg x \le \neg y \iff y \le x$. -/
theorem wNeg_wLe_wNeg_iff (x y : X) : wLe (wNeg x) (wNeg y) ↔ wLe y x := by
  rw [wLe_def, wNeg_wImp_wNeg, ← wLe_def]

private lemma wLe_wSup_left (x y : X) : wLe x (wSup x y) := by
  have h := @InvolutiveBEAlgebra.le_cup_left X (WajsbergAlgebra.toInvolutiveBEAlgebra X) x y
  rwa [wajsberg_toInvolutiveBEAlgebra_cup, toInvolutiveBEAlgebra_le] at h
private lemma wLe_wSup_right (x y : X) : wLe y (wSup x y) := by
  rw [wSup_comm]; exact wLe_wSup_left y x
private lemma wSup_wLe_of_wLe {x y z : X} (hx : wLe x z) (hy : wLe y z) : wLe (wSup x y) z := by
  have h1 : wLe (wImp z x) (wImp y x) := wLe_wImp_left hy x
  have h2 : wLe (wSup y x) (wSup z x) := by rw [wSup_def, wSup_def]; exact wLe_wImp_left h1 x
  have hz : wSup z x = z := by rw [wSup_comm, wSup_def, (wLe_def x z).1 hx, one_wImp]
  rw [wSup_comm x y]; rwa [hz] at h2
private lemma wInf_wLe_left (x y : X) : wLe (wInf x y) x := by
  rw [← wNeg_wLe_wNeg_iff, wNeg_wInf]; exact wLe_wSup_left (wNeg x) (wNeg y)
private lemma wInf_wLe_right (x y : X) : wLe (wInf x y) y := by
  rw [wInf_comm]; exact wInf_wLe_left y x
private lemma wLe_wInf_of_wLe {x y z : X} (hy : wLe x y) (hz : wLe x z) : wLe x (wInf y z) := by
  rw [← wNeg_wLe_wNeg_iff, wNeg_wInf]
  exact wSup_wLe_of_wLe ((wNeg_wLe_wNeg_iff y x).2 hy) ((wNeg_wLe_wNeg_iff z x).2 hz)

/-- Associativity of `wInf`: $(x \wedge y) \wedge z = x \wedge (y \wedge z)$. -/
theorem wInf_assoc (x y z : X) : wInf (wInf x y) z = wInf x (wInf y z) := by
  refine wLe_antisymm ?_ ?_
  · exact wLe_wInf_of_wLe (wLe_trans (wInf_wLe_left _ _) (wInf_wLe_left _ _))
      (wLe_wInf_of_wLe (wLe_trans (wInf_wLe_left _ _) (wInf_wLe_right _ _)) (wInf_wLe_right _ _))
  · exact wLe_wInf_of_wLe
      (wLe_wInf_of_wLe (wInf_wLe_left _ _) (wLe_trans (wInf_wLe_right _ _) (wInf_wLe_left _ _)))
      (wLe_trans (wInf_wLe_right _ _) (wInf_wLe_right _ _))

/-- Absorption identity $x \to (x \wedge y) = x \to y$ in any Wajsberg algebra. -/
@[scoped simp] theorem wImp_wInf_self (x y : X) : wImp x (wInf x y) = wImp x y := by
  calc
    wImp x (wInf x y) = wImp (wNeg (wInf x y)) (wNeg x) := (wNeg_wImp_wNeg (wInf x y) x).symm
    _ = wImp (wImp (wImp (wNeg y) (wNeg x)) (wNeg x)) (wNeg x) := by
          rw [wNeg_wInf, wSup_comm, wSup_def]
    _ = wImp (wNeg y) (wNeg x) :=
          @BCKAlgebra.bckImp_bckImp_bckImp X (toBoundedBCKAlgebra X).toBCKAlgebra (wNeg x) (wNeg y)
    _ = wImp x y := wNeg_wImp_wNeg y x

/-- Prop. 4.5(1): $(y \vee x) \to y = x \to y$. -/
@[scoped simp] theorem wImp_wSup_left (x y : X) : wImp (wSup y x) y = wImp x y := by
  rw [← wNeg_wImp_wNeg y (wSup y x), wNeg_wSup, wImp_wInf_self, wNeg_wImp_wNeg]
/-- Prop. 4.5(2): $x \wedge (x \vee y) = x$. -/
@[simp, grind =] theorem wInf_wSup_self (x y : X) : wInf x (wSup x y) = x :=
  (wLeQ_iff.1 ((wLeQ_iff_wLe x (wSup x y)).2 (wLe_wSup_left x y))).symm
/-- Prop. 4.5(3): $(y \vee x) \vee y = x \vee y$. -/
@[simp, grind =] theorem wSup_wSup_right (x y : X) : wSup (wSup y x) y = wSup x y := by
  rw [wSup_def (wSup y x) y, wImp_wSup_left, ← wSup_def]
/-- Prop. 4.5(4): $(x \wedge y) \wedge z = y \wedge (x \wedge z)$. -/
theorem wInf_left_comm_right (x y z : X) : wInf (wInf x y) z = wInf y (wInf x z) := by
  rw [wInf_comm x y, wInf_assoc]
/-- Prop. 4.5(5): $x \to ((x \wedge y) \wedge x) = x \to y$. -/
@[scoped simp] theorem wImp_wInf_wInf_self (x y : X) : wImp x (wInf (wInf x y) x) = wImp x y := by
  rw [wInf_comm (wInf x y) x, wImp_wInf_self, wImp_wInf_self]

/-- Prop. 4.5(6): $x \wedge (\neg x \to y) = x$. -/
@[simp, grind =] theorem wInf_wImp_wNeg (x y : X) : wInf x (wImp (wNeg x) y) = x := by
  have h0y : wLe (wNeg wOne) y := (wLe_def _ _).2 (wNeg_one_wImp y)
  have hmono : wLe (wImp (wNeg x) (wNeg wOne)) (wImp (wNeg x) y) :=
    @BCKAlgebra.bckImp_mono_right X (toBoundedBCKAlgebra X).toBCKAlgebra _ _ h0y (wNeg x)
  rw [← wNeg_eq_wImp_wNeg_one, wNeg_wNeg] at hmono
  exact (wLeQ_iff.1 (wLeQ_of_wLe hmono)).symm

/-- Prop. 4.5(7): $(x \to y) \to (x \wedge y) = x$. -/
theorem wImp_wImp_wInf (x y : X) : wImp (wImp x y) (wInf x y) = x := by
  have h6 : wInf (wNeg x) (wImp x y) = wNeg x := by
    simpa only [wNeg_wNeg] using wInf_wImp_wNeg (wNeg x) y
  have hcomm_neg : wImp (wImp x y) (wNeg x) = wImp x (wNeg (wImp x y)) := by
    rw [wNeg_eq_wImp_wNeg_one x, wNeg_eq_wImp_wNeg_one (wImp x y), wImp_swap]
  calc
    wImp (wImp x y) (wInf x y)
      = wImp (wNeg (wInf x y)) (wNeg (wImp x y)) := (wNeg_wImp_wNeg (wInf x y) (wImp x y)).symm
    _ = wImp (wImp (wImp x y) (wNeg x)) (wNeg (wImp x y)) := by
          rw [wNeg_wInf, wSup_comm, wSup_def, wNeg_wImp_wNeg y x]
    _ = wSup x (wNeg (wImp x y)) := by rw [hcomm_neg, ← wSup_def]
    _ = wNeg (wInf (wNeg x) (wImp x y)) := by rw [wSup_eq_wNeg_wInf_wNeg, wNeg_wNeg]
    _ = x := by rw [h6, wNeg_wNeg]

/-- Prop. 4.5(8): $(z \wedge x) \to (y \wedge x) = (z \wedge x) \to y$. -/
theorem wImp_wInf_right (x y z : X) : wImp (wInf z x) (wInf y x) = wImp (wInf z x) y := by
  have hcap_imp : ∀ a b c : X, wImp (wInf a b) c = wImp (wImp b a) (wImp b c) := by
    intro a b c
    simpa only [wajsberg_toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_imp] using
      @InvolutiveBEAlgebra.cap_imp X (WajsbergAlgebra.toInvolutiveBEAlgebra X) a b c
  rw [hcap_imp, wInf_comm y x, wImp_wInf_self, ← hcap_imp]

/-- Prop. 4.5(9): $\neg(x \to y) \wedge x = \neg(x \to y)$. -/
@[simp, grind =] theorem wNeg_wImp_wInf_self (x y : X) :
    wInf (wNeg (wImp x y)) x = wNeg (wImp x y) := by
  have hle : wLe (wNeg x) (wImp x y) := by
    refine (wLeQ_iff_wLe _ _).1 ?_
    rw [wLeQ_iff]
    simpa only [wNeg_wNeg] using (wInf_wImp_wNeg (wNeg x) y).symm
  have hle' : wLe (wNeg (wImp x y)) x := by rw [← wNeg_wLe_wNeg_iff, wNeg_wNeg]; exact hle
  exact (wLeQ_iff.1 (wLeQ_of_wLe hle')).symm

/-- Prop. 4.5(10): $(x \wedge y) \wedge y = x \wedge y$. -/
@[simp, grind =] theorem wInf_wInf_self (x y : X) : wInf (wInf x y) y = wInf x y := by
  rw [wInf_assoc, wInf_self]
/-- Prop. 4.5(11a): $x \wedge y \le_Q y$. -/
theorem wInf_wLeQ_right (x y : X) : wLeQ (wInf x y) y := (wLeQ_iff_wLe _ _).2 (wInf_wLe_right x y)
/-- Prop. 4.5(11b): $y \le_Q x \vee y$. -/
theorem right_wLeQ_wSup (x y : X) : wLeQ y (wSup x y) := (wLeQ_iff_wLe _ _).2 (wLe_wSup_right x y)
/-- Prop. 4.5(12): $(x \wedge y) \wedge (y \wedge z) = (x \wedge y) \wedge z$.
-/
theorem wInf_wInf_wInf (x y z : X) : wInf (wInf x y) (wInf y z) = wInf (wInf x y) z := by
  rw [← wInf_assoc, wInf_wInf_self]

/-- Prop. 4.7(1a): $x \le_Q y$ implies $z \to x \le_Q z \to y$. -/
theorem wImp_wLeQ_of_wLeQ_right {x y : X} (h : wLeQ x y) (z : X) : wLeQ (wImp z x) (wImp z y) :=
  (wLeQ_iff_wLe _ _).2 <|
    @BCKAlgebra.bckImp_mono_right X (toBoundedBCKAlgebra X).toBCKAlgebra _ _
      ((wLeQ_iff_wLe x y).1 h) z
/-- Prop. 4.7(1b): $x \le_Q y$ implies $y \to z \le_Q x \to z$. -/
theorem wImp_wLeQ_of_wLeQ_left {x y : X} (h : wLeQ x y) (z : X) : wLeQ (wImp y z) (wImp x z) :=
  (wLeQ_iff_wLe _ _).2 (wLe_wImp_left ((wLeQ_iff_wLe x y).1 h) z)
/-- Prop. 4.7(1c): $x \le_Q y$ implies $\neg y \le_Q \neg x$. -/
theorem wNeg_wLeQ_wNeg {x y : X} (h : wLeQ x y) : wLeQ (wNeg y) (wNeg x) :=
  (wLeQ_iff_wLe _ _).2 ((wNeg_wLe_wNeg_iff y x).2 ((wLeQ_iff_wLe x y).1 h))
/-- Prop. 4.7(2): $x \le_Q y$ and $x \le_Q z$ imply $x \le_Q y \wedge z$. -/
theorem wLeQ_wInf {x y z : X} (hy : wLeQ x y) (hz : wLeQ x z) : wLeQ x (wInf y z) :=
  (wLeQ_iff_wLe _ _).2 (wLe_wInf_of_wLe ((wLeQ_iff_wLe x y).1 hy) ((wLeQ_iff_wLe x z).1 hz))
/-- Prop. 4.7(3): $y \le_Q x$ and $z \le_Q x$ imply $y \vee z \le_Q x$. -/
theorem wSup_wLeQ {x y z : X} (hy : wLeQ y x) (hz : wLeQ z x) : wLeQ (wSup y z) x :=
  (wLeQ_iff_wLe _ _).2 (wSup_wLe_of_wLe ((wLeQ_iff_wLe y x).1 hy) ((wLeQ_iff_wLe z x).1 hz))
/-- Prop. 4.7(4a): $x \le_Q y$ implies $x \vee z \le_Q y \vee z$. -/
theorem wSup_wLeQ_wSup_right {x y : X} (h : wLeQ x y) (z : X) : wLeQ (wSup x z) (wSup y z) := by
  rw [wSup_def, wSup_def]; exact wImp_wLeQ_of_wLeQ_left (wImp_wLeQ_of_wLeQ_left h z) z
/-- Prop. 4.7(4b): $x \le_Q y$ implies $x \wedge z \le_Q y \wedge z$. -/
theorem wInf_wLeQ_wInf_right {x y : X} (h : wLeQ x y) (z : X) : wLeQ (wInf x z) (wInf y z) := by
  rw [wInf_eq_wNeg_wSup_wNeg, wInf_eq_wNeg_wSup_wNeg]
  exact wNeg_wLeQ_wNeg (wSup_wLeQ_wSup_right (wNeg_wLeQ_wNeg h) (wNeg z))

/-- Prop. 4.8: $x \to (y \wedge z) = (x \to y) \wedge (x \to z)$. -/
theorem wImp_wInf (x y z : X) : wImp x (wInf y z) = wInf (wImp x y) (wImp x z) := by
  have hiff : ∀ u : X, wLe u (wImp x (wInf y z)) ↔ wLe u (wInf (wImp x y) (wImp x z)) := by
    intro u
    have hcomm : ∀ a b c : X, wLe c (wImp b a) ↔ wLe b (wImp c a) :=
      fun a b c ↦ @BCKAlgebra.le_bckImp_comm X (toBoundedBCKAlgebra X).toBCKAlgebra a b c
    calc
      wLe u (wImp x (wInf y z))
        ↔ wLe u (wImp (wSup (wNeg y) (wNeg z)) (wNeg x)) := by
            rw [← wNeg_wImp_wNeg (wInf y z) x, wNeg_wInf]
      _ ↔ wLe (wSup (wNeg y) (wNeg z)) (wImp u (wNeg x)) := hcomm _ _ _
      _ ↔ wLe (wNeg y) (wImp u (wNeg x)) ∧ wLe (wNeg z) (wImp u (wNeg x)) :=
            ⟨fun h ↦ ⟨wLe_trans (wLe_wSup_left _ _) h, wLe_trans (wLe_wSup_right _ _) h⟩,
              fun ⟨h1, h2⟩ ↦ wSup_wLe_of_wLe h1 h2⟩
      _ ↔ wLe u (wImp x y) ∧ wLe u (wImp x z) := by
            rw [hcomm (wNeg x) u (wNeg y), hcomm (wNeg x) u (wNeg z),
              wNeg_wImp_wNeg, wNeg_wImp_wNeg]
      _ ↔ wLe u (wInf (wImp x y) (wImp x z)) :=
            ⟨fun ⟨h1, h2⟩ ↦ wLe_wInf_of_wLe h1 h2,
              fun h ↦ ⟨wLe_trans h (wInf_wLe_left _ _), wLe_trans h (wInf_wLe_right _ _)⟩⟩
  exact wLe_antisymm ((hiff _).1 (wLe_refl _)) ((hiff _).2 (wLe_refl _))

end DerivedCalculus

/-! ### Characterizations of Join-Commutative Quantum-Wajsberg Algebras -/

section WajsbergCharacterizations

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Thm. 4.6: a quantum-Wajsberg algebra is $\vee$-commutative iff
$x \to y = (y \sqcup_{\mathrm{BE}} x) \to y$ and $x \le_Q x \sqcup_{\mathrm{BE}} y$. -/
theorem qw_isSupComm_iff_imp_cup_and_leQ_cup :
    BEAlgebra.IsSupComm X ↔
      (∀ x y : X, imp x y = imp (cup y x) y) ∧ (∀ x y : X, leQ x (cup x y)) := by
  constructor
  · intro h
    refine ⟨fun x y ↦ (cup_imp_right x y).2.symm, fun x y ↦ ?_⟩
    rw [(isSupComm_iff.mp h) x y]; exact right_leQ_cup y x
  · rintro ⟨h1, h2⟩
    rw [isSupComm_iff]
    have habs : ∀ a b : X, cup (cup b a) b = cup a b := fun a b ↦ by
      rw [cup_def (cup b a) b, ← h1 a b, ← cup_def]
    intro x y
    have hxy : leQ (cup x y) (cup y x) := by have h := h2 (cup x y) x; rwa [habs y x] at h
    have hyx : leQ (cup y x) (cup x y) := by have h := h2 (cup y x) y; rwa [habs x y] at h
    exact leQ_antisymm hxy hyx

/-- Single-quantifier form of `qw_isSupComm_iff_imp_cup_and_leQ_cup` (Thm. 4.6). -/
theorem qw_isSupComm_iff_forall_imp_cup_and_leQ_cup :
    BEAlgebra.IsSupComm X ↔ ∀ x y : X, imp x y = imp (cup y x) y ∧ leQ x (cup x y) := by
  rw [qw_isSupComm_iff_imp_cup_and_leQ_cup]
  exact ⟨fun ⟨h1, h2⟩ x y ↦ ⟨h1 x y, h2 x y⟩, fun h ↦ ⟨fun x y ↦ (h x y).1, fun x y ↦ (h x y).2⟩⟩

/-- Thm. 4.10: a quantum-Wajsberg algebra is $\vee$-commutative iff
$x \le y$ implies $x \le_Q y$ for all $x, y \in X$. -/
theorem qw_isSupComm_iff_le_imp_leQ :
    BEAlgebra.IsSupComm X ↔ ∀ x y : X, x ≤ y → leQ x y := by
  constructor
  · intro h x y hxy
    have hcap_comm : cap x y = cap y x := by
      rw [cap_eq_bCompl_cup_bCompl, (isSupComm_iff.mp h) (bCompl x) (bCompl y),
        ← cap_eq_bCompl_cup_bCompl]
    rw [leQ_iff, hcap_comm, (le_iff_cap_eq x y).1 hxy]
  · intro h
    have hcap_le : ∀ a b : X, cap a b ≤ cap b a := fun a b ↦ by
      rw [le_iff_imp_eq_one, ← bCompl_imp_bCompl (cap b a) (cap a b),
        bCompl_cap a b, cup_def, imp_left_comm, bCompl_imp_bCompl,
        bCompl_imp_bCompl, imp_cap_left, BEAlgebra.imp_self]
    have hcap_comm : ∀ a b : X, cap a b = cap b a :=
      fun a b ↦ leQ_antisymm (h _ _ (hcap_le a b)) (h _ _ (hcap_le b a))
    rw [isSupComm_iff]; intro x y
    rw [cup_eq_bCompl_cap_bCompl, hcap_comm (bCompl x) (bCompl y), ← cup_eq_bCompl_cap_bCompl]

/-- Thm. 4.10: a quantum-Wajsberg algebra with $x \le y \implies x \le_Q y$
induces a Wajsberg algebra structure. -/
@[expose, instance_reducible]
def qw_toWajsbergAlgebraOfLeImpLeQ (h : ∀ x y : X, x ≤ y → leQ x y) : WajsbergAlgebra X :=
  BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm (qw_isSupComm_iff_le_imp_leQ.mpr h)

@[scoped simp] theorem qw_toWajsbergAlgebraOfLeImpLeQ_wImp
    (h : ∀ x y : X, x ≤ y → leQ x y) (x y : X) :
    @WajsbergAlgebra.wImp X (qw_toWajsbergAlgebraOfLeImpLeQ h) x y = imp x y := rfl
@[scoped simp] theorem qw_toWajsbergAlgebraOfLeImpLeQ_wNeg
    (h : ∀ x y : X, x ≤ y → leQ x y) (x : X) :
    @WajsbergAlgebra.wNeg X (qw_toWajsbergAlgebraOfLeImpLeQ h) x = bCompl x := rfl
@[scoped simp] theorem qw_toWajsbergAlgebraOfLeImpLeQ_wOne (h : ∀ x y : X, x ≤ y → leQ x y) :
    @WajsbergAlgebra.wOne X (qw_toWajsbergAlgebraOfLeImpLeQ h) = (1 : X) := rfl

end WajsbergCharacterizations

/-- Thm. 4.10: a quantum-Wajsberg algebra `A` arises from a Wajsberg algebra
iff $x \le y \implies x \le_Q y$ for all $x, y \in X$. -/
theorem qw_exists_wajsbergAlgebra_iff_le_imp_leQ {X : Type*} [A : QuantumWajsbergAlgebra X] :
    (∃ W : WajsbergAlgebra X, @WajsbergAlgebra.toQuantumWajsbergAlgebra X W = A) ↔
      ∀ x y : X, x ≤ y → InvolutiveBEAlgebra.leQ x y := by
  constructor
  · rintro ⟨W, rfl⟩
    exact (@qw_isSupComm_iff_le_imp_leQ X (@WajsbergAlgebra.toQuantumWajsbergAlgebra X W)).mp
      (@WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X W)
  · intro h
    exact ⟨qw_toWajsbergAlgebraOfLeImpLeQ h, congrArg Subtype.val
      ((WajsbergAlgebra.equivSupCommQuantumWajsbergAlgebra X).right_inv
        ⟨A, qw_isSupComm_iff_le_imp_leQ.mpr h⟩)⟩

/-! ### Unital Commutative Quantum B-Algebras from Wajsberg and Self-Distributive QW Algebras -/

section QuantumBBridges

/-- Prop. 4.11: every Wajsberg algebra induces an integral quantum B-algebra. -/
@[expose, instance_reducible]
def wajsberg_toIntegralQuantumBAlgebra (X : Type*) [WajsbergAlgebra X] :
    IntegralQuantumBAlgebra X :=
  @BCKAlgebra.toIntegralQuantumBAlgebra X (WajsbergAlgebra.toBoundedBCKAlgebra X).toBCKAlgebra

@[scoped simp] theorem wajsberg_toIntegralQuantumBAlgebra_one (X : Type*) [WajsbergAlgebra X] :
    @One.one X (wajsberg_toIntegralQuantumBAlgebra X).toOne = WajsbergAlgebra.wOne := rfl
@[scoped simp] theorem wajsberg_toIntegralQuantumBAlgebra_qbImp
    (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @QuantumBAlgebra.qbImp X (wajsberg_toIntegralQuantumBAlgebra X).toQuantumBAlgebra x y =
      WajsbergAlgebra.wImp x y := rfl
@[scoped simp] theorem wajsberg_toIntegralQuantumBAlgebra_qbRImp
    (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @QuantumBAlgebra.qbRImp X (wajsberg_toIntegralQuantumBAlgebra X).toQuantumBAlgebra x y =
      WajsbergAlgebra.wImp x y := rfl
/-- The partial order of `wajsberg_toIntegralQuantumBAlgebra X` agrees with `wLe`. -/
theorem wajsberg_toIntegralQuantumBAlgebra_le (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @LE.le X (wajsberg_toIntegralQuantumBAlgebra X).toLE x y ↔ WajsbergAlgebra.wLe x y := Iff.rfl
/-- Prop. 4.11: the quantum B-algebra of a Wajsberg algebra is unital. -/
theorem wajsberg_isUnital_toIntegralQuantumBAlgebra (X : Type*) [WajsbergAlgebra X] :
    @QuantumBAlgebra.IsUnital X (wajsberg_toIntegralQuantumBAlgebra X).toQuantumBAlgebra :=
  @IntegralQuantumBAlgebra.isUnital X (wajsberg_toIntegralQuantumBAlgebra X)
/-- Prop. 4.11: the quantum B-algebra of a Wajsberg algebra is commutative. -/
theorem wajsberg_isCommutative_toIntegralQuantumBAlgebra (X : Type*) [WajsbergAlgebra X] :
    @QuantumBAlgebra.IsCommutative X (wajsberg_toIntegralQuantumBAlgebra X).toQuantumBAlgebra :=
  @BCKAlgebra.isCommutative_toIntegralQuantumBAlgebra X
    (WajsbergAlgebra.toBoundedBCKAlgebra X).toBCKAlgebra

/-- Cor. 4.12: every self-distributive quantum-Wajsberg algebra induces an
integral quantum B-algebra. -/
@[expose, instance_reducible]
def qw_toIntegralQuantumBAlgebraOfIsSelfDistributive {X : Type*} [QuantumWajsbergAlgebra X]
    (h : BEAlgebra.IsSelfDistributive X) : IntegralQuantumBAlgebra X :=
  @wajsberg_toIntegralQuantumBAlgebra X
    (InvolutiveBEAlgebra.toWajsbergAlgebraOfIsSelfDistributive h)

@[scoped simp] theorem qw_toIntegralQuantumBAlgebraOfIsSelfDistributive_one {X : Type*}
    [QuantumWajsbergAlgebra X] (h : BEAlgebra.IsSelfDistributive X) :
    @One.one X (qw_toIntegralQuantumBAlgebraOfIsSelfDistributive h).toOne = (1 : X) := rfl
@[scoped simp] theorem qw_toIntegralQuantumBAlgebraOfIsSelfDistributive_qbImp {X : Type*}
    [QuantumWajsbergAlgebra X] (h : BEAlgebra.IsSelfDistributive X) (x y : X) :
    @QuantumBAlgebra.qbImp X
      (qw_toIntegralQuantumBAlgebraOfIsSelfDistributive h).toQuantumBAlgebra x y =
      BEAlgebra.imp x y := rfl
@[scoped simp] theorem qw_toIntegralQuantumBAlgebraOfIsSelfDistributive_qbRImp {X : Type*}
    [QuantumWajsbergAlgebra X] (h : BEAlgebra.IsSelfDistributive X) (x y : X) :
    @QuantumBAlgebra.qbRImp X
      (qw_toIntegralQuantumBAlgebraOfIsSelfDistributive h).toQuantumBAlgebra x y =
      BEAlgebra.imp x y := rfl
/-- Cor. 4.12: the quantum B-algebra induced by a self-distributive
quantum-Wajsberg algebra is unital. -/
theorem qw_isUnital_toIntegralQuantumBAlgebraOfIsSelfDistributive {X : Type*}
    [QuantumWajsbergAlgebra X] (h : BEAlgebra.IsSelfDistributive X) :
    @QuantumBAlgebra.IsUnital X
      (qw_toIntegralQuantumBAlgebraOfIsSelfDistributive h).toQuantumBAlgebra :=
  @wajsberg_isUnital_toIntegralQuantumBAlgebra X
    (InvolutiveBEAlgebra.toWajsbergAlgebraOfIsSelfDistributive h)
/-- Cor. 4.12: the quantum B-algebra induced by a self-distributive
quantum-Wajsberg algebra is commutative. -/
theorem qw_isCommutative_toIntegralQuantumBAlgebraOfIsSelfDistributive {X : Type*}
    [QuantumWajsbergAlgebra X] (h : BEAlgebra.IsSelfDistributive X) :
    @QuantumBAlgebra.IsCommutative X
      (qw_toIntegralQuantumBAlgebraOfIsSelfDistributive h).toQuantumBAlgebra :=
  @wajsberg_isCommutative_toIntegralQuantumBAlgebra X
    (InvolutiveBEAlgebra.toWajsbergAlgebraOfIsSelfDistributive h)

end QuantumBBridges

/-! ### Five-Element Non-Boolean Wajsberg Algebra and Non-Chain Product Benchmarks -/

section ConcreteModels

/-- Ex. 4.13: the $5$-element Wajsberg algebra $\{0, a, b, c, 1\}$ (isomorphic
to the $5$-element Łukasiewicz chain $0 < b < c < a < 1$), which is a Wajsberg algebra, a
quantum-Wajsberg algebra, and a commutative integral quantum B-algebra while failing
self-distributivity. -/
inductive FiveElemWajsberg : Type
  | zero | a | b | c | one
  deriving DecidableEq, Repr

namespace FiveElemWajsberg

/-- Finite enumeration of all $5$ elements of `FiveElemWajsberg`. -/
instance instFintype : Fintype FiveElemWajsberg where
  elems := {.zero, .a, .b, .c, .one}
  complete x := by cases x <;> decide
/-- `FiveElemWajsberg` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial FiveElemWajsberg := ⟨⟨.zero, .one, by decide⟩⟩

/-- Implication table of `FiveElemWajsberg`. -/
@[expose] def impTable : FiveElemWajsberg → FiveElemWajsberg → FiveElemWajsberg
  | .zero, _ => .one
  | .a, .zero => .b | .a, .a => .one | .a, .b => .c | .a, .c => .a | .a, .one => .one
  | .b, .zero => .a | .b, .a => .one | .b, .b => .one | .b, .c => .one | .b, .one => .one
  | .c, .zero => .c | .c, .a => .one | .c, .b => .a | .c, .c => .one | .c, .one => .one
  | .one, y => y
/-- Negation table $x^*$ of `FiveElemWajsberg`. -/
@[expose] def negTable : FiveElemWajsberg → FiveElemWajsberg
  | .zero => .one | .a => .b | .b => .a | .c => .c | .one => .zero
/-- Meet table $x \wedge y$ of `FiveElemWajsberg`. -/
@[expose] def infTable : FiveElemWajsberg → FiveElemWajsberg → FiveElemWajsberg
  | .zero, _ => .zero
  | .a, .zero => .zero | .a, .a => .a | .a, .b => .b | .a, .c => .c | .a, .one => .a
  | .b, .zero => .zero | .b, .a => .b | .b, .b => .b | .b, .c => .b | .b, .one => .b
  | .c, .zero => .zero | .c, .a => .c | .c, .b => .b | .c, .c => .c | .c, .one => .c
  | .one, y => y

/-- `FiveElemWajsberg` forms a Wajsberg algebra under `impTable`, `negTable`, and `.one`. -/
instance instWajsbergAlgebra : WajsbergAlgebra FiveElemWajsberg where
  wImp := impTable
  wNeg := negTable
  wOne := .one
  one_wImp x := by cases x <;> rfl
  wImp_trans x y z := by cases x <;> cases y <;> cases z <;> rfl
  wImp_comm_sup x y := by cases x <;> cases y <;> rfl
  wImp_wNeg x y := by cases x <;> cases y <;> rfl
/-- `FiveElemWajsberg` inherits a canonical quantum-Wajsberg algebra structure. -/
instance instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra FiveElemWajsberg :=
  WajsbergAlgebra.toQuantumWajsbergAlgebra FiveElemWajsberg
/-- `FiveElemWajsberg` inherits a canonical integral quantum B-algebra structure, sharing `1` and
`≤` definitionally with `instQuantumWajsbergAlgebra`. -/
instance instIntegralQuantumBAlgebra : IntegralQuantumBAlgebra FiveElemWajsberg :=
  wajsberg_toIntegralQuantumBAlgebra FiveElemWajsberg
/-- Decidability of `≤` on `FiveElemWajsberg`. -/
instance instDecidableLE (x y : FiveElemWajsberg) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

@[scoped simp] theorem wImp_eq (x y : FiveElemWajsberg) :
    WajsbergAlgebra.wImp x y = impTable x y := rfl
@[scoped simp] theorem imp_eq (x y : FiveElemWajsberg) :
    BEAlgebra.imp x y = impTable x y := rfl
/-- Verification that Wajsberg negation agrees with `negTable` on `FiveElemWajsberg`. -/
@[scoped simp] theorem wNeg_eq_negTable (x : FiveElemWajsberg) :
    WajsbergAlgebra.wNeg x = negTable x := rfl
/-- Verification that BE complementation `bCompl` ($x \to 0$) agrees with `negTable`. -/
theorem bCompl_eq_negTable (x : FiveElemWajsberg) : BoundedBEAlgebra.bCompl x = negTable x := by
  rw [BoundedBEAlgebra.bCompl_def]; cases x <;> rfl
/-- Verification that the derived Wajsberg meet `wInf` matches `infTable` at all $25$ pairs. -/
theorem wInf_eq_infTable (x y : FiveElemWajsberg) : wInf x y = infTable x y := by
  rw [wInf_def]; cases x <;> cases y <;> rfl
/-- Verification that the derived involutive-BE meet `cap` matches `infTable` at all $25$ pairs. -/
theorem cap_eq_infTable (x y : FiveElemWajsberg) :
    InvolutiveBEAlgebra.cap x y = infTable x y := by
  rw [wajsberg_toInvolutiveBEAlgebra_cap FiveElemWajsberg, wInf_eq_infTable]
/-- `FiveElemWajsberg` is unital as a quantum B-algebra. -/
theorem isUnital : QuantumBAlgebra.IsUnital FiveElemWajsberg :=
  wajsberg_isUnital_toIntegralQuantumBAlgebra FiveElemWajsberg
/-- `FiveElemWajsberg` is commutative as a quantum B-algebra. -/
theorem isCommutative : QuantumBAlgebra.IsCommutative FiveElemWajsberg :=
  wajsberg_isCommutative_toIntegralQuantumBAlgebra FiveElemWajsberg
/-- Explicit witness of failure of self-distributivity at $(a, a, 0)$ in `FiveElemWajsberg`:
$a \to (a \to 0) = c \neq b = (a \to a) \to (a \to 0)$. -/
theorem imp_a_a_zero_ne :
    BEAlgebra.imp FiveElemWajsberg.a (BEAlgebra.imp .a .zero) ≠
      BEAlgebra.imp (BEAlgebra.imp .a .a) (BEAlgebra.imp .a .zero) := by decide
/-- `FiveElemWajsberg` is not self-distributive, confirming it is a genuine non-Boolean
Łukasiewicz model rather than a Boolean algebra. -/
theorem not_isSelfDistributive : ¬ BEAlgebra.IsSelfDistributive FiveElemWajsberg :=
  fun h ↦ imp_a_a_zero_ne ((BEAlgebra.isSelfDistributive_iff.mp h) .a .a .zero)
/-- Non-vacuity witness verifying the Theorem 4.10 order-collapse hypothesis
$x \le y \implies x \le_Q y$ on the non-Boolean $5$-element chain `FiveElemWajsberg`. -/
theorem le_imp_leQ_witness :
    ∀ x y : FiveElemWajsberg, x ≤ y → InvolutiveBEAlgebra.leQ x y := by
  intro x y h
  rw [InvolutiveBEAlgebra.leQ_iff, cap_eq_infTable]
  change impTable x y = .one at h
  revert h; cases x <;> cases y <;> decide

end FiveElemWajsberg

section BoolProdModel

/-- Componentwise BE algebra structure on a binary product `X × Y`, sharing `One` and `LE`
definitionally with the standard product instances. -/
@[expose, instance_reducible]
def prodBEAlgebra (X Y : Type*) [BEAlgebra X] [BEAlgebra Y] : BEAlgebra (X × Y) where
  imp p q := (BEAlgebra.imp p.1 q.1, BEAlgebra.imp p.2 q.2)
  imp_self p := Prod.ext (BEAlgebra.imp_self p.1) (BEAlgebra.imp_self p.2)
  imp_one p := Prod.ext (BEAlgebra.imp_one p.1) (BEAlgebra.imp_one p.2)
  one_imp p := Prod.ext (BEAlgebra.one_imp p.1) (BEAlgebra.one_imp p.2)
  imp_left_comm p q r :=
    Prod.ext (BEAlgebra.imp_left_comm p.1 q.1 r.1) (BEAlgebra.imp_left_comm p.2 q.2 r.2)
  le_iff_imp_eq_one p q := by
    rw [Prod.le_def, Prod.ext_iff, BEAlgebra.le_iff_imp_eq_one, BEAlgebra.le_iff_imp_eq_one]; rfl

private theorem prod_imp_def {X Y : Type*} [BEAlgebra X] [BEAlgebra Y] (p q : X × Y) :
    @BEAlgebra.imp (X × Y) (prodBEAlgebra X Y) p q =
      (BEAlgebra.imp p.1 q.1, BEAlgebra.imp p.2 q.2) :=
  rfl

/-- Componentwise bounded BE algebra structure on `X × Y`. -/
@[expose, instance_reducible]
def prodBoundedBEAlgebra (X Y : Type*) [BoundedBEAlgebra X] [BoundedBEAlgebra Y] :
    BoundedBEAlgebra (X × Y) where
  toBEAlgebra := prodBEAlgebra X Y
  zero_le p := ⟨BoundedBEAlgebra.zero_le p.1, BoundedBEAlgebra.zero_le p.2⟩

private theorem prod_bCompl_def {X Y : Type*} [BoundedBEAlgebra X] [BoundedBEAlgebra Y]
    (p : X × Y) :
    @BoundedBEAlgebra.bCompl (X × Y) (prodBoundedBEAlgebra X Y) p =
      (BoundedBEAlgebra.bCompl p.1, BoundedBEAlgebra.bCompl p.2) := by
  let _ : BoundedBEAlgebra (X × Y) := prodBoundedBEAlgebra X Y
  rw [BoundedBEAlgebra.bCompl_def, BoundedBEAlgebra.bCompl_def, BoundedBEAlgebra.bCompl_def]; rfl

/-- Componentwise involutive BE algebra structure on `X × Y`. -/
@[expose, instance_reducible]
def prodInvolutiveBEAlgebra (X Y : Type*) [InvolutiveBEAlgebra X] [InvolutiveBEAlgebra Y] :
    InvolutiveBEAlgebra (X × Y) where
  toBoundedBEAlgebra := prodBoundedBEAlgebra X Y
  bCompl_bCompl p := by
    rw [prod_bCompl_def, prod_bCompl_def]
    exact Prod.ext (InvolutiveBEAlgebra.bCompl_bCompl p.1) (InvolutiveBEAlgebra.bCompl_bCompl p.2)

private theorem prod_cap_def {X Y : Type*} [InvolutiveBEAlgebra X] [InvolutiveBEAlgebra Y]
    (p q : X × Y) :
    @InvolutiveBEAlgebra.cap (X × Y) (prodInvolutiveBEAlgebra X Y) p q =
      (InvolutiveBEAlgebra.cap p.1 q.1, InvolutiveBEAlgebra.cap p.2 q.2) := by
  let _ : InvolutiveBEAlgebra (X × Y) := prodInvolutiveBEAlgebra X Y
  rw [InvolutiveBEAlgebra.cap_def, InvolutiveBEAlgebra.cap_def, InvolutiveBEAlgebra.cap_def,
    prod_bCompl_def, prod_bCompl_def, prod_imp_def, prod_imp_def, prod_bCompl_def]

/-- Componentwise quantum-Wajsberg algebra structure on `X × Y`. -/
@[expose, instance_reducible]
def prodQuantumWajsbergAlgebra (X Y : Type*)
    [QuantumWajsbergAlgebra X] [QuantumWajsbergAlgebra Y] :
    QuantumWajsbergAlgebra (X × Y) where
  toInvolutiveBEAlgebra := prodInvolutiveBEAlgebra X Y
  imp_cap_cap p q r := by
    simp only [prod_cap_def, prod_imp_def]
    exact Prod.ext (QuantumWajsbergAlgebra.imp_cap_cap p.1 q.1 r.1)
      (QuantumWajsbergAlgebra.imp_cap_cap p.2 q.2 r.2)

/-- Binary products preserve self-distributivity of BE algebras. -/
theorem prod_isSelfDistributive {X Y : Type*} [BEAlgebra X] [BEAlgebra Y]
    (hX : BEAlgebra.IsSelfDistributive X) (hY : BEAlgebra.IsSelfDistributive Y) :
    @BEAlgebra.IsSelfDistributive (X × Y) (prodBEAlgebra X Y) := by
  let _ : BEAlgebra (X × Y) := prodBEAlgebra X Y
  rw [@BEAlgebra.isSelfDistributive_iff (X × Y) (prodBEAlgebra X Y)]
  intro p q r
  exact Prod.ext ((BEAlgebra.isSelfDistributive_iff.mp hX) p.1 q.1 r.1)
    ((BEAlgebra.isSelfDistributive_iff.mp hY) p.2 q.2 r.2)

/-- The $4$-element product `Bool × Bool` is a self-distributive quantum-Wajsberg algebra. -/
theorem bool_prod_bool_isSelfDistributive :
    @BEAlgebra.IsSelfDistributive (Bool × Bool) (prodBEAlgebra Bool Bool) :=
  prod_isSelfDistributive Bool.isSelfDistributive Bool.isSelfDistributive

/-- Non-chain witness on `Bool × Bool`: `(true, false)` and `(false, true)` are incomparable in
`Bool × Bool`, while inducing a unital commutative integral quantum B-algebra. -/
theorem bool_prod_bool_incomparable_and_comm_quantumB :
    ¬ (((true, false) : Bool × Bool) ≤ (false, true)) ∧
      ¬ (((false, true) : Bool × Bool) ≤ (true, false)) ∧
      @QuantumBAlgebra.IsUnital (Bool × Bool)
        (@qw_toIntegralQuantumBAlgebraOfIsSelfDistributive (Bool × Bool)
          (prodQuantumWajsbergAlgebra Bool Bool)
          bool_prod_bool_isSelfDistributive).toQuantumBAlgebra ∧
      @QuantumBAlgebra.IsCommutative (Bool × Bool)
        (@qw_toIntegralQuantumBAlgebraOfIsSelfDistributive (Bool × Bool)
          (prodQuantumWajsbergAlgebra Bool Bool)
          bool_prod_bool_isSelfDistributive).toQuantumBAlgebra :=
  ⟨by decide, by decide,
    @qw_isUnital_toIntegralQuantumBAlgebraOfIsSelfDistributive (Bool × Bool)
      (prodQuantumWajsbergAlgebra Bool Bool) bool_prod_bool_isSelfDistributive,
    @qw_isCommutative_toIntegralQuantumBAlgebraOfIsSelfDistributive (Bool × Bool)
      (prodQuantumWajsbergAlgebra Bool Bool) bool_prod_bool_isSelfDistributive⟩

end BoolProdModel

end ConcreteModels

end Papers.arxiv_2303_16481

end
