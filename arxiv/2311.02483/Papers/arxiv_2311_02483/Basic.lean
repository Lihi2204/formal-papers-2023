module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Centers of
   quantum-Wajsberg algebras", arXiv:2311.02483v2, https://arxiv.org/abs/2311.02483. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_02483/README.md.
-/

public import Papers.arxiv_2311_02483.Defs
public import PaperLib.Logic.QuantumAlgebra.WajsbergEquivalence

/-!
# Preliminary Identities and Equivalences in Quantum-Wajsberg Algebras

This module formalizes the preliminary arithmetic, order, and commutativity results proved in
Section 2 of L. C. Ciungu, *Centers of quantum-Wajsberg algebras* (`arXiv:2311.02483v2`) on
canonical `BEAlgebra`, `InvolutiveBEAlgebra`, `BoundedBCKAlgebra`, `QuantumWajsbergAlgebra`, and
`WajsbergAlgebra` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_02483.bCompl_imp_imp_eq`,
  `Papers.arxiv_2311_02483.imp_imp_eq_bCompl_imp_bCompl`,
  `Papers.arxiv_2311_02483.bCompl_imp_self_eq_bCompl`: exchange and double-complementation
  implication identities in involutive BE algebras.
- `Papers.arxiv_2311_02483.bCompl_cap_imp_bCompl_imp`,
  `Papers.arxiv_2311_02483.bCompl_cap_cap`,
  `Papers.arxiv_2311_02483.eq_of_leQ_of_imp_eq`,
  `Papers.arxiv_2311_02483.cap_eq_odot_imp`: meet, complement, cancellation, and multiplication
  identities in involutive BE algebras.
- `Papers.arxiv_2311_02483.pqmv_iff_qw`: equivalence between the left-quantum-MV axiom `(Pqmv)`
  and the quantum-Wajsberg axiom `(QW)` under $\Phi$.
- `Papers.arxiv_2311_02483.eq_of_leQ_of_le`,
  `Papers.arxiv_2311_02483.cap_cap_of_leQ`,
  `Papers.arxiv_2311_02483.cap_bCompl_imp_cap_bCompl_imp`,
  `Papers.arxiv_2311_02483.cup_bCompl_imp`,
  `Papers.arxiv_2311_02483.eq_imp_iff`,
  `Papers.arxiv_2311_02483.cap_leQ_imp`,
  `Papers.arxiv_2311_02483.cap_swap_leQ_imp`: order, absorption, fixed-point, and implication
  bounds in quantum-Wajsberg algebras.
- `Papers.arxiv_2311_02483.isSupComm_iff_cap_comm`,
  `Papers.arxiv_2311_02483.isSupComm_iff_le_eq_leQ`,
  `Papers.arxiv_2311_02483.equivLeEqLeQQuantumWajsbergAlgebra`: characterizations of commutative
  quantum-Wajsberg (i.e., Wajsberg) algebras via $\Cap$-commutativity and coincidence of $\le$ with
  $\le_Q$.
- `Papers.arxiv_2311_02483.bck_leQ_cap_of_isSupComm`,
  `Papers.arxiv_2311_02483.bck_cup_leQ_of_isSupComm`,
  `Papers.arxiv_2311_02483.bck_cup_leQ_cup_right_of_isSupComm`,
  `Papers.arxiv_2311_02483.bck_cap_leQ_cap_right_of_isSupComm`: quantum-order lattice bounds in
  bounded commutative BCK algebras.

## Source correspondence

Corresponds to Section 2 (*Preliminaries*) of L. C. Ciungu, *Centers of quantum-Wajsberg algebras*
(`arXiv:2311.02483v2`):

- Lemma 2.1, items (7)–(9): `bCompl_imp_imp_eq`,
  `imp_imp_eq_bCompl_imp_bCompl`, `bCompl_imp_self_eq_bCompl` (cited items (1)–(6) are in
  `PaperLib.Logic.QuantumAlgebra.BEAlgebra`).
- Proposition 2.2, items (4)–(7): `bCompl_cap_imp_bCompl_imp`,
  `bCompl_cap_cap`, `eq_of_leQ_of_imp_eq`, `cap_eq_odot_imp` (cited items (1)–(3) are in
  `PaperLib.Logic.QuantumAlgebra.BEAlgebra`).
- Definitions 2.3–2.4 and Proposition 2.5:
  `pqmv_iff_qw` together with `LeftMBEAlgebra`, `LeftQuantumMVAlgebra`, and
  `QuantumWajsbergAlgebra.equivLeftQuantumMVAlgebra` in
  `PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra`.
- Proposition 2.6 and Proposition 2.7, items (1)–(3): cited
  from `PaperLib.Logic.QuantumAlgebra.QuantumWajsberg`; Proposition 2.7,
  items (4)–(9): `eq_of_leQ_of_le`, `cap_cap_of_leQ`, `cap_bCompl_imp_cap_bCompl_imp`,
  `cup_bCompl_imp`, `eq_imp_iff`, `cap_leQ_imp`, `cap_swap_leQ_imp`.
- Section 2 inline commutativity and order coincidence (`main.tex` lines 355–364):
  `isSupComm_iff_cap_comm`, `isSupComm_iff_le_eq_leQ`, `equivLeEqLeQQuantumWajsbergAlgebra`.
- Proposition 2.8, items (1)–(3): `bck_leQ_cap_of_isSupComm`,
  `bck_cup_leQ_of_isSupComm`, `bck_cup_leQ_cup_right_of_isSupComm`,
  `bck_cap_leQ_cap_right_of_isSupComm`.
-/

public section

namespace Papers.arxiv_2311_02483

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

/-! ### Identities in Involutive BE Algebras -/

section InvolutiveBEIdentities

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- In an involutive BE algebra, $(x \to y)^* \to z = x \to (y^* \to z)$ via exchange and
contraposition. -/
theorem bCompl_imp_imp_eq (x y z : X) :
    imp (bCompl (imp x y)) z = imp x (imp (bCompl y) z) := by
  calc
    imp (bCompl (imp x y)) z
      = imp (bCompl z) (imp x y) := bCompl_imp_comm (imp x y) z
    _ = imp x (imp (bCompl z) y) := imp_left_comm (bCompl z) x y
    _ = imp x (imp (bCompl y) z) := by rw [bCompl_imp_comm z y]

/-- In an involutive BE algebra, $x \to (y \to z) = (x \to y^*)^* \to z$. -/
theorem imp_imp_eq_bCompl_imp_bCompl (x y z : X) :
    imp x (imp y z) = imp (bCompl (imp x (bCompl y))) z := by
  calc
    imp x (imp y z)
      = imp x (imp (bCompl z) (bCompl y)) := by rw [bCompl_imp_bCompl z y]
    _ = imp (bCompl z) (imp x (bCompl y)) := imp_left_comm x (bCompl z) (bCompl y)
    _ = imp (bCompl (imp x (bCompl y))) z := bCompl_imp_comm z (imp x (bCompl y))

/-- In an involutive BE algebra,
$(x^* \to y)^* \to (x^* \to y) = (x^* \to x)^* \to (y^* \to y)$. -/
theorem bCompl_imp_self_eq_bCompl (x y : X) :
    imp (bCompl (imp (bCompl x) y)) (imp (bCompl x) y) =
      imp (bCompl (imp (bCompl x) x)) (imp (bCompl y) y) := by
  calc
    imp (bCompl (imp (bCompl x) y)) (imp (bCompl x) y)
      = imp (bCompl x) (imp (bCompl y) (imp (bCompl x) y)) :=
        bCompl_imp_imp_eq (bCompl x) y (imp (bCompl x) y)
    _ = imp (bCompl x) (imp (bCompl x) (imp (bCompl y) y)) := by
        rw [imp_left_comm (bCompl y) (bCompl x) y]
    _ = imp (bCompl (imp (bCompl x) x)) (imp (bCompl y) y) :=
        (bCompl_imp_imp_eq (bCompl x) x (imp (bCompl y) y)).symm

/-- In an involutive BE algebra, $(x \Cap y)^* \to (y \to x)^* = y \Cup (y \to x)^*$. -/
theorem bCompl_cap_imp_bCompl_imp (x y : X) :
    imp (bCompl (cap x y)) (bCompl (imp y x)) = cup y (bCompl (imp y x)) := by
  rw [cap_eq_bCompl_imp_imp, bCompl_bCompl, imp_bCompl_comm (imp y x) y, ← cup_def]

/-- In an involutive BE algebra, $(x \Cap (y \Cap z))^* = ((z \to x) \Cap (z \to y)) \to z^*$. -/
theorem bCompl_cap_cap (x y z : X) :
    bCompl (cap x (cap y z)) = imp (cap (imp z x) (imp z y)) (bCompl z) := by
  calc
    bCompl (cap x (cap y z))
      = cup (bCompl x) (bCompl (cap y z)) := bCompl_cap x (cap y z)
    _ = imp (imp (bCompl x) (bCompl (cap y z))) (bCompl (cap y z)) := cup_def _ _
    _ = imp (imp (bCompl x) (cup (bCompl y) (bCompl z))) (cup (bCompl y) (bCompl z)) := by
          rw [bCompl_cap y z]
    _ = imp (imp (bCompl x) (imp (imp (bCompl y) (bCompl z)) (bCompl z)))
          (imp (imp (bCompl y) (bCompl z)) (bCompl z)) := by
          rw [cup_def (bCompl y) (bCompl z)]
    _ = imp (imp (imp (bCompl y) (bCompl z)) (imp (bCompl x) (bCompl z)))
          (imp (imp (bCompl y) (bCompl z)) (bCompl z)) := by
          rw [imp_left_comm (bCompl x)]
    _ = imp (cap (imp (bCompl x) (bCompl z)) (imp (bCompl y) (bCompl z))) (bCompl z) := by
          rw [← cap_imp]
    _ = imp (cap (imp z x) (imp z y)) (bCompl z) := by
          rw [bCompl_imp_bCompl, bCompl_imp_bCompl]

/-- Cancellation law in an involutive BE algebra: if $x \le_Q z$, $y \le_Q z$, and
$z \to x = z \to y$, then $x = y$. -/
theorem eq_of_leQ_of_imp_eq {x y z : X} (hx : leQ x z) (hy : leQ y z)
    (himp : imp z x = imp z y) : x = y := by
  calc
    x = cap x z := (leQ_iff x z).mp hx
    _ = bCompl (imp (imp z x) (bCompl z)) := cap_eq_bCompl_imp_imp x z
    _ = bCompl (imp (imp z y) (bCompl z)) := by rw [himp]
    _ = cap y z := (cap_eq_bCompl_imp_imp y z).symm
    _ = y := ((leQ_iff y z).mp hy).symm

/-- In an involutive BE algebra, $x \Cap y = y \odot (y \to x)$. -/
theorem cap_eq_odot_imp (x y : X) : cap x y = odot y (imp y x) := by
  rw [odot_def, imp_bCompl_comm y (imp y x), ← cap_eq_bCompl_imp_imp]

/-- Under the definitional transformation $\Phi$ ($x \odot y = (x \to y^*)^*$), the left-quantum-MV
axiom $x \odot ((x^* \Cup y) \Cup (z \Cup x^*)) = (x \odot y) \Cup (x \odot z)$ holds on an
involutive BE algebra $X$ if and only if the quantum-Wajsberg axiom
$x \to ((x \Cap y) \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$ holds on $X$. -/
theorem pqmv_iff_qw :
    (∀ x y z : X,
      odot x (cup (cup (bCompl x) y) (cup z (bCompl x))) =
        cup (odot x y) (odot x z)) ↔
      (∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) := by
  have hlhs (x y z : X) :
      odot x (cup (cup (bCompl x) y) (cup z (bCompl x))) =
        bCompl (imp x (cap (cap x (bCompl y)) (cap (bCompl z) x))) := by
    rw [odot_def, bCompl_cup, bCompl_cup, bCompl_cup, bCompl_bCompl]
  have hrhs (x y z : X) :
      cup (odot x y) (odot x z) =
        bCompl (cap (imp x (bCompl y)) (imp x (bCompl z))) := by
    rw [odot_def, odot_def, cup_eq_bCompl_cap_bCompl, bCompl_bCompl, bCompl_bCompl]
  constructor
  · intro hpqmv x y z
    have h := hpqmv x (bCompl y) (bCompl z)
    rw [hlhs, hrhs, bCompl_bCompl, bCompl_bCompl, bCompl_inj] at h
    exact h
  · intro hqw x y z
    rw [hlhs, hrhs, hqw x (bCompl y) (bCompl z)]

/-- An involutive BE algebra is join-commutative ($x \Cup y = y \Cup x$ for all $x, y$) if and
only if its derived meet is commutative ($x \Cap y = y \Cap x$ for all $x, y$). -/
theorem isSupComm_iff_cap_comm :
    BEAlgebra.IsSupComm X ↔ ∀ x y : X, cap x y = cap y x := by
  rw [BEAlgebra.isSupComm_iff]
  constructor
  · intro h x y
    rw [cap_eq_bCompl_cup_bCompl, h (bCompl x) (bCompl y), ← cap_eq_bCompl_cup_bCompl]
  · intro h x y
    rw [cup_eq_bCompl_cap_bCompl, h (bCompl x) (bCompl y), ← cup_eq_bCompl_cap_bCompl]

/-- In any nontrivial involutive BE algebra, the bottom and top constants are distinct:
$0 \neq 1$. -/
theorem zero_ne_one [Nontrivial X] : (0 : X) ≠ 1 := by
  intro h01
  have hall : ∀ x : X, x = 1 := fun x ↦ by
    calc
      x = bCompl (bCompl x) := (bCompl_bCompl x).symm
      _ = imp (bCompl x) 0 := bCompl_def (bCompl x)
      _ = imp (bCompl x) 1 := by rw [h01]
      _ = 1 := imp_one (bCompl x)
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab ((hall a).trans (hall b).symm)

end InvolutiveBEIdentities

namespace QWSubalgebra

/-- Every subalgebra of a nontrivial quantum-Wajsberg algebra is nontrivial (since $0 \neq 1$). -/
instance instNontrivial {X : Type*} [QuantumWajsbergAlgebra X] [Nontrivial X]
    (S : QWSubalgebra X) : Nontrivial S :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

end QWSubalgebra

/-! ### Identities and Commutativity Characterizations in Quantum-Wajsberg Algebras -/

section QuantumWajsbergIdentities

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- In a quantum-Wajsberg algebra, if $x \le_Q y$ and $y \le x$, then $x = y$. -/
theorem eq_of_leQ_of_le {x y : X} (h₁ : leQ x y) (h₂ : y ≤ x) : x = y :=
  ((leQ_iff x y).mp h₁).trans ((le_iff_cap_eq y x).mp h₂)

/-- In a quantum-Wajsberg algebra, $x \le_Q y$ implies $x \Cap (y \Cap z) = x \Cap z$. -/
theorem cap_cap_of_leQ {x y : X} (h : leQ x y) (z : X) :
    cap x (cap y z) = cap x z := by
  have h1 := cap_cap_cap x y z
  rwa [← (leQ_iff x y).mp h] at h1

/-- In a quantum-Wajsberg algebra,
$z \Cap ((y^* \to z) \Cap (x^* \to y)) = z \Cap (x^* \to y)$. -/
theorem cap_bCompl_imp_cap_bCompl_imp (x y z : X) :
    cap z (cap (imp (bCompl y) z) (imp (bCompl x) y)) = cap z (imp (bCompl x) y) :=
  cap_cap_of_leQ (leQ_imp z (bCompl y)) (imp (bCompl x) y)

/-- Absorption identity $x \Cup (x \to y)^* = x$ in a quantum-Wajsberg algebra. -/
@[simp, grind =]
theorem cup_bCompl_imp (x y : X) : cup x (bCompl (imp x y)) = x :=
  (cup_eq_left_of_leQ ((leQ_iff _ _).mpr (bCompl_imp_cap_left x y).symm)).symm

/-- Symmetry of implicative fixed points in a quantum-Wajsberg algebra:
$x = y \to x \iff y = x \to y$. -/
theorem eq_imp_iff (x y : X) : x = imp y x ↔ y = imp x y := by
  suffices ∀ {a b : X}, a = imp b a → b = imp a b from ⟨this, this⟩
  intro a b h
  have hcap : cap (bCompl b) (bCompl a) = 0 := by
    rw [← bCompl_cup, cup_def, ← h, BEAlgebra.imp_self, bCompl_one]
  calc
    b = bCompl (bCompl b) := (bCompl_bCompl b).symm
    _ = imp (bCompl b) 0 := bCompl_def (bCompl b)
    _ = imp (bCompl b) (cap (bCompl b) (bCompl a)) := by rw [← hcap]
    _ = imp (bCompl b) (bCompl a) := imp_cap_left (bCompl b) (bCompl a)
    _ = imp a b := bCompl_imp_bCompl b a

/-- In a quantum-Wajsberg algebra, $x \Cap y \le_Q x \to y$. -/
theorem cap_leQ_imp (x y : X) : leQ (cap x y) (imp x y) :=
  leQ_trans (cap_leQ_right x y) (leQ_imp y x)

/-- In a quantum-Wajsberg algebra, $y \Cap x \le_Q x \to y$. -/
theorem cap_swap_leQ_imp (x y : X) : leQ (cap y x) (imp x y) := by
  have h : leQ (bCompl (imp x y)) (bCompl (cap y x)) := by
    have h0 : leQ (bCompl (imp x y)) (imp x (bCompl (imp x y))) :=
      leQ_imp (bCompl (imp x y)) x
    rwa [imp_bCompl_comm x (imp x y), ← bCompl_bCompl (imp (imp x y) (bCompl x)),
      ← cap_eq_bCompl_imp_imp] at h0
  simpa only [bCompl_bCompl] using bCompl_leQ_bCompl h

/-- A quantum-Wajsberg algebra is join-commutative (`BEAlgebra.IsSupComm`) if and only if its
implication order $\le$ coincides with its quantum order $\le_Q$. -/
theorem isSupComm_iff_le_eq_leQ :
    BEAlgebra.IsSupComm X ↔ ∀ x y : X, (x ≤ y ↔ leQ x y) := by
  rw [isSupComm_iff_cap_comm]
  constructor
  · intro hcap x y
    rw [le_iff_cap_eq, hcap y x, leQ_iff, eq_comm]
  · intro h x y
    have hle : ∀ a b : X, leQ (cap a b) (cap b a) := fun a b ↦ by
      have ha : leQ (cap a b) a := (h (cap a b) a).mp (cap_le_left a b)
      have hb : leQ (cap a b) b := cap_leQ_right a b
      have hstep : leQ (cap (cap a b) a) (cap b a) := cap_leQ_cap_right hb a
      rwa [← (leQ_iff (cap a b) a).mp ha] at hstep
    exact leQ_antisymm (hle x y) (hle y x)

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and
quantum-Wajsberg algebra structures on `X` in which $\le$ and $\le_Q$ coincide. -/
def equivLeEqLeQQuantumWajsbergAlgebra (Y : Type*) :
    WajsbergAlgebra Y ≃
      { A : QuantumWajsbergAlgebra Y //
        ∀ x y : Y, @LE.le Y A.toLE x y ↔ @InvolutiveBEAlgebra.leQ Y A.toInvolutiveBEAlgebra x y } :=
  (WajsbergAlgebra.equivSupCommQuantumWajsbergAlgebra Y).trans
    (Equiv.subtypeEquivRight fun A ↦ @isSupComm_iff_le_eq_leQ Y A)

@[simp]
theorem equivLeEqLeQQuantumWajsbergAlgebra_apply {Y : Type*} (W : WajsbergAlgebra Y) :
    equivLeEqLeQQuantumWajsbergAlgebra Y W =
      ⟨@WajsbergAlgebra.toQuantumWajsbergAlgebra Y W,
        (@isSupComm_iff_le_eq_leQ Y (@WajsbergAlgebra.toQuantumWajsbergAlgebra Y W)).mp
          (@WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra Y W)⟩ := by
  rfl

@[simp]
theorem equivLeEqLeQQuantumWajsbergAlgebra_symm_apply {Y : Type*}
    (A : { A : QuantumWajsbergAlgebra Y //
      ∀ x y : Y, @LE.le Y A.toLE x y ↔ @InvolutiveBEAlgebra.leQ Y A.toInvolutiveBEAlgebra x y }) :
    (equivLeEqLeQQuantumWajsbergAlgebra Y).symm A =
      @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm Y A.1.toBoundedBEAlgebra
        ((@isSupComm_iff_le_eq_leQ Y A.1).mpr A.2) := by
  rfl

/-- In a join-commutative quantum-Wajsberg algebra, if $y \le_Q x$ and $z \le_Q x$, then
$y \Cup z \le_Q x$. -/
theorem cup_leQ_of_isSupComm (hcomm : BEAlgebra.IsSupComm X) {x y z : X}
    (hy : leQ y x) (hz : leQ z x) : leQ (cup y z) x := by
  have h1 : leQ (cup y z) (cup x z) := cup_leQ_cup_right hy z
  rw [(BEAlgebra.isSupComm_iff.mp hcomm) x z] at h1
  have h2 : leQ (cup z x) (cup x x) := cup_leQ_cup_right hz x
  rw [cup_self] at h2
  exact leQ_trans h1 h2

/-- In a join-commutative quantum-Wajsberg algebra, if $x \le_Q y$ and $x \le_Q z$, then
$x \le_Q y \Cap z$. -/
theorem leQ_cap_of_isSupComm (hcomm : BEAlgebra.IsSupComm X) {x y z : X}
    (hy : leQ x y) (hz : leQ x z) : leQ x (cap y z) := by
  have h := cup_leQ_of_isSupComm hcomm (bCompl_leQ_bCompl hy) (bCompl_leQ_bCompl hz)
  simpa only [← cap_eq_bCompl_cup_bCompl, bCompl_bCompl] using bCompl_leQ_bCompl h

/-- Since $\le_Q$ is reflexive, quasi-linearity $x \nleq_Q y \to y \le x \land y \neq x$ is
equivalent to $x \nleq_Q y \to y \le x$. -/
theorem isQuasiLinear_iff_le : IsQuasiLinear X ↔ ∀ x y : X, ¬ leQ x y → y ≤ x := by
  rw [isQuasiLinear_iff]
  refine ⟨fun h x y hn ↦ (h x y hn).1, fun h x y hn ↦ ⟨h x y hn, ?_⟩⟩
  rintro rfl
  exact hn (leQ_refl _)

end QuantumWajsbergIdentities

/-! ### Quantum Order Bounds in Bounded Commutative BCK Algebras -/

section BoundedCommutativeBCK

variable {X : Type*} [BoundedBCKAlgebra X]

private lemma toQuantumWajsbergAlgebra_bCompl_eq (hcomm : BEAlgebra.IsSupComm X) (x : X) :
    @BoundedBEAlgebra.bCompl X
      (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
        (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)).toBoundedBEAlgebra x =
      BoundedBEAlgebra.bCompl x := by
  rw [@WajsbergAlgebra.toQuantumWajsbergAlgebra_bCompl X
    (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm),
    BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm_wNeg]

private lemma toQuantumWajsbergAlgebra_cup_eq (hcomm : BEAlgebra.IsSupComm X) (x y : X) :
    @BEAlgebra.cup X
      (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
        (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)).toBEAlgebra x y =
      BEAlgebra.cup x y := by
  rw [@BEAlgebra.cup_def X
    (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
      (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)).toBEAlgebra,
    BEAlgebra.cup_def]
  rfl

private lemma toQuantumWajsbergAlgebra_cap_eq (hcomm : BEAlgebra.IsSupComm X) (x y : X) :
    @InvolutiveBEAlgebra.cap X
      (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
        (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)).toInvolutiveBEAlgebra x y =
      @InvolutiveBEAlgebra.cap X
        (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) x y := by
  rw [@InvolutiveBEAlgebra.cap_def X
    (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
      (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)).toInvolutiveBEAlgebra,
    @InvolutiveBEAlgebra.cap_def X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm),
    toQuantumWajsbergAlgebra_bCompl_eq, toQuantumWajsbergAlgebra_bCompl_eq,
    toQuantumWajsbergAlgebra_bCompl_eq]
  rfl

private lemma toQuantumWajsbergAlgebra_leQ_iff (hcomm : BEAlgebra.IsSupComm X) (x y : X) :
    @InvolutiveBEAlgebra.leQ X
      (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
        (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)).toInvolutiveBEAlgebra x y ↔
      @InvolutiveBEAlgebra.leQ X
        (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) x y := by
  rw [@InvolutiveBEAlgebra.leQ_iff X
    (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
      (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)).toInvolutiveBEAlgebra,
    @InvolutiveBEAlgebra.leQ_iff X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm),
    toQuantumWajsbergAlgebra_cap_eq]

/-- In a join-commutative bounded BCK algebra, if $x \le_Q y$ and $x \le_Q z$, then
$x \le_Q y \Cap z$. -/
theorem bck_leQ_cap_of_isSupComm (hcomm : BEAlgebra.IsSupComm X) {x y z : X}
    (hy : @InvolutiveBEAlgebra.leQ X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) x y)
    (hz : @InvolutiveBEAlgebra.leQ X
      (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) x z) :
    @InvolutiveBEAlgebra.leQ X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) x
      (@InvolutiveBEAlgebra.cap X
        (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) y z) := by
  rw [← toQuantumWajsbergAlgebra_leQ_iff hcomm] at hy hz ⊢
  rw [← toQuantumWajsbergAlgebra_cap_eq hcomm]
  exact @leQ_cap_of_isSupComm X
    (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
      (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm))
    (@WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X
      (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)) x y z hy hz

/-- In a join-commutative bounded BCK algebra, if $y \le_Q x$ and $z \le_Q x$, then
$y \Cup z \le_Q x$. -/
theorem bck_cup_leQ_of_isSupComm (hcomm : BEAlgebra.IsSupComm X) {x y z : X}
    (hy : @InvolutiveBEAlgebra.leQ X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) y x)
    (hz : @InvolutiveBEAlgebra.leQ X
      (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) z x) :
    @InvolutiveBEAlgebra.leQ X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm)
      (BEAlgebra.cup y z) x := by
  rw [← toQuantumWajsbergAlgebra_leQ_iff hcomm] at hy hz ⊢
  rw [← toQuantumWajsbergAlgebra_cup_eq hcomm]
  exact @cup_leQ_of_isSupComm X
    (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
      (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm))
    (@WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X
      (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)) x y z hy hz

/-- In a join-commutative bounded BCK algebra, $x \le_Q y$ implies $x \Cup z \le_Q y \Cup z$. -/
theorem bck_cup_leQ_cup_right_of_isSupComm (hcomm : BEAlgebra.IsSupComm X) {x y : X}
    (h : @InvolutiveBEAlgebra.leQ X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) x y)
    (z : X) :
    @InvolutiveBEAlgebra.leQ X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm)
      (BEAlgebra.cup x z) (BEAlgebra.cup y z) := by
  rw [← toQuantumWajsbergAlgebra_leQ_iff hcomm] at h ⊢
  rw [← toQuantumWajsbergAlgebra_cup_eq hcomm, ← toQuantumWajsbergAlgebra_cup_eq hcomm]
  exact @QuantumWajsbergAlgebra.cup_leQ_cup_right X
    (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
      (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)) x y h z

/-- In a join-commutative bounded BCK algebra, $x \le_Q y$ implies $x \Cap z \le_Q y \Cap z$. -/
theorem bck_cap_leQ_cap_right_of_isSupComm (hcomm : BEAlgebra.IsSupComm X) {x y : X}
    (h : @InvolutiveBEAlgebra.leQ X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) x y)
    (z : X) :
    @InvolutiveBEAlgebra.leQ X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm)
      (@InvolutiveBEAlgebra.cap X (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) x z)
      (@InvolutiveBEAlgebra.cap X
        (BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm hcomm) y z) := by
  rw [← toQuantumWajsbergAlgebra_leQ_iff hcomm] at h ⊢
  rw [← toQuantumWajsbergAlgebra_cap_eq hcomm, ← toQuantumWajsbergAlgebra_cap_eq hcomm]
  exact @QuantumWajsbergAlgebra.cap_leQ_cap_right X
    (@WajsbergAlgebra.toQuantumWajsbergAlgebra X
      (BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm)) x y h z

end BoundedCommutativeBCK

end Papers.arxiv_2311_02483

end
