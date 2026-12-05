module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Centers of
   quantum-Wajsberg algebras", arXiv:2311.02483v1, https://arxiv.org/abs/2311.02483. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_02483/README.md.
-/

public import Papers.arxiv_2311_02483.Basic

/-!
# The Wajsberg-Center of Quantum-Wajsberg Algebras

This module formalizes Section 3 of L. C. Ciungu, *Centers of quantum-Wajsberg algebras*
(`arXiv:2311.02483v1`), establishing the properties of the commutation relation $\mathcal{C}$ and
proving that the commutative center $\mathcal{Z}(X)$ of a quantum-Wajsberg algebra $X$ forms a
Wajsberg subalgebra of $X$ (linearly ordered whenever $X$ is quasi-linear), all proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_02483.Commutes.cup_comm`,
  `Papers.arxiv_2311_02483.commutes_iff_cup_comm`,
  `Papers.arxiv_2311_02483.commutes_iff_imp_imp_cap`: characterizations of commuting elements
  via $\Cup$-commutativity and the implication-meet identity $(x \to y) \to (x \Cap y) = x$.
- `Papers.arxiv_2311_02483.Commutes.refl`,
  `Papers.arxiv_2311_02483.Commutes.symm`,
  `Papers.arxiv_2311_02483.Commutes.of_leQ`,
  `Papers.arxiv_2311_02483.Commutes.bCompl`,
  `Papers.arxiv_2311_02483.commutes_bCompl_cap_bCompl_imp`: basic symmetry, comparability, and
  complementation properties of $\mathcal{C}$.
- `Papers.arxiv_2311_02483.cap_cap_eq_cap_cap_of_commutes`,
  `Papers.arxiv_2311_02483.cap_cap_comm_of_commutes`,
  `Papers.arxiv_2311_02483.imp_cap_of_commutes`: restricted associativity/exchange of $\Cap$ and
  distributivity of $\to$ over $\Cap$ on pairwise commuting triples.
- `Papers.arxiv_2311_02483.bCompl_mem_centerSet`,
  `Papers.arxiv_2311_02483.cap_mem_centerSet`,
  `Papers.arxiv_2311_02483.bCompl_imp_mem_centerSet`,
  `Papers.arxiv_2311_02483.imp_mem_centerSet`: closure of $\mathcal{Z}(X)$ under ${}^*$, $\Cap$,
  $x^* \to y$, and $\to$.
- `Papers.arxiv_2311_02483.wajsbergCenter`,
  `Papers.arxiv_2311_02483.instBoundedBCKAlgebraWajsbergCenter`,
  `Papers.arxiv_2311_02483.instWajsbergAlgebraWajsbergCenter`,
  `Papers.arxiv_2311_02483.toQuantumWajsbergAlgebra_wajsbergCenter`: the Wajsberg-center
  subalgebra $\mathcal{Z}(X)$ and its canonical bounded commutative BCK and Wajsberg algebra
  structures.
- `Papers.arxiv_2311_02483.isSupComm_iff_wajsbergCenter_eq_top`,
  `Papers.arxiv_2311_02483.exists_wajsbergAlgebra_iff_wajsbergCenter_eq_top`: characterization
  of Wajsberg algebras among quantum-Wajsberg algebras by $\mathcal{Z}(X) = X$.
- `Papers.arxiv_2311_02483.le_total_wajsbergCenter`,
  `Papers.arxiv_2311_02483.linearOrderWajsbergCenter`: linear order on $\mathcal{Z}(X)$ when $X$
  is quasi-linear.

## Source correspondence

Corresponds to Section 3 (*The Wajsberg-center of quantum-Wajsberg algebras*, lines 376–617) of
L. C. Ciungu, *Centers of quantum-Wajsberg algebras* (`arXiv:2311.02483v1`):

- Definitions 3.1–3.2 and Definition 3.20: defined in `Papers.arxiv_2311_02483.Defs`.
- Section 3 inline (`main.tex` line 398): `commutes_zero_left`, `commutes_zero_right`,
  `commutes_one_left`, `commutes_one_right`, `zero_mem_centerSet`, `one_mem_centerSet`.
- Lemma 3.3: `Commutes.cup_comm`, `commutes_iff_cup_comm`.
- Lemma 3.4: `commutes_iff_imp_imp_cap`.
- Proposition 3.5, items (1)–(4): `Commutes.refl`, `Commutes.symm`,
  `commutes_comm`, `instReflCommutes`, `instSymmCommutes`, `Commutes.of_leQ`, `Commutes.of_geQ`,
  `commutes_of_leQ_or_leQ`, `Commutes.bCompl`, `commutes_bCompl_bCompl_iff`,
  `commutes_bCompl_cap_bCompl_imp`.
- Corollary 3.6: `bCompl_mem_centerSet`, `bCompl_mem_centerSet_iff`.
- Proposition 3.7: `cap_cap_eq_cap_cap_of_commutes`.
- Corollary 3.8: `cap_cap_comm_of_commutes`, `Commutes.cap_left`.
- Corollary 3.9: `cap_mem_centerSet`.
- Proposition 3.10: `imp_cap_leQ_cap_imp_of_commutes`.
- Lemma 3.11: `cap_cap_leQ_cap_of_commutes`.
- Proposition 3.12: `cap_imp_le_imp_cap_of_commutes`.
- Proposition 3.13: `imp_cap_of_commutes`.
- Corollary 3.14: `bCompl_cap_imp_cap_of_mem_centerSet`.
- Corollary 3.15: `bCompl_cap_imp_of_mem_centerSet`.
- Proposition 3.16: `bCompl_imp_mem_centerSet`.
- Corollary 3.17: `imp_mem_centerSet`.
- Theorem 3.18: `wajsbergCenter`, `isSupComm_wajsbergCenter`,
  `le_iff_leQ_wajsbergCenter`, `instBoundedBCKAlgebraWajsbergCenter`,
  `instWajsbergAlgebraWajsbergCenter`, `toQuantumWajsbergAlgebra_wajsbergCenter`.
- Corollary 3.19: `isSupComm_iff_wajsbergCenter_eq_top`,
  `isSupComm_iff_centerSet_eq_univ`, `exists_wajsbergAlgebra_iff_wajsbergCenter_eq_top`,
  `exists_wajsbergAlgebra_iff_centerSet_eq_univ`.
- Proposition 3.21: `isQuasiLinear_wajsbergCenter`,
  `le_total_wajsbergCenter`, `leQ_total_of_mem_centerSet`, `linearOrderWajsbergCenter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_02483

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

/-! ### Commuting Elements and Closure Properties of $\mathcal{Z}(X)$ -/

section CommutesAndCenterSet

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- The bottom element $0$ commutes on the left with every element of $X$. -/
theorem commutes_zero_left (x : X) : Commutes 0 x := by
  rw [commutes_iff, zero_cap, cap_zero]

/-- The bottom element $0$ commutes on the right with every element of $X$. -/
theorem commutes_zero_right (x : X) : Commutes x 0 := by
  rw [commutes_iff, cap_zero, zero_cap]

/-- The top element $1$ commutes on the left with every element of $X$. -/
theorem commutes_one_left (x : X) : Commutes 1 x := by
  rw [commutes_iff, one_cap, cap_one]

/-- The top element $1$ commutes on the right with every element of $X$. -/
theorem commutes_one_right (x : X) : Commutes x 1 := by
  rw [commutes_iff, cap_one, one_cap]

/-- The bottom element $0$ belongs to the commutative center $\mathcal{Z}(X)$. -/
theorem zero_mem_centerSet : (0 : X) ∈ centerSet X :=
  mem_centerSet_iff.mpr commutes_zero_left

/-- The top element $1$ belongs to the commutative center $\mathcal{Z}(X)$. -/
theorem one_mem_centerSet : (1 : X) ∈ centerSet X :=
  mem_centerSet_iff.mpr commutes_one_left

/-- If $x$ and $y$ commute ($x \Cap y = y \Cap x$), then $x \Cup y = y \Cup x$. -/
theorem Commutes.cup_comm {x y : X} (h : Commutes x y) : cup x y = cup y x := by
  calc
    cup x y
      = imp (imp x y) y := cup_def x y
    _ = imp (imp x y) (imp (imp y x) (cap x y)) := by
          rw [imp_imp_cap y x]
    _ = imp (imp y x) (imp (imp x y) (cap x y)) :=
          imp_left_comm (imp x y) (imp y x) (cap x y)
    _ = imp (imp y x) (imp (imp x y) (cap y x)) := by
          rw [commutes_iff.mp h]
    _ = imp (imp y x) x := by
          rw [imp_imp_cap x y]
    _ = cup y x := (cup_def y x).symm

/-- Two elements of a quantum-Wajsberg algebra commute if and only if $x \Cup y = y \Cup x$. -/
theorem commutes_iff_cup_comm {x y : X} : Commutes x y ↔ cup x y = cup y x := by
  refine ⟨Commutes.cup_comm, fun h ↦ ?_⟩
  have hb : Commutes (bCompl x) (bCompl y) := by
    rw [commutes_iff, ← bCompl_cup, h, bCompl_cup]
  rw [commutes_iff, cap_eq_bCompl_cup_bCompl, hb.cup_comm, ← cap_eq_bCompl_cup_bCompl]

/-- Characterization of commuting elements via implication and meet:
$x \mathcal{C} y \iff (x \to y) \to (x \Cap y) = x$. -/
theorem commutes_iff_imp_imp_cap {x y : X} :
    Commutes x y ↔ imp (imp x y) (cap x y) = x := by
  constructor
  · intro h
    rw [commutes_iff.mp h, imp_imp_cap]
  · intro h
    have himp : imp (imp x y) (cap x y) = imp (imp x y) (cap y x) :=
      h.trans (imp_imp_cap x y).symm
    exact commutes_iff.mpr
      (eq_of_leQ_of_imp_eq (cap_leQ_imp x y) (cap_swap_leQ_imp x y) himp)

/-- Every element commutes with itself ($x \mathcal{C} x$). -/
theorem Commutes.refl (x : X) : Commutes x x :=
  commutes_iff.mpr rfl

/-- The commutation relation $\mathcal{C}$ is symmetric. -/
theorem Commutes.symm {x y : X} (h : Commutes x y) : Commutes y x :=
  commutes_iff.mpr (commutes_iff.mp h).symm

/-- Symmetry equivalence for `Commutes`: $x \mathcal{C} y \iff y \mathcal{C} x$. -/
theorem commutes_comm {x y : X} : Commutes x y ↔ Commutes y x :=
  ⟨Commutes.symm, Commutes.symm⟩

/-- Reflexivity typeclass instance for the commutation relation `Commutes`. -/
instance instReflCommutes : Std.Refl (@Commutes X _) :=
  ⟨Commutes.refl⟩

/-- Symmetry typeclass instance for the commutation relation `Commutes`. -/
instance instSymmCommutes : Std.Symm (@Commutes X _) :=
  ⟨fun _ _ ↦ Commutes.symm⟩

/-- If $x \le_Q y$, then $x$ and $y$ commute. -/
theorem Commutes.of_leQ {x y : X} (h : leQ x y) : Commutes x y :=
  commutes_iff.mpr (((leQ_iff x y).mp h).symm.trans (leQ_imp_cap_comm_and_cup h).1)

/-- If $y \le_Q x$, then $x$ and $y$ commute. -/
theorem Commutes.of_geQ {x y : X} (h : leQ y x) : Commutes x y :=
  (Commutes.of_leQ h).symm

/-- Any two $\le_Q$-comparable elements of a quantum-Wajsberg algebra commute. -/
theorem commutes_of_leQ_or_leQ {x y : X} (h : leQ x y ∨ leQ y x) : Commutes x y :=
  h.elim Commutes.of_leQ Commutes.of_geQ

/-- Complementation preserves the commutation relation: $x \mathcal{C} y \implies x^* \mathcal{C}
y^*$. -/
theorem Commutes.bCompl {x y : X} (h : Commutes x y) : Commutes (bCompl x) (bCompl y) := by
  rw [commutes_iff, ← bCompl_cup, h.cup_comm, bCompl_cup]

/-- Complementation reflects and preserves commutation:
$x^* \mathcal{C} y^* \iff x \mathcal{C} y$. -/
theorem commutes_bCompl_bCompl_iff {x y : X} :
    Commutes (bCompl x) (bCompl y) ↔ Commutes x y :=
  ⟨fun h ↦ by simpa only [bCompl_bCompl] using h.bCompl, Commutes.bCompl⟩

/-- For any $x, y \in X$, the complements $(x \Cap y)^*$ and $(x \to y)^*$ commute. -/
theorem commutes_bCompl_cap_bCompl_imp (x y : X) :
    Commutes (bCompl (cap x y)) (bCompl (imp x y)) :=
  Commutes.of_geQ (bCompl_leQ_bCompl (leQ_trans (cap_leQ_right x y) (leQ_imp y x)))

/-- The commutative center $\mathcal{Z}(X)$ is closed under complementation ${}^*$. -/
theorem bCompl_mem_centerSet {x : X} (hx : x ∈ centerSet X) : bCompl x ∈ centerSet X := by
  rw [mem_centerSet_iff] at hx ⊢
  intro z
  have hcup : cup x (bCompl z) = cup (bCompl z) x := (hx (bCompl z)).cup_comm
  rw [commutes_iff]
  calc
    cap (bCompl x) z
      = cap (bCompl x) (bCompl (bCompl z)) := by rw [bCompl_bCompl]
    _ = bCompl (cup x (bCompl z)) := (bCompl_cup x (bCompl z)).symm
    _ = bCompl (cup (bCompl z) x) := by rw [hcup]
    _ = cap (bCompl (bCompl z)) (bCompl x) := bCompl_cup (bCompl z) x
    _ = cap z (bCompl x) := by rw [bCompl_bCompl]

/-- An element belongs to $\mathcal{Z}(X)$ if and only if its complement belongs to
$\mathcal{Z}(X)$. -/
theorem bCompl_mem_centerSet_iff {x : X} :
    bCompl x ∈ centerSet X ↔ x ∈ centerSet X :=
  ⟨fun h ↦ by simpa only [bCompl_bCompl] using bCompl_mem_centerSet h, bCompl_mem_centerSet⟩

/-- Exchange of $\Cap$ when $x$ commutes with both $y$ and $z$:
$(x \Cap y) \Cap z = y \Cap (x \Cap z)$. -/
theorem cap_cap_eq_cap_cap_of_commutes {x y z : X}
    (hxy : Commutes x y) (hxz : Commutes x z) :
    cap (cap x y) z = cap y (cap x z) := by
  calc
    cap (cap x y) z
      = cap (cap y x) z := by rw [commutes_iff.mp hxy]
    _ = cap (cap y x) (cap x z) := (cap_cap_cap y x z).symm
    _ = bCompl (imp (imp (bCompl (cap y x)) (bCompl (cap x z))) (bCompl (cap x z))) :=
          cap_def (cap y x) (cap x z)
    _ = bCompl (imp (imp (bCompl (cap y x)) (bCompl (cap z x))) (bCompl (cap z x))) := by
          rw [commutes_iff.mp hxz]
    _ = bCompl (imp (imp (cap z x) (cap y x)) (bCompl (cap z x))) := by
          rw [bCompl_imp_bCompl (cap y x) (cap z x)]
    _ = bCompl (imp (imp (cap z x) y) (bCompl (cap z x))) := by
          rw [cap_imp_cap x y z]
    _ = bCompl (imp (imp (bCompl y) (bCompl (cap z x))) (bCompl (cap z x))) := by
          rw [← bCompl_imp_bCompl y (cap z x)]
    _ = cap y (cap z x) := (cap_def y (cap z x)).symm
    _ = cap y (cap x z) := by rw [← commutes_iff.mp hxz]

/-- Pairwise commuting elements satisfy $(x \Cap y) \Cap z = z \Cap (x \Cap y)$. -/
theorem cap_cap_comm_of_commutes {x y z : X}
    (hxy : Commutes x y) (hyz : Commutes y z) (hxz : Commutes x z) :
    cap (cap x y) z = cap z (cap x y) := by
  calc
    cap (cap x y) z
      = cap y (cap x z) := cap_cap_eq_cap_cap_of_commutes hxy hxz
    _ = cap y (cap z x) := by rw [commutes_iff.mp hxz]
    _ = cap (cap z y) x := (cap_cap_eq_cap_cap_of_commutes hyz.symm hxz.symm).symm
    _ = cap (cap y z) x := by rw [commutes_iff.mp hyz]
    _ = cap z (cap y x) := cap_cap_eq_cap_cap_of_commutes hyz hxy.symm
    _ = cap z (cap x y) := by rw [commutes_iff.mp hxy]

/-- If $x, y, z$ pairwise commute, then $x \Cap y$ commutes with $z$. -/
theorem Commutes.cap_left {x y z : X}
    (hxy : Commutes x y) (hyz : Commutes y z) (hxz : Commutes x z) :
    Commutes (cap x y) z :=
  commutes_iff.mpr (cap_cap_comm_of_commutes hxy hyz hxz)

/-- The commutative center $\mathcal{Z}(X)$ is closed under the derived meet $\Cap$. -/
theorem cap_mem_centerSet {x y : X} (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) :
    cap x y ∈ centerSet X := by
  rw [mem_centerSet_iff] at hx hy ⊢
  intro z
  exact (hx y).cap_left (hy z) (hx z)

/-- If $y$ and $z$ commute, then $x \to (y \Cap z) \le_Q (x \to y) \Cap (x \to z)$ for every
$x \in X$. -/
theorem imp_cap_leQ_cap_imp_of_commutes (x : X) {y z : X} (hyz : Commutes y z) :
    leQ (imp x (cap y z)) (cap (imp x y) (imp x z)) := by
  have h1 :
      cap (imp (bCompl (imp x (cap z y))) (bCompl (imp x z)))
          (imp (bCompl (imp x y)) (bCompl (imp x z))) =
        imp (bCompl (imp x (cap z y))) (bCompl (imp x z)) := by
    have hzy : leQ (imp x (cap z y)) (imp x y) :=
      imp_leQ_imp_of_leQ_right (cap_leQ_right z y) x
    have hb : leQ (bCompl (imp x y)) (bCompl (imp x (cap z y))) :=
      bCompl_leQ_bCompl hzy
    exact ((leQ_iff _ _).mp (imp_leQ_imp_of_leQ_left hb (bCompl (imp x z)))).symm
  have h2 : cap (imp x (cap y z)) (imp x z) = imp x (cap y z) :=
    ((leQ_iff _ _).mp (imp_leQ_imp_of_leQ_right (cap_leQ_right y z) x)).symm
  rw [leQ_iff]
  symm
  calc
    cap (imp x (cap y z)) (cap (imp x y) (imp x z))
      = bCompl (bCompl (cap (imp x (cap y z)) (cap (imp x y) (imp x z)))) :=
          (bCompl_bCompl _).symm
    _ = bCompl (imp (cap (imp (imp x z) (imp x (cap y z)))
          (imp (imp x z) (imp x y))) (bCompl (imp x z))) := by
          rw [bCompl_cap_cap]
    _ = bCompl (imp (cap (imp (bCompl (imp x (cap y z))) (bCompl (imp x z)))
          (imp (bCompl (imp x y)) (bCompl (imp x z)))) (bCompl (imp x z))) := by
          rw [← bCompl_imp_bCompl (imp x (cap y z)) (imp x z),
            ← bCompl_imp_bCompl (imp x y) (imp x z)]
    _ = bCompl (imp (cap (imp (bCompl (imp x (cap z y))) (bCompl (imp x z)))
          (imp (bCompl (imp x y)) (bCompl (imp x z)))) (bCompl (imp x z))) := by
          rw [commutes_iff.mp hyz]
    _ = bCompl (imp (imp (bCompl (imp x (cap z y))) (bCompl (imp x z)))
          (bCompl (imp x z))) := by
          rw [h1]
    _ = bCompl (imp (imp (bCompl (imp x (cap y z))) (bCompl (imp x z)))
          (bCompl (imp x z))) := by
          rw [← commutes_iff.mp hyz]
    _ = cap (imp x (cap y z)) (imp x z) := (cap_def _ _).symm
    _ = imp x (cap y z) := h2

/-- If $x, y, z$ pairwise commute, then $y \Cap (z \Cap x) \le_Q y \Cap z$. -/
theorem cap_cap_leQ_cap_of_commutes {x y z : X}
    (hxy : Commutes x y) (hxz : Commutes x z) (hyz : Commutes y z) :
    leQ (cap y (cap z x)) (cap y z) := by
  have hzx : leQ (cap z x) z := by
    rw [← commutes_iff.mp hxz]
    exact cap_leQ_right x z
  have hstep : leQ (cap (cap z x) y) (cap z y) := cap_leQ_cap_right hzx y
  rwa [cap_cap_comm_of_commutes hxz.symm hxy hyz.symm, ← commutes_iff.mp hyz] at hstep

/-- If $x, y, z$ pairwise commute, then $(x \to y) \Cap (x \to z) \le x \to (y \Cap z)$. -/
theorem cap_imp_le_imp_cap_of_commutes {x y z : X}
    (hxy : Commutes x y) (hxz : Commutes x z) (hyz : Commutes y z) :
    cap (imp x y) (imp x z) ≤ imp x (cap y z) := by
  rw [le_iff_imp_eq_one]
  calc
    imp (cap (imp x y) (imp x z)) (imp x (cap y z))
      = imp (bCompl (imp x (cap y z))) (bCompl (cap (imp x y) (imp x z))) :=
          (bCompl_imp_bCompl _ _).symm
    _ = imp (bCompl (imp x (cap y z))) (cup (bCompl (imp x y)) (bCompl (imp x z))) := by
          rw [bCompl_cap]
    _ = imp (bCompl (imp x (cap y z)))
          (imp (imp (bCompl (imp x y)) (bCompl (imp x z))) (bCompl (imp x z))) := by
          rw [cup_def]
    _ = imp (imp (bCompl (imp x y)) (bCompl (imp x z)))
          (imp (bCompl (imp x (cap y z))) (bCompl (imp x z))) :=
          imp_left_comm _ _ _
    _ = imp (imp (imp x z) (imp x y)) (imp (imp x z) (imp x (cap y z))) := by
          rw [bCompl_imp_bCompl, bCompl_imp_bCompl]
    _ = imp (imp (cap z x) y) (imp (cap z x) (cap y z)) := by
          rw [← cap_imp z x y, ← cap_imp z x (cap y z)]
    _ = imp (cap y (cap z x)) (cap y z) :=
          (cap_imp y (cap z x) (cap y z)).symm
    _ = 1 :=
          (le_iff_imp_eq_one _ _).mp
            (le_of_leQ (cap_cap_leQ_cap_of_commutes hxy hxz hyz))

/-- Right distributivity of $\to$ over $\Cap$ on pairwise commuting triples: if $x \mathcal{C} y$,
$x \mathcal{C} z$, and $y \mathcal{C} z$, then $x \to (y \Cap z) = (x \to y) \Cap (x \to z)$. -/
theorem imp_cap_of_commutes {x y z : X}
    (hxy : Commutes x y) (hxz : Commutes x z) (hyz : Commutes y z) :
    imp x (cap y z) = cap (imp x y) (imp x z) :=
  eq_of_leQ_of_le
    (imp_cap_leQ_cap_imp_of_commutes x hyz)
    (cap_imp_le_imp_cap_of_commutes hxy hxz hyz)

/-- For $y \in \mathcal{Z}(X)$ and arbitrary $x, z \in X$,
$(z \Cap x)^* \to ((z \to x)^* \Cap y) =
((z \Cap x)^* \to (z \to x)^*) \Cap ((z \Cap x)^* \to y)$. -/
theorem bCompl_cap_imp_cap_of_mem_centerSet {y : X} (hy : y ∈ centerSet X) (x z : X) :
    imp (bCompl (cap z x)) (cap (bCompl (imp z x)) y) =
      cap (imp (bCompl (cap z x)) (bCompl (imp z x))) (imp (bCompl (cap z x)) y) :=
  imp_cap_of_commutes
    (commutes_bCompl_cap_bCompl_imp z x)
    ((mem_centerSet_iff.mp hy) (bCompl (cap z x))).symm
    ((mem_centerSet_iff.mp hy) (bCompl (imp z x))).symm

private lemma bCompl_cap_imp_of_mem_centerSet_aux {x y : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) (z : X) :
    imp (bCompl (cap z x)) y = cap (imp (bCompl y) z) (imp (bCompl x) y) := by
  have hy' : bCompl y ∈ centerSet X := bCompl_mem_centerSet hy
  calc
    imp (bCompl (cap z x)) y
      = imp (bCompl y) (cap z x) := bCompl_imp_comm (cap z x) y
    _ = cap (imp (bCompl y) z) (imp (bCompl y) x) :=
          imp_cap_of_commutes
            ((mem_centerSet_iff.mp hy') z)
            ((mem_centerSet_iff.mp hy') x)
            ((mem_centerSet_iff.mp hx) z).symm
    _ = cap (imp (bCompl y) z) (imp (bCompl x) y) := by
          rw [bCompl_imp_comm y x]

/-- For $x, y, z \in \mathcal{Z}(X)$,
$(z \Cap x)^* \to y = (y^* \to z) \Cap (x^* \to y)$. -/
theorem bCompl_cap_imp_of_mem_centerSet {x y z : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    imp (bCompl (cap z x)) y = cap (imp (bCompl y) z) (imp (bCompl x) y) := by
  have hy' : bCompl y ∈ centerSet X := bCompl_mem_centerSet hy
  calc
    imp (bCompl (cap z x)) y
      = imp (bCompl y) (cap z x) := bCompl_imp_comm (cap z x) y
    _ = cap (imp (bCompl y) z) (imp (bCompl y) x) :=
          imp_cap_of_commutes
            ((mem_centerSet_iff.mp hy') z)
            ((mem_centerSet_iff.mp hx) (bCompl y)).symm
            ((mem_centerSet_iff.mp hz) x)
    _ = cap (imp (bCompl y) z) (imp (bCompl x) y) := by
          rw [bCompl_imp_comm y x]

/-- If $x, y \in \mathcal{Z}(X)$, then $x^* \to y \in \mathcal{Z}(X)$. -/
theorem bCompl_imp_mem_centerSet {x y : X} (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) :
    imp (bCompl x) y ∈ centerSet X := by
  rw [mem_centerSet_iff]
  intro z
  have hzx : Commutes z x := ((mem_centerSet_iff.mp hx) z).symm
  have hzy : Commutes (bCompl (imp z x)) y :=
    ((mem_centerSet_iff.mp hy) (bCompl (imp z x))).symm
  have hz1 : imp (imp z x) (cap z x) = z := commutes_iff_imp_imp_cap.mp hzx
  have hz2 : imp (imp (bCompl (imp z x)) y) (cap (bCompl (imp z x)) y) = bCompl (imp z x) :=
    commutes_iff_imp_imp_cap.mp hzy
  have hswap :
      imp (bCompl (cap z x)) (bCompl (imp z x)) =
        imp (bCompl (cap x z)) (bCompl (imp z x)) := by
    rw [commutes_iff.mp hzx]
  have hmain : imp (imp z (imp (bCompl x) y)) (cap z (imp (bCompl x) y)) = z := by
    symm
    calc
      z = imp (imp z x) (cap z x) := hz1.symm
      _ = imp (bCompl (bCompl (imp z x))) (cap z x) := by
            rw [bCompl_bCompl (imp z x)]
      _ = imp (bCompl (imp (imp (bCompl (imp z x)) y) (cap (bCompl (imp z x)) y))) (cap z x) :=
            congrArg (fun t ↦ imp (bCompl t) (cap z x)) hz2.symm
      _ = imp (imp (bCompl (imp z x)) y) (imp (bCompl (cap (bCompl (imp z x)) y)) (cap z x)) :=
            bCompl_imp_imp_eq _ _ _
      _ = imp (imp (bCompl (imp z x)) y) (imp (bCompl (cap z x)) (cap (bCompl (imp z x)) y)) := by
            rw [bCompl_imp_comm (cap (bCompl (imp z x)) y) (cap z x)]
      _ = imp (imp (bCompl (imp z x)) y)
            (cap (imp (bCompl (cap z x)) (bCompl (imp z x))) (imp (bCompl (cap z x)) y)) := by
            rw [bCompl_cap_imp_cap_of_mem_centerSet hy x z]
      _ = imp (imp (bCompl (imp z x)) y)
            (cap (imp (bCompl (cap x z)) (bCompl (imp z x))) (imp (bCompl (cap z x)) y)) := by
            rw [hswap]
      _ = imp (imp (bCompl (imp z x)) y)
            (cap (cup z (bCompl (imp z x))) (imp (bCompl (cap z x)) y)) := by
            rw [bCompl_cap_imp_bCompl_imp x z]
      _ = imp (imp (bCompl (imp z x)) y) (cap z (imp (bCompl (cap z x)) y)) := by
            rw [cup_bCompl_imp z x]
      _ = imp (imp (bCompl (imp z x)) y)
            (cap z (cap (imp (bCompl y) z) (imp (bCompl x) y))) := by
            rw [bCompl_cap_imp_of_mem_centerSet_aux hx hy z]
      _ = imp (imp (bCompl (imp z x)) y) (cap z (imp (bCompl x) y)) := by
            rw [cap_bCompl_imp_cap_bCompl_imp x y z]
      _ = imp (imp z (imp (bCompl x) y)) (cap z (imp (bCompl x) y)) := by
            rw [bCompl_imp_imp_eq z x y]
  exact (commutes_iff_imp_imp_cap.mpr hmain).symm

/-- The commutative center $\mathcal{Z}(X)$ is closed under implication $\to$. -/
theorem imp_mem_centerSet {x y : X} (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) :
    imp x y ∈ centerSet X := by
  have h := bCompl_imp_mem_centerSet (bCompl_mem_centerSet hx) hy
  rwa [bCompl_bCompl] at h

end CommutesAndCenterSet

/-! ### The Wajsberg-Center Subalgebra and Wajsberg Structure -/

section WajsbergCenterSubalgebra

/-- The *Wajsberg-center* (or *commutative center*) $\mathcal{Z}(X)$ of a quantum-Wajsberg algebra
$X$, bundled as a quantum-Wajsberg subalgebra of $X$. -/
def wajsbergCenter (X : Type*) [QuantumWajsbergAlgebra X] : QWSubalgebra X where
  carrier := centerSet X
  zero_mem' := zero_mem_centerSet
  one_mem' := one_mem_centerSet
  imp_mem' := imp_mem_centerSet

theorem wajsbergCenter_def (X : Type*) [QuantumWajsbergAlgebra X] :
    wajsbergCenter X =
      ⟨centerSet X, zero_mem_centerSet, one_mem_centerSet, imp_mem_centerSet⟩ := by
  rfl

@[simp, grind =]
theorem coe_wajsbergCenter (X : Type*) [QuantumWajsbergAlgebra X] :
    ((wajsbergCenter X : QWSubalgebra X) : Set X) = centerSet X := by
  rfl

@[simp, grind =]
theorem mem_wajsbergCenter_iff {X : Type*} [QuantumWajsbergAlgebra X] {x : X} :
    x ∈ wajsbergCenter X ↔ x ∈ centerSet X :=
  Iff.rfl

/-- The Wajsberg-center $\mathcal{Z}(X)$ is join-commutative (`BEAlgebra.IsSupComm`). -/
theorem isSupComm_wajsbergCenter {X : Type*} [QuantumWajsbergAlgebra X] :
    BEAlgebra.IsSupComm (wajsbergCenter X) := by
  rw [BEAlgebra.isSupComm_iff]
  intro x y
  apply Subtype.ext
  rw [QWSubalgebra.coe_cup, QWSubalgebra.coe_cup]
  exact ((mem_centerSet_iff.mp (mem_wajsbergCenter_iff.mp x.2)) y.1).cup_comm

/-- On the Wajsberg-center $\mathcal{Z}(X)$, the BE implication order $\le$ and the quantum order
$\le_Q$ coincide. -/
theorem le_iff_leQ_wajsbergCenter {X : Type*} [QuantumWajsbergAlgebra X]
    (x y : wajsbergCenter X) : x ≤ y ↔ leQ x y :=
  (isSupComm_iff_le_eq_leQ.mp isSupComm_wajsbergCenter) x y

/-- Canonical bounded (commutative) BCK algebra structure on the Wajsberg-center $\mathcal{Z}(X)$,
sharing $1$, $0$, $\le$, and $\to$ definitionally with `QWSubalgebra.instBoundedBEAlgebra`. -/
instance instBoundedBCKAlgebraWajsbergCenter {X : Type*} [QuantumWajsbergAlgebra X] :
    BoundedBCKAlgebra (wajsbergCenter X) where
  toBCKAlgebra := BEAlgebra.toBCKAlgebraOfIsSupComm isSupComm_wajsbergCenter
  toZero := (QWSubalgebra.instBoundedBEAlgebra (wajsbergCenter X)).toZero
  zero_le := BoundedBEAlgebra.zero_le

/-- Canonical Wajsberg algebra structure on the Wajsberg-center $\mathcal{Z}(X)$ of a
quantum-Wajsberg algebra $X$. -/
instance instWajsbergAlgebraWajsbergCenter {X : Type*} [QuantumWajsbergAlgebra X] :
    WajsbergAlgebra (wajsbergCenter X) :=
  BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm isSupComm_wajsbergCenter

@[simp]
theorem wImp_wajsbergCenter {X : Type*} [QuantumWajsbergAlgebra X]
    (x y : wajsbergCenter X) :
    WajsbergAlgebra.wImp x y = imp x y := by
  rfl

@[simp]
theorem wNeg_wajsbergCenter {X : Type*} [QuantumWajsbergAlgebra X]
    (x : wajsbergCenter X) :
    WajsbergAlgebra.wNeg x = bCompl x := by
  rfl

@[simp]
theorem wOne_wajsbergCenter {X : Type*} [QuantumWajsbergAlgebra X] :
    (WajsbergAlgebra.wOne : wajsbergCenter X) = 1 := by
  rfl

@[simp]
theorem wLe_wajsbergCenter_iff {X : Type*} [QuantumWajsbergAlgebra X]
    (x y : wajsbergCenter X) :
    WajsbergAlgebra.wLe x y ↔ x ≤ y := by
  rw [WajsbergAlgebra.wLe_def, wImp_wajsbergCenter, wOne_wajsbergCenter, le_iff_imp_eq_one]

/-- Converting the Wajsberg algebra structure on $\mathcal{Z}(X)$ back to a quantum-Wajsberg
algebra recovers the induced subalgebra structure `QWSubalgebra.instQuantumWajsbergAlgebra`. -/
theorem toQuantumWajsbergAlgebra_wajsbergCenter {X : Type*} [QuantumWajsbergAlgebra X] :
    @WajsbergAlgebra.toQuantumWajsbergAlgebra (wajsbergCenter X)
      instWajsbergAlgebraWajsbergCenter =
      QWSubalgebra.instQuantumWajsbergAlgebra (wajsbergCenter X) :=
  congrArg Subtype.val
    ((WajsbergAlgebra.equivSupCommQuantumWajsbergAlgebra (wajsbergCenter X)).right_inv
      ⟨QWSubalgebra.instQuantumWajsbergAlgebra (wajsbergCenter X), isSupComm_wajsbergCenter⟩)

/-- A quantum-Wajsberg algebra $X$ is join-commutative if and only if its center set is all of
$X$. -/
theorem isSupComm_iff_centerSet_eq_univ {X : Type*} [QuantumWajsbergAlgebra X] :
    BEAlgebra.IsSupComm X ↔ centerSet X = Set.univ := by
  rw [isSupComm_iff_cap_comm, Set.eq_univ_iff_forall]
  simp only [mem_centerSet_iff, commutes_iff]

/-- A quantum-Wajsberg algebra $X$ is join-commutative if and only if its Wajsberg-center
subalgebra equals `⊤`. -/
theorem isSupComm_iff_wajsbergCenter_eq_top {X : Type*} [QuantumWajsbergAlgebra X] :
    BEAlgebra.IsSupComm X ↔ wajsbergCenter X = ⊤ := by
  rw [isSupComm_iff_centerSet_eq_univ, ← coe_wajsbergCenter, ← QWSubalgebra.coe_top,
    SetLike.coe_set_eq]

/-- A quantum-Wajsberg algebra $X$ arises from a Wajsberg algebra structure on $X$ if and only if
its Wajsberg-center subalgebra equals `⊤`. -/
theorem exists_wajsbergAlgebra_iff_wajsbergCenter_eq_top {X : Type*}
    [QuantumWajsbergAlgebra X] :
    (∃ W : WajsbergAlgebra X,
      @WajsbergAlgebra.toQuantumWajsbergAlgebra X W = ‹QuantumWajsbergAlgebra X›) ↔
      wajsbergCenter X = ⊤ := by
  rw [← isSupComm_iff_wajsbergCenter_eq_top]
  constructor
  · rintro ⟨W, hW⟩
    have hcomm :
        @BEAlgebra.IsSupComm X (@WajsbergAlgebra.toQuantumWajsbergAlgebra X W).toBEAlgebra :=
      @WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X W
    rwa [hW] at hcomm
  · intro hcomm
    refine ⟨BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm hcomm, ?_⟩
    exact congrArg Subtype.val
      ((WajsbergAlgebra.equivSupCommQuantumWajsbergAlgebra X).right_inv
        ⟨‹QuantumWajsbergAlgebra X›, hcomm⟩)

/-- A quantum-Wajsberg algebra $X$ arises from a Wajsberg algebra structure on $X$ if and only if
$\mathcal{Z}(X) = X$. -/
theorem exists_wajsbergAlgebra_iff_centerSet_eq_univ {X : Type*}
    [QuantumWajsbergAlgebra X] :
    (∃ W : WajsbergAlgebra X,
      @WajsbergAlgebra.toQuantumWajsbergAlgebra X W = ‹QuantumWajsbergAlgebra X›) ↔
      centerSet X = Set.univ := by
  rw [exists_wajsbergAlgebra_iff_wajsbergCenter_eq_top, ← isSupComm_iff_wajsbergCenter_eq_top,
    isSupComm_iff_centerSet_eq_univ]

end WajsbergCenterSubalgebra

/-! ### Quasi-Linear Quantum-Wajsberg Algebras and Linear Order on $\mathcal{Z}(X)$ -/

section QuasiLinearWajsbergCenter

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- If $X$ is a quasi-linear quantum-Wajsberg algebra, then its Wajsberg-center $\mathcal{Z}(X)$ is
also quasi-linear. -/
theorem isQuasiLinear_wajsbergCenter (hql : IsQuasiLinear X) :
    IsQuasiLinear (wajsbergCenter X) := by
  rw [isQuasiLinear_iff] at hql ⊢
  intro x y hn
  rw [QWSubalgebra.coe_leQ_coe] at hn
  obtain ⟨hle, hne⟩ := hql x.1 y.1 hn
  exact ⟨hle, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- In a quasi-linear quantum-Wajsberg algebra $X$, the order $\le$ on the Wajsberg-center
$\mathcal{Z}(X)$ is total. -/
theorem le_total_wajsbergCenter (hql : IsQuasiLinear X) (x y : wajsbergCenter X) :
    x ≤ y ∨ y ≤ x := by
  by_cases h : x ≤ y
  · exact Or.inl h
  · have hn : ¬ leQ x y := fun hq ↦ h ((le_iff_leQ_wajsbergCenter x y).mpr hq)
    exact Or.inr ((isQuasiLinear_iff_le.mp (isQuasiLinear_wajsbergCenter hql)) x y hn)

/-- Any two elements of the commutative center $\mathcal{Z}(X)$ of a quasi-linear quantum-Wajsberg
algebra are $\le_Q$-comparable. -/
theorem leQ_total_of_mem_centerSet (hql : IsQuasiLinear X) {x y : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) : leQ x y ∨ leQ y x := by
  have h :=
    le_total_wajsbergCenter hql
      ⟨x, mem_wajsbergCenter_iff.mpr hx⟩ ⟨y, mem_wajsbergCenter_iff.mpr hy⟩
  rwa [le_iff_leQ_wajsbergCenter, le_iff_leQ_wajsbergCenter,
    QWSubalgebra.coe_leQ_coe, QWSubalgebra.coe_leQ_coe] at h

/-- Linear order structure on the Wajsberg-center $\mathcal{Z}(X)$ of a quasi-linear
quantum-Wajsberg algebra $X$, extending `BCKAlgebra.toPartialOrder (wajsbergCenter X)` and sharing
`LE` definitionally with `Subtype.instLE`. -/
@[instance_reducible]
noncomputable def linearOrderWajsbergCenter (hql : IsQuasiLinear X) :
    LinearOrder (wajsbergCenter X) where
  __ := BCKAlgebra.toPartialOrder (wajsbergCenter X)
  le_total := le_total_wajsbergCenter hql
  toDecidableLE := Classical.decRel _

@[simp]
theorem linearOrderWajsbergCenter_toPartialOrder (hql : IsQuasiLinear X) :
    (linearOrderWajsbergCenter hql).toPartialOrder =
      BCKAlgebra.toPartialOrder (wajsbergCenter X) := by
  rfl

/-- Compatibility of the linear order on $\mathcal{Z}(X)$ with the Wajsberg order `wLe`. -/
theorem linearOrderWajsbergCenter_le_iff_wLe (hql : IsQuasiLinear X)
    (x y : wajsbergCenter X) :
    @LE.le (wajsbergCenter X) (linearOrderWajsbergCenter hql).toLE x y ↔
      WajsbergAlgebra.wLe x y :=
  (wLe_wajsbergCenter_iff x y).symm

/-- Compatibility of the linear order on $\mathcal{Z}(X)$ with the quantum order `leQ`. -/
theorem linearOrderWajsbergCenter_le_iff_leQ (hql : IsQuasiLinear X)
    (x y : wajsbergCenter X) :
    @LE.le (wajsbergCenter X) (linearOrderWajsbergCenter hql).toLE x y ↔ leQ x y :=
  le_iff_leQ_wajsbergCenter x y

end QuasiLinearWajsbergCenter

end Papers.arxiv_2311_02483

end
