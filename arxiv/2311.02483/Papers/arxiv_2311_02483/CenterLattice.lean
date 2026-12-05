module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Centers of
   quantum-Wajsberg algebras", arXiv:2311.02483v2, https://arxiv.org/abs/2311.02483. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_02483/README.md.
-/

public import Papers.arxiv_2311_02483.WajsbergCenter
public import PaperLib.Order.Lattice.InvolutionLattice

/-!
# The Lattice and Kleene Structure of Wajsberg-Centers

This module formalizes Section 4 of L. C. Ciungu, *Centers of quantum-Wajsberg algebras*
(`arXiv:2311.02483v2`), proving the distributivity, least upper bound, and greatest lower bound
properties of the Wajsberg-center $\mathcal{Z}(X)$ of a quantum-Wajsberg algebra $X$, equipping
$\mathcal{Z}(X)$ with its canonical bounded distributive sublattice structure inside
$(X, \le_Q, 0, 1)$, establishing the implication and multiplication identities on
$\mathcal{Z}(X)$, and proving that $(\mathcal{Z}(X), \Cap, \Cup, {}^*, 0, 1)$ is a Kleene algebra
(`KleeneLattice`), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_02483.imp_cap_wajsbergCenter`,
  `Papers.arxiv_2311_02483.odot_cup_wajsbergCenter`,
  `Papers.arxiv_2311_02483.cap_cup_wajsbergCenter`,
  `Papers.arxiv_2311_02483.cup_cap_wajsbergCenter`: distributivity of $\to$ over $\Cap$,
  $\odot$ over $\Cup$, $\Cap$ over $\Cup$, and $\Cup$ over $\Cap$ on $\mathcal{Z}(X)$ (with
  `centerSet X` forms).
- `Papers.arxiv_2311_02483.cup_mem_centerSet`, `Papers.arxiv_2311_02483.odot_mem_centerSet`,
  `Papers.arxiv_2311_02483.oplus_mem_centerSet`,
  `Papers.arxiv_2311_02483.isLUB_cup_of_mem_centerSet`,
  `Papers.arxiv_2311_02483.isGLB_cap_of_mem_centerSet`: closure of $\mathcal{Z}(X)$ and least
  upper / greatest lower bound properties in $(X, \le_Q)$ and $\mathcal{Z}(X)$.
- `Papers.arxiv_2311_02483.instDistribLatticeWajsbergCenter`,
  `Papers.arxiv_2311_02483.instBoundedOrderWajsbergCenter`: canonical bounded distributive
  sublattice structure on `wajsbergCenter X` sharing `LE` definitionally with `Subtype.instLE`.
- `Papers.arxiv_2311_02483.imp_cup_wajsbergCenter`,
  `Papers.arxiv_2311_02483.odot_cap_wajsbergCenter`,
  `Papers.arxiv_2311_02483.cup_imp_wajsbergCenter`,
  `Papers.arxiv_2311_02483.cap_imp_wajsbergCenter`,
  `Papers.arxiv_2311_02483.cup_imp_leQ_cup_imp_cup_wajsbergCenter`,
  `Papers.arxiv_2311_02483.cap_imp_leQ_cap_imp_cap_wajsbergCenter`: implication and
  multiplication identities and inequalities on $\mathcal{Z}(X)$.
- `Papers.arxiv_2311_02483.cap_bCompl_odot_odot_bCompl_wajsbergCenter`,
  `Papers.arxiv_2311_02483.odot_cap_bCompl_wajsbergCenter`,
  `Papers.arxiv_2311_02483.cap_bCompl_leQ_cup_bCompl_wajsbergCenter`,
  `Papers.arxiv_2311_02483.instKleeneLatticeWajsbergCenter`: orthogonality, Kleene regularity,
  and canonical `KleeneLattice` structure on `wajsbergCenter X`.

## Source correspondence

Corresponds to Section 4 (*The lattice structure of Wajsberg-centers*, lines 621–768) of
L. C. Ciungu, *Centers of quantum-Wajsberg algebras* (`arXiv:2311.02483v2`):

- Proposition 4.1, (1)–(4): `imp_cap_of_mem_centerSet`,
  `imp_cap_wajsbergCenter`, `odot_cup_of_mem_centerSet`, `odot_cup_wajsbergCenter`,
  `cap_cup_wajsbergCenter`, `cap_cup_of_mem_centerSet`, `cup_cap_wajsbergCenter`,
  `cup_cap_of_mem_centerSet`.
- Lemma 4.2, (1)–(2): `cup_mem_centerSet`, `odot_mem_centerSet`,
  `oplus_mem_centerSet`, `left_leQ_cup_of_mem_centerSet`, `cup_leQ_of_mem_centerSet`,
  `cap_leQ_left_of_mem_centerSet`, `leQ_cap_of_mem_centerSet`, `isLUB_cup_of_mem_centerSet`,
  `isGLB_cap_of_mem_centerSet`, `isLUB_cup_wajsbergCenter`, `isGLB_cap_wajsbergCenter`.
- Theorem 4.3: `instDistribLatticeWajsbergCenter`,
  `instBoundedOrderWajsbergCenter`, `sup_wajsbergCenter_eq_cup`, `inf_wajsbergCenter_eq_cap`,
  `top_wajsbergCenter_eq_one`, `bot_wajsbergCenter_eq_zero`, `le_wajsbergCenter_iff_coe_leQ`,
  `isLUB_coe_sup_wajsbergCenter`, `isGLB_coe_inf_wajsbergCenter`.
- Proposition 4.4, (1)–(4): `imp_cup_wajsbergCenter`,
  `imp_cup_of_mem_centerSet`, `odot_cap_wajsbergCenter`, `odot_cap_of_mem_centerSet`,
  `cup_imp_of_mem_centerSet`, `cup_imp_wajsbergCenter`, `cap_imp_wajsbergCenter`,
  `cap_imp_of_mem_centerSet` (see `README.md#formalization-notes` regarding the typographical slip
  in item (2)).
- Proposition 4.5, (1)–(2): `cup_imp_leQ_cup_imp_cup_wajsbergCenter`,
  `cup_imp_leQ_cup_imp_cup_of_mem_centerSet`, `cap_imp_leQ_cap_imp_cap_wajsbergCenter`,
  `cap_imp_leQ_cap_imp_cap_of_mem_centerSet`.
- Proposition 4.6, (1)–(3): `cap_bCompl_odot_odot_bCompl`,
  `cap_bCompl_odot_odot_bCompl_wajsbergCenter`, `odot_cap_bCompl_wajsbergCenter`,
  `odot_cap_bCompl_of_mem_centerSet`, `cap_bCompl_leQ_cup_bCompl_wajsbergCenter`,
  `cap_bCompl_leQ_cup_bCompl_of_mem_centerSet`.
- Definition 4.7 and Theorem 4.8:
  `kleeneLatticeOfAxioms`, `instKleeneLatticeWajsbergCenter`, `inv_wajsbergCenter_eq_bCompl`.
-/

public section

namespace Papers.arxiv_2311_02483

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

/-! ### Distributivity of $\to$, $\odot$, $\Cap$, and $\Cup$ on $\mathcal{Z}(X)$ -/

section Distributivity

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- If $x$ and $y$ commute, then $x \le_Q x \Cup y$. -/
theorem Commutes.left_leQ_cup {x y : X} (h : Commutes x y) : leQ x (cup x y) :=
  h.cup_comm ▸ right_leQ_cup y x

/-- If $x$ and $y$ commute, then $x \Cap y \le_Q x$. -/
theorem Commutes.cap_leQ_left {x y : X} (h : Commutes x y) : leQ (cap x y) x :=
  (commutes_iff.mp h) ▸ cap_leQ_right y x

/-- Left quantum-order upper bound for $\Cup$ on $\mathcal{Z}(X)$. -/
theorem left_leQ_cup_wajsbergCenter (x y : wajsbergCenter X) : leQ x (cup x y) := by
  rw [(BEAlgebra.isSupComm_iff.mp isSupComm_wajsbergCenter) x y]
  exact right_leQ_cup y x

/-- Right quantum-order upper bound for $\Cup$ on $\mathcal{Z}(X)$. -/
theorem right_leQ_cup_wajsbergCenter (x y : wajsbergCenter X) : leQ y (cup x y) :=
  right_leQ_cup x y

/-- Left quantum-order lower bound for $\Cap$ on $\mathcal{Z}(X)$. -/
theorem cap_leQ_left_wajsbergCenter (x y : wajsbergCenter X) : leQ (cap x y) x := by
  rw [((isSupComm_iff_cap_comm (X := wajsbergCenter X)).mp isSupComm_wajsbergCenter) x y]
  exact cap_leQ_right y x

/-- Right quantum-order lower bound for $\Cap$ on $\mathcal{Z}(X)$. -/
theorem cap_leQ_right_wajsbergCenter (x y : wajsbergCenter X) : leQ (cap x y) y :=
  cap_leQ_right x y

/-- Distributivity of $\to$ over $\Cap$ when $y, z \in \mathcal{Z}(X)$. -/
theorem imp_cap_of_mem_centerSet (x : X) {y z : X}
    (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    imp x (cap y z) = cap (imp x y) (imp x z) :=
  imp_cap_of_commutes ((mem_centerSet_iff.mp hy) x).symm
    ((mem_centerSet_iff.mp hz) x).symm ((mem_centerSet_iff.mp hy) z)

/-- Distributivity of $\to$ over $\Cap$ on $\mathcal{Z}(X)$. -/
theorem imp_cap_wajsbergCenter (x y z : wajsbergCenter X) :
    imp x (cap y z) = cap (imp x y) (imp x z) :=
  Subtype.ext (by
    simp only [QWSubalgebra.coe_imp, QWSubalgebra.coe_cap]
    exact imp_cap_of_mem_centerSet x.1
      (mem_wajsbergCenter_iff.mp y.2) (mem_wajsbergCenter_iff.mp z.2))

/-- Distributivity of $\odot$ over $\Cup$ when $y, z \in \mathcal{Z}(X)$. -/
theorem odot_cup_of_mem_centerSet (x : X) {y z : X}
    (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    odot x (cup y z) = cup (odot x y) (odot x z) := by
  rw [odot_def x (cup y z), bCompl_cup y z,
    imp_cap_of_mem_centerSet x (bCompl_mem_centerSet hy) (bCompl_mem_centerSet hz),
    bCompl_cap, ← odot_def x y, ← odot_def x z]

/-- Distributivity of $\odot$ over $\Cup$ on $\mathcal{Z}(X)$. -/
theorem odot_cup_wajsbergCenter (x y z : wajsbergCenter X) :
    odot x (cup y z) = cup (odot x y) (odot x z) :=
  Subtype.ext (by
    simp only [QWSubalgebra.coe_odot, QWSubalgebra.coe_cup]
    exact odot_cup_of_mem_centerSet x.1
      (mem_wajsbergCenter_iff.mp y.2) (mem_wajsbergCenter_iff.mp z.2))

/-- Distributivity of $\Cap$ over $\Cup$ on $\mathcal{Z}(X)$. -/
theorem cap_cup_wajsbergCenter (x y z : wajsbergCenter X) :
    cap x (cup y z) = cup (cap x y) (cap x z) := by
  have hy_odot : leQ (odot y (imp (cup y z) x)) (cap x y) := by
    rw [odot_comm y, cap_eq_odot_imp x y, odot_comm y]
    exact odot_leQ_odot_right (imp_leQ_imp_of_leQ_left (left_leQ_cup_wajsbergCenter y z) x) y
  have hz_odot : leQ (odot z (imp (cup y z) x)) (cap x z) := by
    rw [odot_comm z, cap_eq_odot_imp x z, odot_comm z]
    exact odot_leQ_odot_right (imp_leQ_imp_of_leQ_left (right_leQ_cup_wajsbergCenter y z) x) z
  have hle1 : leQ (cap x (cup y z)) (cup (cap x y) (cap x z)) := by
    rw [cap_eq_odot_imp x (cup y z), odot_comm (cup y z),
      odot_cup_wajsbergCenter (imp (cup y z) x) y z, odot_comm _ y, odot_comm _ z]
    exact cup_leQ_of_isSupComm isSupComm_wajsbergCenter
      (leQ_trans hy_odot (left_leQ_cup_wajsbergCenter _ _))
      (leQ_trans hz_odot (right_leQ_cup_wajsbergCenter _ _))
  have hle2 : leQ (cup (cap x y) (cap x z)) (cap x (cup y z)) :=
    leQ_cap_of_isSupComm isSupComm_wajsbergCenter
      (cup_leQ_of_isSupComm isSupComm_wajsbergCenter
        (cap_leQ_left_wajsbergCenter x y) (cap_leQ_left_wajsbergCenter x z))
      (cup_leQ_of_isSupComm isSupComm_wajsbergCenter
        (leQ_trans (cap_leQ_right_wajsbergCenter x y) (left_leQ_cup_wajsbergCenter y z))
        (leQ_trans (cap_leQ_right_wajsbergCenter x z) (right_leQ_cup_wajsbergCenter y z)))
  exact leQ_antisymm hle1 hle2

/-- Distributivity of $\Cap$ over $\Cup$ for elements $x, y, z \in \mathcal{Z}(X)$. -/
theorem cap_cup_of_mem_centerSet {x y z : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    cap x (cup y z) = cup (cap x y) (cap x z) := by
  simpa only [QWSubalgebra.coe_cap, QWSubalgebra.coe_cup] using congrArg Subtype.val
    (cap_cup_wajsbergCenter ⟨x, mem_wajsbergCenter_iff.mpr hx⟩
      ⟨y, mem_wajsbergCenter_iff.mpr hy⟩ ⟨z, mem_wajsbergCenter_iff.mpr hz⟩)

/-- Distributivity of $\Cup$ over $\Cap$ on $\mathcal{Z}(X)$. -/
theorem cup_cap_wajsbergCenter (x y z : wajsbergCenter X) :
    cup x (cap y z) = cap (cup x y) (cup x z) := by
  rw [cup_eq_bCompl_cap_bCompl x (cap y z), bCompl_cap y z,
    cap_cup_wajsbergCenter (bCompl x) (bCompl y) (bCompl z), ← bCompl_cup x y, ← bCompl_cup x z,
    ← cap_eq_bCompl_cup_bCompl (cup x y) (cup x z)]

/-- Distributivity of $\Cup$ over $\Cap$ for elements $x, y, z \in \mathcal{Z}(X)$. -/
theorem cup_cap_of_mem_centerSet {x y z : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    cup x (cap y z) = cap (cup x y) (cup x z) := by
  simpa only [QWSubalgebra.coe_cap, QWSubalgebra.coe_cup] using congrArg Subtype.val
    (cup_cap_wajsbergCenter ⟨x, mem_wajsbergCenter_iff.mpr hx⟩
      ⟨y, mem_wajsbergCenter_iff.mpr hy⟩ ⟨z, mem_wajsbergCenter_iff.mpr hz⟩)

end Distributivity

/-! ### Closure and Least Upper / Greatest Lower Bounds of $\mathcal{Z}(X)$ -/

section BoundsAndLUBGLB

/-- Canonical partial order on a quantum-Wajsberg algebra $X$ induced by $\le_Q$, with exposed
order relation `@LE.le X (quantumPartialOrder X).toLE = leQ`. -/
@[expose, instance_reducible]
def quantumPartialOrder (X : Type*) [QuantumWajsbergAlgebra X] : PartialOrder X where
  le := leQ
  le_refl := leQ_refl
  le_trans _ _ _ := leQ_trans
  le_antisymm _ _ := leQ_antisymm

@[simp, grind =]
theorem quantumPartialOrder_le_iff {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    @LE.le X (quantumPartialOrder X).toLE x y ↔ leQ x y :=
  Iff.rfl

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- The commutative center $\mathcal{Z}(X)$ is closed under $\Cup$. -/
theorem cup_mem_centerSet {x y : X} (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) :
    cup x y ∈ centerSet X := by
  rw [cup_eq_bCompl_cap_bCompl]
  exact bCompl_mem_centerSet
    (cap_mem_centerSet (bCompl_mem_centerSet hx) (bCompl_mem_centerSet hy))

/-- The commutative center $\mathcal{Z}(X)$ is closed under $\odot$. -/
theorem odot_mem_centerSet {x y : X} (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) :
    odot x y ∈ centerSet X := by
  rw [odot_def]
  exact bCompl_mem_centerSet (imp_mem_centerSet hx (bCompl_mem_centerSet hy))

/-- The commutative center $\mathcal{Z}(X)$ is closed under $\oplus$. -/
theorem oplus_mem_centerSet {x y : X} (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) :
    oplus x y ∈ centerSet X := by
  rw [oplus_def]
  exact bCompl_imp_mem_centerSet hx hy

/-- If $x \in \mathcal{Z}(X)$, then $x \le_Q x \Cup y$ for every $y \in X$. -/
theorem left_leQ_cup_of_mem_centerSet {x : X} (hx : x ∈ centerSet X) (y : X) :
    leQ x (cup x y) :=
  ((mem_centerSet_iff.mp hx) y).left_leQ_cup

/-- If $x \in \mathcal{Z}(X)$, then $x \Cap y \le_Q x$ for every $y \in X$. -/
theorem cap_leQ_left_of_mem_centerSet {x : X} (hx : x ∈ centerSet X) (y : X) :
    leQ (cap x y) x :=
  ((mem_centerSet_iff.mp hx) y).cap_leQ_left

/-- For $x, y \in \mathcal{Z}(X)$ and any $z \in X$, $x \le_Q z$ and $y \le_Q z$ imply
$x \Cup y \le_Q z$. -/
theorem cup_leQ_of_mem_centerSet {x y z : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X)
    (hxz : leQ x z) (hyz : leQ y z) : leQ (cup x y) z := by
  have hx1 : imp (bCompl z) (bCompl x) = 1 := by
    rw [bCompl_imp_bCompl z x]
    exact (le_iff_imp_eq_one x z).mp (le_of_leQ hxz)
  have hy1 : imp (bCompl z) (bCompl y) = 1 := by
    rw [bCompl_imp_bCompl z y]
    exact (le_iff_imp_eq_one y z).mp (le_of_leQ hyz)
  have himp : imp (cup x y) z = 1 := by
    rw [← bCompl_imp_bCompl z (cup x y), bCompl_cup x y,
      imp_cap_of_mem_centerSet (bCompl z) (bCompl_mem_centerSet hx) (bCompl_mem_centerSet hy),
      hx1, hy1, one_cap]
  have hcap : cap z (cup x y) = cup x y :=
    (le_iff_cap_eq (cup x y) z).mp ((le_iff_imp_eq_one (cup x y) z).mpr himp)
  exact (leQ_iff (cup x y) z).mpr
    (by rw [commutes_iff.mp ((mem_centerSet_iff.mp (cup_mem_centerSet hx hy)) z), hcap])

/-- For $x, y \in \mathcal{Z}(X)$ and any $z \in X$, $z \le_Q x$ and $z \le_Q y$ imply
$z \le_Q x \Cap y$. -/
theorem leQ_cap_of_mem_centerSet {x y z : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X)
    (hzx : leQ z x) (hzy : leQ z y) : leQ z (cap x y) := by
  have himp : imp z (cap x y) = 1 := by
    rw [imp_cap_of_mem_centerSet z hx hy,
      (le_iff_imp_eq_one z x).mp (le_of_leQ hzx),
      (le_iff_imp_eq_one z y).mp (le_of_leQ hzy), one_cap]
  have hcap : cap (cap x y) z = z :=
    (le_iff_cap_eq z (cap x y)).mp ((le_iff_imp_eq_one z (cap x y)).mpr himp)
  exact (leQ_iff z (cap x y)).mpr
    (by rw [← commutes_iff.mp ((mem_centerSet_iff.mp (cap_mem_centerSet hx hy)) z), hcap])

/-- For $x, y \in \mathcal{Z}(X)$, $x \Cup y$ is the least upper bound of $\{x, y\}$ in
$(X, \le_Q)$. -/
theorem isLUB_cup_of_mem_centerSet {x y : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) :
    @IsLUB X (quantumPartialOrder X).toLE {x, y} (cup x y) := by
  refine ⟨?_, fun z hz ↦ cup_leQ_of_mem_centerSet hx hy (hz (Or.inl rfl)) (hz (Or.inr rfl))⟩
  rintro z (rfl | rfl)
  · exact left_leQ_cup_of_mem_centerSet hx y
  · exact right_leQ_cup x z

/-- For $x, y \in \mathcal{Z}(X)$, $x \Cap y$ is the greatest lower bound of $\{x, y\}$ in
$(X, \le_Q)$. -/
theorem isGLB_cap_of_mem_centerSet {x y : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) :
    @IsGLB X (quantumPartialOrder X).toLE {x, y} (cap x y) := by
  refine ⟨?_, fun z hz ↦ leQ_cap_of_mem_centerSet hx hy (hz (Or.inl rfl)) (hz (Or.inr rfl))⟩
  rintro z (rfl | rfl)
  · exact cap_leQ_left_of_mem_centerSet hx y
  · exact cap_leQ_right x z

/-- Least upper bound property for $\Cup$ with respect to $\le_Q$ on $\mathcal{Z}(X)$. -/
theorem cup_leQ_wajsbergCenter {x y z : wajsbergCenter X}
    (hxz : leQ x z) (hyz : leQ y z) : leQ (cup x y) z := by
  have hcomm := (isSupComm_iff_cap_comm (X := wajsbergCenter X)).mp isSupComm_wajsbergCenter
  rw [leQ_iff]
  symm
  calc
    cap (cup x y) z = cup (cap z x) (cap z y) := by
      rw [hcomm (cup x y) z, cap_cup_wajsbergCenter z x y]
    _ = cup x y := by
      rw [hcomm z x, hcomm z y, ← (leQ_iff x z).mp hxz, ← (leQ_iff y z).mp hyz]

/-- Greatest lower bound property for $\Cap$ with respect to $\le_Q$ on $\mathcal{Z}(X)$. -/
theorem leQ_cap_wajsbergCenter {x y z : wajsbergCenter X}
    (hzx : leQ z x) (hzy : leQ z y) : leQ z (cap x y) := by
  have hcomm := (isSupComm_iff_cap_comm (X := wajsbergCenter X)).mp isSupComm_wajsbergCenter
  rw [leQ_iff]
  symm
  calc
    cap z (cap x y) = cap y (cap x z) := by
      rw [hcomm z (cap x y),
        cap_cap_eq_cap_cap_of_commutes (commutes_iff.mpr (hcomm x y))
          (commutes_iff.mpr (hcomm x z))]
    _ = z := by rw [hcomm x z, ← (leQ_iff z x).mp hzx, hcomm y z, ← (leQ_iff z y).mp hzy]

/-- Left upper bound for $\Cup$ with respect to $\le$ on $\mathcal{Z}(X)$. -/
theorem left_le_cup_wajsbergCenter (x y : wajsbergCenter X) : x ≤ cup x y :=
  BEAlgebra.le_cup x y

/-- Right upper bound for $\Cup$ with respect to $\le$ on $\mathcal{Z}(X)$. -/
theorem right_le_cup_wajsbergCenter (x y : wajsbergCenter X) : y ≤ cup x y :=
  (le_iff_leQ_wajsbergCenter y (cup x y)).mpr (right_leQ_cup_wajsbergCenter x y)

/-- Least upper bound property for $\Cup$ with respect to $\le$ on $\mathcal{Z}(X)$. -/
theorem cup_le_wajsbergCenter {x y z : wajsbergCenter X}
    (hxz : x ≤ z) (hyz : y ≤ z) : cup x y ≤ z :=
  (le_iff_leQ_wajsbergCenter (cup x y) z).mpr
    (cup_leQ_wajsbergCenter
      ((le_iff_leQ_wajsbergCenter x z).mp hxz) ((le_iff_leQ_wajsbergCenter y z).mp hyz))

/-- Left lower bound for $\Cap$ with respect to $\le$ on $\mathcal{Z}(X)$. -/
theorem cap_le_left_wajsbergCenter (x y : wajsbergCenter X) : cap x y ≤ x :=
  cap_le_left x y

/-- Right lower bound for $\Cap$ with respect to $\le$ on $\mathcal{Z}(X)$. -/
theorem cap_le_right_wajsbergCenter (x y : wajsbergCenter X) : cap x y ≤ y :=
  cap_le_right x y

/-- Greatest lower bound property for $\Cap$ with respect to $\le$ on $\mathcal{Z}(X)$. -/
theorem le_cap_wajsbergCenter {x y z : wajsbergCenter X}
    (hzx : z ≤ x) (hzy : z ≤ y) : z ≤ cap x y :=
  (le_iff_leQ_wajsbergCenter z (cap x y)).mpr
    (leQ_cap_wajsbergCenter
      ((le_iff_leQ_wajsbergCenter z x).mp hzx) ((le_iff_leQ_wajsbergCenter z y).mp hzy))

/-- In $\mathcal{Z}(X)$, $x \Cup y$ is the least upper bound of $\{x, y\}$. -/
theorem isLUB_cup_wajsbergCenter (x y : wajsbergCenter X) : IsLUB {x, y} (cup x y) := by
  refine ⟨?_, fun z hz ↦ cup_le_wajsbergCenter (hz (Or.inl rfl)) (hz (Or.inr rfl))⟩
  rintro z (rfl | rfl)
  · exact left_le_cup_wajsbergCenter z y
  · exact right_le_cup_wajsbergCenter x z

/-- In $\mathcal{Z}(X)$, $x \Cap y$ is the greatest lower bound of $\{x, y\}$. -/
theorem isGLB_cap_wajsbergCenter (x y : wajsbergCenter X) : IsGLB {x, y} (cap x y) := by
  refine ⟨?_, fun z hz ↦ le_cap_wajsbergCenter (hz (Or.inl rfl)) (hz (Or.inr rfl))⟩
  rintro z (rfl | rfl)
  · exact cap_le_left_wajsbergCenter z y
  · exact cap_le_right_wajsbergCenter x z

end BoundsAndLUBGLB

/-! ### Bounded Distributive Sublattice Structure on $\mathcal{Z}(X)$ -/

section SublatticeStructure

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Canonical distributive lattice structure on the Wajsberg-center $\mathcal{Z}(X)$, sharing `LE`
definitionally with `Subtype.instLE` (`QWSubalgebra.instBoundedBEAlgebra`) and `PartialOrder`
definitionally with `BCKAlgebra.toPartialOrder (wajsbergCenter X)`, with join $\Cup$ and meet
$\Cap$. -/
instance instDistribLatticeWajsbergCenter : DistribLattice (wajsbergCenter X) where
  le := (· ≤ ·)
  le_refl := BCKAlgebra.le_refl
  le_trans _ _ _ := BCKAlgebra.le_trans
  le_antisymm _ _ := BCKAlgebra.le_antisymm
  sup := cup
  le_sup_left := left_le_cup_wajsbergCenter
  le_sup_right := right_le_cup_wajsbergCenter
  sup_le _ _ _ := cup_le_wajsbergCenter
  inf := cap
  inf_le_left := cap_le_left_wajsbergCenter
  inf_le_right := cap_le_right_wajsbergCenter
  le_inf _ _ _ := le_cap_wajsbergCenter
  le_sup_inf x y z :=
    show cap (cup x y) (cup x z) ≤ cup x (cap y z) from
      (cup_cap_wajsbergCenter x y z) ▸ BEAlgebra.le_refl _

/-- Canonical bounded order structure on the Wajsberg-center $\mathcal{Z}(X)$ with top $1$ and
bottom $0$. -/
instance instBoundedOrderWajsbergCenter : BoundedOrder (wajsbergCenter X) where
  top := 1
  le_top := BEAlgebra.le_one
  bot := 0
  bot_le := BoundedBEAlgebra.zero_le

@[simp, grind =]
theorem sup_wajsbergCenter_eq_cup (x y : wajsbergCenter X) : x ⊔ y = cup x y := by
  rfl

@[simp, grind =]
theorem inf_wajsbergCenter_eq_cap (x y : wajsbergCenter X) : x ⊓ y = cap x y := by
  rfl

@[simp, grind =]
theorem top_wajsbergCenter_eq_one : (⊤ : wajsbergCenter X) = 1 := by
  rfl

@[simp, grind =]
theorem bot_wajsbergCenter_eq_zero : (⊥ : wajsbergCenter X) = 0 := by
  rfl

/-- Definitional compatibility of `instDistribLatticeWajsbergCenter.toPartialOrder` with
`BCKAlgebra.toPartialOrder (wajsbergCenter X)`. -/
theorem instDistribLatticeWajsbergCenter_toPartialOrder :
    (instDistribLatticeWajsbergCenter : DistribLattice (wajsbergCenter X)).toPartialOrder =
      BCKAlgebra.toPartialOrder (wajsbergCenter X) := by
  rfl

/-- Definitional compatibility of `instDistribLatticeWajsbergCenter.toLE` with
`(QWSubalgebra.instBoundedBEAlgebra (wajsbergCenter X)).toLE`. -/
theorem instDistribLatticeWajsbergCenter_toLE :
    (instDistribLatticeWajsbergCenter : DistribLattice (wajsbergCenter X)).toLE =
      (QWSubalgebra.instBoundedBEAlgebra (wajsbergCenter X)).toLE := by
  rfl

/-- The sublattice inclusion `Subtype.val : wajsbergCenter X → X` preserves top (`⊤` maps to
`1`). -/
theorem coe_top_wajsbergCenter : (((⊤ : wajsbergCenter X) : X)) = 1 := by
  rfl

/-- The sublattice inclusion `Subtype.val : wajsbergCenter X → X` preserves bottom (`⊥` maps to
`0`). -/
theorem coe_bot_wajsbergCenter : (((⊥ : wajsbergCenter X) : X)) = 0 := by
  rfl

/-- The sublattice inclusion `Subtype.val : wajsbergCenter X → X` sends binary joins `x ⊔ y` to
`cup (x : X) (y : X)`. -/
theorem coe_sup_wajsbergCenter (x y : wajsbergCenter X) :
    ((x ⊔ y : wajsbergCenter X) : X) = cup (x : X) (y : X) := by
  rw [sup_wajsbergCenter_eq_cup, QWSubalgebra.coe_cup]

/-- The sublattice inclusion `Subtype.val : wajsbergCenter X → X` sends binary meets `x ⊓ y` to
`cap (x : X) (y : X)`. -/
theorem coe_inf_wajsbergCenter (x y : wajsbergCenter X) :
    ((x ⊓ y : wajsbergCenter X) : X) = cap (x : X) (y : X) := by
  rw [inf_wajsbergCenter_eq_cap, QWSubalgebra.coe_cap]

/-- The sublattice inclusion `Subtype.val : wajsbergCenter X → X` reflects and preserves order
with respect to $\le_Q$. -/
theorem le_wajsbergCenter_iff_coe_leQ (x y : wajsbergCenter X) :
    x ≤ y ↔ leQ (x : X) (y : X) :=
  (le_iff_leQ_wajsbergCenter x y).trans QWSubalgebra.coe_leQ_coe

/-- The image of `x ⊔ y` in $\mathcal{Z}(X)$ under `Subtype.val` is the least upper bound of
`{(x : X), (y : X)}` in $(X, \le_Q)$. -/
theorem isLUB_coe_sup_wajsbergCenter (x y : wajsbergCenter X) :
    @IsLUB X (quantumPartialOrder X).toLE {(x : X), (y : X)}
      ((x ⊔ y : wajsbergCenter X) : X) := by
  rw [coe_sup_wajsbergCenter]
  exact isLUB_cup_of_mem_centerSet (mem_wajsbergCenter_iff.mp x.2) (mem_wajsbergCenter_iff.mp y.2)

/-- The image of `x ⊓ y` in $\mathcal{Z}(X)$ under `Subtype.val` is the greatest lower bound of
`{(x : X), (y : X)}` in $(X, \le_Q)$. -/
theorem isGLB_coe_inf_wajsbergCenter (x y : wajsbergCenter X) :
    @IsGLB X (quantumPartialOrder X).toLE {(x : X), (y : X)}
      ((x ⊓ y : wajsbergCenter X) : X) := by
  rw [coe_inf_wajsbergCenter]
  exact isGLB_cap_of_mem_centerSet (mem_wajsbergCenter_iff.mp x.2) (mem_wajsbergCenter_iff.mp y.2)

end SublatticeStructure

/-! ### Implication, Multiplication, and Orthogonality Identities on $\mathcal{Z}(X)$ -/

section ImplicationAndOdotIdentities

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Distributivity of $\to$ over $\Cup$ on $\mathcal{Z}(X)$:
$x \to (y \Cup z) = (x \to y) \Cup (x \to z)$. -/
theorem imp_cup_wajsbergCenter (x y z : wajsbergCenter X) :
    imp x (cup y z) = cup (imp x y) (imp x z) := by
  have hle1 : leQ (cup (imp x y) (imp x z)) (imp x (cup y z)) :=
    cup_leQ_wajsbergCenter
      (imp_leQ_imp_of_leQ_right (left_leQ_cup_wajsbergCenter y z) x)
      (imp_leQ_imp_of_leQ_right (right_leQ_cup_wajsbergCenter y z) x)
  have hub : ∀ u : wajsbergCenter X,
      leQ (imp x y) u → leQ (imp x z) u → leQ (imp x (cup y z)) u := by
    intro u huy huz
    have hcap := (isSupComm_iff_cap_comm (X := wajsbergCenter X)).mp isSupComm_wajsbergCenter
    have hxy_odot : leQ (cap x y) (odot u x) := by
      rw [hcap x y, cap_eq_odot_imp y x, odot_comm x (imp x y)]
      exact odot_leQ_odot_right huy x
    have hxz_odot : leQ (cap x z) (odot u x) := by
      rw [hcap x z, cap_eq_odot_imp z x, odot_comm x (imp x z)]
      exact odot_leQ_odot_right huz x
    have hcap_odot : leQ (cap x (cup y z)) (odot u x) := by
      rw [cap_cup_wajsbergCenter x y z]
      exact cup_leQ_wajsbergCenter hxy_odot hxz_odot
    have hbx_le : leQ (bCompl x) u := by
      rw [bCompl_def x]
      exact leQ_trans (imp_leQ_imp_of_leQ_right (zero_leQ y) x) huy
    have hstep := imp_leQ_imp_of_leQ_right hcap_odot x
    have hrhs : imp x (odot u x) = u := by
      rw [odot_def u x, imp_bCompl_comm x, ← cup_def u (bCompl x)]
      exact (cup_eq_left_of_leQ hbx_le).symm
    rwa [imp_cap_left x (cup y z), hrhs] at hstep
  exact leQ_antisymm
    (hub _ (left_leQ_cup_wajsbergCenter _ _) (right_leQ_cup_wajsbergCenter _ _)) hle1

/-- Distributivity of $\to$ over $\Cup$ for elements $x, y, z \in \mathcal{Z}(X)$. -/
theorem imp_cup_of_mem_centerSet {x y z : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    imp x (cup y z) = cup (imp x y) (imp x z) := by
  simpa only [QWSubalgebra.coe_imp, QWSubalgebra.coe_cup] using congrArg Subtype.val
    (imp_cup_wajsbergCenter ⟨x, mem_wajsbergCenter_iff.mpr hx⟩
      ⟨y, mem_wajsbergCenter_iff.mpr hy⟩ ⟨z, mem_wajsbergCenter_iff.mpr hz⟩)

/-- Distributivity of $\odot$ over $\Cap$ on $\mathcal{Z}(X)$:
$x \odot (y \Cap z) = (x \odot y) \Cap (x \odot z)$. -/
theorem odot_cap_wajsbergCenter (x y z : wajsbergCenter X) :
    odot x (cap y z) = cap (odot x y) (odot x z) := by
  rw [odot_def x (cap y z), bCompl_cap y z, imp_cup_wajsbergCenter x (bCompl y) (bCompl z),
    bCompl_cup, ← odot_def x y, ← odot_def x z]

/-- Distributivity of $\odot$ over $\Cap$ for elements $x, y, z \in \mathcal{Z}(X)$. -/
theorem odot_cap_of_mem_centerSet {x y z : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    odot x (cap y z) = cap (odot x y) (odot x z) := by
  simpa only [QWSubalgebra.coe_odot, QWSubalgebra.coe_cap] using congrArg Subtype.val
    (odot_cap_wajsbergCenter ⟨x, mem_wajsbergCenter_iff.mpr hx⟩
      ⟨y, mem_wajsbergCenter_iff.mpr hy⟩ ⟨z, mem_wajsbergCenter_iff.mpr hz⟩)

/-- Left join anti-distributivity of $\to$ when $y, z \in \mathcal{Z}(X)$:
$(y \Cup z) \to x = (y \to x) \Cap (z \to x)$. -/
theorem cup_imp_of_mem_centerSet (x : X) {y z : X}
    (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    imp (cup y z) x = cap (imp y x) (imp z x) := by
  rw [← bCompl_imp_bCompl x (cup y z), bCompl_cup,
    imp_cap_of_mem_centerSet (bCompl x) (bCompl_mem_centerSet hy) (bCompl_mem_centerSet hz),
    bCompl_imp_bCompl, bCompl_imp_bCompl]

/-- Left join anti-distributivity of $\to$ on $\mathcal{Z}(X)$. -/
theorem cup_imp_wajsbergCenter (x y z : wajsbergCenter X) :
    imp (cup y z) x = cap (imp y x) (imp z x) :=
  Subtype.ext (by
    simp only [QWSubalgebra.coe_imp, QWSubalgebra.coe_cup, QWSubalgebra.coe_cap]
    exact cup_imp_of_mem_centerSet x.1
      (mem_wajsbergCenter_iff.mp y.2) (mem_wajsbergCenter_iff.mp z.2))

/-- Left meet anti-distributivity of $\to$ on $\mathcal{Z}(X)$:
$(y \Cap z) \to x = (y \to x) \Cup (z \to x)$. -/
theorem cap_imp_wajsbergCenter (x y z : wajsbergCenter X) :
    imp (cap y z) x = cup (imp y x) (imp z x) := by
  rw [← bCompl_imp_bCompl x (cap y z), bCompl_cap, imp_cup_wajsbergCenter,
    bCompl_imp_bCompl, bCompl_imp_bCompl]

/-- Left meet anti-distributivity of $\to$ for elements $x, y, z \in \mathcal{Z}(X)$. -/
theorem cap_imp_of_mem_centerSet {x y z : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    imp (cap y z) x = cup (imp y x) (imp z x) := by
  simpa only [QWSubalgebra.coe_imp, QWSubalgebra.coe_cap, QWSubalgebra.coe_cup] using
    congrArg Subtype.val (cap_imp_wajsbergCenter ⟨x, mem_wajsbergCenter_iff.mpr hx⟩
      ⟨y, mem_wajsbergCenter_iff.mpr hy⟩ ⟨z, mem_wajsbergCenter_iff.mpr hz⟩)

/-- Join-implication inequality on $\mathcal{Z}(X)$:
$x \Cup (y \to z) \le_Q (x \Cup y) \to (x \Cup z)$. -/
theorem cup_imp_leQ_cup_imp_cup_wajsbergCenter (x y z : wajsbergCenter X) :
    leQ (cup x (imp y z)) (imp (cup x y) (cup x z)) := by
  rw [cup_imp_wajsbergCenter (cup x z) x y, imp_cup_wajsbergCenter x x z,
    imp_cup_wajsbergCenter y x z, BEAlgebra.imp_self x, BEAlgebra.one_cup, one_cap]
  exact cup_leQ_cup_right (leQ_imp x y) (imp y z)

/-- Join-implication inequality for elements $x, y, z \in \mathcal{Z}(X)$. -/
theorem cup_imp_leQ_cup_imp_cup_of_mem_centerSet {x y z : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    leQ (cup x (imp y z)) (imp (cup x y) (cup x z)) := by
  have h := cup_imp_leQ_cup_imp_cup_wajsbergCenter
    ⟨x, mem_wajsbergCenter_iff.mpr hx⟩ ⟨y, mem_wajsbergCenter_iff.mpr hy⟩
    ⟨z, mem_wajsbergCenter_iff.mpr hz⟩
  rwa [QWSubalgebra.coe_leQ_coe, QWSubalgebra.coe_cup, QWSubalgebra.coe_imp,
    QWSubalgebra.coe_imp, QWSubalgebra.coe_cup, QWSubalgebra.coe_cup] at h

/-- Meet-implication inequality on $\mathcal{Z}(X)$:
$x \Cap (y \to z) \le_Q (x \Cap y) \to (x \Cap z)$. -/
theorem cap_imp_leQ_cap_imp_cap_wajsbergCenter (x y z : wajsbergCenter X) :
    leQ (cap x (imp y z)) (imp (cap x y) (cap x z)) := by
  rw [cap_imp_wajsbergCenter (cap x z) x y, imp_cap_wajsbergCenter x x z,
    imp_cap_wajsbergCenter y x z, BEAlgebra.imp_self x, one_cap]
  exact leQ_trans (cap_leQ_cap_right (leQ_imp x y) (imp y z))
    (right_leQ_cup (imp x z) (cap (imp y x) (imp y z)))

/-- Meet-implication inequality for elements $x, y, z \in \mathcal{Z}(X)$. -/
theorem cap_imp_leQ_cap_imp_cap_of_mem_centerSet {x y z : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) (hz : z ∈ centerSet X) :
    leQ (cap x (imp y z)) (imp (cap x y) (cap x z)) := by
  have h := cap_imp_leQ_cap_imp_cap_wajsbergCenter
    ⟨x, mem_wajsbergCenter_iff.mpr hx⟩ ⟨y, mem_wajsbergCenter_iff.mpr hy⟩
    ⟨z, mem_wajsbergCenter_iff.mpr hz⟩
  rwa [QWSubalgebra.coe_leQ_coe, QWSubalgebra.coe_cap, QWSubalgebra.coe_imp,
    QWSubalgebra.coe_imp, QWSubalgebra.coe_cap, QWSubalgebra.coe_cap] at h

/-- Orthogonality identity $(x^* \odot y) \Cap (x \odot y^*) = 0$ in any quantum-Wajsberg
algebra. -/
theorem cap_bCompl_odot_odot_bCompl (x y : X) :
    cap (odot (bCompl x) y) (odot x (bCompl y)) = 0 := by
  rw [odot_def (bCompl x) y, odot_def x (bCompl y), bCompl_imp_bCompl x y, bCompl_bCompl y,
    ← bCompl_cup (imp y x) (imp x y), imp_cup_imp y x, bCompl_one]

/-- Orthogonality identity $(x^* \odot y) \Cap (x \odot y^*) = 0$ on $\mathcal{Z}(X)$. -/
theorem cap_bCompl_odot_odot_bCompl_wajsbergCenter (x y : wajsbergCenter X) :
    cap (odot (bCompl x) y) (odot x (bCompl y)) = 0 :=
  cap_bCompl_odot_odot_bCompl x y

/-- Product of complementary meets vanishes on $\mathcal{Z}(X)$:
$(x \Cap x^*) \odot (y \Cap y^*) = 0$. -/
theorem odot_cap_bCompl_wajsbergCenter (x y : wajsbergCenter X) :
    odot (cap x (bCompl x)) (cap y (bCompl y)) = 0 := by
  have hy1 : odot (cap x (bCompl x)) y = cap (odot x y) (odot (bCompl x) y) := by
    rw [odot_comm _ y, odot_cap_wajsbergCenter, odot_comm y x, odot_comm y (bCompl x)]
  have hy2 : odot (cap x (bCompl x)) (bCompl y) =
      cap (odot x (bCompl y)) (odot (bCompl x) (bCompl y)) := by
    rw [odot_comm _ (bCompl y), odot_cap_wajsbergCenter, odot_comm (bCompl y) x,
      odot_comm (bCompl y) (bCompl x)]
  have hassoc (a b c d : wajsbergCenter X) :
      cap (cap a b) (cap c d) = cap (cap a (cap b c)) d := by
    simp only [← inf_wajsbergCenter_eq_cap]
    rw [← inf_assoc (a ⊓ b) c d, inf_assoc a b c]
  rw [odot_cap_wajsbergCenter, hy1, hy2, hassoc, cap_bCompl_odot_odot_bCompl_wajsbergCenter,
    cap_zero, zero_cap]

/-- Product of complementary meets vanishes for elements $x, y \in \mathcal{Z}(X)$. -/
theorem odot_cap_bCompl_of_mem_centerSet {x y : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) :
    odot (cap x (bCompl x)) (cap y (bCompl y)) = 0 := by
  simpa only [QWSubalgebra.coe_odot, QWSubalgebra.coe_cap, QWSubalgebra.coe_bCompl,
    QWSubalgebra.coe_zero] using congrArg Subtype.val
    (odot_cap_bCompl_wajsbergCenter ⟨x, mem_wajsbergCenter_iff.mpr hx⟩
      ⟨y, mem_wajsbergCenter_iff.mpr hy⟩)

/-- Kleene regularity inequality $x \Cap x^* \le_Q y \Cup y^*$ on $\mathcal{Z}(X)$. -/
theorem cap_bCompl_leQ_cup_bCompl_wajsbergCenter (x y : wajsbergCenter X) :
    leQ (cap x (bCompl x)) (cup y (bCompl y)) := by
  have hcomm := (isSupComm_iff_cap_comm (X := wajsbergCenter X)).mp isSupComm_wajsbergCenter
  have himp : imp (cap x (bCompl x)) (cup y (bCompl y)) = 1 := by
    rw [imp_eq_bCompl_odot_bCompl, bCompl_cup, bCompl_bCompl, hcomm (bCompl y) y,
      odot_cap_bCompl_wajsbergCenter, bCompl_zero]
  exact (le_iff_leQ_wajsbergCenter _ _).mp ((le_iff_imp_eq_one _ _).mpr himp)

/-- Kleene regularity inequality $x \Cap x^* \le_Q y \Cup y^*$ for elements
$x, y \in \mathcal{Z}(X)$. -/
theorem cap_bCompl_leQ_cup_bCompl_of_mem_centerSet {x y : X}
    (hx : x ∈ centerSet X) (hy : y ∈ centerSet X) :
    leQ (cap x (bCompl x)) (cup y (bCompl y)) := by
  have h := cap_bCompl_leQ_cup_bCompl_wajsbergCenter
    ⟨x, mem_wajsbergCenter_iff.mpr hx⟩ ⟨y, mem_wajsbergCenter_iff.mpr hy⟩
  rwa [QWSubalgebra.coe_leQ_coe, QWSubalgebra.coe_cap, QWSubalgebra.coe_bCompl,
    QWSubalgebra.coe_cup, QWSubalgebra.coe_bCompl] at h

end ImplicationAndOdotIdentities

/-! ### Kleene Algebra Structure on $\mathcal{Z}(X)$ -/

section KleeneStructure

/-- Constructor building a `KleeneLattice` on a bounded distributive lattice from double
involution $(x^*)^* = x$, De Morgan's join law $(x \vee y)^* = x^* \wedge y^*$, and Kleene
regularity $x \wedge x^* \le y \vee y^*$. -/
@[instance_reducible]
def kleeneLatticeOfAxioms {L : Type*} [DistribLattice L] [BoundedOrder L]
    (f : L → L) (hinv : ∀ x : L, f (f x) = x)
    (hsup : ∀ x y : L, f (x ⊔ y) = f x ⊓ f y)
    (hkleene : ∀ x y : L, x ⊓ f x ≤ y ⊔ f y) : KleeneLattice L where
  __ := (inferInstance : DistribLattice L)
  __ := (inferInstance : BoundedOrder L)
  inv := f
  inv_antitone x y hxy := by
    have h2 : f y ⊓ f x = f y := by rw [inf_comm, ← hsup x y, sup_eq_right.mpr hxy]
    exact inf_eq_left.mp h2
  inv_inv := hinv
  kleene_cond := hkleene

/-- Action of `InvolutionLattice.inv` on `kleeneLatticeOfAxioms`. -/
theorem inv_kleeneLatticeOfAxioms {L : Type*} [DistribLattice L] [BoundedOrder L]
    (f : L → L) (hinv : ∀ x : L, f (f x) = x)
    (hsup : ∀ x y : L, f (x ⊔ y) = f x ⊓ f y)
    (hkleene : ∀ x y : L, x ⊓ f x ≤ y ⊔ f y) (x : L) :
    @InvolutionLattice.inv L (kleeneLatticeOfAxioms f hinv hsup hkleene).toInvolutionLattice x =
      f x := by
  rfl

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Canonical Kleene algebra (`KleeneLattice`) structure on
$(\mathcal{Z}(X), \Cap, \Cup, {}^*, 0, 1)$, extending `instDistribLatticeWajsbergCenter` and
`instBoundedOrderWajsbergCenter` with involution `bCompl`. -/
instance instKleeneLatticeWajsbergCenter : KleeneLattice (wajsbergCenter X) :=
  kleeneLatticeOfAxioms bCompl bCompl_bCompl bCompl_cup
    (fun x y ↦ by
      rw [inf_wajsbergCenter_eq_cap, sup_wajsbergCenter_eq_cup, le_iff_leQ_wajsbergCenter]
      exact cap_bCompl_leQ_cup_bCompl_wajsbergCenter x y)

@[simp, grind =]
theorem inv_wajsbergCenter_eq_bCompl (x : wajsbergCenter X) :
    InvolutionLattice.inv x = bCompl x := by
  rfl

/-- Kleene regularity (`InvolutionLattice.IsKleeneRegular`) of $\mathcal{Z}(X)$. -/
theorem isKleeneRegular_wajsbergCenter :
    InvolutionLattice.IsKleeneRegular (wajsbergCenter X) :=
  PseudoKleeneAlgebra.isKleeneRegular (wajsbergCenter X)

end KleeneStructure

end Papers.arxiv_2311_02483

end
