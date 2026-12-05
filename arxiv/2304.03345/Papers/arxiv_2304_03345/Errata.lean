module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ji, "A note on regular polyhedra over
   finite fields", arXiv:2304.03345v1 (2023-04-06), https://arxiv.org/abs/2304.03345v1. Original
   paper copyright (c) 2023 Caleb Ji, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Papers.arxiv_2304_03345.Cartographic
public import Papers.arxiv_2304_03345.UniversalPolyhedron

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary Counterexamples, Cosine Subrings, and Quadratic-Extension Specializations

Complementing the main formalizations of Caleb Ji, *A note on regular polyhedra over finite fields*
(`arXiv:2304.03345v1`), this module formalizes under standard Lean axioms the concrete boundary
counterexamples, universal sub-$\mathbb{Z}$-algebras of definition, and finite-field sharpness
theorems associated with the statement discrepancies in `arXiv:2304.03345v1`:

1. **Boundary case $n = 2$ of reducing $G_{4, 4}$ modulo $n$** (Section 3.2, Proposition 3.2,
   lines 454–456 and 496–509): in $\mathrm{GL}_3(\mathbb{Z})$, the half-turn $\rho_f^2$ is
   nontrivial, yet modulo $2$ it reduces to $I_3$, collapsing $\rho_v$ and $\rho_f$ to a single
   involution and $\rho_e$ to $1$. Consequently, `polyhedronGroup (ZMod 2) 0 (-1)` is isomorphic to
   `Multiplicative (ZMod 2)` of cardinality $2$ rather than the $1 \times 1$ square-grid group
   `SquareGridGroup 1` of cardinality $4$, and the induced regular 2-map has degree $2$ and genus
   $0$ rather than genus $1$.
2. **Universal cosine subrings $\mathbb{Z}[\cos\theta, \cos\gamma] \subseteq \mathbb{R}$ and
   denominator primes** (Section 2, lines 369–370; Section 3.1, line 394 vs Table 2,
   lines 428–429): formalizing specialization via ring homomorphisms out of
   `polyhedronCosineSubring p q = Subring.closure {realCosTheta q, realCosGamma p q}` shows that
   `polyhedronCosineSubring 3 5 →+* R` (dodecahedron) is nonempty if and only if $2$ and $5$ are
   units in $R$ and $5$ is a square in $R$, whereas `polyhedronCosineSubring 5 3 →+* R`
   (icosahedron) is nonempty if and only if $2$ and $3$ are units in $R$ and $5$ is a square in
   $R$. In particular, the icosahedron admits no specialization to any nontrivial ring of
   characteristic $3$ (`icosahedronCosineSubring_isEmpty_of_three_eq_zero`), yet specializes over
   $\mathbb{Z}/5\mathbb{Z}$ to $A_5$ (`icosahedronCosineHomZModFive`,
   `icosahedronSubringZModFiveEquiv`), while the dodecahedron admits no specialization in
   characteristic $5$ (`dodecahedronCosineSubring_isEmpty_of_five_eq_zero`), yet specializes in
   characteristic $3$ over $\mathbb{F}_9 \cong (\mathbb{Z}/3\mathbb{Z})[\sqrt{5}]$ to $A_5$
   (`dodecahedronCosineHomF9`, `dodecahedronSubringF9Equiv`).
3. **Prime-field vs quadratic-extension specializations** (Section 3.1, lines 394 and 437): by
   quadratic reciprocity (`isSquare_five_zmod_iff`), prime-field specialization into `ZMod p`
   exists for the dodecahedron iff $p \notin \{2, 5\}$ and $p \equiv 1, 4 \pmod{5}$, and for the
   icosahedron iff $p \notin \{2, 3\}$ and $p = 5$ or $p \equiv 1, 4 \pmod{5}$; for primes with
   $p \equiv 2, 3 \pmod{5}$ (such as $p = 3$ for the dodecahedron and $p = 7$ for both), no ring
   homomorphism into `ZMod p` exists, whereas passing to the quadratic extension field
   `QuadraticAlgebra (ZMod p) 5 0` ($\mathbb{F}_{p^2}$, of cardinality $p^2$ by
   `natCard_quadraticAlgebra_zmod_five`) restores both specialization homomorphisms and the
   icosahedral automorphism group $A_5$.
4. **Marked vertex-face orders for $(3, 5)$ vs $(5, 3)$** (Section 1.3, Table 1, line 259):
   although $G_{3, 5} \simeq^* G_{5, 3} \simeq^* A_5$ as abstract groups, the marked generator
   orders $(\mathrm{ord}(\overline{\rho}_v), \mathrm{ord}(\overline{\rho}_f))$ equal $(3, 5)$ for
   $G_{3, 5}$ and $(5, 3)$ for $G_{5, 3}$, distinguishing the dual Platonic pairs.

## Main declarations

* `g44Int_rotF_sq_ne_one`, `g44ZModTwo_map_rotF_sq`, `g44ZModTwo_rotF_sq`,
  `g44ZModTwo_rotV_eq_rotF`, `g44ZModTwo_rotE_eq_one`, `g44ZModTwo_orderOf_rotV`,
  `g44ZModTwo_orderOf_rotE`, `g44ZModTwo_orderOf_rotF`: modulo-$2$ collapse of the generators of
  $G_{4, 4}$.
* `polyhedronGroupG44ZModTwoEquiv`, `polyhedronGroupG44ZModTwo_natCard`,
  `isEmpty_polyhedronGroupG44ZModTwo_equiv_squareGrid`, `g44ZModTwoRegularMap`,
  `isRegular_g44ZModTwoRegularMap`, `g44ZModTwoRegularMap_sigma1_eq_one`,
  `genus_g44ZModTwoRegularMap`, `genus_g44ZModTwoRegularMap_ne_squareGrid`: exact modulo-$2$ group
  $\mathbb{Z}/2\mathbb{Z}$, non-isomorphism with `SquareGridGroup 1`, and genus-$0$ regular map.
* `polyhedronCosineSubring`, `cosineSubringTheta`, `cosineSubringGamma`,
  `nonempty_dodecahedronCosineSubring_ringHom_iff`,
  `nonempty_icosahedronCosineSubring_ringHom_iff`,
  `nonempty_tetrahedronCosineSubring_ringHom_iff`,
  `nonempty_octahedronCosineSubring_ringHom_iff`: universal cosine subrings
  $\mathbb{Z}[\cos\theta, \cos\gamma] \subseteq \mathbb{R}$ and exact ring-homomorphism existence
  criteria into arbitrary commutative rings.
* `icosahedronCosineSubring_isEmpty_of_three_eq_zero`,
  `dodecahedronCosineSubring_isEmpty_of_five_eq_zero`, `icosahedronCosineHomZModFive`,
  `icosahedronSubringZModFiveEquiv`, `natCard_quadraticAlgebra_zmod_five`,
  `dodecahedronCosineHomF9`, `dodecahedronSubringF9Equiv`: characteristic-$3$ vs characteristic-$5$
  witnesses for the icosahedron and dodecahedron.
* `isSquare_five_zmod_iff`, `nonempty_dodecahedronCosineSubring_zmod_iff`,
  `nonempty_icosahedronCosineSubring_zmod_iff`, `isEmpty_dodecahedronCosineSubring_zmod_seven`,
  `isEmpty_icosahedronCosineSubring_zmod_seven`, `dodecahedronQuadExtGroupEquiv`,
  `icosahedronQuadExtGroupEquiv`: quadratic-reciprocity criteria over $\mathbb{Z}/p\mathbb{Z}$ and
  $A_5$ realizations over $\mathbb{F}_{p^2}$.
* `orderOf_quotRhoV_three_five`, `orderOf_quotRhoF_three_five`, `orderOf_quotRhoV_five_three`,
  `orderOf_quotRhoF_five_three`, `icosahedron_quotRho_orders_ne_dodecahedron`,
  `icosahedron_realCos_ne_dodecahedron`: marked generator orders distinguishing $(3, 5)$ and
  $(5, 3)$.

## Source correspondence

* Section 1.3, Table 1 (line 259): `orderOf_quotRhoV_three_five`, `orderOf_quotRhoF_three_five`,
  `orderOf_quotRhoV_five_three`, `orderOf_quotRhoF_five_three`,
  `icosahedron_quotRho_orders_ne_dodecahedron`, `icosahedron_realCos_ne_dodecahedron`.
* Section 2 (lines 369–370) and Section 3.1 (line 394, Table 2 lines 428–429, and line 437):
  `polyhedronCosineSubring`, `nonempty_dodecahedronCosineSubring_ringHom_iff`,
  `nonempty_icosahedronCosineSubring_ringHom_iff`,
  `nonempty_tetrahedronCosineSubring_ringHom_iff`,
  `nonempty_octahedronCosineSubring_ringHom_iff`,
  `icosahedronCosineSubring_isEmpty_of_three_eq_zero`,
  `dodecahedronCosineSubring_isEmpty_of_five_eq_zero`, `icosahedronCosineHomZModFive`,
  `icosahedronSubringZModFiveEquiv`, `natCard_quadraticAlgebra_zmod_five`,
  `dodecahedronCosineHomF9`, `dodecahedronSubringF9Equiv`, `isSquare_five_zmod_iff`,
  `nonempty_dodecahedronCosineSubring_zmod_iff`, `nonempty_icosahedronCosineSubring_zmod_iff`,
  `dodecahedronQuadExtGroupEquiv`, `icosahedronQuadExtGroupEquiv`.
* Section 3.2, Proposition 3.2 at $n = 2$ (lines 454–456 and 496–509): `g44Int_rotF_sq_ne_one`,
  `g44ZModTwo_map_rotF_sq`, `g44ZModTwo_rotF_sq`, `g44ZModTwo_rotV_eq_rotF`,
  `g44ZModTwo_rotE_eq_one`, `polyhedronGroupG44ZModTwoEquiv`, `polyhedronGroupG44ZModTwo_natCard`,
  `isEmpty_polyhedronGroupG44ZModTwo_equiv_squareGrid`, `g44ZModTwoRegularMap`,
  `genus_g44ZModTwoRegularMap`, `genus_g44ZModTwoRegularMap_ne_squareGrid`.

## Formalization Notes

* Section 1.3, Table 1 (`arXiv:2304.03345v1`, line 259): the icosahedron row prints `(3, 5)` rather
  than `(5, 3)`.
* Section 3.1 (`arXiv:2304.03345v1`, line 394 vs Table 2 lines 428–429 and Proposition 3.1
  line 437): line 394 interchanges the excluded denominator primes $\{2, 5\}$ of the dodecahedron
  and $\{2, 3\}$ of the icosahedron, and prime-field specialization into $\mathbb{F}_p$ additionally
  requires $5$ to be a quadratic residue modulo $p$ (with primes $p \equiv 2, 3 \pmod{5}$
  specializing over $\mathbb{F}_{p^2}$).
* Section 3.2, Proposition 3.2 (`arXiv:2304.03345v1`, lines 454–456 and 496–509): at the boundary
  value $n = 2$, the half-turn $\rho_f^2$ reduces to $I_3 \pmod{2}$, yielding a group of order $2$
  and a degenerate regular map of genus $0$ rather than a $1 \times 1$ square-grid torus map of
  order $4$ and genus $1$ (the sharp statement holds for all $n \ge 3$).
-/

public section

namespace Papers.arxiv_2304_03345

/-! ### 1. Boundary Case $n = 2$ of Modulo-$n$ Square-Grid Reduction -/

section BoundaryCaseModTwo

/-- Over $\mathbb{Z}$, the half-turn face rotation `rotF ℤ 0 ^ 2` is nontrivial in
$\mathrm{GL}_3(\mathbb{Z})$. -/
theorem g44Int_rotF_sq_ne_one : rotF ℤ 0 ^ 2 ≠ 1 := fun h ↦ by
  have h00 : ((rotF ℤ 0 ^ 2 : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ) 0 0 = 1 := by
    rw [h, Units.val_one, Matrix.one_apply_eq]
  rw [sq, Units.val_mul, val_rotF] at h00
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, rotFMat_zero_zero,
    rotFMat_zero_one, rotFMat_one_zero, rotFMat_zero_two, rotFMat_two_zero] at h00
  omega

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the face rotation `rotF (ZMod 2) 0` has square $1$. -/
theorem g44ZModTwo_rotF_sq : rotF (ZMod 2) 0 ^ 2 = 1 := by
  apply Units.ext
  rw [sq, Units.val_mul, val_rotF, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, rotFMat_zero_zero, rotFMat_zero_one, rotFMat_zero_two, rotFMat_one_zero,
      rotFMat_one_one, rotFMat_one_two, rotFMat_two_zero, rotFMat_two_one, rotFMat_two_two,
      Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
      Matrix.one_apply_ne] <;>
    decide

/-- Although `rotF ℤ 0 ^ 2 ≠ 1` in $\mathrm{GL}_3(\mathbb{Z})$, its reduction modulo $2$ is the
identity in $\mathrm{GL}_3(\mathbb{Z}/2\mathbb{Z})$. -/
theorem g44ZModTwo_map_rotF_sq :
    Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2)) (rotF ℤ 0 ^ 2) = 1 := by
  rw [map_pow, map_rotF, map_zero]
  exact g44ZModTwo_rotF_sq

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the square-tiling vertex rotation `rotV (ZMod 2) 0 (-1)`
coincides with the face rotation `rotF (ZMod 2) 0`. -/
theorem g44ZModTwo_rotV_eq_rotF : rotV (ZMod 2) 0 (-1) = rotF (ZMod 2) 0 := by
  apply Units.ext
  rw [val_rotV, val_rotF]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      rotVMat_zero_zero, rotVMat_zero_one, rotVMat_zero_two,
      rotVMat_one_zero, rotVMat_one_one, rotVMat_one_two,
      rotVMat_two_zero, rotVMat_two_one, rotVMat_two_two,
      rotFMat_zero_zero, rotFMat_zero_one, rotFMat_zero_two,
      rotFMat_one_zero, rotFMat_one_one, rotFMat_one_two,
      rotFMat_two_zero, rotFMat_two_one, rotFMat_two_two] <;>
    decide

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the square-tiling edge rotation `rotE (ZMod 2) (-1)` collapses
to the identity matrix. -/
theorem g44ZModTwo_rotE_eq_one : rotE (ZMod 2) (-1) = 1 := by
  rw [← rotF_mul_rotV (ZMod 2) 0 (-1), g44ZModTwo_rotV_eq_rotF, ← sq, g44ZModTwo_rotF_sq]

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the face rotation `rotF (ZMod 2) 0` is distinct from $1$. -/
theorem g44ZModTwo_rotF_ne_one : rotF (ZMod 2) 0 ≠ 1 := fun h ↦ by
  have h01 : ((rotF (ZMod 2) 0 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) :
      Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 1 = 0 := by
    rw [h, Units.val_one, Matrix.one_apply_ne (by decide)]
  rw [val_rotF, rotFMat_zero_one] at h01
  revert h01; decide

/-- At $n = 2$, `rotF (ZMod 2) 0` has order $2$ rather than $4$. -/
theorem g44ZModTwo_orderOf_rotF : orderOf (rotF (ZMod 2) 0) = 2 :=
  orderOf_eq_prime g44ZModTwo_rotF_sq g44ZModTwo_rotF_ne_one

/-- At $n = 2$, `rotV (ZMod 2) 0 (-1)` has order $2$ rather than $4$. -/
theorem g44ZModTwo_orderOf_rotV : orderOf (rotV (ZMod 2) 0 (-1)) = 2 := by
  rw [g44ZModTwo_rotV_eq_rotF, g44ZModTwo_orderOf_rotF]

/-- At $n = 2$, `rotE (ZMod 2) (-1)` has order $1$ rather than $2$. -/
theorem g44ZModTwo_orderOf_rotE : orderOf (rotE (ZMod 2) (-1)) = 1 := by
  rw [g44ZModTwo_rotE_eq_one, orderOf_one]

private theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rw [← ZMod.natCast_zmod_val a]
  have hlt : a.val < 2 := a.val_lt
  interval_cases a.val
  · exact Or.inl rfl
  · exact Or.inr rfl

private def zmodTwoToPolyhedronG44 :
    Multiplicative (ZMod 2) →* polyhedronGroup (ZMod 2) 0 (-1) where
  toFun r :=
    if Multiplicative.toAdd r = 0 then 1
    else ⟨rotF (ZMod 2) 0, rotF_mem_polyhedronGroup (ZMod 2) 0 (-1)⟩
  map_one' := by simp
  map_mul' r₁ r₂ := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective r₁
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective r₂
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hf2 : (⟨rotF (ZMod 2) 0, rotF_mem_polyhedronGroup (ZMod 2) 0 (-1)⟩ :
        polyhedronGroup (ZMod 2) 0 (-1)) *
        ⟨rotF (ZMod 2) 0, rotF_mem_polyhedronGroup (ZMod 2) 0 (-1)⟩ = 1 :=
      Subtype.ext (by simpa [sq] using g44ZModTwo_rotF_sq)
    rw [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · rw [add_zero, ite_eq_left rfl, mul_one]
    · rw [zero_add, ite_eq_left rfl, ite_eq_right h10, one_mul]
    · rw [add_zero, ite_eq_right h10, ite_eq_left rfl, mul_one]
    · rw [h11, ite_eq_left rfl, ite_eq_right h10, hf2]

private theorem zmodTwoToPolyhedronG44_bijective :
    Function.Bijective zmodTwoToPolyhedronG44 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ h
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective r₁
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective r₂
    have hval := congrArg Subtype.val h
    change (if a = 0 then (1 : polyhedronGroup (ZMod 2) 0 (-1))
        else ⟨rotF (ZMod 2) 0, _⟩).val =
      (if b = 0 then (1 : polyhedronGroup (ZMod 2) 0 (-1))
        else ⟨rotF (ZMod 2) 0, _⟩).val at hval
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · rfl
    · rw [ite_eq_left rfl, ite_eq_right h10, Subgroup.coe_one] at hval
      exact False.elim (g44ZModTwo_rotF_ne_one hval.symm)
    · rw [ite_eq_right h10, ite_eq_left rfl, Subgroup.coe_one] at hval
      exact False.elim (g44ZModTwo_rotF_ne_one hval)
    · rfl
  · rintro ⟨g, hg⟩
    rw [polyhedronGroup_eq_closure_rotV_rotF, g44ZModTwo_rotV_eq_rotF,
      Set.pair_eq_singleton] at hg
    have hmem : g = 1 ∨ g = rotF (ZMod 2) 0 := by
      refine Subgroup.closure_induction ?_ (Or.inl rfl) ?_ ?_ hg
      · intro x hx; exact Or.inr (Set.mem_singleton_iff.mp hx)
      · rintro x y _ _ (rfl | rfl) (rfl | rfl)
        · exact Or.inl (mul_one 1)
        · exact Or.inr (one_mul _)
        · exact Or.inr (mul_one _)
        · exact Or.inl (by rw [← sq, g44ZModTwo_rotF_sq])
      · rintro x _ (rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (inv_eq_of_mul_eq_one_right (by rw [← sq, g44ZModTwo_rotF_sq]))
    rcases hmem with rfl | rfl
    · exact ⟨1, by rw [map_one]; rfl⟩
    · exact ⟨Multiplicative.ofAdd 1, Subtype.ext (by
        change (if (1 : ZMod 2) = 0 then (1 : polyhedronGroup (ZMod 2) 0 (-1))
          else ⟨rotF (ZMod 2) 0, rotF_mem_polyhedronGroup (ZMod 2) 0 (-1)⟩).val =
            rotF (ZMod 2) 0
        rw [ite_eq_right h10])⟩

/-- Explicit isomorphism identifying the modulo-$2$ reduction `polyhedronGroup (ZMod 2) 0 (-1)` of
$G_{4, 4}$ with the cyclic group `Multiplicative (ZMod 2)` of order $2$. -/
noncomputable def polyhedronGroupG44ZModTwoEquiv :
    polyhedronGroup (ZMod 2) 0 (-1) ≃* Multiplicative (ZMod 2) :=
  (MulEquiv.ofBijective zmodTwoToPolyhedronG44 zmodTwoToPolyhedronG44_bijective).symm

/-- At $n = 2$, `polyhedronGroup (ZMod 2) 0 (-1)` has cardinality $2$ rather than $n^2 = 4$. -/
theorem polyhedronGroupG44ZModTwo_natCard :
    Nat.card (polyhedronGroup (ZMod 2) 0 (-1)) = 2 := by
  rw [Nat.card_congr polyhedronGroupG44ZModTwoEquiv.toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- At $n = 2$, `polyhedronGroup (ZMod 2) 0 (-1)` is not isomorphic to the $1 \times 1$ square-grid
group `SquareGridGroup (2 / 2)`. -/
theorem isEmpty_polyhedronGroupG44ZModTwo_equiv_squareGrid :
    IsEmpty (polyhedronGroup (ZMod 2) 0 (-1) ≃* SquareGridGroup (2 / 2)) :=
  ⟨fun e ↦ by
    have hcard := Nat.card_congr e.toEquiv
    rw [polyhedronGroupG44ZModTwo_natCard, natCard_squareGridGroup] at hcard
    omega⟩

/-- Over $\mathbb{Z}/2\mathbb{Z}$, `rotV (ZMod 2) 0 (-1) ^ 4 = 1`. -/
theorem g44ZModTwo_rotV_pow_four : rotV (ZMod 2) 0 (-1) ^ 4 = 1 := by
  rw [g44ZModTwo_rotV_eq_rotF, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, g44ZModTwo_rotF_sq, one_pow]

/-- Over $\mathbb{Z}/2\mathbb{Z}$, `rotF (ZMod 2) 0 ^ 4 = 1`. -/
theorem g44ZModTwo_rotF_pow_four : rotF (ZMod 2) 0 ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, g44ZModTwo_rotF_sq, one_pow]

/-- Canonical surjective triangle-group homomorphism from $\Delta(4, 2, 4)$ onto
`polyhedronGroup (ZMod 2) 0 (-1)` at $n = 2$. -/
def g44ZModTwoTriangleHom :
    TauCeti.TriangleGroup 4 2 4 →* polyhedronGroup (ZMod 2) 0 (-1) :=
  (triangleRepOfPow g44ZModTwo_rotV_pow_four g44ZModTwo_rotF_pow_four).codRestrict
    (polyhedronGroup (ZMod 2) 0 (-1)) fun g ↦
      range_triangleRepOfPow g44ZModTwo_rotV_pow_four g44ZModTwo_rotF_pow_four ▸ ⟨g, rfl⟩

/-- Coercion formula for `g44ZModTwoTriangleHom`. -/
@[simp, grind =] theorem coe_g44ZModTwoTriangleHom_apply (g : TauCeti.TriangleGroup 4 2 4) :
    (g44ZModTwoTriangleHom g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) =
      triangleRepOfPow g44ZModTwo_rotV_pow_four g44ZModTwo_rotF_pow_four g := (rfl)

/-- `g44ZModTwoTriangleHom` is surjective onto `polyhedronGroup (ZMod 2) 0 (-1)`. -/
theorem g44ZModTwoTriangleHom_surjective : Function.Surjective g44ZModTwoTriangleHom := by
  rintro ⟨h, hh⟩
  rw [← range_triangleRepOfPow g44ZModTwo_rotV_pow_four g44ZModTwo_rotF_pow_four] at hh
  obtain ⟨g, rfl⟩ := hh
  exact ⟨g, rfl⟩

private noncomputable def g44ZModTwoCosetEquiv :
    TauCeti.TriangleGroup 4 2 4 ⧸ g44ZModTwoTriangleHom.ker ≃ Fin 2 := by
  have hcard : Nat.card (TauCeti.TriangleGroup 4 2 4 ⧸ g44ZModTwoTriangleHom.ker) = 2 := by
    rw [← Subgroup.index_eq_card, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr g44ZModTwoTriangleHom_surjective, Subgroup.card_top,
      polyhedronGroupG44ZModTwo_natCard]
  have : Finite (TauCeti.TriangleGroup 4 2 4 ⧸ g44ZModTwoTriangleHom.ker) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  exact Finite.equivFinOfCardEq hcard

/-- Degree-$2$ regular permutation triple (dessin) induced by reducing $G_{4, 4}$ modulo $2$,
constructed as the coset triple of $\ker(\Delta(4, 2, 4) \twoheadrightarrow
\mathrm{polyhedronGroup}\,(\mathbb{Z}/2\mathbb{Z})\,0\,(-1))$. -/
noncomputable def g44ZModTwoRegularMap : TauCeti.PermutationTriple 2 :=
  TauCeti.TriangleGroup.cosetTriple g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv

/-- `g44ZModTwoRegularMap` is a regular permutation triple. -/
theorem isRegular_g44ZModTwoRegularMap : g44ZModTwoRegularMap.IsRegular := by
  rw [g44ZModTwoRegularMap, TauCeti.TriangleGroup.isRegular_cosetTriple_iff]
  exact g44ZModTwoTriangleHom.normal_ker

/-- The monodromy group of `g44ZModTwoRegularMap` is isomorphic to
`polyhedronGroup (ZMod 2) 0 (-1)`. -/
noncomputable def monodromyGroup_g44ZModTwoRegularMap_equiv :
    g44ZModTwoRegularMap.monodromyGroup ≃* polyhedronGroup (ZMod 2) 0 (-1) :=
  let ρ := TauCeti.TriangleGroup.toPerm g44ZModTwoRegularMap
    (TauCeti.TriangleGroup.cosetTriple_σ0_pow g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv)
    (TauCeti.TriangleGroup.cosetTriple_σ1_pow g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv)
    (TauCeti.TriangleGroup.cosetTriple_σinf_pow g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv)
  have hker := TauCeti.TriangleGroup.ker_toPerm_cosetTriple_of_normal
    g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv
  ((MulEquiv.subgroupCongr (TauCeti.TriangleGroup.range_toPerm _ _ _ _)).symm.trans
    (QuotientGroup.quotientKerEquivRange ρ).symm).trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective g44ZModTwoTriangleHom
        g44ZModTwoTriangleHom_surjective))

/-- In `g44ZModTwoRegularMap`, the edge monodromy permutation `σ1` is trivial. -/
@[simp, grind =] theorem g44ZModTwoRegularMap_sigma1_eq_one : g44ZModTwoRegularMap.σ1 = 1 := by
  have hker := TauCeti.TriangleGroup.ker_toPerm_cosetTriple_of_normal
    (ha := TauCeti.TriangleGroup.cosetTriple_σ0_pow g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv)
    (hb := TauCeti.TriangleGroup.cosetTriple_σ1_pow g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv)
    (hc := TauCeti.TriangleGroup.cosetTriple_σinf_pow g44ZModTwoTriangleHom.ker
      g44ZModTwoCosetEquiv)
    g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv
  have hy_ker : TauCeti.TriangleGroup.y 4 2 4 ∈ g44ZModTwoTriangleHom.ker := by
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    rw [coe_g44ZModTwoTriangleHom_apply, triangleRepOfPow_y, g44ZModTwo_rotV_eq_rotF, ← sq,
      g44ZModTwo_rotF_sq, Subgroup.coe_one]
  rw [← TauCeti.TriangleGroup.toPerm_y g44ZModTwoRegularMap
    (TauCeti.TriangleGroup.cosetTriple_σ0_pow g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv)
    (TauCeti.TriangleGroup.cosetTriple_σ1_pow g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv)
    (TauCeti.TriangleGroup.cosetTriple_σinf_pow g44ZModTwoTriangleHom.ker g44ZModTwoCosetEquiv)]
  exact MonoidHom.mem_ker.mp (hker.symm ▸ hy_ker)

/-- The regular map obtained by reducing $G_{4, 4}$ modulo $2$ has genus $0$, rather than genus $1$
as for an elliptic curve. -/
@[simp, grind =] theorem genus_g44ZModTwoRegularMap : g44ZModTwoRegularMap.genus = 0 :=
  genus_eq_zero_of_sigma1_eq_one isRegular_g44ZModTwoRegularMap g44ZModTwoRegularMap_sigma1_eq_one

/-- At $n = 2$, the genus $0$ of `g44ZModTwoRegularMap` differs from the genus $1$ of the
$1 \times 1$ square-grid torus map `squareGridRegularMap (by decide : 0 < 2 / 2)`. -/
theorem genus_g44ZModTwoRegularMap_ne_squareGrid :
    g44ZModTwoRegularMap.genus ≠ (squareGridRegularMap (by decide : 0 < 2 / 2)).genus := by
  rw [genus_g44ZModTwoRegularMap, genus_squareGridRegularMap]
  decide

end BoundaryCaseModTwo

/-! ### 2. Universal Cosine Subrings $\mathbb{Z}[\cos\theta, \cos\gamma] \subseteq \mathbb{R}$ and
Denominator Units -/

section CosineSubrings

private theorem isUnit_left_of_mul_eq_one {M : Type*} [CommMonoid M] {a b : M} (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, mul_comm b a ▸ h⟩, rfl⟩

/-- The canonical sub-$\mathbb{Z}$-algebra $\mathbb{Z}[\cos\theta_q, \cos\gamma_{p, q}] \subseteq
\mathbb{R}$ generated by the two real angle cosines of the regular $(p, q)$ polyhedron or tiling. -/
noncomputable def polyhedronCosineSubring (p q : ℕ) : Subring ℝ :=
  Subring.closure {realCosTheta q, realCosGamma p q}

/-- Defining formula for `polyhedronCosineSubring p q`. -/
theorem polyhedronCosineSubring_def (p q : ℕ) :
    polyhedronCosineSubring p q = Subring.closure {realCosTheta q, realCosGamma p q} := (rfl)

/-- The face-angle cosine generator $\cos\theta_q$ inside `polyhedronCosineSubring p q`. -/
noncomputable def cosineSubringTheta (p q : ℕ) : polyhedronCosineSubring p q :=
  ⟨realCosTheta q, Subring.subset_closure (Set.mem_insert _ _)⟩

/-- The dihedral-angle cosine generator $\cos\gamma_{p, q}$ inside `polyhedronCosineSubring p q`. -/
noncomputable def cosineSubringGamma (p q : ℕ) : polyhedronCosineSubring p q :=
  ⟨realCosGamma p q, Subring.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

/-- Real coercion of `cosineSubringTheta p q`. -/
@[simp, grind =] theorem coe_cosineSubringTheta (p q : ℕ) :
    (cosineSubringTheta p q : ℝ) = realCosTheta q := (rfl)

/-- Real coercion of `cosineSubringGamma p q`. -/
@[simp, grind =] theorem coe_cosineSubringGamma (p q : ℕ) :
    (cosineSubringGamma p q : ℝ) = realCosGamma p q := (rfl)

private theorem errata_realCosTheta_three : realCosTheta 3 = 1 / 2 := by
  rw [realCosTheta_def, Nat.cast_ofNat]
  have hang : ((3 : ℝ) - 2) * Real.pi / 3 = Real.pi / 3 := by ring
  rw [hang, Real.cos_pi_div_three]

private theorem errata_sin_sq_pi_div_three : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
  have h := one_add_realCosTheta (by decide : 3 ≠ 0)
  rw [errata_realCosTheta_three, Nat.cast_ofNat] at h
  linarith

private theorem errata_cos_sq_pi_div_four : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.cos_pi_div_four]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4) * hs2

private theorem errata_cos_sq_pi_div_five :
    Real.cos (Real.pi / 5) ^ 2 = (3 + Real.sqrt 5) / 8 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_five]
  linear_combination (1 / 16) * hs5

private theorem errata_realCosGamma_three_three : realCosGamma 3 3 = 1 / 3 := by
  rw [realCosGamma_def, Nat.cast_ofNat, Real.cos_pi_div_three, errata_sin_sq_pi_div_three]
  norm_num

private theorem errata_realCosGamma_four_three : realCosGamma 4 3 = -1 / 3 := by
  rw [realCosGamma_def, Nat.cast_ofNat, Nat.cast_ofNat, errata_cos_sq_pi_div_four,
    errata_sin_sq_pi_div_three]
  norm_num

private theorem errata_realCosTheta_five : realCosTheta 5 = (1 - Real.sqrt 5) / 4 := by
  have h := one_sub_realCosTheta (by decide : 5 ≠ 0)
  rw [Nat.cast_ofNat, errata_cos_sq_pi_div_five] at h
  linarith

private theorem errata_realCosGamma_three_five : realCosGamma 3 5 = -Real.sqrt 5 / 5 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsin5 : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 5), errata_cos_sq_pi_div_five]
  have hden : (5 : ℝ) - Real.sqrt 5 ≠ 0 := fun h0 ↦ by
    have hsq : Real.sqrt 5 ^ 2 = 25 := by linear_combination -(5 + Real.sqrt 5) * h0
    linarith
  rw [realCosGamma_def, Nat.cast_ofNat, Nat.cast_ofNat, Real.cos_pi_div_three, hsin5]
  field_simp [hden]; ring_nf; linarith [hs5]

private theorem errata_realCosGamma_five_three : realCosGamma 5 3 = -Real.sqrt 5 / 3 := by
  rw [realCosGamma_def, Nat.cast_ofNat, Nat.cast_ofNat, errata_cos_sq_pi_div_five,
    errata_sin_sq_pi_div_three]
  ring

/-- In the dodecahedron cosine subring `polyhedronCosineSubring 3 5`, $2$ has explicit inverse
$2 \cos^2\theta_5 - \cos\theta_5$. -/
theorem dodecahedronCosineSubring_two_mul_inv :
    2 * (2 * cosineSubringTheta 3 5 ^ 2 - cosineSubringTheta 3 5) = 1 := by
  apply Subtype.ext
  change (2 : ℝ) * (2 * (cosineSubringTheta 3 5 : ℝ) ^ 2 - (cosineSubringTheta 3 5 : ℝ)) = 1
  rw [coe_cosineSubringTheta, errata_realCosTheta_five]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4) * hs5

/-- In the dodecahedron cosine subring `polyhedronCosineSubring 3 5`, $5$ has explicit inverse
$\cos^2\gamma_{3, 5}$. -/
theorem dodecahedronCosineSubring_five_mul_inv :
    5 * cosineSubringGamma 3 5 ^ 2 = 1 := by
  apply Subtype.ext
  change (5 : ℝ) * (cosineSubringGamma 3 5 : ℝ) ^ 2 = 1
  rw [coe_cosineSubringGamma, errata_realCosGamma_three_five]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 5) * hs5

/-- In the dodecahedron cosine subring `polyhedronCosineSubring 3 5`, the element
$-5 \cos\gamma_{3, 5}$ has square $5$. -/
theorem dodecahedronCosineSubring_sqrtFive_sq :
    (-5 * cosineSubringGamma 3 5) ^ 2 = 5 := by
  apply Subtype.ext
  change (-5 * (cosineSubringGamma 3 5 : ℝ)) ^ 2 = 5
  rw [coe_cosineSubringGamma, errata_realCosGamma_three_five]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination hs5

/-- In the icosahedron cosine subring `polyhedronCosineSubring 5 3`, $2$ has explicit inverse
$\cos\theta_3$. -/
theorem icosahedronCosineSubring_two_mul_inv :
    2 * cosineSubringTheta 5 3 = 1 := by
  apply Subtype.ext
  change (2 : ℝ) * (cosineSubringTheta 5 3 : ℝ) = 1
  rw [coe_cosineSubringTheta, errata_realCosTheta_three]
  norm_num

/-- In the icosahedron cosine subring `polyhedronCosineSubring 5 3`, $3$ has explicit inverse
$6 \cos^2\gamma_{5, 3} - 3$. -/
theorem icosahedronCosineSubring_three_mul_inv :
    3 * (6 * cosineSubringGamma 5 3 ^ 2 - 3) = 1 := by
  apply Subtype.ext
  change (3 : ℝ) * (6 * (cosineSubringGamma 5 3 : ℝ) ^ 2 - 3) = 1
  rw [coe_cosineSubringGamma, errata_realCosGamma_five_three]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination 2 * hs5

/-- In the icosahedron cosine subring `polyhedronCosineSubring 5 3`, the element
$-3 \cos\gamma_{5, 3}$ has square $5$. -/
theorem icosahedronCosineSubring_sqrtFive_sq :
    (-3 * cosineSubringGamma 5 3) ^ 2 = 5 := by
  apply Subtype.ext
  change (-3 * (cosineSubringGamma 5 3 : ℝ)) ^ 2 = 5
  rw [coe_cosineSubringGamma, errata_realCosGamma_five_three]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination hs5

private theorem nat_sq_eq_five_mul_sq {m n : ℕ} (h : m ^ 2 = 5 * n ^ 2) : m = 0 ∧ n = 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        pow_eq_zero_iff] at h
      exact ⟨h, rfl⟩
    · have h5m : 5 ∣ m := (by decide : Nat.Prime 5).dvd_of_dvd_pow ⟨n ^ 2, h⟩
      obtain ⟨k, rfl⟩ := h5m
      have hkn : n ^ 2 = 5 * k ^ 2 := by nlinarith
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun hk ↦ hn (by
        subst hk; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          pow_eq_zero_iff] at hkn; exact hkn)
      have hkl : k < n := by nlinarith [sq_pos_of_pos hk0]
      exact False.elim (hn (ih k hkl hkn).1)

private noncomputable def sqrtFiveIntLift {R : Type*} [CommRing R] {s : R} (hs : s ^ 2 = 5) :
    QuadraticAlgebra ℤ 5 0 →+* R :=
  (QuadraticAlgebra.lift (R := ℤ) (a := 5) (b := 0) (A := R)
    ⟨s, by simpa [sq] using hs⟩).toRingHom

private theorem sqrtFiveIntLift_apply {R : Type*} [CommRing R] {s : R} (hs : s ^ 2 = 5)
    (z : QuadraticAlgebra ℤ 5 0) :
    sqrtFiveIntLift hs z = (z.re : R) + (z.im : R) * s := by
  change z.re • (1 : R) + z.im • s = (z.re : R) + (z.im : R) * s
  simp [zsmul_eq_mul]

private noncomputable def sqrtFiveIntToReal : QuadraticAlgebra ℤ 5 0 →+* ℝ :=
  sqrtFiveIntLift (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))

private theorem sqrtFiveIntToReal_injective : Function.Injective sqrtFiveIntToReal := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [sqrtFiveIntToReal, sqrtFiveIntLift_apply] at hz
  have hsqR : (z.re : ℝ) ^ 2 = 5 * (z.im : ℝ) ^ 2 := by
    have hre : (z.re : ℝ) = -(z.im : ℝ) * Real.sqrt 5 := by linarith
    calc (z.re : ℝ) ^ 2 = (-(z.im : ℝ) * Real.sqrt 5) ^ 2 := by rw [hre]
      _ = (z.im : ℝ) ^ 2 * Real.sqrt 5 ^ 2 := by ring
      _ = 5 * (z.im : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hsqZ : z.re ^ 2 = 5 * z.im ^ 2 := by exact_mod_cast hsqR
  have hsqN : z.re.natAbs ^ 2 = 5 * z.im.natAbs ^ 2 := by
    zify; simpa [sq_abs] using hsqZ
  obtain ⟨hre0, him0⟩ := nat_sq_eq_five_mul_sq hsqN
  ext
  · exact Int.natAbs_eq_zero.mp hre0
  · exact Int.natAbs_eq_zero.mp him0

private theorem closure_scaled_by_pow {p q d : ℕ}
    (htheta : ∃ a : QuadraticAlgebra ℤ 5 0, realCosTheta q * (d : ℝ) = sqrtFiveIntToReal a)
    (hgamma : ∃ b : QuadraticAlgebra ℤ 5 0, realCosGamma p q * (d : ℝ) = sqrtFiveIntToReal b)
    (w : ℝ) (hw : w ∈ polyhedronCosineSubring p q) :
    ∃ (n : ℕ) (c : QuadraticAlgebra ℤ 5 0), w * (d : ℝ) ^ n = sqrtFiveIntToReal c := by
  refine Subring.closure_induction ?_ ⟨0, 0, by simp⟩ ⟨0, 1, by simp⟩ ?_ ?_ ?_ hw
  · rintro x (rfl | rfl)
    · obtain ⟨a, ha⟩ := htheta; exact ⟨1, a, by simpa using ha⟩
    · obtain ⟨b, hb⟩ := hgamma; exact ⟨1, b, by simpa using hb⟩
  · rintro x y _ _ ⟨m, a, ha⟩ ⟨n, b, hb⟩
    refine ⟨m + n, (d : QuadraticAlgebra ℤ 5 0) ^ n * a + (d : QuadraticAlgebra ℤ 5 0) ^ m * b, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← ha, ← hb]
    ring
  · rintro x _ ⟨n, a, ha⟩
    exact ⟨n, -a, by rw [map_neg, ← ha]; ring⟩
  · rintro x y _ _ ⟨m, a, ha⟩ ⟨n, b, hb⟩
    exact ⟨m + n, a * b, by rw [map_mul, ← ha, ← hb]; ring⟩

private noncomputable def cosineSubringRingHomOfSqrtFive {p q d : ℕ} {R : Type*} [CommRing R]
    {sSub : polyhedronCosineSubring p q} (hsSub_coe : (sSub : ℝ) = Real.sqrt 5)
    (hdSub : IsUnit (d : polyhedronCosineSubring p q))
    (htheta : ∃ a : QuadraticAlgebra ℤ 5 0, realCosTheta q * (d : ℝ) = sqrtFiveIntToReal a)
    (hgamma : ∃ b : QuadraticAlgebra ℤ 5 0, realCosGamma p q * (d : ℝ) = sqrtFiveIntToReal b)
    (hdR : IsUnit (d : R)) {s : R} (hs : s ^ 2 = 5) :
    polyhedronCosineSubring p q →+* R := by
  have hsSub_sq : sSub ^ 2 = 5 := by
    apply Subtype.ext
    change (sSub : ℝ) ^ 2 = 5
    rw [hsSub_coe]; exact Real.sq_sqrt (by norm_num)
  let fSub : QuadraticAlgebra ℤ 5 0 →+* polyhedronCosineSubring p q := sqrtFiveIntLift hsSub_sq
  have hfSub_coe : ∀ a : QuadraticAlgebra ℤ 5 0, (fSub a : ℝ) = sqrtFiveIntToReal a := fun a ↦ by
    change ((sqrtFiveIntLift hsSub_sq a : polyhedronCosineSubring p q) : ℝ) = _
    rw [sqrtFiveIntLift_apply, sqrtFiveIntToReal, sqrtFiveIntLift_apply]
    push_cast; rw [hsSub_coe]
  let alg : Algebra (QuadraticAlgebra ℤ 5 0) (polyhedronCosineSubring p q) := fSub.toAlgebra
  have hloc : @IsLocalization.Away (QuadraticAlgebra ℤ 5 0) _ (d : QuadraticAlgebra ℤ 5 0)
      (polyhedronCosineSubring p q) _ alg := by
    refine @IsLocalization.Away.mk (QuadraticAlgebra ℤ 5 0) _
      (polyhedronCosineSubring p q) _ alg (d : QuadraticAlgebra ℤ 5 0) ?_ ?_ ?_
    · change IsUnit (fSub d); rwa [map_natCast]
    · intro z
      obtain ⟨n, c, hc⟩ := closure_scaled_by_pow htheta hgamma z.1 z.2
      refine ⟨n, c, Subtype.ext ?_⟩
      change (z : ℝ) * (fSub d : ℝ) ^ n = (fSub c : ℝ)
      rw [map_natCast, Subring.coe_natCast, hfSub_coe]; exact hc
    · intro a b hab
      have hreal : sqrtFiveIntToReal a = sqrtFiveIntToReal b := by
        rw [← hfSub_coe a, ← hfSub_coe b]; exact congrArg Subtype.val hab
      exact ⟨0, by rw [sqrtFiveIntToReal_injective hreal]⟩
  let gR : QuadraticAlgebra ℤ 5 0 →+* R := sqrtFiveIntLift hs
  have hgR_unit : IsUnit (gR (d : QuadraticAlgebra ℤ 5 0)) := by rwa [map_natCast]
  exact @IsLocalization.Away.lift (QuadraticAlgebra ℤ 5 0) _
    (polyhedronCosineSubring p q) _ alg R _ (d : QuadraticAlgebra ℤ 5 0) hloc gR hgR_unit

/-- **Universal specialization criterion for the dodecahedron cosine subring**: for any commutative
ring $R$, a ring homomorphism `polyhedronCosineSubring 3 5 →+* R` exists if and only if $2$ and $5$
are units in $R$ and $5$ is a square in $R$. -/
theorem nonempty_dodecahedronCosineSubring_ringHom_iff (R : Type*) [CommRing R] :
    Nonempty (polyhedronCosineSubring 3 5 →+* R) ↔
      IsUnit (2 : R) ∧ IsUnit (5 : R) ∧ ∃ s : R, s ^ 2 = 5 := by
  constructor
  · rintro ⟨φ⟩
    have h2 : (2 : R) * φ (2 * cosineSubringTheta 3 5 ^ 2 - cosineSubringTheta 3 5) = 1 := by
      have := congrArg φ dodecahedronCosineSubring_two_mul_inv
      rwa [map_mul, map_ofNat, map_one] at this
    have h5 : (5 : R) * φ (cosineSubringGamma 3 5 ^ 2) = 1 := by
      have := congrArg φ dodecahedronCosineSubring_five_mul_inv
      rwa [map_mul, map_ofNat, map_one] at this
    refine ⟨isUnit_left_of_mul_eq_one h2, isUnit_left_of_mul_eq_one h5,
      φ (-5 * cosineSubringGamma 3 5), ?_⟩
    rw [← map_pow, dodecahedronCosineSubring_sqrtFive_sq, map_ofNat]
  · rintro ⟨h2, h5, s, hs⟩
    have h2Sub : IsUnit (2 : polyhedronCosineSubring 3 5) :=
      isUnit_left_of_mul_eq_one dodecahedronCosineSubring_two_mul_inv
    have h5Sub : IsUnit (5 : polyhedronCosineSubring 3 5) :=
      isUnit_left_of_mul_eq_one dodecahedronCosineSubring_five_mul_inv
    have h20Sub : IsUnit ((20 : ℕ) : polyhedronCosineSubring 3 5) := by
      rw [show ((20 : ℕ) : polyhedronCosineSubring 3 5) = 2 * 2 * 5 by norm_num]
      exact (h2Sub.mul h2Sub).mul h5Sub
    have h20R : IsUnit ((20 : ℕ) : R) := by
      rw [show ((20 : ℕ) : R) = 2 * 2 * 5 by norm_num]
      exact (h2.mul h2).mul h5
    refine ⟨cosineSubringRingHomOfSqrtFive (p := 3) (q := 5) (d := 20)
      (sSub := -5 * cosineSubringGamma 3 5)
      (by
        change -(5 : ℝ) * (cosineSubringGamma 3 5 : ℝ) = Real.sqrt 5
        rw [coe_cosineSubringGamma, errata_realCosGamma_three_five]; ring)
      h20Sub
      ⟨⟨5, -5⟩, by
        rw [errata_realCosTheta_five, sqrtFiveIntToReal, sqrtFiveIntLift_apply]
        push_cast; ring⟩
      ⟨⟨0, -4⟩, by
        rw [errata_realCosGamma_three_five, sqrtFiveIntToReal, sqrtFiveIntLift_apply]
        push_cast; ring⟩
      h20R hs⟩

/-- **Universal specialization criterion for the icosahedron cosine subring**: for any commutative
ring $R$, a ring homomorphism `polyhedronCosineSubring 5 3 →+* R` exists if and only if $2$ and $3$
are units in $R$ and $5$ is a square in $R$. -/
theorem nonempty_icosahedronCosineSubring_ringHom_iff (R : Type*) [CommRing R] :
    Nonempty (polyhedronCosineSubring 5 3 →+* R) ↔
      IsUnit (2 : R) ∧ IsUnit (3 : R) ∧ ∃ s : R, s ^ 2 = 5 := by
  constructor
  · rintro ⟨φ⟩
    have h2 : (2 : R) * φ (cosineSubringTheta 5 3) = 1 := by
      have := congrArg φ icosahedronCosineSubring_two_mul_inv
      rwa [map_mul, map_ofNat, map_one] at this
    have h3 : (3 : R) * φ (6 * cosineSubringGamma 5 3 ^ 2 - 3) = 1 := by
      have := congrArg φ icosahedronCosineSubring_three_mul_inv
      rwa [map_mul, map_ofNat, map_one] at this
    refine ⟨isUnit_left_of_mul_eq_one h2, isUnit_left_of_mul_eq_one h3,
      φ (-3 * cosineSubringGamma 5 3), ?_⟩
    rw [← map_pow, icosahedronCosineSubring_sqrtFive_sq, map_ofNat]
  · rintro ⟨h2, h3, s, hs⟩
    have h2Sub : IsUnit (2 : polyhedronCosineSubring 5 3) :=
      isUnit_left_of_mul_eq_one icosahedronCosineSubring_two_mul_inv
    have h3Sub : IsUnit (3 : polyhedronCosineSubring 5 3) :=
      isUnit_left_of_mul_eq_one icosahedronCosineSubring_three_mul_inv
    have h6Sub : IsUnit ((6 : ℕ) : polyhedronCosineSubring 5 3) := by
      rw [show ((6 : ℕ) : polyhedronCosineSubring 5 3) = 2 * 3 by norm_num]
      exact h2Sub.mul h3Sub
    have h6R : IsUnit ((6 : ℕ) : R) := by
      rw [show ((6 : ℕ) : R) = 2 * 3 by norm_num]
      exact h2.mul h3
    refine ⟨cosineSubringRingHomOfSqrtFive (p := 5) (q := 3) (d := 6)
      (sSub := -3 * cosineSubringGamma 5 3)
      (by
        change -(3 : ℝ) * (cosineSubringGamma 5 3 : ℝ) = Real.sqrt 5
        rw [coe_cosineSubringGamma, errata_realCosGamma_five_three]; ring)
      h6Sub
      ⟨⟨3, 0⟩, by
        rw [errata_realCosTheta_three, sqrtFiveIntToReal, sqrtFiveIntLift_apply]
        push_cast; ring⟩
      ⟨⟨0, -2⟩, by
        rw [errata_realCosGamma_five_three, sqrtFiveIntToReal, sqrtFiveIntLift_apply]
        push_cast; ring⟩
      h6R hs⟩

private theorem closure_int_scaled_by_six {p q : ℕ}
    (htheta : ∃ a : ℤ, realCosTheta q * 6 = (a : ℝ))
    (hgamma : ∃ b : ℤ, realCosGamma p q * 6 = (b : ℝ))
    (w : ℝ) (hw : w ∈ polyhedronCosineSubring p q) :
    ∃ (n : ℕ) (c : ℤ), w * (6 : ℝ) ^ n = (c : ℝ) := by
  refine Subring.closure_induction ?_ ⟨0, 0, by simp⟩ ⟨0, 1, by simp⟩ ?_ ?_ ?_ hw
  · rintro x (rfl | rfl)
    · obtain ⟨a, ha⟩ := htheta; exact ⟨1, a, by simpa using ha⟩
    · obtain ⟨b, hb⟩ := hgamma; exact ⟨1, b, by simpa using hb⟩
  · rintro x y _ _ ⟨m, a, ha⟩ ⟨n, b, hb⟩
    refine ⟨m + n, 6 ^ n * a + 6 ^ m * b, ?_⟩
    push_cast; rw [← ha, ← hb]; ring
  · rintro x _ ⟨n, a, ha⟩
    exact ⟨n, -a, by push_cast; rw [← ha]; ring⟩
  · rintro x y _ _ ⟨m, a, ha⟩ ⟨n, b, hb⟩
    exact ⟨m + n, a * b, by push_cast; rw [← ha, ← hb]; ring⟩

private noncomputable def cosineSubringRingHomOfSixUnit {p q : ℕ} {R : Type*} [CommRing R]
    (h6Sub : IsUnit ((6 : ℕ) : polyhedronCosineSubring p q))
    (htheta : ∃ a : ℤ, realCosTheta q * 6 = (a : ℝ))
    (hgamma : ∃ b : ℤ, realCosGamma p q * 6 = (b : ℝ))
    (h6R : IsUnit ((6 : ℕ) : R)) : polyhedronCosineSubring p q →+* R := by
  have hloc : IsLocalization.Away (6 : ℤ) (polyhedronCosineSubring p q) := by
    refine IsLocalization.Away.mk (6 : ℤ) (by simpa using h6Sub) (fun z ↦ ?_) (fun a b hab ↦ ?_)
    · obtain ⟨n, c, hc⟩ := closure_int_scaled_by_six htheta hgamma z.1 z.2
      refine ⟨n, c, Subtype.ext ?_⟩
      change (z : ℝ) * (6 : ℝ) ^ n = (c : ℝ)
      exact hc
    · have hreal : (a : ℝ) = (b : ℝ) := by simpa using congrArg Subtype.val hab
      exact ⟨0, by rw [Int.cast_injective hreal]⟩
  exact @IsLocalization.Away.lift ℤ _ (polyhedronCosineSubring p q) _ _ R _ (6 : ℤ) hloc
    (Int.castRingHom R) (by simpa using h6R)

/-- **Universal specialization criterion for the tetrahedron cosine subring**: a ring homomorphism
`polyhedronCosineSubring 3 3 →+* R` exists if and only if $2$ and $3$ are units in $R$. -/
theorem nonempty_tetrahedronCosineSubring_ringHom_iff (R : Type*) [CommRing R] :
    Nonempty (polyhedronCosineSubring 3 3 →+* R) ↔ IsUnit (2 : R) ∧ IsUnit (3 : R) := by
  have h2Sub : 2 * cosineSubringTheta 3 3 = 1 := by
    apply Subtype.ext
    change (2 : ℝ) * (cosineSubringTheta 3 3 : ℝ) = 1
    rw [coe_cosineSubringTheta, errata_realCosTheta_three]; norm_num
  have h3Sub : 3 * cosineSubringGamma 3 3 = 1 := by
    apply Subtype.ext
    change (3 : ℝ) * (cosineSubringGamma 3 3 : ℝ) = 1
    rw [coe_cosineSubringGamma, errata_realCosGamma_three_three]; norm_num
  constructor
  · rintro ⟨φ⟩
    have h2R : (2 : R) * φ (cosineSubringTheta 3 3) = 1 := by
      have := congrArg φ h2Sub; rwa [map_mul, map_ofNat, map_one] at this
    have h3R : (3 : R) * φ (cosineSubringGamma 3 3) = 1 := by
      have := congrArg φ h3Sub; rwa [map_mul, map_ofNat, map_one] at this
    exact ⟨isUnit_left_of_mul_eq_one h2R, isUnit_left_of_mul_eq_one h3R⟩
  · rintro ⟨h2, h3⟩
    have h6Sub : IsUnit ((6 : ℕ) : polyhedronCosineSubring 3 3) := by
      rw [show ((6 : ℕ) : polyhedronCosineSubring 3 3) = 2 * 3 by norm_num]
      exact (isUnit_left_of_mul_eq_one h2Sub).mul (isUnit_left_of_mul_eq_one h3Sub)
    have h6R : IsUnit ((6 : ℕ) : R) := by
      rw [show ((6 : ℕ) : R) = 2 * 3 by norm_num]; exact h2.mul h3
    exact ⟨cosineSubringRingHomOfSixUnit h6Sub
      ⟨3, by rw [errata_realCosTheta_three]; norm_num⟩
      ⟨2, by rw [errata_realCosGamma_three_three]; norm_num⟩ h6R⟩

/-- **Universal specialization criterion for the octahedron cosine subring**: a ring homomorphism
`polyhedronCosineSubring 4 3 →+* R` exists if and only if $2$ and $3$ are units in $R$. -/
theorem nonempty_octahedronCosineSubring_ringHom_iff (R : Type*) [CommRing R] :
    Nonempty (polyhedronCosineSubring 4 3 →+* R) ↔ IsUnit (2 : R) ∧ IsUnit (3 : R) := by
  have h2Sub : 2 * cosineSubringTheta 4 3 = 1 := by
    apply Subtype.ext
    change (2 : ℝ) * (cosineSubringTheta 4 3 : ℝ) = 1
    rw [coe_cosineSubringTheta, errata_realCosTheta_three]; norm_num
  have h3Sub : 3 * (-cosineSubringGamma 4 3) = 1 := by
    apply Subtype.ext
    change (3 : ℝ) * -(cosineSubringGamma 4 3 : ℝ) = 1
    rw [coe_cosineSubringGamma, errata_realCosGamma_four_three]; norm_num
  constructor
  · rintro ⟨φ⟩
    have h2R : (2 : R) * φ (cosineSubringTheta 4 3) = 1 := by
      have := congrArg φ h2Sub; rwa [map_mul, map_ofNat, map_one] at this
    have h3R : (3 : R) * φ (-cosineSubringGamma 4 3) = 1 := by
      have := congrArg φ h3Sub; rwa [map_mul, map_ofNat, map_one] at this
    exact ⟨isUnit_left_of_mul_eq_one h2R, isUnit_left_of_mul_eq_one h3R⟩
  · rintro ⟨h2, h3⟩
    have h6Sub : IsUnit ((6 : ℕ) : polyhedronCosineSubring 4 3) := by
      rw [show ((6 : ℕ) : polyhedronCosineSubring 4 3) = 2 * 3 by norm_num]
      exact (isUnit_left_of_mul_eq_one h2Sub).mul (isUnit_left_of_mul_eq_one h3Sub)
    have h6R : IsUnit ((6 : ℕ) : R) := by
      rw [show ((6 : ℕ) : R) = 2 * 3 by norm_num]; exact h2.mul h3
    exact ⟨cosineSubringRingHomOfSixUnit h6Sub
      ⟨3, by rw [errata_realCosTheta_three]; norm_num⟩
      ⟨-2, by rw [errata_realCosGamma_four_three]; norm_num⟩ h6R⟩

/-- No ring homomorphism exists from the icosahedron cosine subring `polyhedronCosineSubring 5 3`
into any nontrivial commutative ring of characteristic $3$ (`(3 : R) = 0`). -/
theorem icosahedronCosineSubring_isEmpty_of_three_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    (h3 : (3 : R) = 0) : IsEmpty (polyhedronCosineSubring 5 3 →+* R) :=
  ⟨fun φ ↦ by
    obtain ⟨_, hu3, _⟩ := (nonempty_icosahedronCosineSubring_ringHom_iff R).mp ⟨φ⟩
    rw [h3] at hu3
    exact not_isUnit_zero hu3⟩

/-- No ring homomorphism exists from the dodecahedron cosine subring `polyhedronCosineSubring 3 5`
into any nontrivial commutative ring of characteristic $5$ (`(5 : R) = 0`). -/
theorem dodecahedronCosineSubring_isEmpty_of_five_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    (h5 : (5 : R) = 0) : IsEmpty (polyhedronCosineSubring 3 5 →+* R) :=
  ⟨fun φ ↦ by
    obtain ⟨_, hu5, _⟩ := (nonempty_dodecahedronCosineSubring_ringHom_iff R).mp ⟨φ⟩
    rw [h5] at hu5
    exact not_isUnit_zero hu5⟩

/-- In particular, `polyhedronCosineSubring 5 3 →+* ZMod 3` is empty. -/
theorem isEmpty_icosahedronCosineSubring_zmod_three :
    IsEmpty (polyhedronCosineSubring 5 3 →+* ZMod 3) := by
  have : Fact (1 < 3) := ⟨by decide⟩
  exact icosahedronCosineSubring_isEmpty_of_three_eq_zero (by decide)

/-- In particular, `polyhedronCosineSubring 3 5 →+* ZMod 5` is empty. -/
theorem isEmpty_dodecahedronCosineSubring_zmod_five :
    IsEmpty (polyhedronCosineSubring 3 5 →+* ZMod 5) := by
  have : Fact (1 < 5) := ⟨by decide⟩
  exact dodecahedronCosineSubring_isEmpty_of_five_eq_zero (by decide)

end CosineSubrings

/-! ### 3. Quadratic Reciprocity, $p = 5$ Icosahedron, and $\mathbb{F}_{p^2}$ Specializations -/

section QuadraticExtensionsAndAutomorphisms

private theorem omega_sq_eq_five (R : Type*) [CommRing R] :
    (QuadraticAlgebra.omega : QuadraticAlgebra R 5 0) ^ 2 = 5 := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul, add_zero,
    ← Algebra.algebraMap_eq_smul_one, map_ofNat]

private theorem mat_pow_three_of_charpoly_one {R : Type*} [CommRing R]
    {M : Matrix (Fin 3) (Fin 3) R} {c : R}
    (hchar : M.charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + 1))
    (hc : c = 1) : M ^ 3 = 1 := by
  have hpoly : M.charpoly = Polynomial.X ^ 3 - 1 := by rw [hchar, hc, map_one]; ring
  have haeval := Matrix.aeval_self_charpoly M
  rw [hpoly, map_sub, map_pow, Polynomial.aeval_X, map_one] at haeval
  exact sub_eq_zero.mp haeval

private theorem mat_pow_five_of_charpoly_gold {R : Type*} [CommRing R]
    {M : Matrix (Fin 3) (Fin 3) R} {c : R}
    (hchar : M.charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + 1))
    (hc : c ^ 2 - c - 1 = 0) : M ^ 5 = 1 := by
  have hpoly :
      (Polynomial.X ^ 2 + Polynomial.C (1 - c) * Polynomial.X + 1) * M.charpoly =
        Polynomial.X ^ 5 - 1 -
          Polynomial.C (c ^ 2 - c - 1) * (Polynomial.X ^ 3 - Polynomial.X ^ 2) := by
    rw [hchar]; simp only [map_sub, map_one, map_pow]; ring
  rw [hc, map_zero, zero_mul, sub_zero] at hpoly
  have haeval := congrArg (Polynomial.aeval M) hpoly
  rw [map_mul, Matrix.aeval_self_charpoly, mul_zero, map_sub, map_pow, Polynomial.aeval_X,
    map_one] at haeval
  exact sub_eq_zero.mp haeval.symm

private theorem rotV_mul_rotF_ne_one_of_two_ne {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0)
    (x y : R) : rotV R x y * rotF R x ≠ 1 := fun h ↦ by
  have he : rotE R y = 1 := by
    calc rotE R y = rotF R x * rotV R x y := (rotF_mul_rotV R x y).symm
      _ = rotF R x * (rotV R x y * rotF R x) * (rotF R x)⁻¹ := by group
      _ = 1 := by rw [h, mul_one, mul_inv_cancel]
  have h10 : ((rotE R y : Matrix.GeneralLinearGroup (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) 1 0 = 0 := by
    rw [he, Units.val_one, Matrix.one_apply_ne (by decide)]
  rw [val_rotE, rotEMat_one_zero] at h10
  exact h2 h10

private noncomputable def altFiveEquivOfPow35 {R : Type*} [CommRing R] {x y : R}
    (h2 : (2 : R) ≠ 0) (hv : rotV R x y ^ 3 = 1) (hf : rotF R x ^ 5 = 1) :
    polyhedronGroup R x y ≃* alternatingGroup (Fin 5) := by
  let e : alternatingGroup (Fin 5) ≃* TauCeti.TriangleGroup 3 2 5 :=
    TauCeti.TriangleGroup.equivIcosahedral.symm.trans (TauCeti.TriangleGroup.swapXY 2 3 5)
  let rep := triangleRepOfPow hv hf
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hne : (rep.comp e.toMonoidHom)
      (TauCeti.TriangleGroup.equivIcosahedral (TauCeti.TriangleGroup.x 2 3 5)) ≠ 1 := by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply, TauCeti.TriangleGroup.swapXY_x, map_inv, rep,
      triangleRepOfPow_y, ne_eq, inv_eq_one]
    exact rotV_mul_rotF_ne_one_of_two_ne h2 x y
  have hinj_comp : Function.Injective (rep.comp e.toMonoidHom) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hsimple.eq_bot_or_eq_top_of_normal (rep.comp e.toMonoidHom).ker with hbot | htop
    · exact hbot
    · exact False.elim (hne (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top _)))
  have hinj : Function.Injective rep := fun a b hab ↦ e.symm.injective <| hinj_comp <| by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    exact hab
  exact (((MonoidHom.ofInjective hinj).trans
    (MulEquiv.subgroupCongr (range_triangleRepOfPow hv hf))).symm.trans
      (TauCeti.TriangleGroup.swapXY 3 2 5)).trans TauCeti.TriangleGroup.equivIcosahedral

private noncomputable def altFiveEquivOfPow53 {R : Type*} [CommRing R] {x y : R}
    (h2 : (2 : R) ≠ 0) (hv : rotV R x y ^ 5 = 1) (hf : rotF R x ^ 3 = 1) :
    polyhedronGroup R x y ≃* alternatingGroup (Fin 5) := by
  let e : alternatingGroup (Fin 5) ≃* TauCeti.TriangleGroup 5 2 3 :=
    TauCeti.TriangleGroup.equivIcosahedral.symm.trans
      ((TauCeti.TriangleGroup.swapXY 2 3 5).trans (TauCeti.TriangleGroup.swapXZ 3 2 5))
  let rep := triangleRepOfPow hv hf
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hne : (rep.comp e.toMonoidHom)
      (TauCeti.TriangleGroup.equivIcosahedral (TauCeti.TriangleGroup.x 2 3 5)) ≠ 1 := by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply, TauCeti.TriangleGroup.swapXY_x, map_inv,
      TauCeti.TriangleGroup.swapXZ_y, inv_inv, rep, triangleRepOfPow_y]
    exact rotV_mul_rotF_ne_one_of_two_ne h2 x y
  have hinj_comp : Function.Injective (rep.comp e.toMonoidHom) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hsimple.eq_bot_or_eq_top_of_normal (rep.comp e.toMonoidHom).ker with hbot | htop
    · exact hbot
    · exact False.elim (hne (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top _)))
  have hinj : Function.Injective rep := fun a b hab ↦ e.symm.injective <| hinj_comp <| by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    exact hab
  exact (((MonoidHom.ofInjective hinj).trans
    (MulEquiv.subgroupCongr (range_triangleRepOfPow hv hf))).symm.trans
      (TauCeti.TriangleGroup.swapXZ 5 2 3)).trans
        ((TauCeti.TriangleGroup.swapXY 3 2 5).trans TauCeti.TriangleGroup.equivIcosahedral)

private noncomputable def dodecahedronAltFiveOfField {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    polyhedronGroup K ((1 - s) / 4) (-s / 5) ≃* alternatingGroup (Fin 5) := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hv : rotV K ((1 - s) / 4) (-s / 5) ^ 3 = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, val_rotV, Units.val_one]
    exact mat_pow_three_of_charpoly_one (charpoly_rotVMat K _ _)
      (by field_simp [h4, h5]; linear_combination hs)
  have hf : rotF K ((1 - s) / 4) ^ 5 = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, val_rotF, Units.val_one]
    exact mat_pow_five_of_charpoly_gold (charpoly_rotFMat K _)
      (by field_simp [h4]; linear_combination 4 * hs)
  exact altFiveEquivOfPow35 h2 hv hf

private noncomputable def icosahedronAltFiveOfField {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    polyhedronGroup K (1 / 2) (-s / 3) ≃* alternatingGroup (Fin 5) := by
  have hv : rotV K (1 / 2) (-s / 3) ^ 5 = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, val_rotV, Units.val_one]
    exact mat_pow_five_of_charpoly_gold (charpoly_rotVMat K _ _)
      (by field_simp [h2, h3]; linear_combination 9 * hs)
  have hf : rotF K (1 / 2) ^ 3 = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, val_rotF, Units.val_one]
    exact mat_pow_three_of_charpoly_one (charpoly_rotFMat K _) (by field_simp [h2])
  exact altFiveEquivOfPow53 h2 hv hf

private theorem zmod_five_eq_three_of_two_mul (a : ZMod 5) (h : (2 : ZMod 5) * a = 1) :
    a = 3 := by
  have h32 : (3 : ZMod 5) * 2 = 1 := by decide
  calc a = 1 * a := (one_mul a).symm
    _ = ((3 : ZMod 5) * 2) * a := by rw [h32]
    _ = 3 * (2 * a) := mul_assoc 3 2 a
    _ = 3 * 1 := by rw [h]
    _ = 3 := mul_one 3

private theorem zmod_five_eq_zero_of_neg_three_mul_sq (b : ZMod 5)
    (h : (-3 * b) ^ 2 = (5 : ZMod 5)) : b = 0 := by
  rw [← ZMod.natCast_zmod_val b] at h ⊢
  have hlt : b.val < 5 := b.val_lt
  interval_cases b.val <;> revert h <;> decide

/-- Canonical specialization ring homomorphism `polyhedronCosineSubring 5 3 →+* ZMod 5` for the
icosahedron at $p = 5$ (sending $\cos\theta_3 \mapsto 3$ and $\cos\gamma_{5, 3} \mapsto 0$). -/
noncomputable def icosahedronCosineHomZModFive : polyhedronCosineSubring 5 3 →+* ZMod 5 :=
  Classical.choice <| (nonempty_icosahedronCosineSubring_ringHom_iff (ZMod 5)).mpr
    ⟨isUnit_left_of_mul_eq_one (by decide : (2 : ZMod 5) * 3 = 1),
     isUnit_left_of_mul_eq_one (by decide : (3 : ZMod 5) * 2 = 1),
     0, by decide⟩

/-- Explicit evaluation of `icosahedronCosineHomZModFive` on the two cosine generators:
$\cos\theta_3 \mapsto 3$ and $\cos\gamma_{5, 3} \mapsto 0$ in `ZMod 5`. -/
theorem icosahedronCosineHomZModFive_eval :
    icosahedronCosineHomZModFive (cosineSubringTheta 5 3) = 3 ∧
      icosahedronCosineHomZModFive (cosineSubringGamma 5 3) = 0 := by
  have hθ : (2 : ZMod 5) * icosahedronCosineHomZModFive (cosineSubringTheta 5 3) = 1 := by
    have := congrArg icosahedronCosineHomZModFive icosahedronCosineSubring_two_mul_inv
    rwa [map_mul, map_ofNat, map_one] at this
  have hγ : (-3 * icosahedronCosineHomZModFive (cosineSubringGamma 5 3)) ^ 2 = (5 : ZMod 5) := by
    have := congrArg icosahedronCosineHomZModFive icosahedronCosineSubring_sqrtFive_sq
    rwa [map_pow, map_mul, map_neg, map_ofNat, map_ofNat] at this
  exact ⟨zmod_five_eq_three_of_two_mul _ hθ, zmod_five_eq_zero_of_neg_three_mul_sq _ hγ⟩

/-- Specializing the icosahedron cosine subring at $p = 5$ into
$\mathrm{GL}_3(\mathbb{Z}/5\mathbb{Z})$ produces a group isomorphic to
`alternatingGroup (Fin 5)`. -/
noncomputable def icosahedronSubringZModFiveEquiv :
    polyhedronGroup (ZMod 5)
        (icosahedronCosineHomZModFive (cosineSubringTheta 5 3))
        (icosahedronCosineHomZModFive (cosineSubringGamma 5 3)) ≃*
      alternatingGroup (Fin 5) := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h3 : (3 : ZMod 5) ≠ 0 := by decide
  have h32 : (3 : ZMod 5) * 2 = 1 := by decide
  have hs0 : (0 : ZMod 5) ^ 2 = 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hhalf : (3 : ZMod 5) = 1 / 2 := (eq_div_iff h2).mpr h32
  have heq : polyhedronGroup (ZMod 5)
      (icosahedronCosineHomZModFive (cosineSubringTheta 5 3))
      (icosahedronCosineHomZModFive (cosineSubringGamma 5 3)) =
    polyhedronGroup (ZMod 5) (1 / 2) (-(0 : ZMod 5) / 3) := by
    rw [icosahedronCosineHomZModFive_eval.1, icosahedronCosineHomZModFive_eval.2, hhalf]
    simp
  exact (MulEquiv.subgroupCongr heq).trans (icosahedronAltFiveOfField h2 h3 hs0)

/-- Scoped primality witness for $p = 3$ supporting $\mathbb{F}_9$ specializations. -/
scoped instance errataInstFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Scoped witness that $5 \equiv 2 \pmod{3}$ is a quadratic nonresidue in `ZMod 3`, endowing
`QuadraticAlgebra (ZMod 3) 5 0` with its field structure as $\mathbb{F}_9$. -/
scoped instance errataInstFactNotIsSquareFiveZModThree : Fact (¬ IsSquare (5 : ZMod 3)) :=
  ⟨by
    rintro ⟨x, hx⟩
    rw [← ZMod.natCast_zmod_val x] at hx
    have hlt : x.val < 3 := x.val_lt
    interval_cases x.val <;> revert hx <;> decide⟩

/-- For any nonzero modulus $p$, `QuadraticAlgebra (ZMod p) 5 0` is finite of cardinality $p^2$. -/
theorem natCard_quadraticAlgebra_zmod_five (p : ℕ) [NeZero p] :
    Finite (QuadraticAlgebra (ZMod p) 5 0) ∧
      Nat.card (QuadraticAlgebra (ZMod p) 5 0) = p ^ 2 := by
  refine ⟨Finite.of_equiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd 5 0).symm, ?_⟩
  rw [Nat.card_congr (QuadraticAlgebra.equivProd 5 0), Nat.card_prod, Nat.card_zmod, sq]

/-- Canonical specialization ring homomorphism from the dodecahedron cosine subring
`polyhedronCosineSubring 3 5` into
$\mathbb{F}_9 = \mathrm{QuadraticAlgebra}\,(\mathbb{Z}/3\mathbb{Z})\,5\,0$, demonstrating that the
dodecahedron cosines are well-defined in characteristic $3$. -/
noncomputable def dodecahedronCosineHomF9 :
    polyhedronCosineSubring 3 5 →+* QuadraticAlgebra (ZMod 3) 5 0 :=
  Classical.choice <| (nonempty_dodecahedronCosineSubring_ringHom_iff _).mpr
    ⟨isUnit_iff_ne_zero.mpr fun h ↦ by
       have hre := congrArg QuadraticAlgebra.re h; revert hre; decide,
     isUnit_iff_ne_zero.mpr fun h ↦ by
       have hre := congrArg QuadraticAlgebra.re h; revert hre; decide,
     QuadraticAlgebra.omega, omega_sq_eq_five (ZMod 3)⟩

/-- Over $\mathbb{F}_9 = \mathrm{QuadraticAlgebra}\,(\mathbb{Z}/3\mathbb{Z})\,5\,0$, the
dodecahedron retains its full automorphism group `alternatingGroup (Fin 5)`. -/
noncomputable def dodecahedronSubringF9Equiv :
    polyhedronGroup (QuadraticAlgebra (ZMod 3) 5 0)
        ((1 - QuadraticAlgebra.omega) / 4) (-QuadraticAlgebra.omega / 5) ≃*
      alternatingGroup (Fin 5) :=
  dodecahedronAltFiveOfField
    (fun h ↦ by have hre := congrArg QuadraticAlgebra.re h; revert hre; decide)
    (fun h ↦ by have hre := congrArg QuadraticAlgebra.re h; revert hre; decide)
    (omega_sq_eq_five (ZMod 3))

private theorem isSquare_zmod_five_natCast_iff {r : ℕ} (hr : r < 5) :
    IsSquare ((r : ℕ) : ZMod 5) ↔ r = 0 ∨ r = 1 ∨ r = 4 := by
  interval_cases r
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, by decide⟩⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨1, by decide⟩⟩
  · refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ by omega⟩
    exfalso
    rw [← ZMod.natCast_zmod_val x] at hx
    have hlt : x.val < 5 := x.val_lt
    interval_cases x.val <;> revert hx <;> decide
  · refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ by omega⟩
    exfalso
    rw [← ZMod.natCast_zmod_val x] at hx
    have hlt : x.val < 5 := x.val_lt
    interval_cases x.val <;> revert hx <;> decide
  · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨2, by decide⟩⟩

/-- **Quadratic-reciprocity characterization of $\sqrt{5} \in \mathbb{Z}/p\mathbb{Z}$**: for any
prime $p$, $5$ is a square in `ZMod p` if and only if $p = 2$, $p = 5$, $p \equiv 1 \pmod{5}$, or
$p \equiv 4 \pmod{5}$. -/
theorem isSquare_five_zmod_iff (p : ℕ) [Fact p.Prime] :
    IsSquare (5 : ZMod p) ↔ p = 2 ∨ p = 5 ∨ p % 5 = 1 ∨ p % 5 = 4 := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨1, ?_⟩⟩
    rw [mul_one]
    exact (ZMod.natCast_eq_natCast_iff' 5 1 2).mpr rfl
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h5cast : (5 : ZMod p) = ((5 : ℕ) : ZMod p) := by norm_num
    rw [h5cast, ← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) rfl hp2]
    have hcast : (p : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := by
      rw [ZMod.natCast_eq_natCast_iff']; simp
    rw [hcast, isSquare_zmod_five_natCast_iff (Nat.mod_lt p (by decide))]
    constructor
    · rintro (h0 | h1 | h4)
      · have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases Nat.Prime.eq_one_or_self_of_dvd Fact.out 5 hdvd with h51 | h5p
        · omega
        · exact Or.inr (Or.inl h5p.symm)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h4))
    · rintro (rfl | rfl | h1 | h4)
      · exact False.elim (hp2 rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h4)

private theorem isUnit_natCast_zmod_prime_iff {p q : ℕ} [Fact p.Prime] (hq : q.Prime) :
    IsUnit ((q : ℕ) : ZMod p) ↔ p ≠ q := by
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro hndvd rfl; exact hndvd dvd_rfl
  · intro hpq hdvd
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | rfl
    · exact Nat.not_prime_one (h1 ▸ Fact.out)
    · exact hpq rfl

/-- **Exact prime-field ($\mathbb{Z}/p\mathbb{Z}$) specialization criterion for the dodecahedron**:
for a prime $p$, a ring homomorphism `polyhedronCosineSubring 3 5 →+* ZMod p` exists if and only if
$p \ne 2$, $p \ne 5$, and $p \equiv 1 \text{ or } 4 \pmod{5}$. -/
theorem nonempty_dodecahedronCosineSubring_zmod_iff (p : ℕ) [Fact p.Prime] :
    Nonempty (polyhedronCosineSubring 3 5 →+* ZMod p) ↔
      p ≠ 2 ∧ p ≠ 5 ∧ (p % 5 = 1 ∨ p % 5 = 4) := by
  rw [nonempty_dodecahedronCosineSubring_ringHom_iff]
  have h2 := isUnit_natCast_zmod_prime_iff (p := p) Nat.prime_two
  have h5 := isUnit_natCast_zmod_prime_iff (p := p) (by decide : Nat.Prime 5)
  have hsq : (∃ s : ZMod p, s ^ 2 = 5) ↔ IsSquare (5 : ZMod p) :=
    ⟨fun ⟨s, hs⟩ ↦ ⟨s, by rw [← sq, hs]⟩, fun ⟨s, hs⟩ ↦ ⟨s, by rw [sq, ← hs]⟩⟩
  simp only [Nat.cast_ofNat] at h2 h5
  rw [h2, h5, hsq, isSquare_five_zmod_iff]
  tauto

/-- **Exact prime-field ($\mathbb{Z}/p\mathbb{Z}$) specialization criterion for the icosahedron**:
for a prime $p$, a ring homomorphism `polyhedronCosineSubring 5 3 →+* ZMod p` exists if and only if
$p \ne 2$, $p \ne 3$, and ($p = 5$ or $p \equiv 1 \text{ or } 4 \pmod{5}$). -/
theorem nonempty_icosahedronCosineSubring_zmod_iff (p : ℕ) [Fact p.Prime] :
    Nonempty (polyhedronCosineSubring 5 3 →+* ZMod p) ↔
      p ≠ 2 ∧ p ≠ 3 ∧ (p = 5 ∨ p % 5 = 1 ∨ p % 5 = 4) := by
  rw [nonempty_icosahedronCosineSubring_ringHom_iff]
  have h2 := isUnit_natCast_zmod_prime_iff (p := p) Nat.prime_two
  have h3 := isUnit_natCast_zmod_prime_iff (p := p) Nat.prime_three
  have hsq : (∃ s : ZMod p, s ^ 2 = 5) ↔ IsSquare (5 : ZMod p) :=
    ⟨fun ⟨s, hs⟩ ↦ ⟨s, by rw [← sq, hs]⟩, fun ⟨s, hs⟩ ↦ ⟨s, by rw [sq, ← hs]⟩⟩
  simp only [Nat.cast_ofNat] at h2 h3
  rw [h2, h3, hsq, isSquare_five_zmod_iff]
  tauto

/-- Concrete prime $p = 7 \notin \{2, 3, 5\}$ ($7 \equiv 2 \pmod{5}$): neither the dodecahedron nor
the icosahedron cosine subring admits a homomorphism into the prime field `ZMod 7`. -/
theorem isEmpty_dodecahedronCosineSubring_zmod_seven :
    IsEmpty (polyhedronCosineSubring 3 5 →+* ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← not_nonempty_iff, nonempty_dodecahedronCosineSubring_zmod_iff]
  omega

/-- Concrete prime $p = 7 \notin \{2, 3, 5\}$: `polyhedronCosineSubring 5 3 →+* ZMod 7` is empty. -/
theorem isEmpty_icosahedronCosineSubring_zmod_seven :
    IsEmpty (polyhedronCosineSubring 5 3 →+* ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← not_nonempty_iff, nonempty_icosahedronCosineSubring_zmod_iff]
  omega

private theorem quadExt_natCast_ne_zero (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) :
    ((q : ℕ) : QuadraticAlgebra (ZMod p) 5 0) ≠ 0 := fun h ↦ by
  have hre : ((q : ℕ) : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  exact (isUnit_natCast_zmod_prime_iff hq).mpr hpq |>.ne_zero hre

/-- **Quadratic-extension ($\mathbb{F}_{p^2}$) specialization of the dodecahedron**: for every prime
$p \notin \{2, 5\}$ at which $5$ is a quadratic nonresidue modulo $p$ ($p \equiv 2, 3 \pmod{5}$),
`QuadraticAlgebra (ZMod p) 5 0` is a field of order $p^2$ over which the dodecahedron specializes to
`alternatingGroup (Fin 5)`. -/
noncomputable def dodecahedronQuadExtGroupEquiv (p : ℕ) [Fact p.Prime]
    [Fact (¬ IsSquare (5 : ZMod p))] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    polyhedronGroup (QuadraticAlgebra (ZMod p) 5 0)
        ((1 - QuadraticAlgebra.omega) / 4) (-QuadraticAlgebra.omega / 5) ≃*
      alternatingGroup (Fin 5) :=
  dodecahedronAltFiveOfField
    (by simpa using quadExt_natCast_ne_zero p 2 Nat.prime_two hp2)
    (by simpa using quadExt_natCast_ne_zero p 5 (by decide) hp5)
    (omega_sq_eq_five (ZMod p))

/-- **Quadratic-extension ($\mathbb{F}_{p^2}$) specialization of the icosahedron**: for every prime
$p \notin \{2, 3\}$ at which $5$ is a quadratic nonresidue modulo $p$ ($p \equiv 2, 3 \pmod{5}$),
`QuadraticAlgebra (ZMod p) 5 0` is a field of order $p^2$ over which the icosahedron specializes to
`alternatingGroup (Fin 5)`. -/
noncomputable def icosahedronQuadExtGroupEquiv (p : ℕ) [Fact p.Prime]
    [Fact (¬ IsSquare (5 : ZMod p))] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    polyhedronGroup (QuadraticAlgebra (ZMod p) 5 0)
        (1 / 2) (-QuadraticAlgebra.omega / 3) ≃*
      alternatingGroup (Fin 5) :=
  icosahedronAltFiveOfField
    (by simpa using quadExt_natCast_ne_zero p 2 Nat.prime_two hp2)
    (by simpa using quadExt_natCast_ne_zero p 3 Nat.prime_three hp3)
    (omega_sq_eq_five (ZMod p))

/-- For every prime $p \notin \{2, 5\}$ with `¬ IsSquare (5 : ZMod p)`, the dodecahedron cosine
subring admits a specialization homomorphism into `QuadraticAlgebra (ZMod p) 5 0`. -/
theorem nonempty_dodecahedronCosineSubring_quadExt (p : ℕ) [Fact p.Prime]
    [Fact (¬ IsSquare (5 : ZMod p))] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Nonempty (polyhedronCosineSubring 3 5 →+* QuadraticAlgebra (ZMod p) 5 0) :=
  (nonempty_dodecahedronCosineSubring_ringHom_iff _).mpr
    ⟨isUnit_iff_ne_zero.mpr (by simpa using quadExt_natCast_ne_zero p 2 Nat.prime_two hp2),
     isUnit_iff_ne_zero.mpr (by simpa using quadExt_natCast_ne_zero p 5 (by decide) hp5),
     QuadraticAlgebra.omega, omega_sq_eq_five (ZMod p)⟩

/-- For every prime $p \notin \{2, 3\}$ with `¬ IsSquare (5 : ZMod p)`, the icosahedron cosine
subring admits a specialization homomorphism into `QuadraticAlgebra (ZMod p) 5 0`. -/
theorem nonempty_icosahedronCosineSubring_quadExt (p : ℕ) [Fact p.Prime]
    [Fact (¬ IsSquare (5 : ZMod p))] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Nonempty (polyhedronCosineSubring 5 3 →+* QuadraticAlgebra (ZMod p) 5 0) :=
  (nonempty_icosahedronCosineSubring_ringHom_iff _).mpr
    ⟨isUnit_iff_ne_zero.mpr (by simpa using quadExt_natCast_ne_zero p 2 Nat.prime_two hp2),
     isUnit_iff_ne_zero.mpr (by simpa using quadExt_natCast_ne_zero p 3 Nat.prime_three hp3),
     QuadraticAlgebra.omega, omega_sq_eq_five (ZMod p)⟩

/-- Scoped primality witness for $p = 7$ supporting $\mathbb{F}_{49}$ specializations. -/
scoped instance errataInstFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Scoped witness that $5$ is a quadratic nonresidue in `ZMod 7`, endowing
`QuadraticAlgebra (ZMod 7) 5 0` with its field structure as $\mathbb{F}_{49}$. -/
scoped instance errataInstFactNotIsSquareFiveZModSeven : Fact (¬ IsSquare (5 : ZMod 7)) :=
  ⟨by
    rintro ⟨x, hx⟩
    rw [← ZMod.natCast_zmod_val x] at hx
    have hlt : x.val < 7 := x.val_lt
    interval_cases x.val <;> revert hx <;> decide⟩

/-- Concrete specialization of the dodecahedron at $p = 7$ over $\mathbb{F}_{49}$, instantiating
`dodecahedronQuadExtGroupEquiv`. -/
noncomputable def dodecahedronSubringF49Equiv :
    polyhedronGroup (QuadraticAlgebra (ZMod 7) 5 0)
        ((1 - QuadraticAlgebra.omega) / 4) (-QuadraticAlgebra.omega / 5) ≃*
      alternatingGroup (Fin 5) :=
  dodecahedronQuadExtGroupEquiv 7 (by decide) (by decide)

/-- Concrete specialization of the icosahedron at $p = 7$ over $\mathbb{F}_{49}$, instantiating
`icosahedronQuadExtGroupEquiv`. -/
noncomputable def icosahedronSubringF49Equiv :
    polyhedronGroup (QuadraticAlgebra (ZMod 7) 5 0)
        (1 / 2) (-QuadraticAlgebra.omega / 3) ≃*
      alternatingGroup (Fin 5) :=
  icosahedronQuadExtGroupEquiv 7 (by decide) (by decide)

end QuadraticExtensionsAndAutomorphisms

/-! ### 4. Marked Generator Orders Distinguishing $(3, 5)$ and $(5, 3)$ -/

section DualPlatonicGeneratorOrders

/-- In $G_{3, 5}$ (dodecahedron), the marked vertex rotation `quotRhoV 3 5` has exact order $3$. -/
@[simp, grind =] theorem orderOf_quotRhoV_three_five : orderOf (quotRhoV 3 5) = 3 := by
  rw [← (regularPolyhedronQuotientEquivTriangle 3 5).orderOf_eq,
    regularPolyhedronQuotientEquivTriangle_quotRhoV, TauCeti.TriangleGroup.orderOf_x]
  decide

/-- In $G_{3, 5}$ (dodecahedron), the marked face rotation `quotRhoF 3 5` has exact order $5$. -/
@[simp, grind =] theorem orderOf_quotRhoF_three_five : orderOf (quotRhoF 3 5) = 5 := by
  rw [← (regularPolyhedronQuotientEquivTriangle 3 5).orderOf_eq,
    regularPolyhedronQuotientEquivTriangle_quotRhoF, TauCeti.TriangleGroup.orderOf_z]
  decide

/-- In $G_{5, 3}$ (icosahedron), the marked vertex rotation `quotRhoV 5 3` has exact order $5$. -/
@[simp, grind =] theorem orderOf_quotRhoV_five_three : orderOf (quotRhoV 5 3) = 5 := by
  rw [← (regularPolyhedronQuotientEquivTriangle 5 3).orderOf_eq,
    regularPolyhedronQuotientEquivTriangle_quotRhoV, TauCeti.TriangleGroup.orderOf_x]
  decide

/-- In $G_{5, 3}$ (icosahedron), the marked face rotation `quotRhoF 5 3` has exact order $3$. -/
@[simp, grind =] theorem orderOf_quotRhoF_five_three : orderOf (quotRhoF 5 3) = 3 := by
  rw [← (regularPolyhedronQuotientEquivTriangle 5 3).orderOf_eq,
    regularPolyhedronQuotientEquivTriangle_quotRhoF, TauCeti.TriangleGroup.orderOf_z]
  decide

/-- The marked vertex-face order pairs $(\mathrm{ord}(\overline{\rho}_v),
\mathrm{ord}(\overline{\rho}_f))$ of the icosahedron $G_{5, 3}$ and dodecahedron $G_{3, 5}$ are
$(5, 3) \ne (3, 5)$. -/
theorem icosahedron_quotRho_orders_ne_dodecahedron :
    (orderOf (quotRhoV 5 3), orderOf (quotRhoF 5 3)) ≠
      (orderOf (quotRhoV 3 5), orderOf (quotRhoF 3 5)) := by
  rw [orderOf_quotRhoV_five_three, orderOf_quotRhoF_five_three,
    orderOf_quotRhoV_three_five, orderOf_quotRhoF_three_five]
  decide

/-- Over $\mathbb{R}$, the angle-cosine pairs $(\cos\theta_3, \cos\gamma_{5, 3})$ of the icosahedron
and $(\cos\theta_5, \cos\gamma_{3, 5})$ of the dodecahedron are distinct. -/
theorem icosahedron_realCos_ne_dodecahedron :
    (realCosTheta 3, realCosGamma 5 3) ≠ (realCosTheta 5, realCosGamma 3 5) := fun h ↦ by
  have h1 : realCosTheta 3 = realCosTheta 5 := congrArg Prod.fst h
  rw [errata_realCosTheta_three, errata_realCosTheta_five] at h1
  have hs5_neg : Real.sqrt 5 = -1 := by linarith
  linarith [Real.sqrt_nonneg 5]

end DualPlatonicGeneratorOrders

end Papers.arxiv_2304_03345

end
