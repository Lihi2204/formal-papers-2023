module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri,
   "Representation and Embedding of Pseudo MV-algebras with Square Roots II. Closures",
   arXiv:2306.06114, https://arxiv.org/abs/2306.06114. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
public import PaperLib.Algebra.Order.ConvexLatticeSubgroup
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Algebra.Order.RepresentableLatticeGroup
public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Divisibility
public import PaperLib.Algebra.PseudoMVAlgebra.Hom
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Defs
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Quotient
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Perfect
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.UnitInterval
public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import PaperLib.GroupTheory.Nilpotent.MalcevOrder
public import PaperLib.GroupTheory.Torsion.ReducedUlm
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Papers.arxiv_2306_06114.RDGEmbedding
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.Algebra.Order.LatticeGroup.Basic
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Normal
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime
import PaperLib.Algebra.PseudoMVAlgebra.PartialAdd
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection

/-!
# Examples of $\mathcal{RDG}$ $\ell$-Groups, Infinitesimal Ideals, and Minimal Dyadic Hulls

This module formalizes the concrete $\mathcal{RDG}$ examples and minimal non-commutative dyadic
hull construction in Section 5.2 of `main.tex` (`arXiv:2306.06114`):
- Dyadic rationals `dyadicRat : Subring ℚ` and the lexicographically bi-ordered $3$-tuple
  Heisenberg groups `Additive (TauCeti.HeisenbergGroup R)` for $R \in \{\mathbb{Z}, \mathbb{D},
  \mathbb{Q}, \mathbb{R}\}$ together with `HeisenbergLex4` and `HeisenbergLex4Q` (Example
  `\label{div001}`(i)–(ii)).
- Closure of $\mathcal{RDG}$ under lexicographic extension by abelian linearly ordered groups,
  subgroups of $\mathbb{R}$, and Mal'cev's embedding of locally nilpotent linearly ordered groups
  (Example `\label{div001}`(iii)–(iv)).
- The unique maximal proper convex $\ell$-subgroup (and $\ell$-ideal) `infinitesimalLatticeIdeal`
  and corresponding maximal normal ideal `infinitesimalIdeal` of a linearly ordered pseudo
  MV-algebra, together with strict square root embedding of strongly $(H, u)$-perfect algebras with
  `K ∈ \mathcal{RDG}` (Remark `\label{div2}`).
- The minimal $2$-divisible non-commutative dyadic Heisenberg subgroup `heisenbergLex4D` of
  `HeisenbergLex4Q` containing `HeisenbergLex4` (Example 5.12).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.06114`), Section 5.2:
- Example `\label{div001}` (`main.tex:208-227`): `heisenbergLexLinearOrder`, `heisenbergUnit`,
  `isStrongOrderUnit_heisenbergUnit`, `heisenbergGroupMapHom`, `not_isTwoDivisible_heisenbergInt`,
  `isTwoDivisible_heisenbergDyadic`, `instIsDivisibleHeisenbergGroupField`,
  `isRDG_heisenbergInt`, `isRDG_heisenbergDyadic`, `isRDG_heisenbergRat`, `isRDG_heisenbergReal`,
  `exists_nsmul_eq_heisenbergLex4Q`, `isStrongOrderUnit_heisenbergLex4Q_unit`,
  `isRDG_heisenbergLex4`, `isRDG_heisenbergLex4Q`, `IsRDG.lexLatticeProd`,
  `isRDG_addSubgroup_real_lex_heisenberg`, `isRDG_of_linearOrder_isLocallyNilpotent`,
  `isRDG_lexLatticeProd_of_linearOrder_isLocallyNilpotent`.
- Remark `\label{div2}` (`main.tex:229-234`): `infinitesimalLatticeIdeal`,
  `isLatticeIdeal_infinitesimalLatticeIdeal`, `infinitesimalLatticeIdeal_ne_top`,
  `le_infinitesimalLatticeIdeal_of_ne_top`, `infinitesimalIdeal`,
  `isNormal_infinitesimalIdeal`, `isMaximal_infinitesimalIdeal`,
  `exists_pseudoMVHom_injective_real_quotient_infinitesimalIdeal`,
  `exists_hasStrictSquareRoot_of_isStronglyPerfect_of_isRDG`.
- Example 5.12 (`main.tex:458-463`): `dyadicRat`, `heisenbergLex4D`,
  `isTwoDivisible_heisenbergLex4D`, `heisenbergLex4ToD_injective`, `heisenbergLex4UnitalToD`,
  `unitInterval_heisenbergLex4_example512`, `isNDivisible_two_unitInterval_heisenbergLex4D`,
  `hasStrictSquareRoot_unitInterval_heisenbergLex4D`,
  `heisenbergLex4D_le_of_isTwoDivisible_of_range_le`,
  `eq_top_of_isNDivisible_two_unitInterval_heisenbergLex4D`.

## Formalization Notes

In Example `\label{div001}`(i) (`main.tex:214`), the paper describes
$G_2 = \mathbb{D} \lex \mathbb{D} \lex \mathbb{D}$ as a "linearly ordered divisible $\ell$-group".
In fact $G_2$ is linearly ordered and $2$-divisible (`isTwoDivisible_heisenbergDyadic`), which
suffices for $G_1 \in \mathcal{RDG}$, but $G_2$ is not $n$-divisible (for instance no element
satisfies $3x = (1,0,0)$; see `heisenbergDyadic_not_divisible_counterexample` in
`ErrataCounterexamples.lean`). By contrast, $G_3 = H_3(\mathbb{Q})$ and $G_4 = H_3(\mathbb{R})$ are
genuinely divisible (`instIsDivisibleHeisenbergGroupField`).
-/

public section

open PseudoMVAlgebra UnitIntervalPseudoMV

universe u v

namespace Papers.arxiv_2306_06114

section DyadicRationals

/-- The subring $\mathbb{D} = \{m / 2^k \mid m \in \mathbb{Z}, k \in \mathbb{N}\}$ of dyadic
rational numbers inside `ℚ`. -/
@[expose] def dyadicRat : Subring ℚ where
  carrier := {q : ℚ | ∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / (2 : ℚ) ^ k}
  zero_mem' := ⟨0, 0, by norm_num⟩
  one_mem' := ⟨1, 0, by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨m₁, k₁, rfl⟩ ⟨m₂, k₂, rfl⟩
    refine ⟨m₁ * 2 ^ k₂ + m₂ * 2 ^ k₁, k₁ + k₂, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  neg_mem' := by
    rintro _ ⟨m, k, rfl⟩
    refine ⟨-m, k, ?_⟩
    push_cast
    ring
  mul_mem' := by
    rintro _ _ ⟨m₁, k₁, rfl⟩ ⟨m₂, k₂, rfl⟩
    refine ⟨m₁ * m₂, k₁ + k₂, ?_⟩
    push_cast
    rw [pow_add]
    ring

/-- Membership characterization for `dyadicRat`. -/
@[simp, grind =]
theorem mem_dyadicRat {q : ℚ} :
    q ∈ dyadicRat ↔ ∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / (2 : ℚ) ^ k :=
  Iff.rfl

/-- Carrier set of `dyadicRat`. -/
lemma dyadicRat_def :
    (dyadicRat : Set ℚ) = {q : ℚ | ∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / (2 : ℚ) ^ k} :=
  rfl

/-- Every integer cast belongs to `dyadicRat`. -/
theorem intCast_mem_dyadicRat (m : ℤ) : (m : ℚ) ∈ dyadicRat :=
  ⟨m, 0, by norm_num⟩

/-- Half of any element of `dyadicRat` belongs to `dyadicRat`. -/
theorem half_mem_dyadicRat {q : ℚ} (hq : q ∈ dyadicRat) : q / 2 ∈ dyadicRat := by
  obtain ⟨m, k, rfl⟩ := mem_dyadicRat.mp hq
  refine ⟨m, k + 1, ?_⟩
  rw [pow_succ]
  ring

/-- `dyadicRat` as a linearly ordered additive abelian group is $2$-divisible. -/
theorem isTwoDivisible_dyadicRat : IsTwoDivisible dyadicRat := fun q ↦
  ⟨⟨q.1 / 2, half_mem_dyadicRat q.2⟩, Subtype.ext <| by
    change 2 • (q.1 / 2) = q.1
    rw [nsmul_eq_mul]
    ring⟩

/-- Every element of `dyadicRat` becomes an integer after multiplication by some power of `2`. -/
theorem exists_pow_two_nsmul_eq_intCast_of_mem_dyadicRat {q : ℚ} (hq : q ∈ dyadicRat) :
    ∃ (n : ℕ) (m : ℤ), (2 ^ n) • q = (m : ℚ) := by
  obtain ⟨m, k, rfl⟩ := mem_dyadicRat.mp hq
  refine ⟨k, m, ?_⟩
  rw [nsmul_eq_mul]
  push_cast
  have h2k : ((2 : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp

/-- Any subgroup `H : AddSubgroup ℚ` that is closed under halving and contains `1` contains
`dyadicRat.toAddSubgroup`. -/
theorem dyadicRat_le_of_halving {H : AddSubgroup ℚ} (h1 : (1 : ℚ) ∈ H)
    (hhalf : ∀ q ∈ H, q / 2 ∈ H) : dyadicRat.toAddSubgroup ≤ H := by
  rintro q hq
  obtain ⟨m, k, rfl⟩ := mem_dyadicRat.mp hq
  have hpow : ∀ n : ℕ, (1 : ℚ) / (2 : ℚ) ^ n ∈ H := fun n ↦ by
    induction n with
    | zero => simpa using h1
    | succ j ih =>
      rw [pow_succ, show (1 : ℚ) / ((2 : ℚ) ^ j * 2) = ((1 : ℚ) / (2 : ℚ) ^ j) / 2 by ring]
      exact hhalf _ ih
  rw [div_eq_mul_one_div, ← zsmul_eq_mul]
  exact H.zsmul_mem (hpow k) m

end DyadicRationals

section ExampleDiv001

/-- Lexicographic linear order on `Additive (TauCeti.HeisenbergGroup R)` pulled back along
`TauCeti.HeisenbergGroup.toLexTriple`. -/
@[instance_reducible]
noncomputable def heisenbergLexLinearOrder (R : Type*) [LinearOrder R] :
    LinearOrder (Additive (TauCeti.HeisenbergGroup R)) :=
  LinearOrder.lift'
    (fun p : Additive (TauCeti.HeisenbergGroup R) ↦ TauCeti.HeisenbergGroup.toLexTriple p.toMul)
    (TauCeti.HeisenbergGroup.toLexTriple_injective.comp Additive.toMul.injective)

/-- Lexicographic order characterization on `Additive (TauCeti.HeisenbergGroup R)`. -/
theorem heisenbergLexLinearOrder_le_iff {R : Type*} [LinearOrder R]
    (p q : Additive (TauCeti.HeisenbergGroup R)) :
    @LE.le _ (heisenbergLexLinearOrder R).toLE p q ↔ p.toMul.x < q.toMul.x ∨
      (p.toMul.x = q.toMul.x ∧ (p.toMul.y < q.toMul.y ∨
        (p.toMul.y = q.toMul.y ∧ p.toMul.z ≤ q.toMul.z))) := by
  change p.toMul.toLexTriple ≤ q.toMul.toLexTriple ↔ _
  simp only [TauCeti.HeisenbergGroup.toLexTriple_apply, Prod.Lex.toLex_le_toLex]

/-- Strict lexicographic order characterization on `Additive (TauCeti.HeisenbergGroup R)`. -/
theorem heisenbergLexLinearOrder_lt_iff {R : Type*} [LinearOrder R]
    (p q : Additive (TauCeti.HeisenbergGroup R)) :
    @LT.lt _ (heisenbergLexLinearOrder R).toLT p q ↔ p.toMul.x < q.toMul.x ∨
      (p.toMul.x = q.toMul.x ∧ (p.toMul.y < q.toMul.y ∨
        (p.toMul.y = q.toMul.y ∧ p.toMul.z < q.toMul.z))) := by
  change p.toMul.toLexTriple < q.toMul.toLexTriple ↔ _
  simp only [TauCeti.HeisenbergGroup.toLexTriple_apply, Prod.Lex.toLex_lt_toLex]

/-- Left translation monotonicity of `heisenbergLexLinearOrder`. -/
theorem heisenbergLexLinearOrder_addLeftMono (R : Type*) [Ring R] [LinearOrder R]
    [AddLeftMono R] [AddRightMono R] :
    @AddLeftMono (Additive (TauCeti.HeisenbergGroup R)) _ (heisenbergLexLinearOrder R).toLE := by
  let _ := heisenbergLexLinearOrder R
  refine ⟨fun c a b hab ↦ ?_⟩
  rw [heisenbergLexLinearOrder_le_iff] at hab ⊢
  simp only [toMul_add, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z]
  rcases hab with hx | ⟨hx, hy | ⟨hy, hz⟩⟩
  · exact Or.inl <| (add_le_add (le_refl c.toMul.x) hx.le).lt_of_ne fun h ↦
      hx.ne (add_left_cancel h)
  · refine Or.inr ⟨congrArg (c.toMul.x + ·) hx, Or.inl ?_⟩
    exact (add_le_add (le_refl c.toMul.y) hy.le).lt_of_ne fun h ↦ hy.ne (add_left_cancel h)
  · refine Or.inr ⟨congrArg (c.toMul.x + ·) hx, Or.inr ⟨congrArg (c.toMul.y + ·) hy, ?_⟩⟩
    rw [hy]
    exact add_le_add (add_le_add (le_refl c.toMul.z) hz) (le_refl (c.toMul.x * b.toMul.y))

/-- Right translation monotonicity of `heisenbergLexLinearOrder`. -/
theorem heisenbergLexLinearOrder_addRightMono (R : Type*) [Ring R] [LinearOrder R]
    [AddLeftMono R] [AddRightMono R] :
    @AddRightMono (Additive (TauCeti.HeisenbergGroup R)) _ (heisenbergLexLinearOrder R).toLE := by
  let _ := heisenbergLexLinearOrder R
  refine ⟨fun c a b hab ↦ ?_⟩
  rw [heisenbergLexLinearOrder_le_iff] at hab ⊢
  simp only [toMul_add, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z]
  rcases hab with hx | ⟨hx, hy | ⟨hy, hz⟩⟩
  · exact Or.inl <| (add_le_add hx.le (le_refl c.toMul.x)).lt_of_ne fun h ↦
      hx.ne (add_right_cancel h)
  · refine Or.inr ⟨congrArg (· + c.toMul.x) hx, Or.inl ?_⟩
    exact (add_le_add hy.le (le_refl c.toMul.y)).lt_of_ne fun h ↦ hy.ne (add_right_cancel h)
  · refine Or.inr ⟨congrArg (· + c.toMul.x) hx, Or.inr ⟨congrArg (· + c.toMul.y) hy, ?_⟩⟩
    rw [hx]
    exact add_le_add (add_le_add hz (le_refl c.toMul.z)) (le_refl (b.toMul.x * c.toMul.y))

/-- Local lexicographic linear order instance on `Additive (TauCeti.HeisenbergGroup R)`. -/
noncomputable local instance instLinearOrderAdditiveHeisenberg {R : Type*} [LinearOrder R] :
    LinearOrder (Additive (TauCeti.HeisenbergGroup R)) :=
  heisenbergLexLinearOrder R

local instance instAddLeftMonoAdditiveHeisenberg {R : Type*} [Ring R] [LinearOrder R]
    [AddLeftMono R] [AddRightMono R] :
    AddLeftMono (Additive (TauCeti.HeisenbergGroup R)) :=
  heisenbergLexLinearOrder_addLeftMono R

local instance instAddRightMonoAdditiveHeisenberg {R : Type*} [Ring R] [LinearOrder R]
    [AddLeftMono R] [AddRightMono R] :
    AddRightMono (Additive (TauCeti.HeisenbergGroup R)) :=
  heisenbergLexLinearOrder_addRightMono R

/-- Standard strong order unit `u = (1, 0, 0)` of `Additive (TauCeti.HeisenbergGroup R)`. -/
@[expose] def heisenbergUnit (R : Type*) [Ring R] : Additive (TauCeti.HeisenbergGroup R) :=
  Additive.ofMul ⟨1, 0, 0⟩

/-- First coordinate of `heisenbergUnit R`. -/
@[simp, grind =] lemma heisenbergUnit_toMul_x (R : Type*) [Ring R] :
    (heisenbergUnit R).toMul.x = 1 := rfl

/-- Second coordinate of `heisenbergUnit R`. -/
@[simp, grind =] lemma heisenbergUnit_toMul_y (R : Type*) [Ring R] :
    (heisenbergUnit R).toMul.y = 0 := rfl

/-- Third coordinate of `heisenbergUnit R`. -/
@[simp, grind =] lemma heisenbergUnit_toMul_z (R : Type*) [Ring R] :
    (heisenbergUnit R).toMul.z = 0 := rfl

/-- Nonnegativity of `heisenbergUnit R` when `(0 : R) < 1`. -/
theorem heisenbergUnit_nonneg {R : Type*} [Ring R] [LinearOrder R] (hpos : (0 : R) < 1) :
    (0 : Additive (TauCeti.HeisenbergGroup R)) ≤ heisenbergUnit R :=
  (heisenbergLexLinearOrder_le_iff _ _).mpr (Or.inl <| by
    simpa [TauCeti.HeisenbergGroup.one_x] using hpos)

/-- `(1 : dyadicRat)` is a strong order unit of `dyadicRat`. -/
theorem isStrongOrderUnit_one_dyadicRat : Order.IsStrongOrderUnit (1 : dyadicRat) :=
  (Order.isStrongOrderUnit_iff (u := (1 : dyadicRat))).mpr
    ⟨Subtype.coe_le_coe.mp (by change (0 : ℚ) ≤ 1; norm_num), fun q ↦
      let ⟨n, hn⟩ := exists_nat_ge |(q : ℚ)|
      ⟨n, Subtype.coe_le_coe.mp (by
        change |(q : ℚ)| ≤ ((n • (1 : dyadicRat) : dyadicRat) : ℚ)
        simpa [AddSubgroupClass.coe_nsmul, nsmul_eq_mul] using hn)⟩⟩

/-- `(1 : ℚ)` is a strong order unit of `ℚ`. -/
theorem isStrongOrderUnit_one_rat : Order.IsStrongOrderUnit (1 : ℚ) :=
  (Order.isStrongOrderUnit_iff (u := (1 : ℚ))).mpr
    ⟨zero_le_one, fun q ↦ let ⟨n, hn⟩ := exists_nat_ge |q|
      ⟨n, by simpa [nsmul_eq_mul] using hn⟩⟩

/-- `(1 : ℝ)` is a strong order unit of `ℝ`. -/
theorem isStrongOrderUnit_one_real : Order.IsStrongOrderUnit (1 : ℝ) :=
  (Order.isStrongOrderUnit_iff (u := (1 : ℝ))).mpr
    ⟨zero_le_one, fun x ↦ let ⟨n, hn⟩ := exists_nat_ge |x|
      ⟨n, by simpa [nsmul_eq_mul] using hn⟩⟩

/-- `heisenbergUnit R = (1, 0, 0)` is a strong order unit in `Additive (TauCeti.HeisenbergGroup R)`
whenever `(1 : R)` is a positive strong order unit of `R`. -/
theorem isStrongOrderUnit_heisenbergUnit {R : Type*} [Ring R] [LinearOrder R] [AddLeftMono R]
    [AddRightMono R] (h1 : Order.IsStrongOrderUnit (1 : R)) (hpos : (0 : R) < 1) :
    Order.IsStrongOrderUnit (heisenbergUnit R) := by
  have hn : ∀ k : ℕ, (k • heisenbergUnit R).toMul = ⟨k • (1 : R), 0, 0⟩ := fun k ↦ by
    change (k • Additive.ofMul (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup R)).toMul = _
    rw [toMul_nsmul, toMul_ofMul, TauCeti.HeisenbergGroup.pow_eq]
    simp
  rw [Order.isStrongOrderUnit_iff_neg_nsmul_le_and_le]
  refine ⟨heisenbergUnit_nonneg hpos, fun g ↦ ?_⟩
  obtain ⟨m, hm⟩ := h1.2 g.toMul.x
  have hstrict : |g.toMul.x| < (m + 1) • (1 : R) := by
    rw [succ_nsmul]
    have hle : m • (1 : R) ≤ m • (1 : R) + 1 := by
      simpa only [add_zero] using add_le_add (le_refl (m • (1 : R))) hpos.le
    exact lt_of_le_of_lt hm (hle.lt_of_ne fun h ↦
      hpos.ne (add_left_cancel ((add_zero (m • (1 : R))).trans h)))
  have hneg : -((m + 1) • (1 : R)) < g.toMul.x := by
    have hlo : -|g.toMul.x| ≤ g.toMul.x := neg_abs_le g.toMul.x
    have hle : -((m + 1) • (1 : R)) ≤ -|g.toMul.x| := by
      simpa [add_assoc] using add_le_add (le_refl (-((m + 1) • (1 : R))))
        (add_le_add hstrict.le (le_refl (-|g.toMul.x|)))
    have hlt : -((m + 1) • (1 : R)) < -|g.toMul.x| :=
      hle.lt_of_ne fun heq ↦ hstrict.ne (neg_inj.mp heq.symm)
    exact lt_of_lt_of_le hlt hlo
  have hpos' : g.toMul.x < (m + 1) • (1 : R) := lt_of_le_of_lt (le_abs_self _) hstrict
  refine ⟨m + 1, ?_, ?_⟩
  · rw [heisenbergLexLinearOrder_le_iff, toMul_neg, hn, TauCeti.HeisenbergGroup.inv_x]
    exact Or.inl hneg
  · rw [heisenbergLexLinearOrder_le_iff, hn]
    exact Or.inl hpos'

/-- `heisenbergUnit ℤ = (1, 0, 0)` is a strong order unit of $G_1 = H_3(\mathbb{Z})$. -/
theorem isStrongOrderUnit_heisenbergUnit_int : Order.IsStrongOrderUnit (heisenbergUnit ℤ) :=
  isStrongOrderUnit_heisenbergUnit Order.isStrongOrderUnit_one_int Int.zero_lt_one

/-- `heisenbergUnit dyadicRat` is a strong order unit of $G_2 = H_3(\mathbb{D})$. -/
theorem isStrongOrderUnit_heisenbergUnit_dyadic :
    Order.IsStrongOrderUnit (heisenbergUnit dyadicRat) :=
  isStrongOrderUnit_heisenbergUnit isStrongOrderUnit_one_dyadicRat
    (Subtype.coe_lt_coe.mp (by change (0 : ℚ) < 1; norm_num))

/-- `heisenbergUnit ℚ` is a strong order unit of $G_3 = H_3(\mathbb{Q})$. -/
theorem isStrongOrderUnit_heisenbergUnit_rat : Order.IsStrongOrderUnit (heisenbergUnit ℚ) :=
  isStrongOrderUnit_heisenbergUnit isStrongOrderUnit_one_rat zero_lt_one

/-- `heisenbergUnit ℝ` is a strong order unit of $G_4 = H_3(\mathbb{R})$. -/
theorem isStrongOrderUnit_heisenbergUnit_real : Order.IsStrongOrderUnit (heisenbergUnit ℝ) :=
  isStrongOrderUnit_heisenbergUnit isStrongOrderUnit_one_real zero_lt_one

private def latticeHomOfOrderAddMonoidHom {G H : Type*} [AddGroup G] [LinearOrder G]
    [AddGroup H] [Lattice H] (f : G →+o H) : LatticeAddMonoidHom G H where
  toAddMonoidHom := f.toAddMonoidHom
  map_sup' a b := by
    rcases le_total a b with h | h
    · change f (a ⊔ b) = f a ⊔ f b
      rw [sup_eq_right.mpr h, sup_eq_right.mpr (OrderHomClass.mono f h)]
    · change f (a ⊔ b) = f a ⊔ f b
      rw [sup_eq_left.mpr h, sup_eq_left.mpr (OrderHomClass.mono f h)]
  map_inf' a b := by
    rcases le_total a b with h | h
    · change f (a ⊓ b) = f a ⊓ f b
      rw [inf_eq_left.mpr h, inf_eq_left.mpr (OrderHomClass.mono f h)]
    · change f (a ⊓ b) = f a ⊓ f b
      rw [inf_eq_right.mpr h, inf_eq_right.mpr (OrderHomClass.mono f h)]

/-- Any strictly monotone ring homomorphism `f : R →+* S` lifts via `TauCeti.HeisenbergGroup.map`
to an $\ell$-group homomorphism between `Additive (TauCeti.HeisenbergGroup R)` and
`Additive (TauCeti.HeisenbergGroup S)`. -/
noncomputable def heisenbergGroupMapHom {R S : Type*} [Ring R] [LinearOrder R] [Ring S]
    [LinearOrder S] (f : R →+* S) (hf : StrictMono f) :
    LatticeAddMonoidHom (Additive (TauCeti.HeisenbergGroup R))
      (Additive (TauCeti.HeisenbergGroup S)) :=
  let toF : Additive (TauCeti.HeisenbergGroup R) → Additive (TauCeti.HeisenbergGroup S) :=
    fun p ↦ Additive.ofMul (TauCeti.HeisenbergGroup.map f p.toMul)
  have hmono : ∀ {a b : Additive (TauCeti.HeisenbergGroup R)}, a ≤ b → toF a ≤ toF b :=
    fun hab ↦ by
      rw [heisenbergLexLinearOrder_le_iff] at hab ⊢
      dsimp only [toF]
      rw [toMul_ofMul, toMul_ofMul]
      simp only [TauCeti.HeisenbergGroup.map_apply]
      rcases hab with hx | ⟨hx, hy | ⟨hy, hz⟩⟩
      · exact Or.inl (hf hx)
      · exact Or.inr ⟨congrArg f hx, Or.inl (hf hy)⟩
      · exact Or.inr ⟨congrArg f hx, Or.inr ⟨congrArg f hy, hf.monotone hz⟩⟩
  { toFun := toF
    map_zero' := Additive.toMul.injective (map_one (TauCeti.HeisenbergGroup.map f))
    map_add' := fun a b ↦ Additive.toMul.injective (map_mul (TauCeti.HeisenbergGroup.map f) _ _)
    map_sup' := fun a b ↦ (le_total a b).elim
      (fun h ↦ by rw [sup_eq_right.mpr h, sup_eq_right.mpr (hmono h)])
      (fun h ↦ by rw [sup_eq_left.mpr h, sup_eq_left.mpr (hmono h)])
    map_inf' := fun a b ↦ (le_total a b).elim
      (fun h ↦ by rw [inf_eq_left.mpr h, inf_eq_left.mpr (hmono h)])
      (fun h ↦ by rw [inf_eq_right.mpr h, inf_eq_right.mpr (hmono h)]) }

/-- Evaluation formula for `heisenbergGroupMapHom`. -/
@[simp, grind =]
lemma heisenbergGroupMapHom_apply {R S : Type*} [Ring R] [LinearOrder R] [Ring S] [LinearOrder S]
    (f : R →+* S) (hf : StrictMono f) (p : Additive (TauCeti.HeisenbergGroup R)) :
    (heisenbergGroupMapHom f hf p).toMul = ⟨f p.toMul.x, f p.toMul.y, f p.toMul.z⟩ :=
  TauCeti.HeisenbergGroup.map_apply f p.toMul

/-- `heisenbergGroupMapHom` is injective whenever `f : R →+* S` is strictly monotone. -/
theorem heisenbergGroupMapHom_injective {R S : Type*} [Ring R] [LinearOrder R] [Ring S]
    [LinearOrder S] (f : R →+* S) (hf : StrictMono f) :
    Function.Injective (heisenbergGroupMapHom f hf) := fun _ _ hpq ↦ by
  have hx := congrArg (fun g : Additive (TauCeti.HeisenbergGroup S) ↦ g.toMul.x) hpq
  have hy := congrArg (fun g : Additive (TauCeti.HeisenbergGroup S) ↦ g.toMul.y) hpq
  have hz := congrArg (fun g : Additive (TauCeti.HeisenbergGroup S) ↦ g.toMul.z) hpq
  simp only [heisenbergGroupMapHom_apply] at hx hy hz
  exact Additive.toMul.injective
    (TauCeti.HeisenbergGroup.ext (hf.injective hx) (hf.injective hy) (hf.injective hz))

/-- Canonical $\ell$-group embedding
$G_1 = H_3(\mathbb{Z}) \hookrightarrow G_2 = H_3(\mathbb{D})$. -/
noncomputable def heisenbergIntToDyadicHom :
    LatticeAddMonoidHom (Additive (TauCeti.HeisenbergGroup ℤ))
      (Additive (TauCeti.HeisenbergGroup dyadicRat)) :=
  heisenbergGroupMapHom (Int.castRingHom dyadicRat) fun _ _ h ↦
    Subtype.coe_lt_coe.mp (Int.cast_lt.mpr h)

/-- Injectivity of `heisenbergIntToDyadicHom`. -/
theorem heisenbergIntToDyadicHom_injective : Function.Injective heisenbergIntToDyadicHom :=
  heisenbergGroupMapHom_injective (Int.castRingHom dyadicRat) fun _ _ h ↦
    Subtype.coe_lt_coe.mp (Int.cast_lt.mpr h)

/-- Canonical $\ell$-group embedding
$G_1 = H_3(\mathbb{Z}) \hookrightarrow G_3 = H_3(\mathbb{Q})$. -/
noncomputable def heisenbergIntToRatHom :
    LatticeAddMonoidHom (Additive (TauCeti.HeisenbergGroup ℤ))
      (Additive (TauCeti.HeisenbergGroup ℚ)) :=
  heisenbergGroupMapHom (Int.castRingHom ℚ) fun _ _ h ↦ Int.cast_lt.mpr h

/-- Injectivity of `heisenbergIntToRatHom`. -/
theorem heisenbergIntToRatHom_injective : Function.Injective heisenbergIntToRatHom :=
  heisenbergGroupMapHom_injective (Int.castRingHom ℚ) fun _ _ h ↦ Int.cast_lt.mpr h

/-- Canonical $\ell$-group embedding
$G_1 = H_3(\mathbb{Z}) \hookrightarrow G_4 = H_3(\mathbb{R})$. -/
noncomputable def heisenbergIntToRealHom :
    LatticeAddMonoidHom (Additive (TauCeti.HeisenbergGroup ℤ))
      (Additive (TauCeti.HeisenbergGroup ℝ)) :=
  heisenbergGroupMapHom (Int.castRingHom ℝ) fun _ _ h ↦ Int.cast_lt.mpr h

/-- Injectivity of `heisenbergIntToRealHom`. -/
theorem heisenbergIntToRealHom_injective : Function.Injective heisenbergIntToRealHom :=
  heisenbergGroupMapHom_injective (Int.castRingHom ℝ) fun _ _ h ↦ Int.cast_lt.mpr h

/-- $G_1 = \mathbb{Z} \lex \mathbb{Z} \lex \mathbb{Z}$ is not $2$-divisible (and hence not
divisible). -/
theorem not_isTwoDivisible_heisenbergInt :
    ¬ IsTwoDivisible (Additive (TauCeti.HeisenbergGroup ℤ)) := fun hdiv ↦ by
  obtain ⟨x, hx⟩ := hdiv (heisenbergUnit ℤ)
  have ha := congrArg (fun g : Additive (TauCeti.HeisenbergGroup ℤ) ↦ g.toMul.x) hx
  rw [toMul_nsmul, TauCeti.HeisenbergGroup.pow_eq, heisenbergUnit_toMul_x] at ha
  change 2 * x.toMul.x = 1 at ha
  omega

/-- $G_1 = H_3(\mathbb{Z})$ is not divisible as a group. -/
theorem not_isDivisible_heisenbergInt :
    ¬ Group.IsDivisible (TauCeti.HeisenbergGroup ℤ) := fun hdiv ↦
  not_isTwoDivisible_heisenbergInt fun g ↦
    let ⟨h, hh⟩ := hdiv.exists_pow_eq g.toMul 2 (by decide)
    ⟨Additive.ofMul h, Additive.toMul.injective (by simpa [toMul_nsmul] using hh)⟩

/-- $G_2 = \mathbb{D} \lex \mathbb{D} \lex \mathbb{D}$ is $2$-divisible. -/
theorem isTwoDivisible_heisenbergDyadic :
    IsTwoDivisible (Additive (TauCeti.HeisenbergGroup dyadicRat)) := fun g ↦ by
  let x : dyadicRat := ⟨g.toMul.x.1 / 2, half_mem_dyadicRat g.toMul.x.2⟩
  let y : dyadicRat := ⟨g.toMul.y.1 / 2, half_mem_dyadicRat g.toMul.y.2⟩
  let z : dyadicRat := ⟨(g.toMul.z.1 - x.1 * y.1) / 2,
    half_mem_dyadicRat (dyadicRat.sub_mem g.toMul.z.2 (dyadicRat.mul_mem x.2 y.2))⟩
  refine ⟨Additive.ofMul ⟨x, y, z⟩, Additive.toMul.injective ?_⟩
  rw [toMul_nsmul, toMul_ofMul, TauCeti.HeisenbergGroup.pow_eq]
  refine TauCeti.HeisenbergGroup.ext (Subtype.ext ?_) (Subtype.ext ?_) (Subtype.ext ?_)
  · change 2 * (g.toMul.x.1 / 2) = g.toMul.x.1; ring
  · change 2 * (g.toMul.y.1 / 2) = g.toMul.y.1; ring
  · change 2 * ((g.toMul.z.1 - x.1 * y.1) / 2) +
      ((Nat.choose 2 2 : ℕ) : ℚ) * (x.1 * y.1) = g.toMul.z.1
    norm_num [Nat.choose]; ring

/-- Over any field `R` of characteristic zero, `TauCeti.HeisenbergGroup R` is divisible
($n$-rootable for all `n > 0`). -/
theorem isDivisible_heisenbergGroup_of_field (R : Type*) [Field R] [CharZero R] :
    Group.IsDivisible (TauCeti.HeisenbergGroup R) := ⟨fun g n hn0 ↦ by
  have hn : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  let x : R := g.x / n
  let y : R := g.y / n
  let z : R := (g.z - (n.choose 2 : R) * (x * y)) / n
  refine ⟨⟨x, y, z⟩, ?_⟩
  rw [TauCeti.HeisenbergGroup.pow_eq]
  refine TauCeti.HeisenbergGroup.ext ?_ ?_ ?_
  · dsimp only; rw [nsmul_eq_mul]; exact mul_div_cancel₀ g.x hn
  · dsimp only; rw [nsmul_eq_mul]; exact mul_div_cancel₀ g.y hn
  · dsimp only; rw [nsmul_eq_mul, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn, sub_add_cancel]⟩

/-- Over any field `R` of characteristic zero, every element of
`Additive (TauCeti.HeisenbergGroup R)` is $n$-divisible for all `n > 0`. -/
theorem exists_nsmul_eq_heisenbergGroup_of_field {R : Type*} [Field R] [CharZero R]
    (p : Additive (TauCeti.HeisenbergGroup R)) (n : ℕ) (hn : 0 < n) :
    ∃ q : Additive (TauCeti.HeisenbergGroup R), n • q = p := by
  obtain ⟨q, hq⟩ := (isDivisible_heisenbergGroup_of_field R).exists_pow_eq p.toMul n hn
  exact ⟨Additive.ofMul q, Additive.toMul.injective (by simpa [toMul_nsmul] using hq)⟩

/-- Over any field `R` of characteristic zero, `Additive (TauCeti.HeisenbergGroup R)` is
$2$-divisible. -/
theorem isTwoDivisible_heisenbergGroup_of_field (R : Type*) [Field R] [CharZero R] :
    IsTwoDivisible (Additive (TauCeti.HeisenbergGroup R)) := fun p ↦
  exists_nsmul_eq_heisenbergGroup_of_field p 2 (by decide)

/-- Example `\label{div001}`(i): $G_2 = H_3(\mathbb{D})$ belongs to $\mathcal{RDG}$. -/
theorem isRDG_heisenbergDyadic : IsRDG (Additive (TauCeti.HeisenbergGroup dyadicRat)) :=
  ⟨Additive (TauCeti.HeisenbergGroup dyadicRat), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isTwoDivisible_heisenbergDyadic,
    LatticeAddMonoidHom.id _, Function.injective_id⟩

/-- Example `\label{div001}`(i): $G_3 = H_3(\mathbb{Q})$ belongs to $\mathcal{RDG}$. -/
theorem isRDG_heisenbergRat : IsRDG (Additive (TauCeti.HeisenbergGroup ℚ)) :=
  ⟨Additive (TauCeti.HeisenbergGroup ℚ), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isTwoDivisible_heisenbergGroup_of_field ℚ,
    LatticeAddMonoidHom.id _, Function.injective_id⟩

/-- Example `\label{div001}`(i): $G_4 = H_3(\mathbb{R})$ belongs to $\mathcal{RDG}$. -/
theorem isRDG_heisenbergReal : IsRDG (Additive (TauCeti.HeisenbergGroup ℝ)) :=
  ⟨Additive (TauCeti.HeisenbergGroup ℝ), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isTwoDivisible_heisenbergGroup_of_field ℝ,
    LatticeAddMonoidHom.id _, Function.injective_id⟩

/-- Example `\label{div001}`(i): $G_1 = H_3(\mathbb{Z})$ belongs to $\mathcal{RDG}$. -/
theorem isRDG_heisenbergInt : IsRDG (Additive (TauCeti.HeisenbergGroup ℤ)) :=
  isRDG_heisenbergRat.of_injective heisenbergIntToRatHom heisenbergIntToRatHom_injective

private lemma heisenbergLex4ToQ_le_of_le {x y : HeisenbergLex4} (h : x ≤ y) :
    (⟨x.a, x.b, x.c, x.d⟩ : HeisenbergLex4Q) ≤ ⟨y.a, y.b, y.c, y.d⟩ := by
  rw [HeisenbergLex4.le_def] at h; rw [HeisenbergLex4Q.le_def]
  rcases h with ha | ⟨ha, hb | ⟨hb, hc | ⟨hc, hd⟩⟩⟩
  · exact Or.inl (Int.cast_lt.mpr ha)
  · exact Or.inr ⟨congrArg Int.cast ha, Or.inl (Int.cast_lt.mpr hb)⟩
  · exact Or.inr ⟨congrArg Int.cast ha,
      Or.inr ⟨congrArg Int.cast hb, Or.inl (Int.cast_lt.mpr hc)⟩⟩
  · exact Or.inr ⟨congrArg Int.cast ha, Or.inr ⟨congrArg Int.cast hb,
      Or.inr ⟨congrArg Int.cast hc, Int.cast_le.mpr hd⟩⟩⟩

/-- `HeisenbergLex4` embeds into `HeisenbergLex4Q` as a lattice-ordered group. -/
@[expose] def heisenbergLex4ToQ : LatticeAddMonoidHom HeisenbergLex4 HeisenbergLex4Q where
  toFun p := ⟨p.a, p.b, p.c, p.d⟩
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp
  map_sup' a b := by
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h, sup_eq_right.mpr (heisenbergLex4ToQ_le_of_le h)]
    · rw [sup_eq_left.mpr h, sup_eq_left.mpr (heisenbergLex4ToQ_le_of_le h)]
  map_inf' a b := by
    rcases le_total a b with h | h
    · rw [inf_eq_left.mpr h, inf_eq_left.mpr (heisenbergLex4ToQ_le_of_le h)]
    · rw [inf_eq_right.mpr h, inf_eq_right.mpr (heisenbergLex4ToQ_le_of_le h)]

/-- Evaluation formula for `heisenbergLex4ToQ`. -/
@[simp, grind =]
lemma heisenbergLex4ToQ_apply (p : HeisenbergLex4) :
    heisenbergLex4ToQ p = ⟨p.a, p.b, p.c, p.d⟩ := rfl

/-- Injectivity of `heisenbergLex4ToQ`. -/
theorem heisenbergLex4ToQ_injective : Function.Injective heisenbergLex4ToQ := fun _ _ h ↦
  HeisenbergLex4.ext (Int.cast_injective (congrArg HeisenbergLex4Q.a h))
    (Int.cast_injective (congrArg HeisenbergLex4Q.b h))
    (Int.cast_injective (congrArg HeisenbergLex4Q.c h))
    (Int.cast_injective (congrArg HeisenbergLex4Q.d h))

/-- `HeisenbergLex4` is not $2$-divisible (and hence not divisible). -/
theorem not_isTwoDivisible_heisenbergLex4 : ¬ IsTwoDivisible HeisenbergLex4 := fun hdiv ↦ by
  obtain ⟨x, hx⟩ := hdiv HeisenbergLex4.unit
  rw [two_nsmul] at hx
  have ha := congrArg HeisenbergLex4.a hx
  simp only [HeisenbergLex4.add_a, HeisenbergLex4.unit_a] at ha
  omega

/-- Coordinate formula for `n • p` in `HeisenbergLex4Q`. -/
lemma nsmul_heisenbergLex4Q (p : HeisenbergLex4Q) (n : ℕ) :
    n • p = ⟨(n : ℚ) * p.a, (n : ℚ) * p.b, (n : ℚ) * p.c,
      (n : ℚ) * p.d + (n.choose 2 : ℚ) * (p.b * p.c)⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ k ih =>
    rw [succ_nsmul, ih]
    ext <;> (simp [Nat.choose_succ_succ, Nat.choose_one_right]; ring)

/-- Example `\label{div001}`(ii): `HeisenbergLex4Q` is divisible ($n$-divisible for all
`n > 0`). -/
theorem exists_nsmul_eq_heisenbergLex4Q (p : HeisenbergLex4Q) (n : ℕ) (hn : 0 < n) :
    ∃ q : HeisenbergLex4Q, n • q = p := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨⟨p.a / n, p.b / n, p.c / n,
    (p.d - (n.choose 2 : ℚ) * ((p.b / n) * (p.c / n))) / n⟩, ?_⟩
  rw [nsmul_heisenbergLex4Q]
  ext <;> (dsimp; field_simp); ring

/-- `Multiplicative HeisenbergLex4Q` is divisible as a group (`Group.IsDivisible`). -/
theorem isDivisible_multiplicative_heisenbergLex4Q :
    Group.IsDivisible (Multiplicative HeisenbergLex4Q) := ⟨fun g n hn ↦ by
  obtain ⟨q, hq⟩ := exists_nsmul_eq_heisenbergLex4Q g.toAdd n hn
  exact ⟨Multiplicative.ofAdd q, Multiplicative.toAdd.injective (by simpa [toAdd_pow] using hq)⟩⟩

/-- `HeisenbergLex4Q.unit = (1, 0, 0, 0)` is a strong order unit of `HeisenbergLex4Q`. -/
theorem isStrongOrderUnit_heisenbergLex4Q_unit : Order.IsStrongOrderUnit HeisenbergLex4Q.unit := by
  rw [Order.isStrongOrderUnit_iff_neg_nsmul_le_and_le]
  refine ⟨Fact.out, fun g ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt |g.a|
  refine ⟨n, ?_, ?_⟩
  · rw [HeisenbergLex4Q.le_def, HeisenbergLex4Q.neg_a, nsmul_heisenbergLex4Q]
    exact Or.inl <| by
      simp only [HeisenbergLex4Q.unit_a, mul_one]
      linarith [neg_abs_le g.a]
  · rw [HeisenbergLex4Q.le_def, nsmul_heisenbergLex4Q]
    exact Or.inl <| by
      simp only [HeisenbergLex4Q.unit_a, mul_one]
      linarith [le_abs_self g.a]

/-- `HeisenbergLex4Q` is $2$-divisible. -/
theorem isTwoDivisible_heisenbergLex4Q : IsTwoDivisible HeisenbergLex4Q :=
  fun p ↦ ⟨HeisenbergLex4Q.half p, HeisenbergLex4Q.two_nsmul_half p⟩

/-- Example `\label{div001}`(ii): `HeisenbergLex4Q` belongs to $\mathcal{RDG}$. -/
theorem isRDG_heisenbergLex4Q : IsRDG HeisenbergLex4Q :=
  ⟨HeisenbergLex4Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isTwoDivisible_heisenbergLex4Q, LatticeAddMonoidHom.id HeisenbergLex4Q, Function.injective_id⟩

/-- `HeisenbergLex4` belongs to $\mathcal{RDG}$ and embeds unital-equivalently into
`UnitIntervalPseudoMV HeisenbergLex4Q unit`. -/
theorem isRDG_heisenbergLex4 : IsRDG HeisenbergLex4 :=
  isRDG_heisenbergLex4Q.of_injective heisenbergLex4ToQ heisenbergLex4ToQ_injective

/-- Closure of $\mathcal{RDG}$ under lexicographic extension `LexLatticeProd H G` by any abelian
linearly ordered group `H`. -/
theorem IsRDG.lexLatticeProd {G : Type u} [AddGroup G] [Lattice G]
    (hG : IsRDG G) {H : Type v} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] :
    IsRDG (LexLatticeProd H G) := by
  obtain ⟨D, _, _, _, _, hrepD, hdivD, g, hg⟩ := hG
  let Hd := LatticeDivisibleHull H
  let _ : LinearOrder Hd := latticeDivisibleHullLinearOrder H
  let fH : LatticeAddMonoidHom H Hd := LatticeDivisibleHull.coeLatticeAddMonoidHom H
  have hlt_fH : ∀ {a b : H}, a < b → fH a < fH b := fun hab ↦ by
    rw [lt_iff_le_and_ne, LatticeDivisibleHull.coeLatticeAddMonoidHom_le_iff,
      LatticeDivisibleHull.coeLatticeAddMonoidHom_injective.ne_iff]
    exact ⟨hab.le, hab.ne⟩
  have hdivHD : IsTwoDivisible (LexLatticeProd Hd D) := fun p ↦ by
    obtain ⟨x₁, hx₁⟩ := isTwoDivisible_of_divisibleByNat Hd p.fst
    obtain ⟨x₂, hx₂⟩ := hdivD p.snd
    exact ⟨⟨x₁, x₂⟩, LexLatticeProd.ext hx₁ hx₂⟩
  let α : LatticeAddMonoidHom (LexLatticeProd H G) (LexLatticeProd Hd D) :=
    { toFun := fun p ↦ ⟨fH p.fst, g p.snd⟩
      map_zero' := LexLatticeProd.ext (map_zero fH) (map_zero g)
      map_add' := fun p q ↦ LexLatticeProd.ext (map_add fH p.fst q.fst) (map_add g p.snd q.snd)
      map_sup' := fun p q ↦ by
        rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
        · rw [LexLatticeProd.sup_of_lt hlt, LexLatticeProd.sup_of_lt (hlt_fH hlt)]
        · rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          dsimp only at heq; subst heq; simp [map_sup g]
        · rw [LexLatticeProd.sup_of_gt hgt, LexLatticeProd.sup_of_gt (hlt_fH hgt)]
      map_inf' := fun p q ↦ by
        rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
        · rw [LexLatticeProd.inf_of_lt hlt, LexLatticeProd.inf_of_lt (hlt_fH hlt)]
        · rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          dsimp only at heq; subst heq; simp [map_inf g]
        · rw [LexLatticeProd.inf_of_gt hgt, LexLatticeProd.inf_of_gt (hlt_fH hgt)] }
  have hrepHD : IsRepresentableLatticeGroup (LexLatticeProd Hd D) :=
    isRepresentableLatticeGroup_lexLatticeProd
  exact isRDG_of_exists_ulift hdivHD α fun p q hpq ↦ LexLatticeProd.ext
    (LatticeDivisibleHull.coeLatticeAddMonoidHom_injective (congrArg LexLatticeProd.fst hpq))
    (hg (congrArg LexLatticeProd.snd hpq))

/-- Example `\label{div001}`(iii): for any subgroup `H : AddSubgroup ℝ`, `LexLatticeProd H G₁`
and `LexLatticeProd H G₂` (as well as the $4$-tuple Heisenberg extensions) belong to
$\mathcal{RDG}$. -/
theorem isRDG_addSubgroup_real_lex_heisenberg (H : AddSubgroup ℝ) :
    IsRDG (LexLatticeProd H (Additive (TauCeti.HeisenbergGroup ℤ))) ∧
      IsRDG (LexLatticeProd H (Additive (TauCeti.HeisenbergGroup dyadicRat))) ∧
      IsRDG (LexLatticeProd H HeisenbergLex4) ∧
      IsRDG (LexLatticeProd H HeisenbergLex4Q) :=
  ⟨isRDG_heisenbergInt.lexLatticeProd, isRDG_heisenbergDyadic.lexLatticeProd,
    isRDG_heisenbergLex4.lexLatticeProd, isRDG_heisenbergLex4Q.lexLatticeProd⟩

/-- Example `\label{div001}`(iv) (Mal'cev embedding): every locally nilpotent linearly ordered
additive group belongs to $\mathcal{RDG}$. -/
theorem isRDG_of_linearOrder_isLocallyNilpotent (G : Type u) [AddGroup G] [LinearOrder G]
    [AddLeftMono G] [AddRightMono G] [Group.IsLocallyNilpotent (Multiplicative G)] :
    IsRDG G := by
  obtain ⟨D, _, _, _, _, ι, hι_inj, _, hdivD, _⟩ :=
    AddGroup.exists_biOrdered_divisible_locallyNilpotent_embedding G
  have htwoD : IsTwoDivisible D := fun d ↦ by
    obtain ⟨y, hy⟩ := hdivD.exists_pow_eq (Multiplicative.ofAdd d) 2 (by decide)
    refine ⟨y.toAdd, ?_⟩
    have hy' : Multiplicative.ofAdd (2 • y.toAdd) = Multiplicative.ofAdd d := by
      simpa only [ofAdd_nsmul, ofAdd_toAdd] using hy
    exact Multiplicative.ofAdd.injective hy'
  exact ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, htwoD,
    latticeHomOfOrderAddMonoidHom ι, hι_inj⟩

/-- Example `\label{div001}`(iv): `LexLatticeProd H G` belongs to $\mathcal{RDG}$ for any abelian
linearly ordered group `H` and locally nilpotent linearly ordered group `G`. -/
theorem isRDG_lexLatticeProd_of_linearOrder_isLocallyNilpotent
    (H : Type v) [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    (G : Type u) [AddGroup G] [LinearOrder G] [AddLeftMono G] [AddRightMono G]
    [Group.IsLocallyNilpotent (Multiplicative G)] :
    IsRDG (LexLatticeProd H G) :=
  (isRDG_of_linearOrder_isLocallyNilpotent G).lexLatticeProd

end ExampleDiv001

section RemarkDiv2InfinitesimalIdeal

private lemma isStrongOrderUnit_conj_le_nsmul {G : Type*} [AddGroup G] [LinearOrder G]
    [AddLeftMono G] [AddRightMono G] {u : G} (hu : Order.IsStrongOrderUnit u) (h : G) :
    ∃ n : ℕ, u ≤ n • (h + u + -h) := by
  obtain ⟨n, hn⟩ := hu.2 (-h + u + h)
  refine ⟨n, ?_⟩
  have hnonneg : 0 ≤ -h + u + h := by
    calc (0 : G) = -h + 0 + h := by simp
      _ ≤ -h + u + h := add_le_add (add_le_add le_rfl hu.nonneg) le_rfl
  rw [abs_of_nonneg hnonneg] at hn
  have hconj := add_le_add (add_le_add (le_refl h) hn) (le_refl (-h))
  have hL : h + (-h + u + h) + -h = u := by simp [add_assoc]
  have hR : ∀ k : ℕ, h + (k • u) + -h = k • (h + u + -h) := fun k ↦ by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [succ_nsmul, succ_nsmul, ← ih]
      simp [add_assoc]
  rwa [hL, hR] at hconj

/-- Infinitesimal subgroup `K = {g : G | ∀ n : ℕ, n • |g| < u}` of a linearly ordered group `G`
with strong unit `u` (`0 < u`). -/
def infinitesimalLatticeIdeal (G : Type*) [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] {u : G} (_hu : Order.IsStrongOrderUnit u) (hpos : 0 < u) : AddSubgroup G where
  carrier := {g : G | ∀ n : ℕ, n • |g| < u}
  zero_mem' n := by simpa only [abs_zero, nsmul_zero] using hpos
  add_mem' {a b} ha hb n := by
    rcases le_total |a| |b| with h | h
    · have htri : |a + b| ≤ |a| + |b| + |a| := abs_add_le_triple a b
      have h3 : |a + b| ≤ 3 • |b| := by
        rw [show (3 : ℕ) • |b| = |b| + |b| + |b| by simp [succ_nsmul, add_assoc]]
        exact htri.trans (add_le_add (add_le_add h le_rfl) h)
      exact (nsmul_le_nsmul_right h3 n).trans_lt (by rw [← mul_nsmul']; exact hb (n * 3))
    · have htri : |a + b| ≤ |a| + |b| + |a| := abs_add_le_triple a b
      have h3 : |a + b| ≤ 3 • |a| := by
        rw [show (3 : ℕ) • |a| = |a| + |a| + |a| by simp [succ_nsmul, add_assoc]]
        exact htri.trans (add_le_add (add_le_add le_rfl h) le_rfl)
      exact (nsmul_le_nsmul_right h3 n).trans_lt (by rw [← mul_nsmul']; exact ha (n * 3))
  neg_mem' {a} ha n := by simpa only [abs_neg] using ha n

/-- Membership characterization for `infinitesimalLatticeIdeal`. -/
@[simp, grind =]
theorem mem_infinitesimalLatticeIdeal {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] {u : G} (hu : Order.IsStrongOrderUnit u) (hpos : 0 < u) {g : G} :
    g ∈ infinitesimalLatticeIdeal G hu hpos ↔ ∀ n : ℕ, n • |g| < u :=
  Iff.rfl

/-- `infinitesimalLatticeIdeal` is a normal convex $\ell$-subgroup (`AddSubgroup.IsLatticeIdeal`)
of `G`. -/
theorem isLatticeIdeal_infinitesimalLatticeIdeal {G : Type*} [AddGroup G] [LinearOrder G]
    [AddLeftMono G] [AddRightMono G] {u : G} (hu : Order.IsStrongOrderUnit u) (hpos : 0 < u) :
    AddSubgroup.IsLatticeIdeal G (infinitesimalLatticeIdeal G hu hpos) where
  conj_mem g hg h n := by
    by_contra hnot
    have hle : u ≤ n • |h + g + -h| := not_lt.mp hnot
    obtain ⟨k, hk⟩ := isStrongOrderUnit_conj_le_nsmul hu (-h)
    rw [neg_neg] at hk
    have hconj_abs : |h + g + -h| = h + |g| + -h := by
      rcases le_total 0 g with hg0 | hg0
      · have h0 : 0 ≤ h + g + -h := by
          calc (0 : G) = h + 0 + -h := by simp
            _ ≤ h + g + -h := add_le_add (add_le_add le_rfl hg0) le_rfl
        rw [abs_of_nonneg h0, abs_of_nonneg hg0]
      · have h0 : h + g + -h ≤ 0 := by
          calc h + g + -h ≤ h + 0 + -h := add_le_add (add_le_add le_rfl hg0) le_rfl
            _ = 0 := by simp
        rw [abs_of_nonpos h0, abs_of_nonpos hg0]
        simp [add_assoc]
    have hnsmul_conj : ∀ m : ℕ, m • (h + |g| + -h) = h + (m • |g|) + -h := fun m ↦ by
      induction m with
      | zero => simp
      | succ j ih =>
        rw [succ_nsmul, succ_nsmul, ih]
        simp [add_assoc]
    have h' : u ≤ h + (n • |g|) + -h := by
      simpa only [hconj_abs, hnsmul_conj] using hle
    have hstep : -h + u + h ≤ n • |g| := by
      simpa [add_assoc] using add_le_add (add_le_add (le_refl (-h)) h') (le_refl h)
    exact (hg (k * n)).not_ge <| by
      rw [mul_nsmul']
      exact hk.trans (nsmul_le_nsmul_right hstep k)
  sup_mem' {a b} ha hb n := by
    rcases le_total |a| |b| with h | h
    · have hsup : |a ⊔ b| ≤ |b| := by
        rcases le_total a b with hab | hba
        · rw [sup_eq_right.mpr hab]
        · rw [sup_eq_left.mpr hba]; exact h
      exact (nsmul_le_nsmul_right hsup n).trans_lt (hb n)
    · have hsup : |a ⊔ b| ≤ |a| := by
        rcases le_total a b with hab | hba
        · rw [sup_eq_right.mpr hab]; exact h
        · rw [sup_eq_left.mpr hba]
      exact (nsmul_le_nsmul_right hsup n).trans_lt (ha n)
  mem_of_nonneg_of_le' {x y} hx hxy hy n := by
    have hxy' : |x| ≤ |y| := by
      rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
    exact (nsmul_le_nsmul_right hxy' n).trans_lt (hy n)

/-- `infinitesimalLatticeIdeal` is a proper subgroup since `u ∉ K`. -/
theorem infinitesimalLatticeIdeal_ne_top {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] {u : G} (hu : Order.IsStrongOrderUnit u) (hpos : 0 < u) :
    infinitesimalLatticeIdeal G hu hpos ≠ ⊤ := fun htop ↦ by
  have hu_mem : u ∈ infinitesimalLatticeIdeal G hu hpos := htop ▸ trivial
  have hlt := (mem_infinitesimalLatticeIdeal hu hpos).mp hu_mem 1
  rw [one_nsmul, abs_of_nonneg hpos.le] at hlt
  exact hlt.ne rfl

/-- Maximality of `infinitesimalLatticeIdeal`: every proper convex $\ell$-subgroup `C` of `G`
is contained in `infinitesimalLatticeIdeal G hu hpos`. -/
theorem le_infinitesimalLatticeIdeal_of_ne_top {G : Type*} [AddGroup G] [LinearOrder G]
    [AddLeftMono G] [AddRightMono G] {u : G} (hu : Order.IsStrongOrderUnit u) (hpos : 0 < u)
    {C : AddSubgroup G} [AddSubgroup.IsConvexLatticeSubgroup G C] (hC : C ≠ ⊤) :
    C ≤ infinitesimalLatticeIdeal G hu hpos := by
  intro g hg n
  by_contra hnot
  have huC : u ∈ C :=
    AddSubgroup.IsConvexLatticeSubgroup.mem_of_nonneg_of_le hpos.le (not_lt.mp hnot)
      (C.nsmul_mem (AddSubgroup.IsConvexLatticeSubgroup.abs_mem hg) n)
  refine hC (eq_top_iff.mpr fun x _ ↦ ?_)
  obtain ⟨m, hm⟩ := hu.2 x
  exact AddSubgroup.IsConvexLatticeSubgroup.mem_of_abs_le
    (hm.trans (le_abs_self _)) (C.nsmul_mem huC m)

/-- The quotient `G ⧸ K` modulo `infinitesimalLatticeIdeal` is Archimedean and hence commutative
and embeddable into `ℝ`. -/
theorem isArchimedeanLatticeGroup_quotient_infinitesimal {G : Type*} [AddGroup G] [LinearOrder G]
    [AddLeftMono G] [AddRightMono G] {u : G} (hu : Order.IsStrongOrderUnit u) (hpos : 0 < u) :
    let K := infinitesimalLatticeIdeal G hu hpos
    let _ : AddSubgroup.IsLatticeIdeal G K := isLatticeIdeal_infinitesimalLatticeIdeal hu hpos
    IsArchimedeanLatticeGroup (G ⧸ K) := by
  intro K _
  rw [isArchimedeanLatticeGroup_iff]
  intro q₁ q₂ hq1 hq2 hbound
  induction q₁ using QuotientAddGroup.induction_on with | _ x =>
  induction q₂ using QuotientAddGroup.induction_on with | _ y =>
  have hxneg : x⁻ ∈ K := (QuotientAddGroup.nonneg_iff_negPart_mem K).mp hq1
  have hyneg : y⁻ ∈ K := (QuotientAddGroup.nonneg_iff_negPart_mem K).mp hq2
  have hx_eq : (x : G ⧸ K) = ((x⁺ : G) : G ⧸ K) := by
    conv_lhs => rw [← posPart_sub_negPart x]
    rw [sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg,
      (QuotientAddGroup.eq_zero_iff x⁻).mpr hxneg, neg_zero, add_zero]
  have hy_eq : (y : G ⧸ K) = ((y⁺ : G) : G ⧸ K) := by
    conv_lhs => rw [← posPart_sub_negPart y]
    rw [sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg,
      (QuotientAddGroup.eq_zero_iff y⁻).mpr hyneg, neg_zero, add_zero]
  rw [hx_eq]
  apply (QuotientAddGroup.eq_zero_iff x⁺).mpr
  by_contra hxK
  obtain ⟨m, hm⟩ : ∃ m : ℕ, u ≤ m • x⁺ := by
    have hnot := (mem_infinitesimalLatticeIdeal hu hpos).not.mp hxK
    push Not at hnot
    obtain ⟨m, hm⟩ := hnot
    exact ⟨m, by rwa [abs_of_nonneg (posPart_nonneg x)] at hm⟩
  obtain ⟨k, hk⟩ := hu.2 y⁺
  rw [abs_of_nonneg (posPart_nonneg y)] at hk
  have hn := hbound ((k + 1) * m)
  rw [hx_eq, hy_eq, ← QuotientAddGroup.mk_nsmul] at hn
  have hdiff_le : (0 : G ⧸ K) ≤ (((y⁺ : G) : G ⧸ K) - ((((k + 1) * m) • x⁺ : G) : G ⧸ K)) :=
    sub_nonneg.mpr hn
  rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.nonneg_iff_negPart_mem] at hdiff_le
  have hbig : y⁺ ≤ ((k + 1) * m) • x⁺ := by
    have h1 : k • u + u ≤ (k + 1) • (m • x⁺) := by
      rw [succ_nsmul]
      exact add_le_add (nsmul_le_nsmul_right hm k) hm
    rw [← mul_nsmul'] at h1
    have hku : y⁺ ≤ k • u + u := hk.trans (le_add_of_nonneg_right hpos.le)
    exact hku.trans h1
  have hle0 : y⁺ - (((k + 1) * m) • x⁺) ≤ 0 := sub_nonpos.mpr hbig
  have hneg_eq : (y⁺ - (((k + 1) * m) • x⁺))⁻ = (((k + 1) * m) • x⁺) - y⁺ := by
    rw [negPart_eq_neg_inf_zero, inf_eq_left.mpr hle0, neg_sub]
  rw [hneg_eq] at hdiff_le
  have hu_le_diff : u ≤ -y⁺ + ((((k + 1) * m) • x⁺) - y⁺) + y⁺ := by
    have h1 : k • u + u ≤ ((k + 1) * m) • x⁺ := by
      rw [mul_nsmul', succ_nsmul]
      exact add_le_add (nsmul_le_nsmul_right hm k) hm
    have hneg_hk : -(k • u) ≤ -y⁺ := by
      have h' := add_le_add_right (add_le_add_left hk (-(k • u))) (-y⁺)
      simpa [add_assoc] using h'
    have h2 : u ≤ -y⁺ + ((k + 1) * m) • x⁺ := by
      calc u = -(k • u) + (k • u + u) := (neg_add_cancel_left (k • u) u).symm
        _ ≤ -y⁺ + ((k + 1) * m) • x⁺ := add_le_add hneg_hk h1
    simpa [sub_eq_add_neg, add_assoc] using h2
  have hconj_mem : -y⁺ + ((((k + 1) * m) • x⁺) - y⁺) + y⁺ ∈ K := by
    have hc := (isLatticeIdeal_infinitesimalLatticeIdeal hu hpos).conj_mem _ hdiff_le (-y⁺)
    rwa [neg_neg] at hc
  exact infinitesimalLatticeIdeal_ne_top hu hpos
    (eq_top_iff.mpr fun g _ ↦
      let ⟨r, hr⟩ := hu.2 g
      AddSubgroup.IsConvexLatticeSubgroup.mem_of_abs_le
        (hr.trans (le_abs_self _))
        (K.nsmul_mem (AddSubgroup.IsConvexLatticeSubgroup.mem_of_nonneg_of_le
          hpos.le hu_le_diff hconj_mem) r))

/-- Maximal normal ideal `I = K ∩ [0, u]` of `UnitIntervalPseudoMV G u` in Remark `\label{div2}`. -/
def infinitesimalIdeal (G : Type*) [AddGroup G] [LinearOrder G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u) (hpos : 0 < u) :
    PseudoMVIdeal (UnitIntervalPseudoMV G u) :=
  let K := infinitesimalLatticeIdeal G hu hpos
  let _ : AddSubgroup.IsLatticeIdeal G K := isLatticeIdeal_infinitesimalLatticeIdeal hu hpos
  (UnitIntervalPseudoMV.quotientMkHom (u := u) K).ker

/-- Membership characterization for `infinitesimalIdeal`. -/
@[simp, grind =]
theorem mem_infinitesimalIdeal {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u) (hpos : 0 < u)
    {x : UnitIntervalPseudoMV G u} :
    x ∈ infinitesimalIdeal G hu hpos ↔ x.val ∈ infinitesimalLatticeIdeal G hu hpos := by
  let K := infinitesimalLatticeIdeal G hu hpos
  let _ : AddSubgroup.IsLatticeIdeal G K := isLatticeIdeal_infinitesimalLatticeIdeal hu hpos
  exact UnitIntervalPseudoMV.quotientMkHom_eq_zero_iff K x

/-- `infinitesimalIdeal` is a normal ideal of `UnitIntervalPseudoMV G u`. -/
theorem isNormal_infinitesimalIdeal {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u) (hpos : 0 < u) :
    (infinitesimalIdeal G hu hpos).IsNormal := by
  let K := infinitesimalLatticeIdeal G hu hpos
  let _ : AddSubgroup.IsLatticeIdeal G K := isLatticeIdeal_infinitesimalLatticeIdeal hu hpos
  have _ : Fact ((0 : G ⧸ K) ≤ (u : G ⧸ K)) := ⟨by
    rw [QuotientAddGroup.nonneg_iff_negPart_mem, negPart_eq_neg_inf_zero,
      inf_eq_right.mpr hpos.le, neg_zero]
    exact K.zero_mem⟩
  exact PseudoMVHom.isNormal_ker _

/-- Every quotient `M / I` embeds into the real unit interval MV-algebra `[0, 1]`
(`UnitIntervalPseudoMV ℝ 1`) and `infinitesimalIdeal` is maximal. -/
theorem exists_pseudoMVHom_injective_real_quotient_infinitesimalIdeal
    {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G] [AddRightMono G] {u : G}
    [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u) (hpos : 0 < u) :
    let I := infinitesimalIdeal G hu hpos
    have _ : I.IsNormalClass := ⟨isNormal_infinitesimalIdeal hu hpos⟩
    ∃ φ : PseudoMVHom I.Quotient (UnitIntervalPseudoMV ℝ (1 : ℝ)), Function.Injective φ := by
  intro I _
  let K := infinitesimalLatticeIdeal G hu hpos
  have _ : AddSubgroup.IsLatticeIdeal G K := isLatticeIdeal_infinitesimalLatticeIdeal hu hpos
  have hArch : IsArchimedeanLatticeGroup (G ⧸ K) :=
    isArchimedeanLatticeGroup_quotient_infinitesimal hu hpos
  have hu_ne : (u : G ⧸ K) ≠ 0 := fun h0 ↦
    infinitesimalLatticeIdeal_ne_top hu hpos <| eq_top_iff.mpr fun g _ ↦ by
      obtain ⟨m, hm⟩ := hu.2 g
      exact AddSubgroup.IsConvexLatticeSubgroup.mem_of_abs_le (hm.trans (le_abs_self _))
        (K.nsmul_mem ((QuotientAddGroup.eq_zero_iff u).mp h0) m)
  have hu_pos : (0 : G ⧸ K) < (u : G ⧸ K) :=
    lt_of_le_of_ne (QuotientAddGroup.nonneg_iff_negPart_mem K |>.mpr
      (by rw [negPart_eq_neg_inf_zero, inf_eq_right.mpr hpos.le, neg_zero]
          exact K.zero_mem)) hu_ne.symm
  have _ : Fact ((0 : G ⧸ K) ≤ (u : G ⧸ K)) := ⟨hu_pos.le⟩
  have htot : Std.Total (α := G ⧸ K) (· ≤ ·) := ⟨fun a b ↦ by
    induction a using QuotientAddGroup.induction_on with | _ x =>
    induction b using QuotientAddGroup.induction_on with | _ y =>
    rcases le_total x y with h | h
    · left
      rw [← sup_eq_right, ← QuotientAddGroup.mk_sup, sup_eq_right.mpr h]
    · right
      rw [← sup_eq_right, ← QuotientAddGroup.mk_sup, sup_eq_right.mpr h]⟩
  let _ : AddCommGroup (G ⧸ K) := AddCommGroup.ofIsArchimedeanLatticeGroup (G ⧸ K)
  have _ : IsOrderedAddMonoid (G ⧸ K) :=
    { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
  obtain ⟨f, ⟨hf_inj, hf_u⟩, _⟩ :=
    IsArchimedeanLatticeGroup.existsUnique_latticeAddMonoidHom_real_of_pos hu_pos
  let uf : UnitalLatticeAddMonoidHom (G ⧸ K) ℝ (u : G ⧸ K) 1 := ⟨f, hf_u⟩
  let e1 := (UnitIntervalPseudoMV.quotientMkHom (u := u) K).quotientKerEquivRange
  let e2 := PseudoMVEquiv.ofBijective
    (UnitIntervalPseudoMV.quotientMkHom (u := u) K).range.subtypeHom
    ⟨PseudoMVSubalgebra.subtypeHom_injective _,
      fun z ↦ ⟨⟨z, UnitIntervalPseudoMV.quotientMkHom_surjective K z⟩, rfl⟩⟩
  let ψ : PseudoMVHom I.Quotient (UnitIntervalPseudoMV ℝ (1 : ℝ)) :=
    (UnitIntervalPseudoMV.mapHom uf).comp (e2.toPseudoMVHom.comp e1.toPseudoMVHom)
  have huK : Order.IsStrongOrderUnit (u : G ⧸ K) :=
    hu.map_surjective (LatticeAddMonoidHom.mkQ K) QuotientAddGroup.mk_surjective
  exact ⟨ψ, ((UnitIntervalPseudoMV.mapHom_injective_iff huK uf).mpr hf_inj).comp
    (e2.injective.comp e1.injective)⟩

/-- `infinitesimalIdeal` is a maximal ideal of `UnitIntervalPseudoMV G u`. -/
theorem isMaximal_infinitesimalIdeal {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u) (hpos : 0 < u) :
    (infinitesimalIdeal G hu hpos).IsMaximal := by
  let I := infinitesimalIdeal G hu hpos
  have _ : I.IsNormalClass := ⟨isNormal_infinitesimalIdeal hu hpos⟩
  have h1_not : (1 : UnitIntervalPseudoMV G u) ∉ I := by
    rw [mem_infinitesimalIdeal, UnitIntervalPseudoMV.val_one]
    intro h
    have hlt := (mem_infinitesimalLatticeIdeal hu hpos).mp h 1
    rw [one_nsmul, abs_of_nonneg hpos.le] at hlt
    exact hlt.ne rfl
  refine ⟨(I.eq_top_iff_one_mem).not.mpr h1_not, fun J hIJ ↦ ?_⟩
  by_contra hne
  obtain ⟨x, hxJ, hxI⟩ : ∃ x ∈ J, x ∉ I := by
    by_contra hno
    push Not at hno
    exact hIJ.ne (le_antisymm hIJ.le hno)
  rw [mem_infinitesimalIdeal] at hxI
  have hnot := (mem_infinitesimalLatticeIdeal hu hpos).not.mp hxI
  push Not at hnot
  obtain ⟨n, hn⟩ := hnot
  rw [abs_of_nonneg x.val_nonneg] at hn
  have h1_le : (1 : UnitIntervalPseudoMV G u) ≤ n • x := by
    rw [UnitIntervalPseudoMV.le_def, UnitIntervalPseudoMV.val_one, UnitIntervalPseudoMV.val_nsmul]
    exact le_inf hn le_rfl
  have h1J : (1 : UnitIntervalPseudoMV G u) ∈ J :=
    J.mem_of_le h1_le (J.nsmul_mem hxJ n)
  exact hne ((J.eq_top_iff_one_mem).mpr h1J)

/-- Remark `\label{div2}`: if `M` is strongly `(H, u)`-perfect over a nontrivial abelian linearly
ordered unital $\ell$-group `(H, u)` and its lexicographic residual group `K` belongs to
$\mathcal{RDG}$, then `M` embeds into a pseudo MV-algebra with strict square root. -/
theorem exists_hasStrictSquareRoot_of_isStronglyPerfect_of_isRDG
    {H : Type u} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [Nontrivial H]
    {u : H} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    {M : Type u} [PseudoMVAlgebra M] (hperf : IsStronglyPerfect H u M)
    (hK : ∀ (K : Type u) [AddGroup K] [Lattice K] [AddLeftMono K] [AddRightMono K],
      Nonempty (PseudoMVEquiv M (UnitIntervalPseudoMV (LexLatticeProd H K) ⟨u, 0⟩)) → IsRDG K) :
    ∃ (N : Type u) (_ : PseudoMVAlgebra N) (β : PseudoMVHom M N),
      Function.Injective β ∧ HasStrictSquareRoot N := by
  obtain ⟨K, _, _, _, _, ⟨e⟩⟩ := (isStronglyPerfect_iff_exists_lexLatticeProd_equiv hu).mp hperf
  obtain ⟨N, instN, β, hβ_inj, hstr⟩ :=
    exists_pseudoMVHom_injective_hasStrictSquareRoot_lexLatticeProd (hK K ⟨e⟩) hu
  exact ⟨N, instN, β.comp e.toPseudoMVHom, hβ_inj.comp e.injective, hstr⟩

end RemarkDiv2InfinitesimalIdeal

section Example512MinimalDyadicHeisenberg

/-- Example 5.12 (`main.tex:458-463`): the dyadic Heisenberg $4$-tuple subgroup `heisenbergLex4D`
inside `HeisenbergLex4Q`. -/
@[expose] def heisenbergLex4D : AddSubgroup HeisenbergLex4Q where
  carrier := {p | p.a ∈ dyadicRat ∧ p.b ∈ dyadicRat ∧ p.c ∈ dyadicRat ∧ p.d ∈ dyadicRat}
  zero_mem' := ⟨dyadicRat.zero_mem, dyadicRat.zero_mem, dyadicRat.zero_mem, dyadicRat.zero_mem⟩
  add_mem' {_ _} hp hq :=
    ⟨dyadicRat.add_mem hp.1 hq.1, dyadicRat.add_mem hp.2.1 hq.2.1,
      dyadicRat.add_mem hp.2.2.1 hq.2.2.1,
      dyadicRat.add_mem (dyadicRat.add_mem hp.2.2.2 hq.2.2.2)
        (dyadicRat.mul_mem hp.2.1 hq.2.2.1)⟩
  neg_mem' {_} hp :=
    ⟨dyadicRat.neg_mem hp.1, dyadicRat.neg_mem hp.2.1, dyadicRat.neg_mem hp.2.2.1,
      dyadicRat.add_mem (dyadicRat.neg_mem hp.2.2.2) (dyadicRat.mul_mem hp.2.1 hp.2.2.1)⟩

/-- Membership characterization for `heisenbergLex4D`. -/
@[simp, grind =]
theorem mem_heisenbergLex4D {p : HeisenbergLex4Q} :
    p ∈ heisenbergLex4D ↔
      p.a ∈ dyadicRat ∧ p.b ∈ dyadicRat ∧ p.c ∈ dyadicRat ∧ p.d ∈ dyadicRat :=
  Iff.rfl

instance : LinearOrder heisenbergLex4D := Subtype.instLinearOrder _

instance : AddLeftMono heisenbergLex4D :=
  ⟨fun a _ _ h ↦ Subtype.coe_le_coe.mp
    (add_le_add (le_refl a.1) (Subtype.coe_le_coe.mpr h))⟩

instance : AddRightMono heisenbergLex4D :=
  ⟨fun a _ _ h ↦ Subtype.coe_le_coe.mp
    (add_le_add (Subtype.coe_le_coe.mpr h) (le_refl a.1))⟩

/-- Strong central unit `(1, 0, 0, 0)` of `heisenbergLex4D`. -/
@[expose] def heisenbergLex4DUnit : heisenbergLex4D :=
  ⟨HeisenbergLex4Q.unit, dyadicRat.one_mem, dyadicRat.zero_mem, dyadicRat.zero_mem,
    dyadicRat.zero_mem⟩

instance : Fact ((0 : heisenbergLex4D) ≤ heisenbergLex4DUnit) :=
  ⟨(Fact.out : (0 : HeisenbergLex4Q) ≤ HeisenbergLex4Q.unit)⟩

/-- `heisenbergLex4D` is $2$-divisible. -/
theorem isTwoDivisible_heisenbergLex4D : IsTwoDivisible heisenbergLex4D := fun p ↦ by
  refine ⟨⟨HeisenbergLex4Q.half p.1, ?_⟩, Subtype.ext (HeisenbergLex4Q.two_nsmul_half p.1)⟩
  refine ⟨half_mem_dyadicRat p.2.1, half_mem_dyadicRat p.2.2.1, half_mem_dyadicRat p.2.2.2.1, ?_⟩
  change (4 * p.1.d - p.1.b * p.1.c) / 8 ∈ dyadicRat
  rw [show (4 * p.1.d - p.1.b * p.1.c) / 8 =
      p.1.d / 2 - (((p.1.b * p.1.c) / 2) / 2) / 2 by ring]
  exact dyadicRat.sub_mem (half_mem_dyadicRat p.2.2.2.2)
    (half_mem_dyadicRat (half_mem_dyadicRat
      (half_mem_dyadicRat (dyadicRat.mul_mem p.2.2.1 p.2.2.2.1))))

/-- `heisenbergLex4D` is representable (being linearly ordered). -/
theorem isRepresentableLatticeGroup_heisenbergLex4D :
    IsRepresentableLatticeGroup heisenbergLex4D := inferInstance

/-- Canonical embedding of `HeisenbergLex4` into `heisenbergLex4D`. -/
@[expose] def heisenbergLex4ToD : LatticeAddMonoidHom HeisenbergLex4 heisenbergLex4D where
  toFun p := ⟨⟨p.a, p.b, p.c, p.d⟩,
    intCast_mem_dyadicRat p.a, intCast_mem_dyadicRat p.b,
    intCast_mem_dyadicRat p.c, intCast_mem_dyadicRat p.d⟩
  map_zero' := Subtype.ext (by ext <;> simp)
  map_add' p q := Subtype.ext (by ext <;> simp)
  map_sup' a b := by
    have hq : ∀ {x y : HeisenbergLex4}, x ≤ y →
        (⟨⟨x.a, x.b, x.c, x.d⟩, intCast_mem_dyadicRat x.a, intCast_mem_dyadicRat x.b,
          intCast_mem_dyadicRat x.c, intCast_mem_dyadicRat x.d⟩ : heisenbergLex4D) ≤
        ⟨⟨y.a, y.b, y.c, y.d⟩, intCast_mem_dyadicRat y.a, intCast_mem_dyadicRat y.b,
          intCast_mem_dyadicRat y.c, intCast_mem_dyadicRat y.d⟩ := fun h ↦ by
      change heisenbergLex4ToQ _ ≤ heisenbergLex4ToQ _
      rw [← sup_eq_right, ← map_sup, sup_eq_right.mpr h]
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h, sup_eq_right.mpr (hq h)]
    · rw [sup_eq_left.mpr h, sup_eq_left.mpr (hq h)]
  map_inf' a b := by
    have hq : ∀ {x y : HeisenbergLex4}, x ≤ y →
        (⟨⟨x.a, x.b, x.c, x.d⟩, intCast_mem_dyadicRat x.a, intCast_mem_dyadicRat x.b,
          intCast_mem_dyadicRat x.c, intCast_mem_dyadicRat x.d⟩ : heisenbergLex4D) ≤
        ⟨⟨y.a, y.b, y.c, y.d⟩, intCast_mem_dyadicRat y.a, intCast_mem_dyadicRat y.b,
          intCast_mem_dyadicRat y.c, intCast_mem_dyadicRat y.d⟩ := fun h ↦ by
      change heisenbergLex4ToQ _ ≤ heisenbergLex4ToQ _
      rw [← inf_eq_left, ← map_inf, inf_eq_left.mpr h]
    rcases le_total a b with h | h
    · rw [inf_eq_left.mpr h, inf_eq_left.mpr (hq h)]
    · rw [inf_eq_right.mpr h, inf_eq_right.mpr (hq h)]

/-- Injectivity of `heisenbergLex4ToD`. -/
theorem heisenbergLex4ToD_injective : Function.Injective heisenbergLex4ToD := fun _ _ h ↦
  heisenbergLex4ToQ_injective (congrArg Subtype.val h)

/-- Unital $\ell$-group embedding of `HeisenbergLex4` into `heisenbergLex4D`. -/
@[expose] def heisenbergLex4UnitalToD :
    UnitalLatticeAddMonoidHom HeisenbergLex4 heisenbergLex4D
      HeisenbergLex4.unit heisenbergLex4DUnit :=
  ⟨heisenbergLex4ToD, Subtype.ext rfl⟩

/-- Example 5.12 (`main.tex:458-463`): `UnitIntervalPseudoMV heisenbergLex4D heisenbergLex4DUnit`
is symmetric, linearly ordered, non-abelian, contains `UnitIntervalPseudoMV HeisenbergLex4 unit`
via an embedding, and admits a strict square root. -/
theorem hasStrictSquareRoot_unitInterval_heisenbergLex4D :
    let C := UnitIntervalPseudoMV heisenbergLex4D heisenbergLex4DUnit
    HasStrictSquareRoot C ∧ IsSymmetricPseudoMV C ∧ IsPseudoMVChain C ∧
      (¬ ∀ x y : C, x + y = y + x) ∧
      ∃ β : PseudoMVHom (UnitIntervalPseudoMV HeisenbergLex4 HeisenbergLex4.unit) C,
        Function.Injective β := by
  intro C
  have hcent : heisenbergLex4DUnit ∈ AddSubgroup.center heisenbergLex4D :=
    AddSubgroup.mem_center_iff.mpr fun g ↦ Subtype.ext (by
      refine HeisenbergLex4Q.ext ?_ ?_ ?_ ?_ <;>
        simp [heisenbergLex4DUnit, HeisenbergLex4Q.unit_a, HeisenbergLex4Q.unit_b,
          HeisenbergLex4Q.unit_c, HeisenbergLex4Q.unit_d]; ring)
  have hstr : IsStrictSquareRoot
      (divSquareRoot isTwoDivisible_heisenbergLex4D hcent (u := heisenbergLex4DUnit)) :=
    isStrictSquareRoot_divSquareRoot isTwoDivisible_heisenbergLex4D hcent
  have h10 : (0 : heisenbergLex4D) < heisenbergLex4DUnit :=
    Subtype.coe_lt_coe.mp (lt_of_le_of_ne
      ((HeisenbergLex4Q.le_def 0 HeisenbergLex4Q.unit).mpr (Or.inl (by norm_num)))
      (fun h ↦ by
        have ha := congrArg HeisenbergLex4Q.a h
        change (0 : ℚ) = 1 at ha; norm_num at ha))
  have _ : Nontrivial C := ⟨⟨0, 1, fun h ↦ h10.ne (congrArg UnitIntervalPseudoMV.val h)⟩⟩
  have hchain : IsPseudoMVChain C :=
    (isPseudoMVChain_iff_nontrivial_and_le_total (M := C)).mpr
      ⟨inferInstance, fun x y ↦ le_total x.val y.val⟩
  let β : PseudoMVHom (UnitIntervalPseudoMV HeisenbergLex4 HeisenbergLex4.unit) C :=
    UnitIntervalPseudoMV.mapHom heisenbergLex4UnitalToD
  have hβ_inj : Function.Injective β := fun a b hab ↦
    UnitIntervalPseudoMV.ext (heisenbergLex4ToD_injective (congrArg UnitIntervalPseudoMV.val hab))
  have hncomm : ¬ ∀ x y : C, x + y = y + x := fun hcomm ↦
    HeisenbergLex4.not_add_comm_unitInterval fun x y ↦
      hβ_inj (by rw [map_add, map_add, hcomm (β x) (β y)])
  refine ⟨⟨_, hstr⟩, hstr.isSquareRoot.isSymmetricPseudoMV, hchain, hncomm, β, hβ_inj⟩

/-- Minimality in Example 5.12 (`main.tex:462`): any $2$-divisible subgroup `H₁` of
`HeisenbergLex4Q` containing the image of `HeisenbergLex4` contains `heisenbergLex4D`. -/
theorem heisenbergLex4D_le_of_isTwoDivisible_of_range_le {H₁ : AddSubgroup HeisenbergLex4Q}
    (hdiv : IsTwoDivisible H₁) (hsub : ∀ p : HeisenbergLex4, heisenbergLex4ToQ p ∈ H₁) :
    heisenbergLex4D ≤ H₁ := by
  have haxis : ∀ (e : HeisenbergLex4Q), e ∈ H₁ → e.b * e.c = 0 →
      ∀ q ∈ dyadicRat, (⟨q * e.a, q * e.b, q * e.c, q * e.d⟩ : HeisenbergLex4Q) ∈ H₁ := by
    intro e heH hbc q hq
    obtain ⟨m, k, rfl⟩ := mem_dyadicRat.mp hq
    have hk : ∀ n : ℕ, (⟨e.a / 2 ^ n, e.b / 2 ^ n, e.c / 2 ^ n, e.d / 2 ^ n⟩ :
        HeisenbergLex4Q) ∈ H₁ := fun n ↦ by
      induction n with
      | zero => simpa using heH
      | succ j ih =>
        obtain ⟨⟨r, hrH⟩, hr2⟩ := hdiv ⟨_, ih⟩
        have h2 : r + r = ⟨e.a / 2 ^ j, e.b / 2 ^ j, e.c / 2 ^ j, e.d / 2 ^ j⟩ := by
          simpa [two_nsmul] using congrArg Subtype.val hr2
        have ha := congrArg HeisenbergLex4Q.a h2
        have hb := congrArg HeisenbergLex4Q.b h2
        have hc := congrArg HeisenbergLex4Q.c h2
        have hd := congrArg HeisenbergLex4Q.d h2
        simp only [HeisenbergLex4Q.add_a, HeisenbergLex4Q.add_b, HeisenbergLex4Q.add_c,
          HeisenbergLex4Q.add_d] at ha hb hc hd
        have hb' : r.b = e.b / 2 ^ (j + 1) := by rw [pow_succ, ← div_div]; linarith
        have hc' : r.c = e.c / 2 ^ (j + 1) := by rw [pow_succ, ← div_div]; linarith
        have hrbc : r.b * r.c = 0 := by rw [hb', hc', div_mul_div_comm, hbc, zero_div]
        rw [hrbc, add_zero] at hd
        have ha' : r.a = e.a / 2 ^ (j + 1) := by rw [pow_succ, ← div_div]; linarith
        have hd' : r.d = e.d / 2 ^ (j + 1) := by rw [pow_succ, ← div_div]; linarith
        exact (HeisenbergLex4Q.ext ha' hb' hc' hd' :
          r = ⟨e.a / 2 ^ (j + 1), e.b / 2 ^ (j + 1), e.c / 2 ^ (j + 1), e.d / 2 ^ (j + 1)⟩) ▸ hrH
    let q₀ : HeisenbergLex4Q := ⟨e.a / 2 ^ k, e.b / 2 ^ k, e.c / 2 ^ k, e.d / 2 ^ k⟩
    have hq₀bc : q₀.b * q₀.c = 0 := by dsimp [q₀]; rw [div_mul_div_comm, hbc, zero_div]
    have hnat : ∀ n : ℕ, n • q₀ = ⟨(n : ℚ) / 2 ^ k * e.a, (n : ℚ) / 2 ^ k * e.b,
        (n : ℚ) / 2 ^ k * e.c, (n : ℚ) / 2 ^ k * e.d⟩ := fun n ↦ by
      rw [nsmul_heisenbergLex4Q, hq₀bc, mul_zero, add_zero]
      ext <;> (simp [q₀]; ring)
    have hz : m • q₀ = ⟨(m : ℚ) / 2 ^ k * e.a, (m : ℚ) / 2 ^ k * e.b,
        (m : ℚ) / 2 ^ k * e.c, (m : ℚ) / 2 ^ k * e.d⟩ := by
      cases m with
      | ofNat n => simpa [Int.ofNat_eq_natCast] using hnat n
      | negSucc n =>
        rw [negSucc_zsmul, hnat (n + 1)]
        refine HeisenbergLex4Q.ext ?_ ?_ ?_ ?_ <;>
          simp only [HeisenbergLex4Q.neg_a, HeisenbergLex4Q.neg_b, HeisenbergLex4Q.neg_c,
            HeisenbergLex4Q.neg_d]
        · push_cast; ring
        · push_cast; ring
        · push_cast; ring
        · rw [show ((↑(n + 1) : ℚ) / 2 ^ k * e.b) * ((↑(n + 1) : ℚ) / 2 ^ k * e.c) =
              ((↑(n + 1) : ℚ) / 2 ^ k) ^ 2 * (e.b * e.c) by ring, hbc, mul_zero, add_zero]
          push_cast; ring
    exact hz ▸ H₁.zsmul_mem (hk k) m
  rintro ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd⟩
  have h1 := haxis ⟨1, 0, 0, 0⟩ (hsub ⟨1, 0, 0, 0⟩) (by norm_num) a ha
  have h2 := haxis ⟨0, 1, 0, 0⟩ (hsub ⟨0, 1, 0, 0⟩) (by norm_num) b hb
  have h3 := haxis ⟨0, 0, 1, 0⟩ (hsub ⟨0, 0, 1, 0⟩) (by norm_num) c hc
  have h4 := haxis ⟨0, 0, 0, 1⟩ (hsub ⟨0, 0, 0, 1⟩) (by norm_num) (d - b * c)
    (dyadicRat.sub_mem hd (dyadicRat.mul_mem hb hc))
  simp only [mul_one, mul_zero] at h1 h2 h3 h4
  have hdecomp : (⟨a, b, c, d⟩ : HeisenbergLex4Q) =
      ⟨a, 0, 0, 0⟩ + ⟨0, b, 0, 0⟩ + ⟨0, 0, c, 0⟩ + ⟨0, 0, 0, d - b * c⟩ := by
    refine HeisenbergLex4Q.ext ?_ ?_ ?_ ?_ <;>
      simp only [HeisenbergLex4Q.add_a, HeisenbergLex4Q.add_b, HeisenbergLex4Q.add_c,
        HeisenbergLex4Q.add_d] <;> ring
  rw [hdecomp]
  exact H₁.add_mem (H₁.add_mem (H₁.add_mem h1 h2) h3) h4

/-- Example 5.12 (`main.tex:459-460`): $M = \Gamma(\mathrm{HeisenbergLex4}, u)$ is symmetric,
linearly ordered, and not $2$-divisible. -/
theorem unitInterval_heisenbergLex4_example512 :
    let M := UnitIntervalPseudoMV HeisenbergLex4 HeisenbergLex4.unit
    IsSymmetricPseudoMV M ∧ IsPseudoMVChain M ∧ ¬ PseudoMVAlgebra.IsNDivisible 2 M := by
  intro M
  have h10 : (0 : HeisenbergLex4) < HeisenbergLex4.unit :=
    lt_of_le_of_ne HeisenbergLex4.fact_unit_nonneg.out fun h ↦
      absurd (congrArg HeisenbergLex4.a h) (by decide)
  have _ : Nontrivial M := ⟨⟨0, 1, fun h ↦ h10.ne (congrArg UnitIntervalPseudoMV.val h)⟩⟩
  refine ⟨HeisenbergLex4.isSymmetricPseudoMV_unitInterval,
    (isPseudoMVChain_iff_nontrivial_and_le_total (M := M)).mpr
      ⟨inferInstance, fun x y ↦ le_total x.val y.val⟩, fun hdiv ↦ ?_⟩
  obtain ⟨y, hy⟩ :=
    (UnitIntervalPseudoMV.isNDivisible_iff_forall_icc (n := 2) (by decide)).mp hdiv
      HeisenbergLex4.unit HeisenbergLex4.fact_unit_nonneg.out le_rfl
  have ha := congrArg HeisenbergLex4.a hy
  rw [two_nsmul, HeisenbergLex4.add_a, HeisenbergLex4.unit_a] at ha; omega

/-- Example 5.12 (`main.tex:460`): $C = \Gamma(\mathrm{heisenbergLex4D}, u)$ is $2$-divisible
as a pseudo MV-algebra. -/
theorem isNDivisible_two_unitInterval_heisenbergLex4D :
    PseudoMVAlgebra.IsNDivisible 2
      (UnitIntervalPseudoMV heisenbergLex4D heisenbergLex4DUnit) :=
  (UnitIntervalPseudoMV.isNDivisible_iff_forall_icc (n := 2) (by decide)).mpr fun x _ _ ↦
    isTwoDivisible_heisenbergLex4D x

/-- Example 5.12 (`main.tex:460`): $C = \Gamma(\mathrm{heisenbergLex4D}, u)$ is the least
$2$-divisible pseudo MV-subalgebra of $C$ containing the embedded image of
$M = \Gamma(\mathrm{HeisenbergLex4}, u)$. -/
theorem eq_top_of_isNDivisible_two_unitInterval_heisenbergLex4D
    {S : PseudoMVSubalgebra (UnitIntervalPseudoMV heisenbergLex4D heisenbergLex4DUnit)}
    (hdiv : PseudoMVAlgebra.IsNDivisible 2 S)
    (hM : ∀ x : UnitIntervalPseudoMV HeisenbergLex4 HeisenbergLex4.unit,
      UnitIntervalPseudoMV.mapHom heisenbergLex4UnitalToD x ∈ S) : S = ⊤ := by
  let C := UnitIntervalPseudoMV heisenbergLex4D heisenbergLex4DUnit
  have hhalf : ∀ {p q : C}, p ∈ S → 2 • q.val = p.val → q ∈ S := fun {p q} hp hq ↦ by
    obtain ⟨r, hr_def, hr_eq⟩ := (PseudoMVAlgebra.isNDivisible_iff 2).mp hdiv ⟨p, hp⟩
    have hr_defC : PseudoMVAlgebra.IsPartialNSMulDefined 2 (r : C) :=
      (PseudoMVAlgebra.isPartialNSMulDefined_succ_iff_pMul_eq_zero 1 _).mpr <| by
        rw [one_nsmul, ← PseudoMVSubalgebra.coe_pMul]
        exact congrArg Subtype.val (one_nsmul r ▸
          (PseudoMVAlgebra.isPartialNSMulDefined_succ_iff_pMul_eq_zero 1 r).mp hr_def)
    have h2r : 2 • (r : C).val = 2 • q.val := by
      have h2 := congrArg UnitIntervalPseudoMV.val
        (congrArg Subtype.val hr_eq : ((2 • r : S) : C) = p)
      rw [← UnitIntervalPseudoMV.val_nsmul_of_isPartialNSMulDefined hr_defC]
      have hsr : ((2 • r : S) : C) = 2 • (r : C) := by simp only [two_nsmul]; rfl
      rw [hsr] at h2; exact h2.trans hq.symm
    have hxy := congrArg Subtype.val h2r; simp only [two_nsmul, AddSubgroup.coe_add] at hxy
    have ha := congrArg HeisenbergLex4Q.a hxy; have hb := congrArg HeisenbergLex4Q.b hxy
    have hc := congrArg HeisenbergLex4Q.c hxy; have hd := congrArg HeisenbergLex4Q.d hxy
    simp only [HeisenbergLex4Q.add_a, HeisenbergLex4Q.add_b, HeisenbergLex4Q.add_c,
      HeisenbergLex4Q.add_d] at ha hb hc hd
    have hbc : (r : C).val.1.b = q.val.1.b ∧ (r : C).val.1.c = q.val.1.c :=
      ⟨by linarith, by linarith⟩
    rw [hbc.1, hbc.2] at hd
    exact (UnitIntervalPseudoMV.ext <| Subtype.ext <| HeisenbergLex4Q.ext
      (by linarith) hbc.1 hbc.2 (by linarith) : (r : C) = q).symm ▸ r.2
  have hadd : ∀ {p q z : C}, p ∈ S → q ∈ S → p.val.1 + q.val.1 = z.val.1 → z ∈ S :=
    fun {p q z} hp hq hz ↦ (UnitIntervalPseudoMV.ext <| by
      have hle : p.val + q.val ≤ heisenbergLex4DUnit :=
        Subtype.coe_le_coe.mp (by rw [AddSubgroup.coe_add, hz]; exact z.val_le_unit)
      rw [UnitIntervalPseudoMV.val_add, min_eq_left hle]; exact Subtype.ext hz : p + q = z) ▸
      S.add_mem hp hq
  have hsub : ∀ {p q z : C}, p ∈ S → q ∈ S → p.val.1 - q.val.1 = z.val.1 → z ∈ S :=
    fun {p q z} hp hq hz ↦ (UnitIntervalPseudoMV.ext <| by
      have hle : 0 ≤ p.val - q.val :=
        Subtype.coe_le_coe.mp (by rw [AddSubgroup.coe_sub, hz]; exact z.val_nonneg)
      rw [UnitIntervalPseudoMV.val_pMul, UnitIntervalPseudoMV.val_pNegL, sub_add_sub_cancel,
        max_eq_left hle]; exact Subtype.ext hz : pMul p (pNegL q) = z) ▸
      S.pMul_mem hp (S.pNegL_mem hq)
  have haxis : ∀ {e : C}, e ∈ S → e.val.1.b * e.val.1.c = 0 →
      ∀ (r : ℚ), r ∈ dyadicRat → 0 ≤ r → ∀ (z : C),
      z.val.1 = ⟨r * e.val.1.a, r * e.val.1.b, r * e.val.1.c, r * e.val.1.d⟩ → z ∈ S := by
    intro e heS hbc r hr hr0 z hz_eq
    obtain ⟨m, k, rfl⟩ := mem_dyadicRat.mp hr
    have hm0 : 0 ≤ m := by
      have h2k : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      exact_mod_cast (div_nonneg_iff.mp hr0).elim (·.1) fun h ↦ absurd h.2 (not_le.mpr h2k)
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hk_mem : ∀ j : ℕ, ∃ (q : C), q ∈ S ∧
        q.val.1 = ⟨e.val.1.a / 2 ^ j, e.val.1.b / 2 ^ j,
          e.val.1.c / 2 ^ j, e.val.1.d / 2 ^ j⟩ := fun j ↦ by
      induction j with
      | zero => exact ⟨e, heS, by ext <;> simp⟩
      | succ j ih =>
        obtain ⟨q, hqS, hq_eq⟩ := ih
        let q' : heisenbergLex4D := ⟨⟨q.val.1.a / 2, q.val.1.b / 2, q.val.1.c / 2, q.val.1.d / 2⟩,
          half_mem_dyadicRat q.val.2.1, half_mem_dyadicRat q.val.2.2.1,
          half_mem_dyadicRat q.val.2.2.2.1, half_mem_dyadicRat q.val.2.2.2.2⟩
        have hq'bc : q'.1.b * q'.1.c = 0 := by
          have hqbc : q.val.1.b * q.val.1.c = 0 := by
            rw [hq_eq]; dsimp; rw [div_mul_div_comm, hbc, zero_div]
          dsimp [q']; rw [div_mul_div_comm, hqbc, zero_div]
        have h2q' : 2 • q' = q.val := Subtype.ext <| by
          rw [two_nsmul, AddSubgroup.coe_add]
          exact HeisenbergLex4Q.ext (by dsimp [q']; linarith) (by dsimp [q']; linarith)
            (by dsimp [q']; linarith) (by dsimp [q'] at hq'bc ⊢; linarith)
        have h0q : (0 : heisenbergLex4D) ≤ q' := by
          by_contra hlt; have hlt' := lt_of_not_ge hlt
          exact not_lt.mpr q.val_nonneg (h2q' ▸ (by rw [two_nsmul]; exact add_neg hlt' hlt'))
        have hq'u : q' ≤ heisenbergLex4DUnit :=
          le_trans (le_add_of_nonneg_left h0q) (by rw [← two_nsmul, h2q']; exact q.val_le_unit)
        refine ⟨⟨q', h0q, hq'u⟩, hhalf hqS h2q', ?_⟩
        dsimp [q']; rw [hq_eq]; ext <;> (dsimp; rw [pow_succ, div_div])
    obtain ⟨q, hqS, hq_eq⟩ := hk_mem k
    have hqbc : q.val.1.b * q.val.1.c = 0 := by
      rw [hq_eq]; dsimp; rw [div_mul_div_comm, hbc, zero_div]
    have hns : n • q.val.1 = z.val.1 := by
      rw [nsmul_heisenbergLex4Q, hqbc, mul_zero, add_zero, hz_eq]; ext <;> (simp [hq_eq]; ring)
    have hle_u : n • q.val ≤ heisenbergLex4DUnit := Subtype.coe_le_coe.mp <| by
      change n • q.val.1 ≤ HeisenbergLex4Q.unit; rw [hns]; exact z.val_le_unit
    exact (UnitIntervalPseudoMV.ext <| Subtype.ext <| by
      rw [UnitIntervalPseudoMV.val_nsmul, inf_eq_left.mpr hle_u]; exact hns : n • q = z) ▸
      S.nsmul_mem hqS n
  have hle0 : ∀ {w : HeisenbergLex4Q}, (0 : HeisenbergLex4Q) ≤ w ↔
      0 < w.a ∨ (w.a = 0 ∧ (0 < w.b ∨ (w.b = 0 ∧ (0 < w.c ∨ (w.c = 0 ∧ 0 ≤ w.d))))) := by
    intro w; rw [HeisenbergLex4Q.le_def, HeisenbergLex4Q.zero_a, HeisenbergLex4Q.zero_b,
      HeisenbergLex4Q.zero_c, HeisenbergLex4Q.zero_d]; simp only [eq_comm]
  have hle1 : ∀ {w : HeisenbergLex4Q}, w ≤ HeisenbergLex4Q.unit ↔
      w.a < 1 ∨ (w.a = 1 ∧ (w.b < 0 ∨ (w.b = 0 ∧ (w.c < 0 ∨ (w.c = 0 ∧ w.d ≤ 0))))) := fun {w} ↦ by
    rw [HeisenbergLex4Q.le_def, HeisenbergLex4Q.unit_a, HeisenbergLex4Q.unit_b,
      HeisenbergLex4Q.unit_c, HeisenbergLex4Q.unit_d]
  have h0lt1 : ∀ {w : HeisenbergLex4Q}, w.a = 0 → w ≤ HeisenbergLex4Q.unit := fun h ↦
    hle1.mpr (Or.inl (h ▸ zero_lt_one))
  let mkC (w : HeisenbergLex4Q) (hw : w ∈ heisenbergLex4D) (hw0 : 0 ≤ w)
      (hwu : w ≤ HeisenbergLex4Q.unit) : C :=
    ⟨⟨w, hw⟩, Subtype.coe_le_coe.mp hw0, Subtype.coe_le_coe.mp hwu⟩
  have hM_mem : ∀ (p : HeisenbergLex4) (hp0 : 0 ≤ p) (hpu : p ≤ HeisenbergLex4.unit),
      ∃ q : C, q ∈ S ∧ q.val.1 = ⟨p.a, p.b, p.c, p.d⟩ := fun p hp0 hpu ↦
    ⟨UnitIntervalPseudoMV.mapHom heisenbergLex4UnitalToD ⟨p, hp0, hpu⟩, hM ⟨p, hp0, hpu⟩, by
      rw [congrArg Subtype.val
        (UnitIntervalPseudoMV.val_mapHom_apply heisenbergLex4UnitalToD _)]; rfl⟩
  obtain ⟨e₂, he2, he2_eq⟩ := hM_mem ⟨0, 1, 0, 0⟩
    ((HeisenbergLex4.le_def _ _).mpr (Or.inr ⟨rfl, Or.inl (by decide)⟩))
    ((HeisenbergLex4.le_def _ _).mpr (Or.inl (by decide)))
  obtain ⟨e₃, he3, he3_eq⟩ := hM_mem ⟨0, 0, 1, 0⟩
    ((HeisenbergLex4.le_def _ _).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by decide)⟩⟩))
    ((HeisenbergLex4.le_def _ _).mpr (Or.inl (by decide)))
  obtain ⟨e₄, he4, he4_eq⟩ := hM_mem ⟨0, 0, 0, 1⟩
    ((HeisenbergLex4.le_def _ _).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, by decide⟩⟩⟩))
    ((HeisenbergLex4.le_def _ _).mpr (Or.inl (by decide)))
  have hD : ∀ {d : ℚ} (hd : d ∈ dyadicRat) (hd0 : 0 ≤ d),
      mkC ⟨0, 0, 0, d⟩ ⟨dyadicRat.zero_mem, dyadicRat.zero_mem, dyadicRat.zero_mem, hd⟩
        (hle0.mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, hd0⟩⟩⟩)) (h0lt1 rfl) ∈ S :=
    fun hd hd0 ↦ haxis he4 (by rw [he4_eq]; norm_num) _ hd hd0 _
      (by rw [he4_eq]; exact HeisenbergLex4Q.ext (by ring) (by ring) (by ring) (by ring))
  have h00 : ∀ z : C, z.val.1.a = 0 → z.val.1.b = 0 → z ∈ S := fun z ha hb ↦ by
    have hc0 : 0 ≤ z.val.1.c := (hle0.mp (Subtype.coe_le_coe.mpr z.val_nonneg)).elim
      (fun h ↦ (h.ne' ha).elim) fun ⟨_, h⟩ ↦
        h.elim (fun h' ↦ (h'.ne' hb).elim) fun ⟨_, h'⟩ ↦ h'.elim le_of_lt (·.1.symm.le)
    rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
    · have hd0 : 0 ≤ z.val.1.d := (hle0.mp (Subtype.coe_le_coe.mpr z.val_nonneg)).elim
        (fun h ↦ (h.ne' ha).elim) fun ⟨_, h⟩ ↦
          h.elim (fun h' ↦ (h'.ne' hb).elim) fun ⟨_, h'⟩ ↦
            h'.elim (fun h'' ↦ (h''.ne hc_eq).elim) (·.2)
      exact (UnitIntervalPseudoMV.ext (Subtype.ext (HeisenbergLex4Q.ext ha hb hc_eq.symm rfl)) :
        z = mkC ⟨0, 0, 0, z.val.1.d⟩ ⟨dyadicRat.zero_mem, dyadicRat.zero_mem,
          dyadicRat.zero_mem, z.val.2.2.2.2⟩
          (hle0.mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, hd0⟩⟩⟩)) (h0lt1 rfl)) ▸
        hD z.val.2.2.2.2 hd0
    · have hcC : mkC ⟨0, 0, z.val.1.c, 0⟩ ⟨dyadicRat.zero_mem, dyadicRat.zero_mem,
          z.val.2.2.2.1, dyadicRat.zero_mem⟩
          (hle0.mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hc_pos⟩⟩)) (h0lt1 rfl) ∈ S :=
        haxis he3 (by rw [he3_eq]; norm_num) _ z.val.2.2.2.1 hc_pos.le _
          (by rw [he3_eq]; exact HeisenbergLex4Q.ext (by ring) (by ring) (by ring) (by ring))
      rcases le_or_gt 0 z.val.1.d with hd0 | hd0
      · exact hadd hcC (hD z.val.2.2.2.2 hd0) (by
          refine HeisenbergLex4Q.ext ?_ ?_ ?_ ?_ <;> simp [mkC, ha, hb])
      · exact hsub hcC (hD (dyadicRat.neg_mem z.val.2.2.2.2) (by linarith)) (by
          refine HeisenbergLex4Q.ext ?_ ?_ ?_ ?_ <;> simp [mkC, ha, hb])
  have hzero_a : ∀ z : C, z.val.1.a = 0 → z ∈ S := fun z ha ↦ by
    have hb0 : 0 ≤ z.val.1.b := (hle0.mp (Subtype.coe_le_coe.mpr z.val_nonneg)).elim
      (fun h ↦ (h.ne' ha).elim) fun ⟨_, h⟩ ↦ h.elim le_of_lt (·.1.symm.le)
    rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
    · exact h00 z ha hb_eq.symm
    · have hbB : mkC ⟨0, z.val.1.b, 0, 0⟩ ⟨dyadicRat.zero_mem, z.val.2.2.1,
          dyadicRat.zero_mem, dyadicRat.zero_mem⟩ (hle0.mpr (Or.inr ⟨rfl, Or.inl hb_pos⟩))
          (h0lt1 rfl) ∈ S := haxis he2 (by rw [he2_eq]; norm_num) _ z.val.2.2.1 hb_pos.le _
        (by rw [he2_eq]; exact HeisenbergLex4Q.ext (by ring) (by ring) (by ring) (by ring))
      let w : HeisenbergLex4Q := ⟨0, 0, z.val.1.c, z.val.1.d - z.val.1.b * z.val.1.c⟩
      have hw_mem : w ∈ heisenbergLex4D :=
        ⟨dyadicRat.zero_mem, dyadicRat.zero_mem, z.val.2.2.2.1,
          dyadicRat.sub_mem z.val.2.2.2.2 (dyadicRat.mul_mem z.val.2.2.1 z.val.2.2.2.1)⟩
      rcases le_or_gt (0 : HeisenbergLex4Q) w with hw0 | hw0
      · exact hadd hbB (h00 (mkC w hw_mem hw0 (h0lt1 rfl)) rfl rfl) (by
          refine HeisenbergLex4Q.ext ?_ ?_ ?_ ?_ <;> simp [mkC, w, ha])
      · exact hsub hbB (h00 (mkC (-w) (heisenbergLex4D.neg_mem hw_mem) (neg_pos.mpr hw0).le
          (h0lt1 (by simp [w]))) (by simp [mkC, w]) (by simp [mkC, w])) (by
          refine HeisenbergLex4Q.ext ?_ ?_ ?_ ?_ <;> simp [mkC, w, ha])
  refine PseudoMVSubalgebra.ext fun x ↦ ⟨fun _ ↦ PseudoMVSubalgebra.mem_top x, fun _ ↦ ?_⟩
  have ha0 : 0 ≤ x.val.1.a := (hle0.mp (Subtype.coe_le_coe.mpr x.val_nonneg)).elim
    le_of_lt (·.1.symm.le)
  have ha1 : x.val.1.a ≤ 1 := (hle1.mp (Subtype.coe_le_coe.mpr x.val_le_unit)).elim
    le_of_lt (·.1.le)
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · exact hzero_a x ha_eq.symm
  · rcases eq_or_lt_of_le ha1 with ha_eq | ha_lt
    · have hpL : pNegL x ∈ S := hzero_a (pNegL x) (by
        rw [UnitIntervalPseudoMV.val_pNegL, AddSubgroup.coe_sub, HeisenbergLex4Q.sub_a]
        simp [heisenbergLex4DUnit, HeisenbergLex4Q.unit_a, ha_eq])
      have hback : pNegR (pNegL x) = x := UnitIntervalPseudoMV.ext <| by
        rw [UnitIntervalPseudoMV.val_pNegR, UnitIntervalPseudoMV.val_pNegL, neg_sub, sub_add_cancel]
      exact hback ▸ S.pNegR_mem hpL
    · have haA : mkC ⟨x.val.1.a, 0, 0, 0⟩ ⟨x.val.2.1, dyadicRat.zero_mem,
          dyadicRat.zero_mem, dyadicRat.zero_mem⟩ (hle0.mpr (Or.inl ha_pos))
          (hle1.mpr (Or.inl ha_lt)) ∈ S :=
        haxis S.one_mem (by
          rw [UnitIntervalPseudoMV.val_one]
          simp [heisenbergLex4DUnit, HeisenbergLex4Q.unit_b, HeisenbergLex4Q.unit_c]) _
          x.val.2.1 ha_pos.le _ (by
          rw [UnitIntervalPseudoMV.val_one]
          refine HeisenbergLex4Q.ext ?_ ?_ ?_ ?_ <;>
            simp [heisenbergLex4DUnit, HeisenbergLex4Q.unit_a, HeisenbergLex4Q.unit_b,
              HeisenbergLex4Q.unit_c, HeisenbergLex4Q.unit_d, mkC])
      let w : HeisenbergLex4Q := ⟨0, x.val.1.b, x.val.1.c, x.val.1.d⟩
      have hw_mem : w ∈ heisenbergLex4D :=
        ⟨dyadicRat.zero_mem, x.val.2.2.1, x.val.2.2.2.1, x.val.2.2.2.2⟩
      rcases le_or_gt (0 : HeisenbergLex4Q) w with hw0 | hw0
      · exact hadd haA (hzero_a (mkC w hw_mem hw0 (h0lt1 rfl)) rfl) (by
          refine HeisenbergLex4Q.ext ?_ ?_ ?_ ?_ <;> simp [mkC, w])
      · exact hsub haA (hzero_a (mkC (-w) (heisenbergLex4D.neg_mem hw_mem) (neg_pos.mpr hw0).le
          (h0lt1 (by simp [w]))) (by simp [mkC, w])) (by
          refine HeisenbergLex4Q.ext ?_ ?_ ?_ ?_ <;> simp [mkC, w])

end Example512MinimalDyadicHeisenberg

end Papers.arxiv_2306_06114
