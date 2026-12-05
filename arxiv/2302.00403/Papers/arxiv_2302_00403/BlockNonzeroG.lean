module

public import Papers.arxiv_2302_00403.Preliminaries
public import Papers.arxiv_2302_00403.BlockAlgebra

/-!
# Transposed Poisson Structures on Block Lie Algebras ($g \neq 0$)

This module formalizes Section 3.2.2 ($g \neq 0$) of Kaygorodov and Khrypchenko,
*Transposed Poisson structures on generalized Witt algebras and Block Lie algebras*
(`arXiv:2302.00403`) under standard Lean axioms.

When $g \neq 0$ over a characteristic-zero field $F$, Block's Lie condition provides an additive
map $h : A \to F$ such that $f(a, b) = g(a) h(b) - g(b) h(a)$. Under non-degeneracy of $f$,
each level set $A_{(\lambda, \mu)} = \{a \in A \mid g(a) = \lambda \wedge h(a) = \mu\}$ has at
most one element, every degree-$a$ ($a \neq 0$) homogeneous $\frac{1}{2}$-derivation vanishes
outside $a \in A_{(0, 1)}$ acting on $u_x$ with $x \in A_{(0, -2)}$, and every degree-$0$
$\frac{1}{2}$-derivation is a scalar multiple of $\mathrm{id}$. Consequently,
$$\Delta(L) = \mathrm{span}_F\bigl(\{\mathrm{id}\} \cup
  \{\alpha_{(a, b)} \mid a \in A_{(0, -2)},\ b \in A_{(0, -1)}\}\bigr),$$
and the transposed Poisson structures on $L(A, g, f)$ vanish whenever $A_{(0, -1)} = \emptyset$,
and otherwise coincide with usual Poisson structures obtained by extending symmetric bilinear
products on the complement $V = \mathrm{span}_F\{u_a \mid g(a) = h(a) + 2 = 0\}$ of $[L, L]$ with
values in $Z(L) = \mathrm{span}_F\{u_a \mid g(a) = h(a) + 1 = 0\}$ by zero.

## Main declarations

All declarations live in `Papers.arxiv_2302_00403.BlockAlg`:

* `gradeCoeff_eq_zero_of_mul_ne_zero`,
  `apply_u_eq_zero_of_mul_ne_zero`,
  `gradeCoeff_eq_zero_of_mul_eq_zero`,
  `gradeCoeff_zero_eq_of_g_ne_zero`,
  `homogComponent_zero_eq_smul_id_of_g_ne_zero`:
  vanishing and scalar-identity characterization of homogeneous $\frac{1}{2}$-derivations for
  $g \neq 0$.
* `levelSet`, `levelSet_def`, `mem_levelSet_iff`, `subsingleton_levelSet`:
  level sets $A_{(\lambda, \mu)}$ and their subsingleton property under non-degenerate $f$.
* `alphaPair`, `alphaPair_def`, `alphaPair_u_self`, `alphaPair_u_of_ne`,
  `isDeltaDerivation_alphaPair`, `deltaDerivationSubmodule_eq_of_g_ne_zero`:
  the rank-one $\frac{1}{2}$-derivations $\alpha_{(a, b)}$ and full description of $\Delta(L)$
  when $g \neq 0$.
* `complementSubmodule`, `complementSubmodule_def`, `mem_complementSubmodule_iff`,
  `u_mem_complementSubmodule_iff`, `isCompl_complementSubmodule_derivedSeries_one`,
  `center_le_derivedSeries_one_of_g_ne_zero`:
  the canonical complement $V$ of $[L, L]$ and inclusion $Z(L) \le [L, L]$.
* `eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint`,
  `isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero`,
  `isPoissonMul_of_isTransposedPoissonMul_of_g_ne_zero`:
  classification of transposed Poisson structures on $L(A, g, f)$ for $g \neq 0$ and automatic
  Poisson compatibility.
* `mem_levelSet_BAlg_neg_one_iff`, `mem_levelSet_BAlg_neg_two_iff`,
  `exists_isTransposedPoissonAlgebra_BAlg_iff`,
  `eq_zero_of_isTransposedPoissonMul_BAlg_complex`,
  `exists_isTransposedPoissonAlgebra_BAlg_complex_iff`,
  `mem_levelSet_BAlg_one_neg_one`, `mem_levelSet_BAlg_one_neg_two`,
  `bAlgOneStar`, `bAlgOneMul`, `bAlgOneMul_u_neg_two_self`,
  `isTransposedPoissonAlgebra_bAlgOneMul`, `forall_not_levelSet_BAlg_inv_two`,
  `eq_zero_of_isTransposedPoissonMul_BAlg_inv_two`:
  general $\mathcal{B}(q)$ ($q \neq 0$) level-set characterization, complex existence
  equivalence, and concrete witnesses on $\mathcal{B}(1)$ and $\mathcal{B}(1/2)$ over $\mathbb{Q}$.

## Source correspondence

From `main.tex`:
* : `gradeCoeff_eq_zero_of_mul_ne_zero` (the assumption $a \neq 0$
  follows automatically from $g(x) f(a, x) \neq 0$), `apply_u_eq_zero_of_mul_ne_zero`.
* : `gradeCoeff_eq_zero_of_mul_eq_zero`.
* : `gradeCoeff_zero_eq_of_g_ne_zero`,
  `homogComponent_zero_eq_smul_id_of_g_ne_zero`.
* : `levelSet`, `subsingleton_levelSet`, `alphaPair`,
  `isDeltaDerivation_alphaPair` (established over any commutative ring without needing $g \neq 0$).
* : `deltaDerivationSubmodule_eq_of_g_ne_zero`.
*  and Theorem B(ii)--(iii): `complementSubmodule`,
  `isCompl_complementSubmodule_derivedSeries_one`, `center_le_derivedSeries_one_of_g_ne_zero`,
  `eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint`,
  `isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero`,
  `isPoissonMul_of_isTransposedPoissonMul_of_g_ne_zero`. (In the introduction, Theorem B(iii)
  prints $(g(a), h(a)) \neq (0, -1)$ for the intended $(g(a), h(a)) = (0, -1)$ of
  .)
* Remark on $\mathcal{B}(q)$ ($q \neq 0$): `mem_levelSet_BAlg_neg_one_iff`,
  `mem_levelSet_BAlg_neg_two_iff`, `exists_isTransposedPoissonAlgebra_BAlg_iff`,
  `eq_zero_of_isTransposedPoissonMul_BAlg_complex`,
  `exists_isTransposedPoissonAlgebra_BAlg_complex_iff`,
  `mem_levelSet_BAlg_one_neg_one`, `mem_levelSet_BAlg_one_neg_two`,
  `bAlgOneStar`, `bAlgOneMul`, `bAlgOneMul_u_neg_two_self`,
  `isTransposedPoissonAlgebra_bAlgOneMul`, `forall_not_levelSet_BAlg_inv_two`,
  `eq_zero_of_isTransposedPoissonMul_BAlg_inv_two`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2302_00403

namespace BlockAlg

open LieAlgebra LieAlgebra.BlockLie Prelim

/-! ### 1. Homogeneous $\frac{1}{2}$-Derivations for $g \neq 0$ -/

section HomogeneousGNeZero

private lemma coeff_zero_step {F A : Type*} [CommRing F] [AddCommGroup A]
    {g : A →+ F} {f : A →+ A →+ F} (hf : ∀ c : A, f c c = 0) {a : A} {d : A → F}
    (hcoeff : ∀ x y : A, 2 * (f x y + g (x - y)) * d (x + y) =
      (f (a + x) y + g (a + x - y)) * d x + (f x (a + y) + g (x - a - y)) * d y)
    (z : A) : g (a - z) * d z = (f a z + g (a - z)) * d 0 := by
  have hz := hcoeff z 0
  have hfz0 : f z 0 = 0 := map_zero (f z)
  have hfaz0 : f (a + z) 0 = 0 := map_zero (f (a + z))
  have hfza : f z a = -f a z := apply_comm_neg_of_apply_self hf z a
  simp only [sub_zero, add_zero, hfz0, hfaz0, zero_add, hfza] at hz
  rw [map_add g a z, map_sub g z a] at hz
  rw [map_sub g a z]
  linear_combination -hz

private lemma coeff_neg_step {F A : Type*} [CommRing F] [AddCommGroup A]
    {g : A →+ F} {f : A →+ A →+ F} (hf : ∀ c : A, f c c = 0) {a : A} {d : A → F}
    (hcoeff : ∀ x y : A, 2 * (f x y + g (x - y)) * d (x + y) =
      (f (a + x) y + g (a + x - y)) * d x + (f x (a + y) + g (x - a - y)) * d y)
    (x : A) :
    4 * g x * d 0 = (-f a x + (g a + 2 * g x)) * d x + (-f a x + (2 * g x - g a)) * d (-x) := by
  have hxn := hcoeff x (-x)
  have hfxn : f x (-x) = 0 := by rw [map_neg, hf x, neg_zero]
  have hfzx : f (a + x) (-x) = -f a x := by
    rw [map_add, AddMonoidHom.add_apply, map_neg, map_neg, hf x, neg_zero, add_zero]
  have hfxz : f x (a + -x) = -f a x := by
    rw [map_add, map_neg, hf x, neg_zero, add_zero, apply_comm_neg_of_apply_self hf x a]
  have hgx1 : g (x - -x) = 2 * g x := by
    rw [sub_neg_eq_add, map_add, two_mul]
  have hgx2 : g (a + x - -x) = g a + 2 * g x := by
    rw [sub_neg_eq_add, map_add, map_add, two_mul, add_assoc]
  have hgx3 : g (x - a - -x) = 2 * g x - g a := by
    rw [sub_neg_eq_add, map_add, map_sub]
    ring
  rw [hfxn, hgx1, zero_add, add_neg_cancel, hfzx, hgx2, hfxz, hgx3] at hxn
  linear_combination hxn

private lemma exists_int_mem_avoid_one {F : Type*} [Field F] [CharZero F]
    (s : Finset ℤ) (hs : 1 < s.card) {a₁ b₁ : F} (h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) :
    ∃ k ∈ s, (k : F) * a₁ + b₁ ≠ 0 := by
  classical
  let bad := s.filter fun k : ℤ ↦ (k : F) * a₁ + b₁ = 0
  have hbad : bad.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
    simp only [bad, Finset.mem_filter] at hk₁ hk₂
    rcases h₁ with ha | hb
    · have hk : ((k₁ : F) - (k₂ : F)) * a₁ = 0 := by
        calc ((k₁ : F) - (k₂ : F)) * a₁ = ((k₁ : F) * a₁ + b₁) - ((k₂ : F) * a₁ + b₁) := by ring
          _ = 0 - 0 := by rw [hk₁.2, hk₂.2]
          _ = 0 := sub_zero 0
      exact Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right ha))
    · have hk : ((k₁ : F) - (k₂ : F)) * a₁ = 0 := by
        calc ((k₁ : F) - (k₂ : F)) * a₁ = ((k₁ : F) * a₁ + b₁) - ((k₂ : F) * a₁ + b₁) := by ring
          _ = 0 - 0 := by rw [hk₁.2, hk₂.2]
          _ = 0 := sub_zero 0
      have ha0 : a₁ = 0 → False := by
        intro ha
        rw [ha, mul_zero, zero_add] at hk₁
        exact hb hk₁.2
      exact Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right ha0))
  have hpos : (s \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : s.card ≤ bad.card := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨k, hk⟩ := hpos
  rw [Finset.mem_sdiff] at hk
  refine ⟨k, hk.1, fun hzero ↦ hk.2 ?_⟩
  exact Finset.mem_filter.mpr ⟨hk.1, hzero⟩

private lemma exists_int_mem_avoid_two {F : Type*} [Field F] [CharZero F]
    (s : Finset ℤ) (hs : 2 < s.card)
    {a₁ b₁ a₂ b₂ : F} (h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) (h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0) :
    ∃ k ∈ s, (k : F) * a₁ + b₁ ≠ 0 ∧ (k : F) * a₂ + b₂ ≠ 0 := by
  classical
  let bad₁ := s.filter fun k : ℤ ↦ (k : F) * a₁ + b₁ = 0
  let bad₂ := s.filter fun k : ℤ ↦ (k : F) * a₂ + b₂ = 0
  have hle_one : ∀ a b : F, (a ≠ 0 ∨ b ≠ 0) →
      (s.filter fun k : ℤ ↦ (k : F) * a + b = 0).card ≤ 1 := by
    intro a b hab
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
    simp only [Finset.mem_filter] at hk₁ hk₂
    have ha : a ≠ 0 := by
      rcases hab with ha | hb
      · exact ha
      · intro ha0; rw [ha0, mul_zero, zero_add] at hk₁; exact hb hk₁.2
    have hk : ((k₁ : F) - (k₂ : F)) * a = 0 := by
      calc ((k₁ : F) - (k₂ : F)) * a = ((k₁ : F) * a + b) - ((k₂ : F) * a + b) := by ring
        _ = 0 - 0 := by rw [hk₁.2, hk₂.2]
        _ = 0 := sub_zero 0
    exact Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right ha))
  have hb1 : bad₁.card ≤ 1 := hle_one a₁ b₁ h₁
  have hb2 : bad₂.card ≤ 1 := hle_one a₂ b₂ h₂
  have hpos : (s \ (bad₁ ∪ bad₂)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : s.card ≤ (bad₁ ∪ bad₂).card :=
      Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hle2 : (bad₁ ∪ bad₂).card ≤ bad₁.card + bad₂.card := Finset.card_union_le bad₁ bad₂
    omega
  obtain ⟨k, hk⟩ := hpos
  rw [Finset.mem_sdiff, Finset.mem_union] at hk
  refine ⟨k, hk.1, fun hz1 ↦ hk.2 (Or.inl ?_), fun hz2 ↦ hk.2 (Or.inr ?_)⟩
  · exact Finset.mem_filter.mpr ⟨hk.1, hz1⟩
  · exact Finset.mem_filter.mpr ⟨hk.1, hz2⟩

/-- Over a characteristic-zero field `F`, for any degree-`a` homogeneous `2⁻¹`-derivation `φ` of
`BlockLie g f hf hgf` satisfying `φ (u b) = d b • u (a + b)`, if `g x * f a x ≠ 0` then `d x = 0`
(the source hypothesis `a ≠ 0` follows automatically from `g x * f a x ≠ 0`). -/
theorem gradeCoeff_eq_zero_of_mul_ne_zero {F A : Type*} [Field F] [CharZero F] [AddCommGroup A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    {a x : A} (hxf : g x * f a x ≠ 0)
    {φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} {d : A → F}
    (hφ : ∀ b : A, φ (u b) = d b • u (a + b))
    (hΔ : LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ) : d x = 0 := by
  have hgx : g x ≠ 0 := left_ne_zero_of_mul hxf
  have hfax : f a x ≠ 0 := right_ne_zero_of_mul hxf
  have hcoeff := (isDeltaDerivation_inv_two_iff_coeff (two_ne_zero) hφ).mp hΔ
  have h1 : ∀ z : A, g (a - z) * d z = (f a z + g (a - z)) * d 0 := coeff_zero_step hf hcoeff
  have hx1 : g (a - x) * d x = (f a x + g (a - x)) * d 0 := h1 x
  have hx2 : g (a + x) * d (-x) = (-f a x + g (a + x)) * d 0 := by
    have h := h1 (-x)
    rwa [sub_neg_eq_add, map_neg] at h
  have hneg := coeff_neg_step hf hcoeff x
  have hprod : g (a - x) * g (a + x) * (4 * g x * d 0) =
      (-f a x + (g a + 2 * g x)) * g (a + x) * (g (a - x) * d x) +
        (-f a x + (2 * g x - g a)) * g (a - x) * (g (a + x) * d (-x)) := by
    linear_combination (g (a - x) * g (a + x)) * hneg
  rw [hx1, hx2, map_sub g a x, map_add g a x] at hprod
  have hpoly1 :
      ((-f a x + (g a + 2 * g x)) * (g a + g x) * ((f a x + (g a - g x)) * d 0) +
        (-f a x + (2 * g x - g a)) * (g a - g x) * ((-f a x + (g a + g x)) * d 0)) -
        (g a - g x) * (g a + g x) * (4 * g x * d 0) =
        2 * g x * f a x * (3 * g x - f a x) * d 0 := by ring
  have hzero1 : (2 * g x * f a x) * ((3 * g x - f a x) * d 0) = 0 := by
    calc (2 * g x * f a x) * ((3 * g x - f a x) * d 0)
        = 2 * g x * f a x * (3 * g x - f a x) * d 0 := by ring
      _ = ((-f a x + (g a + 2 * g x)) * (g a + g x) * ((f a x + (g a - g x)) * d 0) +
            (-f a x + (2 * g x - g a)) * (g a - g x) * ((-f a x + (g a + g x)) * d 0)) -
            (g a - g x) * (g a + g x) * (4 * g x * d 0) := hpoly1.symm
      _ = 0 := by rw [hprod, sub_self]
  have h3d0 : (3 * g x - f a x) * d 0 = 0 := by
    have hne : (2 : F) * g x * f a x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hgx) hfax
    exact (mul_eq_zero.mp hzero1).resolve_left hne
  by_cases hcase : f a x = 3 * g x
  · have hk_rel : ∀ k : ℤ,
        (g a - (k : F) * g x) * d (k • x) = (2 * (k : F) * g x + g a) * d 0 := by
      intro k
      have hk := h1 (k • x)
      rw [map_sub g a (k • x), map_zsmul g k x, map_zsmul (f a) k x, zsmul_eq_mul,
        zsmul_eq_mul, hcase] at hk
      linear_combination hk
    have hk1 := hk_rel 1
    have hk2 := hk_rel 2
    have hk3 := hk_rel 3
    simp only [Int.cast_one, one_mul, one_zsmul, Int.cast_ofNat, mul_one] at hk1 hk2 hk3
    have h2x := hcoeff x ((2 : ℤ) • x)
    have hfx2 : f x ((2 : ℤ) • x) = 0 := by
      rw [map_zsmul, zsmul_eq_mul, hf x, mul_zero]
    have hfa2 : f (a + x) ((2 : ℤ) • x) = 6 * g x := by
      rw [map_zsmul, zsmul_eq_mul, map_add, AddMonoidHom.add_apply, hf x, add_zero, hcase]
      ring
    have hfxa2 : f x (a + (2 : ℤ) • x) = -3 * g x := by
      rw [map_add, apply_comm_neg_of_apply_self hf x a, map_zsmul, zsmul_eq_mul, hf x,
        mul_zero, add_zero, hcase]
      ring
    have hg1 : g (x - (2 : ℤ) • x) = -g x := by
      rw [map_sub, map_zsmul, zsmul_eq_mul]; ring
    have hg2 : g (a + x - (2 : ℤ) • x) = g a - g x := by
      rw [map_sub, map_add, map_zsmul, zsmul_eq_mul]; ring
    have hg3 : g (x - a - (2 : ℤ) • x) = -(g a + g x) := by
      rw [map_sub, map_sub, map_zsmul, zsmul_eq_mul]; ring
    have hx2_sum : x + (2 : ℤ) • x = (3 : ℤ) • x := by
      rw [show (3 : ℤ) = 1 + 2 by ring, add_zsmul, one_zsmul]
    rw [hfx2, hg1, zero_add, hx2_sum, hfa2, hg2, hfxa2, hg3] at h2x
    have hstep2 : -2 * g x * d ((3 : ℤ) • x) =
        (5 * g x + g a) * d x - (4 * g x + g a) * d ((2 : ℤ) • x) := by
      linear_combination h2x
    have hprod2 :
        -2 * g x * (g a - g x) * (g a - 2 * g x) * ((g a - 3 * g x) * d ((3 : ℤ) • x)) =
          (5 * g x + g a) * (g a - 2 * g x) * (g a - 3 * g x) * ((g a - g x) * d x) -
            (4 * g x + g a) * (g a - g x) * (g a - 3 * g x) *
              ((g a - 2 * g x) * d ((2 : ℤ) • x)) := by
      linear_combination (g a - g x) * (g a - 2 * g x) * (g a - 3 * g x) * hstep2
    rw [hk1, hk2, hk3] at hprod2
    have hpoly2 :
        ((5 * g x + g a) * (g a - 2 * g x) * (g a - 3 * g x) * ((2 * g x + g a) * d 0) -
          (4 * g x + g a) * (g a - g x) * (g a - 3 * g x) * ((2 * 2 * g x + g a) * d 0)) -
          -2 * g x * (g a - g x) * (g a - 2 * g x) * ((2 * 3 * g x + g a) * d 0) =
          36 * g x ^ 4 * d 0 := by ring
    have hd0_zero : 36 * g x ^ 4 * d 0 = 0 := by
      rw [← hpoly2, hprod2, sub_self]
    have h36 : (36 : F) ≠ 0 := by norm_num
    have hd0 : d 0 = 0 :=
      (mul_eq_zero.mp hd0_zero).resolve_left (mul_ne_zero h36 (pow_ne_zero 4 hgx))
    by_cases hga : g a = g x
    · have hd2 : d ((2 : ℤ) • x) = 0 := by
        rw [hd0, mul_zero, hga] at hk2
        have hne : g x - 2 * g x ≠ 0 := by
          rw [show g x - 2 * g x = -g x by ring]
          exact neg_ne_zero.mpr hgx
        exact (mul_eq_zero.mp hk2).resolve_left hne
      have hd3 : d ((3 : ℤ) • x) = 0 := by
        rw [hd0, mul_zero, hga] at hk3
        have hne : g x - 3 * g x ≠ 0 := by
          rw [show g x - 3 * g x = -2 * g x by ring]
          exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hgx
        exact (mul_eq_zero.mp hk3).resolve_left hne
      rw [hd3, hd2, mul_zero, mul_zero, sub_zero, hga] at hstep2
      have h6 : 6 * g x ≠ 0 := mul_ne_zero (by norm_num) hgx
      have hstep' : 6 * g x * d x = 0 := by linear_combination -hstep2
      exact (mul_eq_zero.mp hstep').resolve_left h6
    · rw [hd0, mul_zero] at hk1
      exact (mul_eq_zero.mp hk1).resolve_left (sub_ne_zero.mpr hga)
  · have h3ne : 3 * g x - f a x ≠ 0 := sub_ne_zero.mpr (Ne.symm hcase)
    have hd0 : d 0 = 0 := (mul_eq_zero.mp h3d0).resolve_left h3ne
    by_cases hga : g a = g x
    · have hdxn : d (-x) = 0 := by
        rw [hd0, mul_zero, map_add, hga, ← two_mul] at hx2
        exact (mul_eq_zero.mp hx2).resolve_left (mul_ne_zero two_ne_zero hgx)
      rw [hd0, mul_zero, hdxn, mul_zero, add_zero, hga] at hneg
      have h3 : -f a x + (g x + 2 * g x) ≠ 0 := by
        intro hz
        apply hcase
        linear_combination -hz
      exact (mul_eq_zero.mp hneg.symm).resolve_left h3
    · rw [hd0, mul_zero, map_sub] at hx1
      exact (mul_eq_zero.mp hx1).resolve_left (sub_ne_zero.mpr hga)

/-- Evaluation form of `gradeCoeff_eq_zero_of_mul_ne_zero`: under the same hypotheses,
`φ (u x) = 0`. -/
theorem apply_u_eq_zero_of_mul_ne_zero {F A : Type*} [Field F] [CharZero F] [AddCommGroup A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    {a x : A} (hxf : g x * f a x ≠ 0)
    {φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} {d : A → F}
    (hφ : ∀ b : A, φ (u b) = d b • u (a + b))
    (hΔ : LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ) : φ (u x) = 0 := by
  rw [hφ x, gradeCoeff_eq_zero_of_mul_ne_zero hxf hφ hΔ, zero_smul]

/-- Over a characteristic-zero field `F`, when `g ≠ 0`, `f` is non-degenerate, and
`f a b = g a * h b - g b * h a`, if `a ≠ 0` and `g x * f a x = 0`, then any degree-`a`
homogeneous `2⁻¹`-derivation coefficient satisfies `d x = 0` unless
`g a = 0 ∧ g x = 0 ∧ h a = 1 ∧ h x = -2`. -/
theorem gradeCoeff_eq_zero_of_mul_eq_zero {F A : Type*} [Field F] [CharZero F] [AddCommGroup A]
    {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    (hfnd : IsNondegenerate f) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a}
    {a x : A} (ha : a ≠ 0) (hxf : g x * f a x = 0)
    {φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} {d : A → F}
    (hφ : ∀ b : A, φ (u b) = d b • u (a + b))
    (hΔ : LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ)
    (hne : ¬(g a = 0 ∧ g x = 0 ∧ h a = 1 ∧ h x = -2)) : d x = 0 := by
  have hcoeff := (isDeltaDerivation_inv_two_iff_coeff (two_ne_zero) hφ).mp hΔ
  have h_pair_step : ∀ y : A, g y ≠ 0 → f a y ≠ 0 →
      f (a + x) y + g (a + x - y) ≠ 0 →
      g (x + y) * f a (x + y) ≠ 0 → d x = 0 := by
    intro y hgy hfay hcoef hmul_xy
    have hdy : d y = 0 := gradeCoeff_eq_zero_of_mul_ne_zero (mul_ne_zero hgy hfay) hφ hΔ
    have hdxy : d (x + y) = 0 := gradeCoeff_eq_zero_of_mul_ne_zero hmul_xy hφ hΔ
    have hc := hcoeff x y
    rw [hdxy, hdy, mul_zero, mul_zero, add_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left hcoef
  by_cases hgax : g (a + x) = 0
  · have hcoef_eq : ∀ y : A, f (a + x) y + g (a + x - y) = -g y * (h (a + x) + 1) := by
      intro y
      rw [hh (a + x) y, map_sub, hgax, zero_mul, zero_sub, zero_sub]
      ring
    by_cases hhax : h (a + x) + 1 = 0
    · have hfax_eq : f a x = g x := by
        have hga : g a = -g x := eq_neg_of_add_eq_zero_left (by simpa [map_add] using hgax)
        have hha : h a = -h x - 1 := by
          have hadd : h a + h x + 1 = 0 := by simpa [map_add] using hhax
          linear_combination hadd
        rw [hh a x, hga, hha]
        ring
      have hgx : g x = 0 := by
        rw [hfax_eq, mul_self_eq_zero] at hxf
        exact hxf
      have hga : g a = 0 := by
        simpa [map_add, hgx] using hgax
      have hha_ne : h a ≠ 0 := by
        intro hha0
        apply ha
        exact (hfnd a).mp fun y ↦ by rw [hh a y, hga, hha0, zero_mul, mul_zero, sub_zero]
      have hhx_eq : h x = -h a - 1 := by
        have hadd : h a + h x + 1 = 0 := by simpa [map_add] using hhax
        linear_combination hadd
      have h2d : ∀ y : A, g y ≠ 0 → 2 * d (x + y) = d y := by
        intro y hgy
        have hc := hcoeff x y
        have hlhs_coef : f x y + g (x - y) = g y * h a := by
          rw [hh x y, map_sub, hgx, zero_mul, zero_sub, zero_sub, hhx_eq]
          ring
        have hrhs_x_coef : f (a + x) y + g (a + x - y) = 0 := by
          rw [hcoef_eq y, hhax, mul_zero]
        have hrhs_y_coef : f x (a + y) + g (x - a - y) = g y * h a := by
          rw [hh x (a + y), map_sub, map_sub, map_add, map_add, hgx, hga, hhx_eq]
          ring
        rw [hlhs_coef, hrhs_x_coef, hrhs_y_coef, zero_mul, zero_add] at hc
        have hgyha : g y * h a ≠ 0 := mul_ne_zero hgy hha_ne
        have hdiff : (g y * h a) * (2 * d (x + y) - d y) = 0 := by linear_combination hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hgyha)
      have hdy_eq : ∀ y : A, g y ≠ 0 → d y = (h a + 1) * d 0 := by
        intro y hgy
        have hc := hcoeff 0 y
        have hf01 : f 0 y = 0 := by rw [map_zero, AddMonoidHom.zero_apply]
        have hf02 : f 0 (a + y) = 0 := by rw [map_zero, AddMonoidHom.zero_apply]
        have hg01 : g (0 - y) = -g y := by rw [zero_sub, map_neg]
        have hg02 : g (0 - a - y) = -g y := by
          rw [zero_sub, map_sub, map_neg, hga, neg_zero, zero_sub]
        have hfa_y : f (a + 0) y + g (a + 0 - y) = -g y * (h a + 1) := by
          rw [add_zero, hh a y, map_sub, hga, zero_mul, zero_sub, zero_sub]
          ring
        rw [hf01, hg01, zero_add, zero_add, hfa_y, hf02, hg02, zero_add] at hc
        have hdiff : g y * (d y - (h a + 1) * d 0) = 0 := by linear_combination -hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hgy)
      obtain ⟨y, hgy⟩ : ∃ y : A, g y ≠ 0 := by
        by_contra! hzero
        exact hg (DFunLike.ext _ _ hzero)
      have hgxy : g (x + y) ≠ 0 := by rwa [map_add, hgx, zero_add]
      have hha1d0 : (h a + 1) * d 0 = 0 := by
        have h2y := h2d y hgy
        rw [hdy_eq (x + y) hgxy, hdy_eq y hgy] at h2y
        linear_combination h2y
      have hdy_zero : ∀ z : A, g z ≠ 0 → d z = 0 := fun z hgz ↦ by
        rw [hdy_eq z hgz, hha1d0]
      have hgxmy : g (x - y) ≠ 0 := by
        rw [map_sub, hgx, zero_sub]
        exact neg_ne_zero.mpr hgy
      have hc := hcoeff (x - y) y
      rw [sub_add_cancel, hdy_zero (x - y) hgxmy, hdy_zero y hgy, mul_zero, mul_zero,
        add_zero] at hc
      have hlhs : f (x - y) y + g (x - y - y) = -g y * (h x + 2) := by
        rw [hh (x - y) y, map_sub, map_sub, map_sub, map_sub, hgx]
        ring
      rw [hlhs] at hc
      have hhx2 : (h x + 2) * d x = 0 := by
        have h2gy : -2 * g y ≠ 0 := mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hgy
        have hc' : (-2 * g y) * ((h x + 2) * d x) = 0 := by linear_combination hc
        exact (mul_eq_zero.mp hc').resolve_left h2gy
      rcases mul_eq_zero.mp hhx2 with hhx | hdx
      · exfalso
        apply hne
        have hhx' : h x = -2 := eq_neg_of_add_eq_zero_left hhx
        have hha' : h a = 1 := by linear_combination hhx_eq - hhx'
        exact ⟨hga, hgx, hha', hhx'⟩
      · exact hdx
    · obtain ⟨y, hfay, hgy⟩ := exists_apply_ne_zero_and_apply_ne_zero (hfnd.apply_ne_zero ha) hg
      have hlin : g x = 0 ∨ f a x = 0 := mul_eq_zero.mp hxf
      have hk_pos : ∀ k ∈ ({1, 2} : Finset ℤ), k ≠ 0 := fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> decide
      obtain ⟨k, hk_mem, hk_mul⟩ : ∃ k ∈ ({1, 2} : Finset ℤ),
          g (x + k • y) * f a (x + k • y) ≠ 0 := by
        rcases hlin with hgx | hfax
        · obtain ⟨k, hk_mem, hk_ne⟩ := exists_int_mem_avoid_one ({1, 2} : Finset ℤ)
            (by decide) (a₁ := f a y) (b₁ := f a x) (Or.inl hfay)
          refine ⟨k, hk_mem, mul_ne_zero ?_ ?_⟩
          · rw [map_add, hgx, zero_add, map_zsmul, zsmul_eq_mul]
            exact mul_ne_zero (Int.cast_ne_zero.mpr (hk_pos k hk_mem)) hgy
          · rwa [map_add, map_zsmul, zsmul_eq_mul, add_comm]
        · obtain ⟨k, hk_mem, hk_ne⟩ := exists_int_mem_avoid_one ({1, 2} : Finset ℤ)
            (by decide) (a₁ := g y) (b₁ := g x) (Or.inl hgy)
          refine ⟨k, hk_mem, mul_ne_zero ?_ ?_⟩
          · rwa [map_add, map_zsmul, zsmul_eq_mul, add_comm]
          · rw [map_add, hfax, zero_add, map_zsmul, zsmul_eq_mul]
            exact mul_ne_zero (Int.cast_ne_zero.mpr (hk_pos k hk_mem)) hfay
      have hkF : (k : F) ≠ 0 := Int.cast_ne_zero.mpr (hk_pos k hk_mem)
      have hgky : g (k • y) ≠ 0 := by
        rw [map_zsmul, zsmul_eq_mul]; exact mul_ne_zero hkF hgy
      have hfaky : f a (k • y) ≠ 0 := by
        rw [map_zsmul, zsmul_eq_mul]; exact mul_ne_zero hkF hfay
      have hcoef_ky : f (a + x) (k • y) + g (a + x - k • y) ≠ 0 := by
        rw [hcoef_eq (k • y)]
        exact mul_ne_zero (neg_ne_zero.mpr hgky) hhax
      exact h_pair_step (k • y) hgky hfaky hcoef_ky hk_mul
  · obtain ⟨y, hfay, hgy⟩ := exists_apply_ne_zero_and_apply_ne_zero (hfnd.apply_ne_zero ha) hg
    have hlin : g x = 0 ∨ f a x = 0 := mul_eq_zero.mp hxf
    have hk_pos : ∀ k ∈ ({1, 2, 3} : Finset ℤ), k ≠ 0 := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> decide
    obtain ⟨k, hk_mem, hk_mul, hk_coef⟩ : ∃ k ∈ ({1, 2, 3} : Finset ℤ),
        g (x + k • y) * f a (x + k • y) ≠ 0 ∧ f (a + x) (k • y) + g (a + x - k • y) ≠ 0 := by
      rcases hlin with hgx | hfax
      · obtain ⟨k, hk_mem, hk1, hk2⟩ := exists_int_mem_avoid_two ({1, 2, 3} : Finset ℤ)
          (by decide) (a₁ := f a y) (b₁ := f a x)
          (a₂ := f (a + x) y - g y) (b₂ := g (a + x)) (Or.inl hfay) (Or.inr hgax)
        refine ⟨k, hk_mem, mul_ne_zero ?_ ?_, ?_⟩
        · rw [map_add, hgx, zero_add, map_zsmul, zsmul_eq_mul]
          exact mul_ne_zero (Int.cast_ne_zero.mpr (hk_pos k hk_mem)) hgy
        · rwa [map_add, map_zsmul, zsmul_eq_mul, add_comm]
        · rwa [map_zsmul, zsmul_eq_mul, map_sub, map_zsmul, zsmul_eq_mul,
            show (k : F) * f (a + x) y + (g (a + x) - (k : F) * g y) =
              (k : F) * (f (a + x) y - g y) + g (a + x) by ring]
      · obtain ⟨k, hk_mem, hk1, hk2⟩ := exists_int_mem_avoid_two ({1, 2, 3} : Finset ℤ)
          (by decide) (a₁ := g y) (b₁ := g x)
          (a₂ := f (a + x) y - g y) (b₂ := g (a + x)) (Or.inl hgy) (Or.inr hgax)
        refine ⟨k, hk_mem, mul_ne_zero ?_ ?_, ?_⟩
        · rwa [map_add, map_zsmul, zsmul_eq_mul, add_comm]
        · rw [map_add, hfax, zero_add, map_zsmul, zsmul_eq_mul]
          exact mul_ne_zero (Int.cast_ne_zero.mpr (hk_pos k hk_mem)) hfay
        · rwa [map_zsmul, zsmul_eq_mul, map_sub, map_zsmul, zsmul_eq_mul,
            show (k : F) * f (a + x) y + (g (a + x) - (k : F) * g y) =
              (k : F) * (f (a + x) y - g y) + g (a + x) by ring]
    have hkF : (k : F) ≠ 0 := Int.cast_ne_zero.mpr (hk_pos k hk_mem)
    exact h_pair_step (k • y)
      (by rw [map_zsmul, zsmul_eq_mul]; exact mul_ne_zero hkF hgy)
      (by rw [map_zsmul, zsmul_eq_mul]; exact mul_ne_zero hkF hfay)
      hk_coef hk_mul

/-- Over a characteristic-zero field `F`, when `g ≠ 0` and `f a b = g a * h b - g b * h a`, every
degree-`0` homogeneous `2⁻¹`-derivation coefficient function is constant: `∀ x, d x = d 0`. -/
theorem gradeCoeff_zero_eq_of_g_ne_zero {F A : Type*} [Field F] [CharZero F] [AddCommGroup A]
    {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {h : A →+ F} (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a}
    {φ₀ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} {d : A → F}
    (hφ₀ : ∀ b : A, φ₀ (u b) = d b • u (0 + b))
    (hΔ : LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ₀) (x : A) : d x = d 0 := by
  have hcoeff := (isDeltaDerivation_inv_two_iff_coeff (two_ne_zero) hφ₀).mp hΔ
  have hdeg0 : ∀ z y : A,
      2 * (f z y + g (z - y)) * d (z + y) = (f z y + g (z - y)) * (d z + d y) := by
    intro z y
    have hc := hcoeff z y
    rw [zero_add, zero_add, sub_zero] at hc
    linear_combination hc
  have h_gx_ne : ∀ z : A, g z ≠ 0 → d z = d 0 := by
    intro z hgz
    have h0 := hdeg0 z 0
    rw [map_zero (f z), sub_zero, zero_add, add_zero] at h0
    have hdiff : g z * (d z - d 0) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hgz)
  by_cases hgx : g x = 0
  · obtain ⟨y, hgy⟩ : ∃ y : A, g y ≠ 0 := by
      by_contra! hzero
      exact hg (DFunLike.ext _ _ hzero)
    have hgxy : g (x + y) ≠ 0 := by rwa [map_add, hgx, zero_add]
    have hdy : d y = d 0 := h_gx_ne y hgy
    have hdxy : d (x + y) = d 0 := h_gx_ne (x + y) hgxy
    by_cases hhx : h x = -1
    · have hny : g (-y) ≠ 0 := by rw [map_neg]; exact neg_ne_zero.mpr hgy
      have hdny : d (-y) = d 0 := h_gx_ne (-y) hny
      have hc := hdeg0 (x + y) (-y)
      have hcoef : f (x + y) (-y) + g (x + y - -y) = g y := by
        rw [hh (x + y) (-y), map_sub, map_add, map_neg, map_add, map_neg, hgx, zero_add, hhx]
        ring
      have hxyny : x + y + -y = x := add_neg_cancel_right x y
      rw [hcoef, hxyny, hdxy, hdny] at hc
      have hdiff : g y * (d x - d 0) = 0 := by linear_combination (1 / 2 : F) * hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hgy)
    · have hc := hdeg0 x y
      have hcoef : f x y + g (x - y) = -g y * (h x + 1) := by
        rw [hh x y, map_sub, hgx, zero_mul, zero_sub, zero_sub]
        ring
      have hhx1 : h x + 1 ≠ 0 := fun h0 ↦ hhx (eq_neg_of_add_eq_zero_left h0)
      have hne : -g y * (h x + 1) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hgy) hhx1
      rw [hcoef, hdxy, hdy] at hc
      have hdiff : (-g y * (h x + 1)) * (d 0 - d x) = 0 := by linear_combination hc
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)).symm
  · exact h_gx_ne x hgx

/-- Over a characteristic-zero field `F`, when `g ≠ 0` and `f a b = g a * h b - g b * h a`, every
degree-`0` homogeneous `2⁻¹`-derivation of `BlockLie g f hf hgf` is a scalar multiple of
`LinearMap.id`. -/
theorem homogComponent_zero_eq_smul_id_of_g_ne_zero {F A : Type*} [Field F] [CharZero F]
    [AddCommGroup A] {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {h : A →+ F} (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a}
    {φ₀ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} {d : A → F}
    (hφ₀ : ∀ b : A, φ₀ (u b) = d b • u (0 + b))
    (hΔ : LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ₀) :
    φ₀ = d 0 • (LinearMap.id : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) := by
  refine linearMap_ext_u fun b ↦ ?_
  rw [hφ₀ b, zero_add, gradeCoeff_zero_eq_of_g_ne_zero hg hh hφ₀ hΔ b,
    LinearMap.smul_apply, LinearMap.id_apply]

end HomogeneousGNeZero

/-! ### 2. Level Sets, $\alpha_{(a, b)}$, and Description of $\Delta(L)$ -/

section LevelSetsAndDelta

/-- The level set `A_{(lam, mu)} = {a : A | g a = lam ∧ h a = mu}`. -/
def levelSet {F A : Type*} [AddZeroClass F] [AddZeroClass A]
    (g h : A →+ F) (lam mu : F) : Set A :=
  {a | g a = lam ∧ h a = mu}

/-- Definitional unfolding of `levelSet`. -/
theorem levelSet_def {F A : Type*} [AddZeroClass F] [AddZeroClass A]
    (g h : A →+ F) (lam mu : F) :
    levelSet g h lam mu = {a | g a = lam ∧ h a = mu} := by rw [levelSet]

/-- Membership characterization for `levelSet`. -/
@[simp, grind =]
theorem mem_levelSet_iff {F A : Type*} [AddZeroClass F] [AddZeroClass A]
    {g h : A →+ F} {lam mu : F} {a : A} :
    a ∈ levelSet g h lam mu ↔ g a = lam ∧ h a = mu := by rw [levelSet_def]; rfl

/-- When `f` is non-degenerate and `f a b = g a * h b - g b * h a`, every level set
`levelSet g h lam mu` is a subsingleton. -/
theorem subsingleton_levelSet {F A : Type*} [Ring F] [AddCommGroup A]
    {g : A →+ F} {f : A →+ A →+ F} (hfnd : IsNondegenerate f) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a) (lam mu : F) :
    (levelSet g h lam mu).Subsingleton := by
  rintro a ha b hb
  rw [mem_levelSet_iff] at ha hb
  have hsub : a - b = 0 := (hfnd (a - b)).mp fun c ↦ by
    rw [hh (a - b) c, map_sub, map_sub, ha.1, hb.1, ha.2, hb.2, sub_self, zero_mul,
      sub_self, mul_zero, sub_self]
  exact sub_eq_zero.mp hsub

/-- The rank-one linear endomorphism `alphaPair a b` of `BlockLie g f hf hgf` sending `u a` to
`u b` and all other basis elements `u c` (`c ≠ a`) to `0`. -/
noncomputable def alphaPair {F A : Type*} [CommRing F] [AddCommGroup A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    (a b : A) : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
  let _ := Classical.decEq A
  (basis : Module.Basis A F (BlockLie g f hf hgf)).constr F fun c ↦ if c = a then u b else 0

/-- Definitional unfolding of `alphaPair`. -/
theorem alphaPair_def {F A : Type*} [CommRing F] [AddCommGroup A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    (a b : A) :
    alphaPair (g := g) (f := f) (hf := hf) (hgf := hgf) a b =
      let _ := Classical.decEq A
      (basis : Module.Basis A F (BlockLie g f hf hgf)).constr F fun c ↦
        if c = a then u b else 0 := by rw [alphaPair]

/-- Evaluation of `alphaPair a b` on `u a`. -/
@[simp, grind =]
theorem alphaPair_u_self {F A : Type*} [CommRing F] [AddCommGroup A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    (a b : A) :
    (alphaPair (g := g) (f := f) (hf := hf) (hgf := hgf) a b) (u a) = u b := by
  rw [alphaPair_def, ← basis_apply a, Module.Basis.constr_basis]
  simp

/-- Evaluation of `alphaPair a b` on `u c` when `c ≠ a`. -/
@[simp, grind =]
theorem alphaPair_u_of_ne {F A : Type*} [CommRing F] [AddCommGroup A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    {a b c : A} (hca : c ≠ a) :
    (alphaPair (g := g) (f := f) (hf := hf) (hgf := hgf) a b) (u c) = 0 := by
  rw [alphaPair_def, ← basis_apply c, Module.Basis.constr_basis]
  simp [hca]

/-- Whenever `f x y = g x * h y - g y * h x`, `a ∈ levelSet g h 0 (-2)`, and
`b ∈ levelSet g h 0 (-1)`, the endomorphism `alphaPair a b` is a `δ`-derivation for every `δ : F`
(without needing `g ≠ 0` or a field structure on `F`). -/
theorem isDeltaDerivation_alphaPair {F A : Type*} [CommRing F] [AddCommGroup A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a}
    {h : A →+ F} (hh : ∀ x y : A, f x y = g x * h y - g y * h x)
    {a b : A} (ha : a ∈ levelSet g h 0 (-2)) (hb : b ∈ levelSet g h 0 (-1)) (δ : F) :
    LieAlgebra.IsDeltaDerivation δ
      (alphaPair (g := g) (f := f) (hf := hf) (hgf := hgf) a b) := by
  rw [mem_levelSet_iff] at ha hb
  rw [isDeltaDerivation_iff_u]
  intro x y
  have hleft :
      (alphaPair (g := g) (f := f) (hf := hf) (hgf := hgf) a b)
        ⁅(u x : BlockLie g f hf hgf), (u y : BlockLie g f hf hgf)⁆ = 0 := by
    rw [lie_u_u, map_smul]
    by_cases hxy : x + y = a
    · have hga : g (x + y) = 0 := by rw [hxy, ha.1]
      have hha : h (x + y) = -2 := by rw [hxy, ha.2]
      have hgx : g y = -g x := eq_neg_of_add_eq_zero_right (by simpa [map_add] using hga)
      have hhx : h y = -h x - 2 := by
        have hsum : h x + h y = -2 := by simpa [map_add] using hha
        linear_combination hsum
      have hcoef : f x y + g (x - y) = 0 := by
        rw [hh x y, map_sub, hgx, hhx]
        ring
      rw [hcoef, zero_smul]
    · rw [alphaPair_u_of_ne hxy, smul_zero]
  have hright_left : ∀ z w : A,
      ⁅(alphaPair (g := g) (f := f) (hf := hf) (hgf := hgf) a b) (u z),
        (u w : BlockLie g f hf hgf)⁆ = 0 := by
    intro z w
    by_cases hza : z = a
    · subst hza
      rw [alphaPair_u_self, lie_u_u]
      have hcoef : f b w + g (b - w) = 0 := by
        rw [hh b w, map_sub, hb.1, hb.2]
        ring
      rw [hcoef, zero_smul]
    · rw [alphaPair_u_of_ne hza, zero_lie]
  have hright_right :
      ⁅(u x : BlockLie g f hf hgf),
        (alphaPair (g := g) (f := f) (hf := hf) (hgf := hgf) a b) (u y)⁆ = 0 := by
    rw [← lie_skew, hright_left y x, neg_zero]
  rw [hleft, hright_left x y, hright_right, add_zero, smul_zero]

/-- Description of $\Delta(L)$ for $g \neq 0$: under characteristic zero, `g ≠ 0`, non-degenerate
`f`, and `f a b = g a * h b - g b * h a`, the submodule of `2⁻¹`-derivations of
`BlockLie g f hf hgf` is spanned by `LinearMap.id` and `{alphaPair a b | a ∈ A_{(0,-2)},
b ∈ A_{(0,-1)}}`. -/
theorem deltaDerivationSubmodule_eq_of_g_ne_zero {F A : Type*} [Field F] [CharZero F]
    [AddCommGroup A] {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    (hfnd : IsNondegenerate f) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a} :
    LieAlgebra.deltaDerivationSubmodule F (BlockLie g f hf hgf) ((2 : F)⁻¹) =
      Submodule.span F
        ({(LinearMap.id : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf)} ∪
          {ψ | ∃ a ∈ levelSet g h 0 (-2), ∃ b ∈ levelSet g h 0 (-1), ψ = alphaPair a b}) := by
  classical
  refine le_antisymm ?_ ?_
  · intro φ hφ
    rw [LieAlgebra.mem_deltaDerivationSubmodule_iff] at hφ
    have hcomp := isDeltaDerivation_iff_forall_homogComponent.mp hφ
    have h0 : ∀ x : A, gradeCoeff φ 0 x = gradeCoeff φ 0 0 :=
      gradeCoeff_zero_eq_of_g_ne_zero hg hh (homogComponent_u φ 0) (hcomp 0)
    have hne : ∀ d x : A, d ≠ 0 → gradeCoeff φ d x ≠ 0 →
        g d = 0 ∧ g x = 0 ∧ h d = 1 ∧ h x = -2 := by
      intro d x hd hdx
      by_contra hnot
      by_cases hmul : g x * f d x = 0
      · exact hdx (gradeCoeff_eq_zero_of_mul_eq_zero hg hfnd hh hd hmul
          (homogComponent_u φ d) (hcomp d) hnot)
      · exact hdx (gradeCoeff_eq_zero_of_mul_ne_zero hmul (homogComponent_u φ d) (hcomp d))
    let c₀ : F := gradeCoeff φ 0 0
    by_cases hex : ∃ a ∈ levelSet g h 0 (-2), ∃ b ∈ levelSet g h 0 (-1), True
    · obtain ⟨a, ha, b, hb, _⟩ := hex
      let c₁ : F := toFinsuppEquiv (φ (u a)) b
      have hdecomp : φ = c₀ • LinearMap.id + c₁ • alphaPair a b := by
        refine linearMap_ext_u fun x ↦ ext_coeff fun y ↦ ?_
        by_cases hyx : y = x
        · subst hyx
          have h0y : gradeCoeff φ 0 y = c₀ := h0 y
          rw [gradeCoeff_apply, zero_add] at h0y
          by_cases hya : y = a
          · subst hya
            have hba : b ≠ y := by
              intro hby
              subst hby
              have h12 : (-1 : F) = -2 := hb.2.symm.trans ha.2
              norm_num at h12
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
              alphaPair_u_self, map_add, map_smul, toFinsuppEquiv_u, Finsupp.coe_add,
              Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hba.symm, smul_eq_mul, mul_one, mul_zero, add_zero, h0y]
          · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
              alphaPair_u_of_ne hya, smul_zero, add_zero, map_smul, toFinsuppEquiv_u,
              Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, h0y]
        · have hyx' : y - x ≠ 0 := sub_ne_zero.mpr hyx
          by_cases hxa : x = a
          · subst hxa
            by_cases hyb : y = b
            · subst hyb
              simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
                alphaPair_u_self, map_add, map_smul, toFinsuppEquiv_u, Finsupp.coe_add,
                Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_of_ne hyx,
                Finsupp.single_eq_same, smul_eq_mul, mul_zero, mul_one, zero_add, c₁]
            · have hzero : toFinsuppEquiv (φ (u x)) y = 0 := by
                by_contra hnz
                have hcoeff_nz : gradeCoeff φ (y - x) x ≠ 0 := by
                  rwa [gradeCoeff_apply, sub_add_cancel]
                obtain ⟨hgd, _, hhd, _⟩ := hne (y - x) x hyx' hcoeff_nz
                have hy_mem : y ∈ levelSet g h 0 (-1) := by
                  rw [mem_levelSet_iff]
                  constructor
                  · have hg' : g y - g x = 0 := by simpa [map_sub] using hgd
                    rw [ha.1, sub_zero] at hg'
                    exact hg'
                  · have hh' : h y - h x = 1 := by simpa [map_sub] using hhd
                    rw [ha.2] at hh'
                    linear_combination hh'
                exact hyb (subsingleton_levelSet hfnd hh 0 (-1) hy_mem hb)
              simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
                alphaPair_u_self, map_add, map_smul, toFinsuppEquiv_u, Finsupp.coe_add,
                Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_of_ne hyx,
                Finsupp.single_eq_of_ne hyb, smul_eq_mul, mul_zero, add_zero, hzero]
          · have hzero : toFinsuppEquiv (φ (u x)) y = 0 := by
              by_contra hnz
              have hcoeff_nz : gradeCoeff φ (y - x) x ≠ 0 := by
                rwa [gradeCoeff_apply, sub_add_cancel]
              obtain ⟨_, hgx, _, hhx⟩ := hne (y - x) x hyx' hcoeff_nz
              exact hxa (subsingleton_levelSet hfnd hh 0 (-2) ⟨hgx, hhx⟩ ha)
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
              alphaPair_u_of_ne hxa, smul_zero, add_zero, map_smul, toFinsuppEquiv_u,
              Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_of_ne hyx, smul_eq_mul,
              mul_zero, hzero]
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))) ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨a, ha, b, hb, rfl⟩))
    · push Not at hex
      have hdecomp : φ = c₀ • LinearMap.id := by
        refine linearMap_ext_u fun x ↦ ext_coeff fun y ↦ ?_
        by_cases hyx : y = x
        · subst hyx
          have h0y : gradeCoeff φ 0 y = c₀ := h0 y
          rw [gradeCoeff_apply, zero_add] at h0y
          simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, toFinsuppEquiv_u,
            Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, h0y]
        · have hyx' : y - x ≠ 0 := sub_ne_zero.mpr hyx
          have hzero : toFinsuppEquiv (φ (u x)) y = 0 := by
            by_contra hnz
            have hcoeff_nz : gradeCoeff φ (y - x) x ≠ 0 := by
              rwa [gradeCoeff_apply, sub_add_cancel]
            obtain ⟨hgd, hgx, hhd, hhx⟩ := hne (y - x) x hyx' hcoeff_nz
            have hy_mem : y ∈ levelSet g h 0 (-1) := by
              rw [mem_levelSet_iff]
              constructor
              · have hg' : g y - g x = 0 := by simpa [map_sub] using hgd
                rwa [hgx, sub_zero] at hg'
              · have hh' : h y - h x = 1 := by simpa [map_sub] using hhd
                rw [hhx] at hh'
                linear_combination hh'
            exact hex x ⟨hgx, hhx⟩ y hy_mem
          simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, toFinsuppEquiv_u,
            Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_of_ne hyx, smul_eq_mul, mul_zero,
            hzero]
      rw [hdecomp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
  · rw [Submodule.span_le]
    rintro ψ (rfl | ⟨a, ha, b, hb, rfl⟩)
    · rw [SetLike.mem_coe, LieAlgebra.mem_deltaDerivationSubmodule_iff]
      simpa using Prelim.isDeltaDerivation_inv_two_smul_id
        (F := F) (L := BlockLie g f hf hgf) two_ne_zero 1
    · rw [SetLike.mem_coe, LieAlgebra.mem_deltaDerivationSubmodule_iff]
      exact isDeltaDerivation_alphaPair hh ha hb ((2 : F)⁻¹)

end LevelSetsAndDelta

/-! ### 3. Classification of Transposed Poisson Structures for $g \neq 0$ -/

section Classification

/-- The canonical complement `V = span (u '' {a | g a = 0 ∧ h a + 2 = 0})` of `[L, L]` in
`BlockLie g f hf hgf`. -/
noncomputable def complementSubmodule {F A : Type*} [CommRing F] [AddCommGroup A]
    (g h : A →+ F) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a} :
    Submodule F (BlockLie g f hf hgf) :=
  Submodule.span F ((u : A → BlockLie g f hf hgf) '' {a | g a = 0 ∧ h a + 2 = 0})

/-- Definitional unfolding of `complementSubmodule`. -/
theorem complementSubmodule_def {F A : Type*} [CommRing F] [AddCommGroup A]
    (g h : A →+ F) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a} :
    (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) =
      Submodule.span F ((u : A → BlockLie g f hf hgf) '' {a | g a = 0 ∧ h a + 2 = 0}) := by
  rw [complementSubmodule]

/-- Coordinate characterization of membership in `complementSubmodule`. -/
theorem mem_complementSubmodule_iff {F A : Type*} [CommRing F] [AddCommGroup A]
    {g h : A →+ F} {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a}
    {x : BlockLie g f hf hgf} :
    x ∈ (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) ↔
      ∀ a : A, toFinsuppEquiv x a ≠ 0 → g a = 0 ∧ h a + 2 = 0 := by
  rw [complementSubmodule_def, mem_span_u_iff]
  rfl

/-- Membership of a basis vector `u a` in `complementSubmodule`. -/
@[simp, grind =]
theorem u_mem_complementSubmodule_iff {F A : Type*} [CommRing F] [Nontrivial F] [AddCommGroup A]
    {g h : A →+ F} {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a} {a : A} :
    (u a : BlockLie g f hf hgf) ∈
        (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) ↔
      g a = 0 ∧ h a + 2 = 0 := by
  rw [complementSubmodule_def, u_mem_span_u_iff]
  rfl

/-- Over a field `F`, when `g ≠ 0` and `f a b = g a * h b - g b * h a`, `complementSubmodule g h`
is complementary to the derived ideal `[L, L]` in `BlockLie g f hf hgf` (without needing
non-degeneracy of `f` or characteristic zero). -/
theorem isCompl_complementSubmodule_derivedSeries_one {F A : Type*} [Field F] [AddCommGroup A]
    {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {h : A →+ F} (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a} :
    IsCompl (complementSubmodule g h : Submodule F (BlockLie g f hf hgf))
      (LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule := by
  classical
  rw [derivedSeries_one_toSubmodule_eq_of_g_ne_zero hg hh, complementSubmodule_def]
  refine ⟨Submodule.disjoint_def.mpr fun x hxV hxD ↦ ?_, codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · rw [mem_span_u_iff] at hxV hxD
    refine ext_coeff fun a ↦ ?_
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_contra ha
    obtain ⟨hga, hha⟩ := hxV a ha
    rcases hxD a ha with hga' | hha'
    · exact hga' hga
    · exact hha' hha
  · let repr := (basis : Module.Basis A F (BlockLie g f hf hgf)).repr x
    have hx_sum :
        x = ∑ a ∈ repr.support, repr a • (u a : BlockLie g f hf hgf) := by
      have hlin := (basis : Module.Basis A F (BlockLie g f hf hgf)).linearCombination_repr x
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
      simpa [basis_apply, repr] using hlin.symm
    let p : A → Prop := fun a ↦ g a = 0 ∧ h a + 2 = 0
    have hsplit :
        ∑ a ∈ repr.support with p a, repr a • (u a : BlockLie g f hf hgf) +
          ∑ a ∈ repr.support with ¬p a, repr a • (u a : BlockLie g f hf hgf) = x := by
      rw [Finset.sum_filter_add_sum_filter_not, hx_sum]
    rw [← hsplit]
    refine Submodule.add_mem_sup ?_ ?_
    · refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.mem_filter] at ha
      exact ⟨a, ha.2, rfl⟩
    · refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.mem_filter] at ha
      exact ⟨a, not_and_or.mp ha.2, rfl⟩

/-- Over any field `F`, when `g ≠ 0` and `f a b = g a * h b - g b * h a`, the center of
`BlockLie g f hf hgf` is contained in `[L, L]` (without needing non-degeneracy of `f` or
characteristic zero). -/
theorem center_le_derivedSeries_one_of_g_ne_zero {F A : Type*} [Field F] [AddCommGroup A]
    {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    {h : A →+ F} (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a} :
    (LieAlgebra.center F (BlockLie g f hf hgf)).toSubmodule ≤
      (LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule := by
  rw [center_toSubmodule_eq_of_g_ne_zero hg hh, derivedSeries_one_toSubmodule_eq_of_g_ne_zero hg hh]
  refine Submodule.span_mono (Set.image_mono fun a ha ↦ ?_)
  right
  intro ha2
  have h1 : (1 : F) = 0 := by
    calc (1 : F) = (h a + 2) - (h a + 1) := by ring
      _ = 0 - 0 := by rw [ha2, ha.2]
      _ = 0 := sub_zero 0
  exact one_ne_zero h1

/-- First part of the classification (`g ≠ 0`): if `∀ a : A, ¬(g a = 0 ∧ h a + 1 = 0)`, then every
transposed Poisson multiplication on `BlockLie g f hf hgf` is zero. -/
theorem eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint {F A : Type*}
    [Field F] [CharZero F] [AddCommGroup A]
    {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    (hfnd : IsNondegenerate f) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a}
    (hdisj : ∀ a : A, ¬(g a = 0 ∧ h a + 1 = 0))
    {mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 := by
  have hΔ : LieAlgebra.deltaDerivationSubmodule F (BlockLie g f hf hgf) ((2 : F)⁻¹) =
      Submodule.span F {(LinearMap.id : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf)} := by
    rw [deltaDerivationSubmodule_eq_of_g_ne_zero hg hfnd hh]
    have hemp : {ψ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf |
        ∃ a ∈ levelSet g h 0 (-2), ∃ b ∈ levelSet g h 0 (-1), ψ = alphaPair a b} = ∅ := by
      ext ψ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a _ b hb _
      exact hdisj b ⟨hb.1, by rw [hb.2]; ring⟩
    rw [hemp, Set.union_empty]
  have hnt : Nontrivial A := by
    obtain ⟨a, hga⟩ : ∃ a : A, g a ≠ 0 := by
      by_contra! hzero
      exact hg (DFunLike.ext _ _ hzero)
    exact ⟨⟨a, 0, fun ha0 ↦ hga (by rw [ha0, map_zero])⟩⟩
  exact eq_zero_of_isTransposedPoissonMul_of_not_isLieAbelian
    two_ne_zero (not_isLieAbelian hfnd) hΔ.le hmul

/-- Second part of the classification (`g ≠ 0`): when `∃ a : A, g a = 0 ∧ h a + 1 = 0`, a
bilinear map `mul` on `BlockLie g f hf hgf` is a transposed Poisson multiplication if and only if
it is the extension by zero of a symmetric `F`-bilinear map `star` on `complementSubmodule g h`
with values in `LieAlgebra.center F (BlockLie g f hf hgf)`. -/
theorem isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero {F A : Type*}
    [Field F] [CharZero F] [AddCommGroup A]
    {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    (hfnd : IsNondegenerate f) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a}
    (hex : ∃ a : A, g a = 0 ∧ h a + 1 = 0)
    (mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) :
    LieAlgebra.IsTransposedPoissonMul mul ↔
      ∃ star :
          (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
          (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
          LieAlgebra.center F (BlockLie g f hf hgf),
        (∀ x y, star x y = star y x) ∧
          mul = LieAlgebra.extensionByZero
            (isCompl_complementSubmodule_derivedSeries_one hg hh) star := by
  classical
  constructor
  · intro hmul
    obtain ⟨b₀, hgb0, hhb0⟩ := hex
    have hb₀_mem : b₀ ∈ levelSet g h 0 (-1) :=
      ⟨hgb0, eq_neg_of_add_eq_zero_left hhb0⟩
    let a₂ : A := (2 : ℤ) • b₀
    have ha₂_mem : a₂ ∈ levelSet g h 0 (-2) := by
      refine ⟨?_, ?_⟩
      · simp [a₂, map_zsmul, hgb0]
      · simp [a₂, map_zsmul, zsmul_eq_mul, hb₀_mem.2]
    have hΔ := deltaDerivationSubmodule_eq_of_g_ne_zero (hf := hf) (hgf := hgf) hg hfnd hh
    have hmul_der := (Prelim.isTransposedPoissonMul_iff_forall_isDeltaDerivation
      two_ne_zero).mp hmul
    have hcoeff_form : ∀ c : A, ∃ k l : F,
        mul (u c) = k • LinearMap.id + l • alphaPair a₂ b₀ := by
      intro c
      have hmem : mul (u c) ∈
          Submodule.span F
            ({(LinearMap.id : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf)} ∪
              {ψ | ∃ a ∈ levelSet g h 0 (-2), ∃ b ∈ levelSet g h 0 (-1), ψ = alphaPair a b}) := by
        rw [← hΔ, LieAlgebra.mem_deltaDerivationSubmodule_iff]
        exact hmul_der.2.2 (u c)
      have hset :
          ({(LinearMap.id : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf)} ∪
            {ψ | ∃ a ∈ levelSet g h 0 (-2), ∃ b ∈ levelSet g h 0 (-1), ψ = alphaPair a b}) =
            {(LinearMap.id : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf),
              alphaPair a₂ b₀} := by
        ext ψ
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro (rfl | ⟨a, ha, b, hb, rfl⟩)
          · exact Or.inl rfl
          · right
            have ha_eq : a = a₂ := subsingleton_levelSet hfnd hh 0 (-2) ha ha₂_mem
            have hb_eq : b = b₀ := subsingleton_levelSet hfnd hh 0 (-1) hb hb₀_mem
            rw [ha_eq, hb_eq]
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨a₂, ha₂_mem, b₀, hb₀_mem, rfl⟩
      rw [hset, Submodule.mem_span_pair] at hmem
      obtain ⟨k, l, hkl⟩ := hmem
      exact ⟨k, l, hkl.symm⟩
    choose k l hkl using hcoeff_form
    have hnt : Nontrivial A := by
      obtain ⟨z, hgz⟩ : ∃ z : A, g z ≠ 0 := by
        by_contra! hzero
        exact hg (DFunLike.ext _ _ hzero)
      exact ⟨⟨z, 0, fun hz0 ↦ hgz (by rw [hz0, map_zero])⟩⟩
    let _ : Infinite A := hfnd.infinite
    have hk_zero : ∀ c : A, k c = 0 := by
      intro c
      by_cases hca : c = a₂
      · subst hca
        obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset ({a₂, b₀} : Finset A)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        have heq := hmul_der.1 (u a₂) (u d)
        rw [hkl a₂, hkl d] at heq
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
          alphaPair_u_of_ne hd.1, alphaPair_u_self, smul_zero, add_zero] at heq
        have hc := congrArg (fun z : BlockLie g f hf hgf ↦ toFinsuppEquiv z d) heq
        simp only [map_add, map_smul, toFinsuppEquiv_u, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hd.1, Finsupp.single_eq_of_ne hd.2, smul_eq_mul, mul_one,
          mul_zero, add_zero] at hc
        exact hc
      · obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset ({a₂, c} : Finset A)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        have heq := hmul_der.1 (u c) (u d)
        rw [hkl c, hkl d] at heq
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
          alphaPair_u_of_ne hd.1, alphaPair_u_of_ne hca, smul_zero, add_zero] at heq
        have hc := congrArg (fun z : BlockLie g f hf hgf ↦ toFinsuppEquiv z d) heq
        simp only [map_smul, toFinsuppEquiv_u, Finsupp.coe_smul, Pi.smul_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne hd.2, smul_eq_mul, mul_one,
          mul_zero] at hc
        exact hc
    have hmul_u_u : ∀ c d : A,
        mul (u c) (u d) = if c = a₂ ∧ d = a₂ then l a₂ • u b₀ else 0 := by
      intro c d
      split_ifs with hcd
      · rw [hcd.1, hcd.2, hkl a₂, hk_zero a₂, zero_smul, zero_add,
          LinearMap.smul_apply, alphaPair_u_self]
      · by_cases hd : d = a₂
        · have hc : c ≠ a₂ := fun hc ↦ hcd ⟨hc, hd⟩
          rw [hmul_der.1 (u c) (u d), hkl d, hk_zero d, zero_smul, zero_add,
            LinearMap.smul_apply, alphaPair_u_of_ne hc, smul_zero]
        · rw [hkl c, hk_zero c, zero_smul, zero_add, LinearMap.smul_apply,
            alphaPair_u_of_ne hd, smul_zero]
    have hcenter : ∀ x y : BlockLie g f hf hgf,
        mul x y ∈ LieAlgebra.center F (BlockLie g f hf hgf) := by
      have hub : (u b₀ : BlockLie g f hf hgf) ∈ LieAlgebra.center F (BlockLie g f hf hgf) := by
        rw [← LieSubmodule.mem_toSubmodule, center_toSubmodule_eq_of_g_ne_zero hg hh]
        exact Submodule.subset_span ⟨b₀, ⟨hgb0, hhb0⟩, rfl⟩
      have hu : ∀ c d : A, mul (u c) (u d) ∈ LieAlgebra.center F (BlockLie g f hf hgf) := by
        intro c d
        rw [hmul_u_u c d]
        split_ifs
        · exact (LieAlgebra.center F (BlockLie g f hf hgf)).smul_mem _ hub
        · exact (LieAlgebra.center F (BlockLie g f hf hgf)).zero_mem
      intro x y
      rw [← LieSubmodule.mem_toSubmodule,
        ← (basis : Module.Basis A F (BlockLie g f hf hgf)).linearCombination_repr x,
        ← (basis : Module.Basis A F (BlockLie g f hf hgf)).linearCombination_repr y,
        Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
      simp only [basis_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
      rw [LieSubmodule.mem_toSubmodule]
      exact hu c d
    have hleft : ∀ x ∈ LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1,
        ∀ y : BlockLie g f hf hgf, mul x y = 0 := by
      intro x hx y
      rw [← LieSubmodule.mem_toSubmodule,
        derivedSeries_one_toSubmodule_eq_of_g_ne_zero hg hh] at hx
      have hx_lin : x ∈ LinearMap.ker
          { toFun := fun z : BlockLie g f hf hgf ↦ mul z y
            map_add' := fun z₁ z₂ ↦ by simp
            map_smul' := fun r z ↦ by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] } := by
        refine Submodule.span_le.mpr ?_ hx
        rintro _ ⟨c, hc, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
        have hca : c ≠ a₂ := by
          intro hce
          subst hce
          rcases hc with hgc | hhc
          · exact hgc ha₂_mem.1
          · exact hhc (by rw [ha₂_mem.2]; ring)
        rw [← (basis : Module.Basis A F (BlockLie g f hf hgf)).linearCombination_repr y,
          Finsupp.linearCombination_apply, Finsupp.sum]
        simp only [basis_apply, map_sum, map_smul]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [hmul_u_u c d]
        split_ifs with hcd
        · exact absurd hcd.1 hca
        · exact smul_zero _
      simpa [LinearMap.mem_ker] using hx_lin
    have hright : ∀ x : BlockLie g f hf hgf,
        ∀ y ∈ LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1, mul x y = 0 := by
      intro x y hy
      rw [hmul_der.1 x y]
      exact hleft y hy x
    refine ⟨LieAlgebra.restrictToCenter (complementSubmodule g h) mul hcenter,
      fun x y ↦ Subtype.ext ?_, ?_⟩
    · simp [hmul_der.1 x.1 y.1]
    · exact LieAlgebra.eq_extensionByZero_of_mem_center_of_derived_zero
        (isCompl_complementSubmodule_derivedSeries_one hg hh) mul hcenter
        fun x d hd ↦ ⟨hright x d hd, hleft d hd x⟩
  · rintro ⟨star, hsymm, rfl⟩
    have hcompl := isCompl_complementSubmodule_derivedSeries_one (hf := hf) (hgf := hgf) hg hh
    have hassoc := (Prelim.isAssociative_extensionByZero_iff hcompl star).mp
      (Prelim.isAssociative_extensionByZero_of_center_le_derived hcompl star
        (center_le_derivedSeries_one_of_g_ne_zero hg hh))
    exact Prelim.isTransposedPoissonMul_extensionByZero hcompl star hsymm hassoc

/-- Every transposed Poisson multiplication on `BlockLie g f hf hgf` when `g ≠ 0`, `f` is
non-degenerate, and `f a b = g a * h b - g b * h a` over a characteristic-zero field `F` is also a
usual Poisson multiplication. -/
theorem isPoissonMul_of_isTransposedPoissonMul_of_g_ne_zero {F A : Type*}
    [Field F] [CharZero F] [AddCommGroup A]
    {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    (hfnd : IsNondegenerate f) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a}
    {mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) :
    LieAlgebra.IsPoissonMul mul := by
  by_cases hex : ∃ a : A, g a = 0 ∧ h a + 1 = 0
  · obtain ⟨star, hsymm, rfl⟩ :=
      (isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero hg hfnd hh hex mul).mp hmul
    have hcompl := isCompl_complementSubmodule_derivedSeries_one (hf := hf) (hgf := hgf) hg hh
    have hassoc := (Prelim.isAssociative_extensionByZero_iff hcompl star).mp
      (Prelim.isAssociative_extensionByZero_of_center_le_derived hcompl star
        (center_le_derivedSeries_one_of_g_ne_zero hg hh))
    exact Prelim.isPoissonMul_extensionByZero hcompl star hsymm hassoc
  · push Not at hex
    rw [eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint hg hfnd hh
      (fun a ha ↦ hex a ha.1 ha.2) hmul]
    exact LieAlgebra.isPoissonMul_zero

end Classification

/-! ### 4. General $\mathcal{B}(q)$ ($q \neq 0$) Level Sets and Concrete Witnesses -/

section ConcreteWitnesses

/-- Level-set characterization for `BAlg F q` (`q ≠ 0`) at `(0, -1)`:
`(m, i) ∈ levelSet (blockG q) (blockH q) 0 (-1)` iff `m = 0 ∧ (i : F) = -q`. -/
theorem mem_levelSet_BAlg_neg_one_iff {F : Type*} [Field F] [CharZero F] {q : F} (hq : q ≠ 0)
    (m i : ℤ) :
    (m, i) ∈ levelSet (blockG q) (blockH q) 0 (-1) ↔ m = 0 ∧ (i : F) = -q := by
  simp only [mem_levelSet_iff, blockG_apply, blockH_apply, neg_mul, neg_eq_zero, mul_eq_zero,
    hq, false_or, Int.cast_eq_zero]
  refine and_congr_right fun _ ↦ ?_
  rw [div_eq_iff hq, neg_one_mul]

/-- Level-set characterization for `BAlg F q` (`q ≠ 0`) at `(0, -2)`:
`(m, i) ∈ levelSet (blockG q) (blockH q) 0 (-2)` iff `m = 0 ∧ (i : F) = -2 * q`. -/
theorem mem_levelSet_BAlg_neg_two_iff {F : Type*} [Field F] [CharZero F] {q : F} (hq : q ≠ 0)
    (m i : ℤ) :
    (m, i) ∈ levelSet (blockG q) (blockH q) 0 (-2) ↔ m = 0 ∧ (i : F) = -2 * q := by
  simp only [mem_levelSet_iff, blockG_apply, blockH_apply, neg_mul, neg_eq_zero, mul_eq_zero,
    hq, false_or, Int.cast_eq_zero]
  refine and_congr_right fun _ ↦ ?_
  rw [div_eq_iff hq, neg_mul]

private lemma blockG_ne_zero_of_ne_zero {F : Type*} [Field F] {q : F} (hq : q ≠ 0) :
    blockG q ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (1, 0)
  simp [hq] at h1

/-- Over any characteristic-zero field `F` and nonzero `q : F`, `BAlg F q` admits a nontrivial
transposed Poisson algebra structure if and only if `-q` is the cast of an integer `i : ℤ`. -/
theorem exists_isTransposedPoissonAlgebra_BAlg_iff {F : Type*} [Field F] [CharZero F]
    {q : F} (hq : q ≠ 0) :
    (∃ mul : BAlg F q →ₗ[F] BAlg F q →ₗ[F] BAlg F q,
        LieAlgebra.IsTransposedPoissonAlgebra mul) ↔
      ∃ i : ℤ, (i : F) = -q := by
  classical
  have hg : blockG q ≠ 0 := blockG_ne_zero_of_ne_zero hq
  have hfnd : IsNondegenerate (blockF F) := isNondegenerate_blockF F
  have hh : ∀ a b : ℤ × ℤ, blockF F a b = blockG q a * blockH q b - blockG q b * blockH q a :=
    blockF_eq_of_ne_zero hq
  constructor
  · rintro ⟨mul, hmul⟩
    by_contra! hno
    have hdisj : ∀ a : ℤ × ℤ, ¬(blockG q a = 0 ∧ blockH q a + 1 = 0) := by
      rintro ⟨m, i⟩ ⟨hgm, hhi⟩
      have hmem : (m, i) ∈ levelSet (blockG q) (blockH q) 0 (-1) :=
        ⟨hgm, eq_neg_of_add_eq_zero_left hhi⟩
      exact hno i ((mem_levelSet_BAlg_neg_one_iff hq m i).mp hmem).2
    exact hmul.mul_ne_zero (eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint
      hg hfnd hh hdisj hmul.isTransposedPoissonMul)
  · rintro ⟨i, hi⟩
    have hb₀ : ((0 : ℤ), i) ∈ levelSet (blockG q) (blockH q) 0 (-1) :=
      (mem_levelSet_BAlg_neg_one_iff hq 0 i).mpr ⟨rfl, hi⟩
    have ha₂ : ((0 : ℤ), (2 * i)) ∈ levelSet (blockG q) (blockH q) 0 (-2) := by
      refine (mem_levelSet_BAlg_neg_two_iff hq 0 (2 * i)).mpr ⟨rfl, ?_⟩
      push_cast
      rw [hi]
      ring
    have hub : (u ((0 : ℤ), i) : BAlg F q) ∈ LieAlgebra.center F (BAlg F q) := by
      rw [← LieSubmodule.mem_toSubmodule, center_toSubmodule_eq_of_g_ne_zero hg hh]
      exact Submodule.subset_span ⟨((0 : ℤ), i), ⟨hb₀.1, by rw [hb₀.2]; ring⟩, rfl⟩
    let V := (complementSubmodule (blockG q) (blockH q) : Submodule F (BAlg F q))
    let hcompl := isCompl_complementSubmodule_derivedSeries_one
      (hf := blockF_self F) (hgf := blockB_lieCond q) hg hh
    let star : V →ₗ[F] V →ₗ[F] LieAlgebra.center F (BAlg F q) :=
      LinearMap.mk₂ F
        (fun v w ↦
          ⟨(toFinsuppEquiv v.1 ((0 : ℤ), (2 * i)) *
              toFinsuppEquiv w.1 ((0 : ℤ), (2 * i))) •
              (u ((0 : ℤ), i) : BAlg F q),
            (LieAlgebra.center F (BAlg F q)).smul_mem _ hub⟩)
        (fun _ _ _ ↦ Subtype.ext (by simp [add_mul, add_smul]))
        (fun _ _ _ ↦ Subtype.ext (by simp [mul_assoc, smul_smul]))
        (fun _ _ _ ↦ Subtype.ext (by simp [mul_add, add_smul]))
        (fun _ _ _ ↦ Subtype.ext (by simp [mul_left_comm, smul_smul]))
    let mul : BAlg F q →ₗ[F] BAlg F q →ₗ[F] BAlg F q := LieAlgebra.extensionByZero hcompl star
    have hsymm : ∀ v w : V, star v w = star w v := fun v w ↦
      Subtype.ext (by simp [star, mul_comm])
    have hex : ∃ a : ℤ × ℤ, blockG q a = 0 ∧ blockH q a + 1 = 0 :=
      ⟨((0 : ℤ), i), hb₀.1, by rw [hb₀.2]; ring⟩
    have htp : LieAlgebra.IsTransposedPoissonMul mul :=
      (isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero
        hg hfnd hh hex mul).mpr ⟨star, hsymm, rfl⟩
    have huV : (u ((0 : ℤ), (2 * i)) : BAlg F q) ∈ V := by
      rw [u_mem_complementSubmodule_iff]
      exact ⟨ha₂.1, by rw [ha₂.2]; ring⟩
    have hval : mul (u ((0 : ℤ), (2 * i))) (u ((0 : ℤ), (2 * i))) = u ((0 : ℤ), i) := by
      have h := LieAlgebra.extensionByZero_apply hcompl star ⟨_, huV⟩ ⟨_, huV⟩
      simpa [mul, star] using h
    have hne : mul ≠ 0 := by
      intro h0
      have h0' := DFunLike.congr_fun
        (DFunLike.congr_fun h0 (u ((0 : ℤ), (2 * i)))) (u ((0 : ℤ), (2 * i)))
      rw [hval, LinearMap.zero_apply, LinearMap.zero_apply] at h0'
      exact u_ne_zero ((0 : ℤ), i) h0'
    exact ⟨mul, (Prelim.isTransposedPoissonAlgebra_iff_not_isLieAbelian).mpr
      ⟨hne, not_isLieAbelian hfnd, htp⟩⟩

/-- Over `ℂ`, for any `q ≠ 0` such that `-q` is not an integer (`∀ i : ℤ, (i : ℂ) ≠ -q`), every
transposed Poisson multiplication on `BAlg ℂ q` is zero (`[kk22, Theorem 2.14]` case). -/
theorem eq_zero_of_isTransposedPoissonMul_BAlg_complex {q : ℂ} (hq : q ≠ 0)
    (hnot : ∀ i : ℤ, (i : ℂ) ≠ -q)
    (mul : BAlg ℂ q →ₗ[ℂ] BAlg ℂ q →ₗ[ℂ] BAlg ℂ q)
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 := by
  have hdisj : ∀ a : ℤ × ℤ, ¬(blockG q a = 0 ∧ blockH q a + 1 = 0) := by
    rintro ⟨m, i⟩ ⟨hgm, hhi⟩
    have hmem : (m, i) ∈ levelSet (blockG q) (blockH q) 0 (-1) :=
      ⟨hgm, eq_neg_of_add_eq_zero_left hhi⟩
    exact hnot i ((mem_levelSet_BAlg_neg_one_iff hq m i).mp hmem).2
  exact eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint
    (blockG_complex_ne_zero hq) isNondegenerate_blockF_complex (blockF_eq_of_ne_zero hq)
    hdisj hmul

/-- Over `ℂ`, for any `q ≠ 0`, `BAlg ℂ q` admits a nontrivial transposed Poisson algebra structure
if and only if `∃ i : ℤ, (i : ℂ) = -q` (remark on `\mathcal{B}(q)` at `main.tex:1002--1005`). -/
theorem exists_isTransposedPoissonAlgebra_BAlg_complex_iff {q : ℂ} (hq : q ≠ 0) :
    (∃ mul : BAlg ℂ q →ₗ[ℂ] BAlg ℂ q →ₗ[ℂ] BAlg ℂ q,
        LieAlgebra.IsTransposedPoissonAlgebra mul) ↔
      ∃ i : ℤ, (i : ℂ) = -q :=
  exists_isTransposedPoissonAlgebra_BAlg_iff hq

/-- Witness on `BAlg ℚ 1`: `(0, -1) ∈ levelSet (blockG 1) (blockH 1) 0 (-1)`. -/
theorem mem_levelSet_BAlg_one_neg_one :
    ((0 : ℤ), (-1 : ℤ)) ∈ levelSet (blockG (1 : ℚ)) (blockH (1 : ℚ)) 0 (-1) := by
  simp [mem_levelSet_iff, blockG_apply, blockH_apply]

/-- Witness on `BAlg ℚ 1`: `(0, -2) ∈ levelSet (blockG 1) (blockH 1) 0 (-2)`. -/
theorem mem_levelSet_BAlg_one_neg_two :
    ((0 : ℤ), (-2 : ℤ)) ∈ levelSet (blockG (1 : ℚ)) (blockH (1 : ℚ)) 0 (-2) := by
  simp [mem_levelSet_iff, blockG_apply, blockH_apply]

/-- Symmetric central bilinear multiplication on the complement of `[L, L]` in `BAlg ℚ 1`,
sending `(u (0, -2), u (0, -2))` to `u (0, -1)`. -/
noncomputable def bAlgOneStar :
    (complementSubmodule (blockG (1 : ℚ)) (blockH (1 : ℚ)) : Submodule ℚ (BAlg ℚ 1)) →ₗ[ℚ]
    (complementSubmodule (blockG (1 : ℚ)) (blockH (1 : ℚ)) : Submodule ℚ (BAlg ℚ 1)) →ₗ[ℚ]
    LieAlgebra.center ℚ (BAlg ℚ 1) :=
  LinearMap.mk₂ ℚ
    (fun v w ↦
      ⟨(toFinsuppEquiv v.1 ((0 : ℤ), (-2 : ℤ)) * toFinsuppEquiv w.1 ((0 : ℤ), (-2 : ℤ))) •
          (u ((0 : ℤ), (-1 : ℤ)) : BAlg ℚ 1),
        (LieAlgebra.center ℚ (BAlg ℚ 1)).smul_mem _ mem_center_BAlg_one⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp [add_mul, add_smul]))
    (fun _ _ _ ↦ Subtype.ext (by simp [mul_assoc, smul_smul]))
    (fun _ _ _ ↦ Subtype.ext (by simp [mul_add, add_smul]))
    (fun _ _ _ ↦ Subtype.ext (by simp [mul_left_comm, smul_smul]))

/-- Definitional unfolding of `bAlgOneStar`. -/
theorem bAlgOneStar_def :
    bAlgOneStar = LinearMap.mk₂ ℚ
      (fun v w :
          (complementSubmodule (blockG (1 : ℚ)) (blockH (1 : ℚ)) : Submodule ℚ (BAlg ℚ 1)) ↦
        (⟨(toFinsuppEquiv v.1 ((0 : ℤ), (-2 : ℤ)) * toFinsuppEquiv w.1 ((0 : ℤ), (-2 : ℤ))) •
            (u ((0 : ℤ), (-1 : ℤ)) : BAlg ℚ 1),
          (LieAlgebra.center ℚ (BAlg ℚ 1)).smul_mem _ mem_center_BAlg_one⟩ :
          LieAlgebra.center ℚ (BAlg ℚ 1)))
      (fun _ _ _ ↦ Subtype.ext (by simp [add_mul, add_smul]))
      (fun _ _ _ ↦ Subtype.ext (by simp [mul_assoc, smul_smul]))
      (fun _ _ _ ↦ Subtype.ext (by simp [mul_add, add_smul]))
      (fun _ _ _ ↦ Subtype.ext (by simp [mul_left_comm, smul_smul])) := by
  rw [bAlgOneStar]

/-- Pointwise evaluation of `bAlgOneStar`. -/
@[simp, grind =]
theorem bAlgOneStar_apply
    (v w : (complementSubmodule (blockG (1 : ℚ)) (blockH (1 : ℚ)) : Submodule ℚ (BAlg ℚ 1))) :
    (bAlgOneStar v w : BAlg ℚ 1) =
      (toFinsuppEquiv v.1 ((0 : ℤ), (-2 : ℤ)) * toFinsuppEquiv w.1 ((0 : ℤ), (-2 : ℤ))) •
        (u ((0 : ℤ), (-1 : ℤ)) : BAlg ℚ 1) := by
  rw [bAlgOneStar_def]
  rfl

/-- Explicit non-trivial transposed Poisson (and Poisson) multiplication on `BAlg ℚ 1`. -/
noncomputable def bAlgOneMul : BAlg ℚ 1 →ₗ[ℚ] BAlg ℚ 1 →ₗ[ℚ] BAlg ℚ 1 :=
  LieAlgebra.extensionByZero
    (isCompl_complementSubmodule_derivedSeries_one blockG_rat_one_ne_zero
      (blockF_eq_of_ne_zero one_ne_zero))
    bAlgOneStar

/-- Definitional unfolding of `bAlgOneMul`. -/
theorem bAlgOneMul_def :
    bAlgOneMul = LieAlgebra.extensionByZero
      (isCompl_complementSubmodule_derivedSeries_one blockG_rat_one_ne_zero
        (blockF_eq_of_ne_zero one_ne_zero))
      bAlgOneStar := by
  rw [bAlgOneMul]

/-- Pointwise evaluation of `bAlgOneMul`. -/
@[simp, grind =]
theorem bAlgOneMul_apply (x y : BAlg ℚ 1) :
    bAlgOneMul x y = LieAlgebra.extensionByZero
      (isCompl_complementSubmodule_derivedSeries_one blockG_rat_one_ne_zero
        (blockF_eq_of_ne_zero one_ne_zero))
      bAlgOneStar x y := by
  rw [bAlgOneMul_def]

/-- On `BAlg ℚ 1`, `bAlgOneMul` sends `(u (0, -2), u (0, -2))` to `u (0, -1)`. -/
theorem bAlgOneMul_u_neg_two_self :
    bAlgOneMul (u ((0 : ℤ), (-2 : ℤ))) (u ((0 : ℤ), (-2 : ℤ))) = u ((0 : ℤ), (-1 : ℤ)) := by
  have huV : (u ((0 : ℤ), (-2 : ℤ)) : BAlg ℚ 1) ∈
      (complementSubmodule (blockG (1 : ℚ)) (blockH (1 : ℚ)) : Submodule ℚ (BAlg ℚ 1)) := by
    rw [u_mem_complementSubmodule_iff, blockG_apply, blockH_apply]
    norm_num
  have h := LieAlgebra.extensionByZero_apply
    (isCompl_complementSubmodule_derivedSeries_one blockG_rat_one_ne_zero
      (blockF_eq_of_ne_zero one_ne_zero))
    bAlgOneStar ⟨_, huV⟩ ⟨_, huV⟩
  rw [bAlgOneMul_apply]
  simpa using h

/-- Sanity check: `bAlgOneMul` defines a genuine transposed Poisson algebra (and usual Poisson
multiplication) on `BAlg ℚ 1`. -/
theorem isTransposedPoissonAlgebra_bAlgOneMul :
    LieAlgebra.IsTransposedPoissonAlgebra bAlgOneMul ∧ LieAlgebra.IsPoissonMul bAlgOneMul := by
  have hsymm : ∀ v w :
      (complementSubmodule (blockG (1 : ℚ)) (blockH (1 : ℚ)) : Submodule ℚ (BAlg ℚ 1)),
      bAlgOneStar v w = bAlgOneStar w v := fun v w ↦ Subtype.ext (by simp [mul_comm])
  have htp : LieAlgebra.IsTransposedPoissonMul bAlgOneMul :=
    (isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero
      blockG_rat_one_ne_zero (isNondegenerate_blockF ℚ) (blockF_eq_of_ne_zero one_ne_zero)
      ⟨((0 : ℤ), (-1 : ℤ)), by simp [blockG_apply, blockH_apply]⟩ bAlgOneMul).mpr
      ⟨bAlgOneStar, hsymm, bAlgOneMul_def⟩
  have hne : bAlgOneMul ≠ 0 := by
    intro h0
    have hval := DFunLike.congr_fun
      (DFunLike.congr_fun h0 (u ((0 : ℤ), (-2 : ℤ)))) (u ((0 : ℤ), (-2 : ℤ)))
    rw [bAlgOneMul_u_neg_two_self, LinearMap.zero_apply, LinearMap.zero_apply] at hval
    exact u_ne_zero ((0 : ℤ), (-1 : ℤ)) hval
  exact ⟨(Prelim.isTransposedPoissonAlgebra_iff_not_isLieAbelian).mpr
      ⟨hne, not_isLieAbelian_BAlg 1, htp⟩,
    isPoissonMul_of_isTransposedPoissonMul_of_g_ne_zero blockG_rat_one_ne_zero
      (isNondegenerate_blockF ℚ) (blockF_eq_of_ne_zero one_ne_zero) htp⟩

/-- Witness on `BAlg ℚ (2⁻¹)`: no `(m, i) : ℤ × ℤ` satisfies `blockG (2⁻¹) (m, i) = 0` and
`blockH (2⁻¹) (m, i) + 1 = 0`. -/
theorem forall_not_levelSet_BAlg_inv_two :
    ∀ a : ℤ × ℤ, ¬(blockG ((2 : ℚ)⁻¹) a = 0 ∧ blockH ((2 : ℚ)⁻¹) a + 1 = 0) := by
  rintro ⟨m, i⟩ ⟨_, hhi⟩
  rw [blockH_apply] at hhi
  have hi : (2 : ℚ) * (i : ℚ) + 1 = 0 := by simpa [div_inv_eq_mul, mul_comm] using hhi
  have hint : (2 : ℤ) * i + 1 = 0 := by exact_mod_cast hi
  omega

/-- Every transposed Poisson multiplication on `BAlg ℚ (2⁻¹)` is zero. -/
theorem eq_zero_of_isTransposedPoissonMul_BAlg_inv_two
    (mul : BAlg ℚ ((2 : ℚ)⁻¹) →ₗ[ℚ] BAlg ℚ ((2 : ℚ)⁻¹) →ₗ[ℚ] BAlg ℚ ((2 : ℚ)⁻¹))
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 :=
  eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint
    blockG_rat_inv_two_ne_zero (isNondegenerate_blockF ℚ)
    (blockF_eq_of_ne_zero (by norm_num)) forall_not_levelSet_BAlg_inv_two hmul

end ConcreteWitnesses

end BlockAlg

end Papers.arxiv_2302_00403
