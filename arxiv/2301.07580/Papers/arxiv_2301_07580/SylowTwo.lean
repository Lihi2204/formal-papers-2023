module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.WreathProduct.SylowSymmetric
public import Papers.arxiv_2301_07580.MultiLR
public import Papers.arxiv_2301_07580.WreathCyclic

import TauCeti.Data.ZMod.FinEquiv
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.External.Basic

/-!
# Sylow $2$-Subgroups of $\mathfrak{S}_n$, Conjugacy Invariance, Linear Characters, and $2^n$-Cycles

This module formalizes in Lean under standard Lean axioms the Sylow $2$-subgroup infrastructure,
linear character classification, and nonlinear $2^n$-cycle vanishing from Sections 2.1 and 3 of
Eugenio Giannelli and Giada Volpato, *Sylow branching coefficients and hook partitions*
(`arXiv:2301.07580v1`):

1. **Iterated Sylow $2$-subgroups $P_{2^n}$ of $\mathfrak{S}_{2^n}$**: `sylowTwoPowGroup`,
   `sylowTwoPowSubgroup`, `sylowTwoPowMulEquiv`, `sylowTwoPow`, `sum_twoPowPair`, and base-block
   Young subgroup compatibility `sylowTwoPowBaseSubgroup_le_compPermSubgroup` with
   $\mathfrak{S}_{(2^n, 2^n)} \le \mathfrak{S}_{2^{n + 1}}$.
2. **Binary-expansion Sylow $2$-subgroups $P_n$ of $\mathfrak{S}_n$**: `binaryExponents`,
   `binaryBlockSizes`, `binarySylowGroup`, `binarySylowHom`, `binarySylowSubgroup`,
   `binarySylowMulEquiv`, `binarySylow`, `binarySylowSubgroup_le_compPermSubgroup`, uniqueness of
   strictly decreasing binary expansions `binaryExponents_eq_iff`, and dependent external product
   character decomposition on $\prod_{i : \mathrm{Fin}\,r} G_i$.
3. **Multiplicative equivalence transport and Sylow conjugacy invariance**: transport of
   `irreducibleCharacters`, `linearCharacters`, `characterDegrees`, `irreducibleConstituents`, and
   `branchingCoeff` along arbitrary `MulEquiv`s and between any two `P Q : Sylow p G`.
4. **Linear characters of $P_{2^n}$**: `phiTwoHom`, `phiTwo`, `wreathLinearCharGroup`,
   `wreathLinearChar`, bijection $\{0, 1\}^n \leftrightarrow \mathrm{Lin}(P_{2^n})$, and
   $|\mathrm{Lin}(P_{2^n})| = 2^n$.
5. **Full $2^n$-cycles and `[GN, Lemma 3.11]`**: `wreathFullCycle`, full cycle partition
   `(iteratedCyclicWreathToPerm 2 n (wreathFullCycle n)).partition.parts = {2 ^ n}` for $1 \le n$,
   linear character evaluation on `wreathFullCycle`, and vanishing of nonlinear irreducible
   characters `apply_wreathFullCycle_eq_zero_of_nonlinear`.
-/

@[expose] public section

open CategoryTheory Finset
open scoped BigOperators TensorProduct

namespace TauCeti.PermutationWreathProduct
export PaperLib.PermutationWreathProduct (iteratedCyclicWreath iteratedCyclicWreathToPerm
  iteratedCyclicWreathToPerm_injective imprimitivePermHom imprimitivePermHom_apply
  zmodProdFinPowEquiv card_iteratedCyclicWreath sub_one_mul_padicValNat_factorial_eq)
end TauCeti.PermutationWreathProduct

namespace Papers.arxiv_2301_07580

/-! ### Section 1: Iterated Sylow $2$-Subgroups $P_{2^n}$ and Base-Block Compatibility -/

/-- Abstract iterated wreath-product carrier $W_{2, n} = C_2 \wr \cdots \wr C_2$ ($n$ factors)
isomorphic to $P_{2^n} \le \mathfrak{S}_{2^n}$. -/
abbrev sylowTwoPowGroup (n : ℕ) : Type :=
  TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2 n

/-- Concrete Sylow $2$-subgroup $P_{2^n} \le \mathfrak{S}_{2^n}$, defined as the image of
`iteratedCyclicWreathToPerm 2 n`. -/
def sylowTwoPowSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin (2 ^ n))) :=
  (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n).range

/-- Defining equation for `sylowTwoPowSubgroup`. -/
theorem sylowTwoPowSubgroup_def (n : ℕ) :
    sylowTwoPowSubgroup n =
      (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n).range := rfl

/-- Canonical `Fintype` instance on `sylowTwoPowSubgroup n`. -/
noncomputable instance instFintypeSylowTwoPowSubgroup (n : ℕ) : Fintype (sylowTwoPowSubgroup n) :=
  Fintype.ofFinite _

/-- Membership in `sylowTwoPowSubgroup n`. -/
@[simp, grind =]
theorem mem_sylowTwoPowSubgroup_iff {n : ℕ} {σ : Equiv.Perm (Fin (2 ^ n))} :
    σ ∈ sylowTwoPowSubgroup n ↔
      ∃ w : sylowTwoPowGroup n,
        TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n w = σ := Iff.rfl

/-- Canonical multiplicative isomorphism $W_{2, n} \simeq^* P_{2^n}$. -/
noncomputable def sylowTwoPowMulEquiv (n : ℕ) : sylowTwoPowGroup n ≃* sylowTwoPowSubgroup n :=
  MonoidHom.ofInjective (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm_injective 2 n)

/-- Coercing `sylowTwoPowMulEquiv n w` to `Equiv.Perm (Fin (2 ^ n))` gives
`iteratedCyclicWreathToPerm 2 n w`. -/
@[simp, grind =]
theorem coe_sylowTwoPowMulEquiv_apply (n : ℕ) (w : sylowTwoPowGroup n) :
    (sylowTwoPowMulEquiv n w : Equiv.Perm (Fin (2 ^ n))) =
      TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n w := rfl

/-- Applying `iteratedCyclicWreathToPerm 2 n` to `(sylowTwoPowMulEquiv n).symm x` recovers `x`. -/
@[simp, grind =]
theorem iteratedCyclicWreathToPerm_sylowTwoPowMulEquiv_symm (n : ℕ) (x : sylowTwoPowSubgroup n) :
    TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n
      ((sylowTwoPowMulEquiv n).symm x) = (x : Equiv.Perm (Fin (2 ^ n))) :=
  MonoidHom.apply_ofInjective_symm
    (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm_injective 2 n) x

/-- Applying `(sylowTwoPowMulEquiv n).symm` to the image of `w` recovers `w`. -/
@[simp, grind =]
theorem sylowTwoPowMulEquiv_symm_apply_coe (n : ℕ) (w : sylowTwoPowGroup n)
    (hw : TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n w ∈
      sylowTwoPowSubgroup n) :
    (sylowTwoPowMulEquiv n).symm ⟨_, hw⟩ = w := by
  rw [MulEquiv.symm_apply_eq]; rfl

/-- Cardinality of `sylowTwoPowGroup n`: $|W_{2, n}| = 2^{2^n - 1}$. -/
theorem natCard_sylowTwoPowGroup (n : ℕ) : Nat.card (sylowTwoPowGroup n) = 2 ^ (2 ^ n - 1) := by
  rw [Nat.card_eq_fintype_card,
    (TauCeti.PermutationWreathProduct.card_iteratedCyclicWreath 2 (by decide) n).2.2, Nat.div_one]

/-- Cardinality of `sylowTwoPowSubgroup n`: $|P_{2^n}| = 2^{2^n - 1}$. -/
theorem natCard_sylowTwoPowSubgroup (n : ℕ) :
    Nat.card (sylowTwoPowSubgroup n) = 2 ^ (2 ^ n - 1) := by
  rw [← Nat.card_congr (sylowTwoPowMulEquiv n).toEquiv, natCard_sylowTwoPowGroup]

private theorem digits_two_two_pow_sum (n : ℕ) : (Nat.digits 2 (2 ^ n)).sum = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, mul_comm, Nat.digits_of_two_le_of_pos (by decide) (by positivity),
      Nat.mul_mod_right 2 (2 ^ n), Nat.mul_div_right (2 ^ n) (by decide), List.sum_cons, zero_add,
      ih]

private theorem padicValNat_two_factorial_two_pow (n : ℕ) :
    padicValNat 2 (2 ^ n).factorial = 2 ^ n - 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := TauCeti.PermutationWreathProduct.sub_one_mul_padicValNat_factorial_eq 2 (2 ^ n)
  rwa [show 2 - 1 = 1 from rfl, one_mul, digits_two_two_pow_sum] at h

/-- Bundled Sylow $2$-subgroup $P_{2^n} : \mathrm{Sylow}\, 2\, (\mathrm{Perm}(\mathrm{Fin}(2^n)))$
with underlying subgroup `sylowTwoPowSubgroup n`. -/
def sylowTwoPow (n : ℕ) : Sylow 2 (Equiv.Perm (Fin (2 ^ n))) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Sylow.ofCard (sylowTwoPowSubgroup n) <| by
    rw [natCard_sylowTwoPowSubgroup, Nat.card_perm, Nat.card_fin,
      Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def,
      padicValNat_two_factorial_two_pow]

/-- The underlying subgroup of `sylowTwoPow n` is definitionally `sylowTwoPowSubgroup n`. -/
@[simp, norm_cast]
theorem coe_sylowTwoPow (n : ℕ) :
    (sylowTwoPow n : Subgroup (Equiv.Perm (Fin (2 ^ n)))) = sylowTwoPowSubgroup n := rfl

private theorem val_zmodProdFinPowEquiv_two (n : ℕ) (x : ZMod 2) (y : Fin (2 ^ n)) :
    ((TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 n (x, y) :
        Fin (2 ^ (n + 1))) : ℕ) = y.1 + 2 ^ n * x.val := by
  change ((finCongr (by rw [pow_succ, mul_comm])
      (finProdFinEquiv ((ZMod.finEquiv 2).toEquiv.symm x, y))) : ℕ) = _
  simp

/-- Sum of the two equal block sizes `![2 ^ n, 2 ^ n]` equals `2 ^ (n + 1)`. -/
theorem sum_twoPowPair (n : ℕ) :
    ∑ i : Fin 2, (![2 ^ n, 2 ^ n] : Fin 2 → ℕ) i = 2 ^ (n + 1) := by simp [pow_succ, mul_two]

private theorem zmodProdFinPowEquiv_two_zero (n : ℕ) (y : Fin (2 ^ n)) :
    TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 n (0, y) =
      compBlockEquiv ![2 ^ n, 2 ^ n] (sum_twoPowPair n)
        (⟨0, y⟩ : Σ i : Fin 2, Fin ((![2 ^ n, 2 ^ n] : Fin 2 → ℕ) i)) := by
  ext; rw [val_zmodProdFinPowEquiv_two, val_compBlockEquiv_apply]; simp

private theorem zmodProdFinPowEquiv_two_one (n : ℕ) (y : Fin (2 ^ n)) :
    TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 n (1, y) =
      compBlockEquiv ![2 ^ n, 2 ^ n] (sum_twoPowPair n)
        (⟨1, y⟩ : Σ i : Fin 2, Fin ((![2 ^ n, 2 ^ n] : Fin 2 → ℕ) i)) := by
  ext
  rw [val_zmodProdFinPowEquiv_two, val_compBlockEquiv_apply]
  have hsum : ∑ r : Fin ((1 : Fin 2) : ℕ),
      (![2 ^ n, 2 ^ n] : Fin 2 → ℕ) (Fin.castLE (by decide) r) = 2 ^ n := by
    change ∑ r : Fin 1, (![2 ^ n, 2 ^ n] : Fin 2 → ℕ) (Fin.castLE (by decide) r) = 2 ^ n; simp
  rw [show (1 : ZMod 2).val = 1 from rfl, mul_one, hsum]
  exact Nat.add_comm y.1 (2 ^ n)

/-- Base-block pair helper building `(∀ i : Fin 2, Equiv.Perm (Fin (![m, m] i)))` from two
permutations of `Fin m`. -/
def twoBlockPerm {m : ℕ} (σ₀ σ₁ : Equiv.Perm (Fin m)) :
    ∀ i : Fin 2, Equiv.Perm (Fin ((![m, m] : Fin 2 → ℕ) i)) :=
  Fin.cons (α := fun i : Fin 2 ↦ Equiv.Perm (Fin (![m, m] i))) σ₀
    (Fin.cons (α := fun i : Fin 1 ↦ Equiv.Perm (Fin (![m, m] i.succ))) σ₁ (fun i ↦ i.elim0))

/-- First block component of `twoBlockPerm`. -/
@[simp]
theorem twoBlockPerm_zero {m : ℕ} (σ₀ σ₁ : Equiv.Perm (Fin m)) : twoBlockPerm σ₀ σ₁ 0 = σ₀ := rfl

/-- Second block component of `twoBlockPerm`. -/
@[simp]
theorem twoBlockPerm_one {m : ℕ} (σ₀ σ₁ : Equiv.Perm (Fin m)) : twoBlockPerm σ₀ σ₁ 1 = σ₁ := rfl

/-- On base-group elements `SemidirectProduct.inl f` of $W_{2, n + 1} = W_{2, n} \wr C_2$,
`iteratedCyclicWreathToPerm 2 (n + 1)` acts on consecutive blocks of size $2^n$ via
`compPermHom ![2 ^ n, 2 ^ n]`. -/
theorem iteratedCyclicWreathToPerm_two_succ_inl (n : ℕ) (f : ZMod 2 → sylowTwoPowGroup n) :
    TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 (n + 1)
        (SemidirectProduct.inl f :
          TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
            (Multiplicative (ZMod 2)) (ZMod 2)) =
      compPermHom ![2 ^ n, 2 ^ n] (sum_twoPowPair n)
        (twoBlockPerm
          (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n (f 0))
          (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n (f 1))) := by
  have hzmod : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  let σ := twoBlockPerm
    (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n (f 0))
    (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n (f 1))
  apply Equiv.ext; intro z
  obtain ⟨⟨b, y⟩, rfl⟩ := (TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 n).surjective z
  change (TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 n).permCongr
      (TauCeti.PermutationWreathProduct.imprimitivePermHom
        (D := sylowTwoPowGroup n) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)
        (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n) (SemidirectProduct.inl f))
      (TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 n (b, y)) = _
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply,
    TauCeti.PermutationWreathProduct.imprimitivePermHom_apply,
    SemidirectProduct.right_inl, one_smul, SemidirectProduct.left_inl]
  rcases hzmod b with rfl | rfl
  · rw [zmodProdFinPowEquiv_two_zero, zmodProdFinPowEquiv_two_zero]
    exact (compPermHom_apply_compBlockEquiv ![2 ^ n, 2 ^ n] (sum_twoPowPair n) σ 0 y).symm
  · rw [zmodProdFinPowEquiv_two_one, zmodProdFinPowEquiv_two_one]
    exact (compPermHom_apply_compBlockEquiv ![2 ^ n, 2 ^ n] (sum_twoPowPair n) σ 1 y).symm

/-- Concrete base subgroup $P_{2^n} \times P_{2^n} \le P_{2^{n + 1}} \le \mathfrak{S}_{2^{n + 1}}$,
defined as the image of `baseSubgroup` under `iteratedCyclicWreathToPerm 2 (n + 1)`. -/
def sylowTwoPowBaseSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin (2 ^ (n + 1)))) :=
  (TauCeti.PermutationWreathProduct.baseSubgroup
    (D := sylowTwoPowGroup n) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)).map
    (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 (n + 1))

/-- `sylowTwoPowBaseSubgroup n` is a subgroup of `sylowTwoPowSubgroup (n + 1)`. -/
theorem sylowTwoPowBaseSubgroup_le_sylowTwoPowSubgroup (n : ℕ) :
    sylowTwoPowBaseSubgroup n ≤ sylowTwoPowSubgroup (n + 1) := by
  rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩

/-- `sylowTwoPowBaseSubgroup n` is contained directly in the consecutive-block Young subgroup
`compPermSubgroup ![2 ^ n, 2 ^ n] (sum_twoPowPair n)`. -/
theorem sylowTwoPowBaseSubgroup_le_compPermSubgroup (n : ℕ) :
    sylowTwoPowBaseSubgroup n ≤ compPermSubgroup ![2 ^ n, 2 ^ n] (sum_twoPowPair n) := by
  rintro _ ⟨w, hw, rfl⟩
  let w' : TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
      (Multiplicative (ZMod 2)) (ZMod 2) := w
  have hwinl : w' = SemidirectProduct.inl w'.left :=
    SemidirectProduct.ext rfl ((TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff w').mp hw)
  change TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 (n + 1) w' ∈ _
  rw [hwinl, iteratedCyclicWreathToPerm_two_succ_inl]; exact ⟨_, rfl⟩

/-! ### Section 2: Binary-Expansion Sylow $2$-Subgroups $P_n$ and Product Characters -/

/-- Ascending list of binary-expansion exponents of $n$ (empty when $n = 0$). -/
def binaryExponentsAsc (n : ℕ) : List ℕ :=
  if h : n = 0 then []
  else
    let tail := (binaryExponentsAsc (n / 2)).map (· + 1)
    if n % 2 = 1 then 0 :: tail else tail
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem binaryExponentsAsc_zero : binaryExponentsAsc 0 = [] := by
  unfold binaryExponentsAsc; simp

private theorem binaryExponentsAsc_of_pos {n : ℕ} (hn : 0 < n) :
    binaryExponentsAsc n =
      if n % 2 = 1 then 0 :: (binaryExponentsAsc (n / 2)).map (· + 1)
      else (binaryExponentsAsc (n / 2)).map (· + 1) := by
  conv_lhs => unfold binaryExponentsAsc
  rw [dite_eq_right hn.ne']

private theorem binaryExponentsAsc_sorted_lt (n : ℕ) :
    (binaryExponentsAsc n).Pairwise (· < ·) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [binaryExponentsAsc_zero]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hmap : ((binaryExponentsAsc (n / 2)).map (· + 1)).Pairwise (· < ·) :=
        List.Pairwise.map (· + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1)
          (ih (n / 2) (Nat.div_lt_self hpos (by decide)))
      rw [binaryExponentsAsc_of_pos hpos]
      by_cases hmod : n % 2 = 1
      · rw [ite_eq_left hmod, List.pairwise_cons]
        refine ⟨fun a ha ↦ ?_, hmap⟩
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos b
      · rw [ite_eq_right hmod]; exact hmap

private theorem sum_map_two_pow_binaryExponentsAsc (n : ℕ) :
    ((binaryExponentsAsc n).map (2 ^ ·)).sum = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [binaryExponentsAsc_zero]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hdiv := ih (n / 2) (Nat.div_lt_self hpos (by decide))
      have hmap : (((binaryExponentsAsc (n / 2)).map (· + 1)).map (2 ^ ·)).sum = 2 * (n / 2) := by
        rw [List.map_map]
        have hfn : ((2 ^ ·) ∘ (· + 1)) = fun x ↦ 2 * 2 ^ x :=
          funext fun x ↦ by simp [Function.comp_apply, pow_succ, mul_comm]
        rw [hfn, List.sum_map_mul_left, hdiv]
      rw [binaryExponentsAsc_of_pos hpos]
      have hdm := Nat.mod_add_div n 2
      by_cases hmod : n % 2 = 1
      · rw [ite_eq_left hmod, List.map_cons, List.sum_cons, pow_zero, hmap]; omega
      · rw [ite_eq_right hmod, hmap]; omega

private theorem length_binaryExponentsAsc_eq_digits_sum (n : ℕ) :
    (binaryExponentsAsc n).length = (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [binaryExponentsAsc_zero]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hdiv := ih (n / 2) (Nat.div_lt_self hpos (by decide))
      rw [binaryExponentsAsc_of_pos hpos, Nat.digits_of_two_le_of_pos (by decide) hpos,
        List.sum_cons]
      by_cases hmod : n % 2 = 1
      · rw [ite_eq_left hmod, List.length_cons, List.length_map, hdiv, hmod, add_comm]
      · have hmod0 : n % 2 = 0 := by omega
        rw [ite_eq_right hmod, List.length_map, hdiv, hmod0, zero_add]

/-- The strictly decreasing list $k_1 > k_2 > \cdots > k_t \ge 0$ of exponents in the binary
expansion $n = \sum_{i = 1}^t 2^{k_i}$ (empty when $n = 0$). -/
def binaryExponents (n : ℕ) : List ℕ := (binaryExponentsAsc n).reverse

/-- At $n = 0$, `binaryExponents 0` is empty. -/
@[simp]
theorem binaryExponents_zero : binaryExponents 0 = [] := by
  rw [binaryExponents, binaryExponentsAsc_zero]; rfl

/-- `binaryExponents n` is empty if and only if $n = 0$. -/
@[simp]
theorem binaryExponents_eq_nil_iff {n : ℕ} : binaryExponents n = [] ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ binaryExponents_zero⟩
  have hsum := sum_map_two_pow_binaryExponentsAsc n
  have hrev : binaryExponentsAsc n = [] := List.reverse_eq_nil_iff.mp h
  simpa [hrev] using hsum.symm

/-- `binaryExponents n` is strictly decreasing (`Pairwise (· > ·)`). -/
theorem binaryExponents_sorted_gt (n : ℕ) : (binaryExponents n).Pairwise (· > ·) := by
  rw [binaryExponents, List.pairwise_reverse]; exact binaryExponentsAsc_sorted_lt n

/-- The length of `binaryExponents n` equals the binary digit sum `(Nat.digits 2 n).sum`. -/
theorem length_binaryExponents (n : ℕ) :
    (binaryExponents n).length = (Nat.digits 2 n).sum := by
  rw [binaryExponents, List.length_reverse, length_binaryExponentsAsc_eq_digits_sum]

/-- Binary-expansion sum identity: $\sum_i 2^{k_i} = n$. -/
theorem sum_two_pow_binaryExponents (n : ℕ) :
    ∑ i : Fin (binaryExponents n).length, 2 ^ (binaryExponents n)[i] = n := by
  have hlen : ((binaryExponents n).map (2 ^ ·)).length = (binaryExponents n).length :=
    List.length_map _
  have hsum : ((binaryExponents n).map (2 ^ ·)).sum = n := by
    rw [binaryExponents, List.map_reverse, List.sum_reverse]
    exact sum_map_two_pow_binaryExponentsAsc n
  rw [← Fin.sum_univ_getElem ((binaryExponents n).map (2 ^ ·)),
    ← Fin.sum_congr' (fun i : Fin ((binaryExponents n).map (2 ^ ·)).length ↦
      ((binaryExponents n).map (2 ^ ·))[i.1]) hlen.symm] at hsum
  simp only [Fin.val_cast, List.getElem_map] at hsum
  exact hsum

private theorem sum_two_pow_lt_of_pairwise_gt :
    ∀ {L : List ℕ} {m : ℕ}, L.Pairwise (· > ·) → (∀ x ∈ L, x < m) → (L.map (2 ^ ·)).sum < 2 ^ m
  | [], m, _, _ => Nat.two_pow_pos m
  | a :: L, m, hp, hlt => by
    rw [List.pairwise_cons] at hp
    have ham : a < m := hlt a List.mem_cons_self
    have ih := sum_two_pow_lt_of_pairwise_gt hp.2 hp.1
    have hpow : 2 ^ (a + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) ham
    have htwo : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [pow_succ, mul_two]
    rw [List.map_cons, List.sum_cons]; omega

private theorem eq_of_pairwise_gt_of_sum_two_pow_eq :
    ∀ {L₁ L₂ : List ℕ}, L₁.Pairwise (· > ·) → L₂.Pairwise (· > ·) →
      (L₁.map (2 ^ ·)).sum = (L₂.map (2 ^ ·)).sum → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: L₂, _, _, hsum => by
    simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at hsum
    have := Nat.two_pow_pos b; omega
  | a :: L₁, [], _, _, hsum => by
    simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at hsum
    have := Nat.two_pow_pos a; omega
  | a :: L₁, b :: L₂, hp₁, hp₂, hsum => by
    rw [List.pairwise_cons] at hp₁ hp₂
    simp only [List.map_cons, List.sum_cons] at hsum
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hlt := sum_two_pow_lt_of_pairwise_gt (L := a :: L₁) (m := b)
        (List.pairwise_cons.mpr hp₁) fun x hx ↦
          (List.mem_cons.mp hx).elim (fun hr ↦ hr ▸ hab) (fun hx' ↦ lt_trans (hp₁.1 x hx') hab)
      simp only [List.map_cons, List.sum_cons] at hlt; omega
    · exact congrArg (a :: ·) (eq_of_pairwise_gt_of_sum_two_pow_eq hp₁.2 hp₂.2 (by omega))
    · have hlt := sum_two_pow_lt_of_pairwise_gt (L := b :: L₂) (m := a)
        (List.pairwise_cons.mpr hp₂) fun x hx ↦
          (List.mem_cons.mp hx).elim (fun hr ↦ hr ▸ hba) (fun hx' ↦ lt_trans (hp₂.1 x hx') hba)
      simp only [List.map_cons, List.sum_cons] at hlt; omega

/-- Uniqueness of the strictly decreasing binary expansion of $n$: any list $L$ with
`L.Pairwise (· > ·)` and `(L.map (2 ^ ·)).sum = n` equals `binaryExponents n`. -/
theorem eq_binaryExponents_iff {L : List ℕ} {n : ℕ} :
    L = binaryExponents n ↔ L.Pairwise (· > ·) ∧ (L.map (2 ^ ·)).sum = n := by
  refine ⟨fun h ↦ h ▸ ⟨binaryExponents_sorted_gt n, ?_⟩, fun ⟨hp, hsum⟩ ↦ ?_⟩
  · rw [binaryExponents, List.map_reverse, List.sum_reverse]
    exact sum_map_two_pow_binaryExponentsAsc n
  · refine eq_of_pairwise_gt_of_sum_two_pow_eq hp (binaryExponents_sorted_gt n) ?_
    rw [hsum, binaryExponents, List.map_reverse, List.sum_reverse]
    exact (sum_map_two_pow_binaryExponentsAsc n).symm

/-- Binary exponents of a pure power of two: `binaryExponents (2 ^ k) = [k]`. -/
@[simp]
theorem binaryExponents_twoPow (k : ℕ) : binaryExponents (2 ^ k) = [k] :=
  (eq_binaryExponents_iff.mpr ⟨List.pairwise_singleton _ k, by simp⟩).symm

/-- Concrete check: `binaryExponents 1 = [0]`. -/
@[simp]
theorem binaryExponents_one : binaryExponents 1 = [0] := binaryExponents_twoPow 0

/-- Concrete check: `binaryExponents 6 = [2, 1]`. -/
theorem binaryExponents_six : binaryExponents 6 = [2, 1] :=
  (eq_binaryExponents_iff.mpr ⟨by decide, by decide⟩).symm

/-- Tuple form of binary-expansion uniqueness: if `k : Fin t → ℕ` is `StrictAnti` and
$\sum_i 2^{k(i)} = n$, then `List.ofFn k = binaryExponents n`. -/
theorem binaryExponents_eq_iff {t n : ℕ} {k : Fin t → ℕ} :
    List.ofFn k = binaryExponents n ↔ StrictAnti k ∧ ∑ i : Fin t, 2 ^ k i = n := by
  rw [eq_binaryExponents_iff, List.pairwise_ofFn, List.map_ofFn]
  have hfn : ((2 ^ ·) ∘ k) = fun i : Fin t ↦ 2 ^ k i := rfl
  rw [hfn, Fin.sum_ofFn]
  exact and_congr_left' ⟨fun h i j hij ↦ h hij, fun h i j hij ↦ h hij⟩

/-- Consecutive binary block sizes $\alpha_i = 2^{k_i}$ for $i : \mathrm{Fin}\,t$ where
`binaryExponents n = [k_1, ..., k_t]`. -/
def binaryBlockSizes (n : ℕ) : Fin (binaryExponents n).length → ℕ :=
  fun i ↦ 2 ^ (binaryExponents n)[i]

/-- Sum of `binaryBlockSizes n` equals $n$. -/
theorem sum_binaryBlockSizes (n : ℕ) : ∑ i, binaryBlockSizes n i = n :=
  sum_two_pow_binaryExponents n

/-- Abstract direct-product Sylow $2$-subgroup carrier
$\prod_{i : \mathrm{Fin}\,t} W_{2, k_i}$ along the strictly decreasing binary expansion of $n$. -/
abbrev binarySylowGroup (n : ℕ) : Type :=
  ∀ i : Fin (binaryExponents n).length, sylowTwoPowGroup (binaryExponents n)[i]

/-- Blockwise permutation embedding of `binarySylowGroup n` into `Equiv.Perm (Fin n)` factoring
through the consecutive-block Young subgroup `compPermSubgroup (binaryBlockSizes n) _`. -/
def binarySylowHom (n : ℕ) : binarySylowGroup n →* Equiv.Perm (Fin n) :=
  (compPermHom (binaryBlockSizes n) (sum_binaryBlockSizes n)).comp
    (MonoidHom.piMap fun i : Fin (binaryExponents n).length ↦
      TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 (binaryExponents n)[i])

/-- `binarySylowHom n` is injective for every $n \in \mathbb{N}$. -/
theorem binarySylowHom_injective (n : ℕ) : Function.Injective (binarySylowHom n) :=
  (compPermHom_injective (binaryBlockSizes n) (sum_binaryBlockSizes n)).comp fun _ _ h ↦
    funext fun i ↦ TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm_injective 2
      (binaryExponents n)[i] (congrFun h i)

/-- Concrete binary-expansion Sylow $2$-subgroup $P_n \le \mathfrak{S}_n$, defined as the range of
`binarySylowHom n`. -/
def binarySylowSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) := (binarySylowHom n).range

/-- Canonical `Fintype` instance on `binarySylowSubgroup n`. -/
noncomputable instance instFintypeBinarySylowSubgroup (n : ℕ) : Fintype (binarySylowSubgroup n) :=
  Fintype.ofFinite _

/-- Membership in `binarySylowSubgroup n`. -/
@[simp, grind =]
theorem mem_binarySylowSubgroup_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ binarySylowSubgroup n ↔ ∃ g : binarySylowGroup n, binarySylowHom n g = σ := Iff.rfl

/-- Canonical multiplicative isomorphism `binarySylowGroup n ≃* binarySylowSubgroup n`. -/
noncomputable def binarySylowMulEquiv (n : ℕ) : binarySylowGroup n ≃* binarySylowSubgroup n :=
  MonoidHom.ofInjective (binarySylowHom_injective n)

/-- Coercing `binarySylowMulEquiv n g` to `Equiv.Perm (Fin n)` yields `binarySylowHom n g`. -/
@[simp, grind =]
theorem coe_binarySylowMulEquiv_apply (n : ℕ) (g : binarySylowGroup n) :
    (binarySylowMulEquiv n g : Equiv.Perm (Fin n)) = binarySylowHom n g := rfl

/-- Applying `binarySylowHom n` to `(binarySylowMulEquiv n).symm x` recovers `x`. -/
@[simp, grind =]
theorem binarySylowHom_binarySylowMulEquiv_symm (n : ℕ) (x : binarySylowSubgroup n) :
    binarySylowHom n ((binarySylowMulEquiv n).symm x) = (x : Equiv.Perm (Fin n)) :=
  MonoidHom.apply_ofInjective_symm (binarySylowHom_injective n) x

/-- `binarySylowSubgroup n` is contained directly in the binary consecutive-block Young subgroup
`compPermSubgroup (binaryBlockSizes n) (sum_binaryBlockSizes n)`. -/
theorem binarySylowSubgroup_le_compPermSubgroup (n : ℕ) :
    binarySylowSubgroup n ≤ compPermSubgroup (binaryBlockSizes n) (sum_binaryBlockSizes n) := by
  rintro _ ⟨g, rfl⟩
  exact ⟨MonoidHom.piMap (fun i ↦
    TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 (binaryExponents n)[i]) g, rfl⟩

/-- Cardinality of `binarySylowGroup n`: $|P_n| = 2^{n - t} = 2^{v_2(n!)}$. -/
theorem natCard_binarySylowGroup (n : ℕ) :
    Nat.card (binarySylowGroup n) = 2 ^ padicValNat 2 n.factorial := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_pi]
  have hfac : ∀ i : Fin (binaryExponents n).length,
      Nat.card (sylowTwoPowGroup (binaryExponents n)[i]) = 2 ^ (2 ^ (binaryExponents n)[i] - 1) :=
    fun _ ↦ natCard_sylowTwoPowGroup _
  simp_rw [hfac, Finset.prod_pow_eq_pow_sum]; congr 1
  have hadd : (∑ i : Fin (binaryExponents n).length, (2 ^ (binaryExponents n)[i] - 1)) +
      (∑ _i : Fin (binaryExponents n).length, 1) =
      ∑ i : Fin (binaryExponents n).length, 2 ^ (binaryExponents n)[i] := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.sub_add_cancel Nat.one_le_two_pow
  have hones : (∑ _i : Fin (binaryExponents n).length, 1) = (Nat.digits 2 n).sum := by
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, length_binaryExponents]
  rw [hones, sum_two_pow_binaryExponents] at hadd
  have hleg := TauCeti.PermutationWreathProduct.sub_one_mul_padicValNat_factorial_eq 2 n
  rw [show 2 - 1 = 1 from rfl, one_mul] at hleg; omega

/-- Cardinality of `binarySylowSubgroup n`: $|P_n| = 2^{v_2(n!)}$. -/
theorem natCard_binarySylowSubgroup (n : ℕ) :
    Nat.card (binarySylowSubgroup n) = 2 ^ padicValNat 2 n.factorial := by
  rw [← Nat.card_congr (binarySylowMulEquiv n).toEquiv, natCard_binarySylowGroup]

/-- Bundled Sylow $2$-subgroup $P_n : \mathrm{Sylow}\, 2\, (\mathrm{Perm}(\mathrm{Fin}\,n))$ built
from `binarySylowSubgroup n`. -/
def binarySylow (n : ℕ) : Sylow 2 (Equiv.Perm (Fin n)) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Sylow.ofCard (binarySylowSubgroup n) <| by
    rw [natCard_binarySylowSubgroup, Nat.card_perm, Nat.card_fin,
      Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def]

/-- The underlying subgroup of `binarySylow n` is definitionally `binarySylowSubgroup n`. -/
@[simp, norm_cast]
theorem coe_binarySylow (n : ℕ) :
    (binarySylow n : Subgroup (Equiv.Perm (Fin n))) = binarySylowSubgroup n := rfl

/-- Blockwise Sylow $2$-subgroup associated to any tuple `k : Fin t → ℕ` with
$\sum_i 2^{k(i)} = n$. -/
def compSylowSubgroup {t n : ℕ} (k : Fin t → ℕ) (hk : ∑ i, 2 ^ k i = n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  ((compPermHom (fun i ↦ 2 ^ k i) hk).comp
    (MonoidHom.piMap fun i : Fin t ↦
      TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 (k i))).range

/-- `compSylowSubgroup k hk` lies inside `compPermSubgroup (fun i ↦ 2 ^ k i) hk`. -/
theorem compSylowSubgroup_le_compPermSubgroup {t n : ℕ} (k : Fin t → ℕ)
    (hk : ∑ i, 2 ^ k i = n) :
    compSylowSubgroup k hk ≤ compPermSubgroup (fun i ↦ 2 ^ k i) hk := by
  rintro _ ⟨_, rfl⟩; exact ⟨_, rfl⟩

private theorem compSylowSubgroup_congr {t n : ℕ} {k₁ k₂ : Fin t → ℕ}
    (hk₁ : ∑ i, 2 ^ k₁ i = n) (hk₂ : ∑ i, 2 ^ k₂ i = n) (heq : k₁ = k₂) :
    compSylowSubgroup k₁ hk₁ = compSylowSubgroup k₂ hk₂ := by subst heq; rfl

/-- When `k : Fin t → ℕ` is `StrictAnti` with $\sum_i 2^{k(i)} = n$, `compSylowSubgroup k hk`
coincides on the nose with `binarySylowSubgroup n`. -/
theorem compSylowSubgroup_eq_binarySylowSubgroup {t n : ℕ} {k : Fin t → ℕ}
    (hanti : StrictAnti k) (hk : ∑ i, 2 ^ k i = n) :
    compSylowSubgroup k hk = binarySylowSubgroup n := by
  have hlist : List.ofFn k = binaryExponents n := binaryExponents_eq_iff.mpr ⟨hanti, hk⟩
  have ht : t = (binaryExponents n).length := by
    simpa [List.length_ofFn] using congrArg List.length hlist
  subst ht
  refine compSylowSubgroup_congr hk (sum_binaryBlockSizes n) (funext fun i ↦ ?_)
  have hi : (List.ofFn k)[i.1] = (binaryExponents n)[i.1] := by simp [hlist]
  simpa using hi

/-- Dependent external tensor product representation $\bigboxtimes_{i : \mathrm{Fin}\,r} U_i$ on
the dependent direct product $\prod_{i : \mathrm{Fin}\,r} G_i$. -/
noncomputable def depPiExternalFDRep {r : ℕ} {G : Fin r → Type*} [∀ i, Group (G i)]
    (U : ∀ i : Fin r, FDRep ℂ (G i)) : FDRep ℂ (∀ i : Fin r, G i) :=
  FDRep.of (Representation.piTensorProduct fun i : Fin r ↦ (U i).ρ.comp (Pi.evalMonoidHom G i))

/-- Character of `depPiExternalFDRep U`: $g \mapsto \prod_{i : \mathrm{Fin}\,r} \chi_{U_i}(g_i)$. -/
@[simp, grind =]
theorem character_depPiExternalFDRep {r : ℕ} {G : Fin r → Type*} [∀ i, Group (G i)]
    (U : ∀ i : Fin r, FDRep ℂ (G i)) (g : ∀ i : Fin r, G i) :
    (depPiExternalFDRep U).character g = ∏ i : Fin r, (U i).character (g i) := by
  rw [depPiExternalFDRep, FDRep.character_of, Representation.char_piTensorProduct]; rfl

/-- Dimension of `depPiExternalFDRep U`. -/
@[simp]
theorem finrank_depPiExternalFDRep {r : ℕ} {G : Fin r → Type*} [∀ i, Group (G i)]
    (U : ∀ i : Fin r, FDRep ℂ (G i)) :
    Module.finrank ℂ (depPiExternalFDRep U) = ∏ i : Fin r, Module.finrank ℂ (U i) :=
  PiTensorProduct.finrank_piTensorProduct

private def depFinConsMulEquiv {r : ℕ} (G : Fin (r + 1) → Type*) [∀ i, Group (G i)] :
    G 0 × (∀ j : Fin r, G j.succ) ≃* (∀ i : Fin (r + 1), G i) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun j ↦ f j.succ)
  left_inv _ := Prod.ext rfl rfl
  right_inv f := Fin.cons_self_tail f
  map_mul' _ _ := funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i

private noncomputable def depPiExternalFinConsEquiv {r : ℕ} {G : Fin (r + 1) → Type*}
    [∀ i, Group (G i)] (U : ∀ i : Fin (r + 1), FDRep ℂ (G i)) :
    (Representation.externalTensor (U 0).ρ
      (depPiExternalFDRep (fun j : Fin r ↦ U j.succ)).ρ).Equiv
      ((depPiExternalFDRep U).ρ.comp (depFinConsMulEquiv G).toMonoidHom) :=
  Representation.Equiv.mk (PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V) fun p ↦ by
    refine TensorProduct.ext (LinearMap.ext fun v₀ ↦ PiTensorProduct.ext <|
      MultilinearMap.ext fun m ↦ ?_)
    have hl : (PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V)
        (Representation.externalTensor (U 0).ρ
          (depPiExternalFDRep fun j : Fin r ↦ U j.succ).ρ p
          (v₀ ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ m :
            (depPiExternalFDRep fun j : Fin r ↦ U j.succ).V))) =
        PiTensorProduct.tprod ℂ (Fin.cons (α := fun i ↦ (U i).V) ((U 0).ρ p.1 v₀)
          fun j ↦ (U j.succ).ρ (p.2 j) (m j)) := by
      have hsub : ((depPiExternalFDRep fun j : Fin r ↦ U j.succ).ρ p.2)
          (PiTensorProduct.tprod ℂ m : (depPiExternalFDRep fun j : Fin r ↦ U j.succ).V) =
          PiTensorProduct.tprod ℂ fun j ↦ (U j.succ).ρ (p.2 j) (m j) := by
        change (Representation.piTensorProduct
            (fun j ↦ (U j.succ).ρ.comp (Pi.evalMonoidHom (fun s ↦ G s.succ) j))) p.2
            (PiTensorProduct.tprod ℂ m) = _
        rw [Representation.piTensorProduct_apply_tprod]; rfl
      have hex := Representation.externalTensor_apply_tmul (U 0).ρ
        (depPiExternalFDRep fun j : Fin r ↦ U j.succ).ρ p v₀
        (PiTensorProduct.tprod ℂ m : (depPiExternalFDRep fun j : Fin r ↦ U j.succ).V)
      rw [congrArg (PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V) hex, hsub]
      exact PiTensorProduct.finConsEquiv_tmul ℂ (fun i ↦ (U i).V) ((U 0).ρ p.1 v₀)
        (fun j ↦ (U j.succ).ρ (p.2 j) (m j))
    have hr : ((depPiExternalFDRep U).ρ.comp (depFinConsMulEquiv G).toMonoidHom) p
        ((PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V)
          (v₀ ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ m : ⨂[ℂ] j : Fin r, (U j.succ).V))) =
        PiTensorProduct.tprod ℂ fun i ↦
          (U i).ρ (Fin.cons p.1 p.2 i) (Fin.cons (α := fun k ↦ (U k).V) v₀ m i) := by
      rw [PiTensorProduct.finConsEquiv_tmul, MonoidHom.comp_apply]
      change (Representation.piTensorProduct
          (fun i ↦ (U i).ρ.comp (Pi.evalMonoidHom G i))) (depFinConsMulEquiv G p)
          (PiTensorProduct.tprod ℂ (Fin.cons (α := fun k ↦ (U k).V) v₀ m)) = _
      rw [Representation.piTensorProduct_apply_tprod]; rfl
    change (PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V)
        (Representation.externalTensor (U 0).ρ
          (depPiExternalFDRep fun j : Fin r ↦ U j.succ).ρ p
          (v₀ ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ m :
            (depPiExternalFDRep fun j : Fin r ↦ U j.succ).V))) =
      ((depPiExternalFDRep U).ρ.comp (depFinConsMulEquiv G).toMonoidHom) p
        ((PiTensorProduct.finConsEquiv ℂ fun i ↦ (U i).V)
          (v₀ ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ m : ⨂[ℂ] j : Fin r, (U j.succ).V)))
    rw [hl, hr]
    congr 1; funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Over $\mathbb{C}$, `depPiExternalFDRep U` of simple representations is simple. -/
theorem simple_depPiExternalFDRep :
    ∀ {r : ℕ} {G : Fin r → Type*} [∀ i, Group (G i)] (U : ∀ i : Fin r, FDRep ℂ (G i)),
      (∀ i, Simple (U i)) → Simple (depPiExternalFDRep U)
  | 0, _, _, U, _ => by
    rw [FDRep.simple_iff_isIrreducible]
    exact Representation.isIrreducible_of_finrank_eq_one _
      (by rw [finrank_depPiExternalFDRep, Fin.prod_univ_zero])
  | r + 1, G, _, U, hU => by
    have _ := simple_depPiExternalFDRep (fun j : Fin r ↦ U j.succ) (fun j ↦ hU j.succ)
    have hext := Representation.isIrreducible_externalTensor (U 0).ρ
      (depPiExternalFDRep (fun j : Fin r ↦ U j.succ)).ρ
      (FDRep.isIrreducible_of_simple (U 0))
      (FDRep.isIrreducible_of_simple (depPiExternalFDRep (fun j : Fin r ↦ U j.succ)))
    let e := depPiExternalFinConsEquiv U
    rw [FDRep.simple_iff_isIrreducible]
    exact ((depFinConsMulEquiv G).toMonoidHom.isIrreducible_comp_surjective_iff
      (depFinConsMulEquiv G).surjective _).mp
      (Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
        (fun g v ↦ LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v) hext)

private theorem exists_iso_depPiExternalFDRep :
    ∀ (r : ℕ) {G : Fin r → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
      (A : FDRep ℂ (∀ i : Fin r, G i)) [Simple A],
      ∃ (U : ∀ i : Fin r, FDRep ℂ (G i)), (∀ i, Simple (U i)) ∧
        Nonempty (depPiExternalFDRep U ≅ A)
  | 0, G, _, _, A, _ => by
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0,
      FDRep.nonempty_iso_of_character_eq _ _ (funext fun f ↦ ?_)⟩
    rw [Subsingleton.elim f 1, character_depPiExternalFDRep, Fin.prod_univ_zero]
    let _ : Invertible (Nat.card (∀ i : Fin 0, G i) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ
      (FDRep.character_mem_irreducibleCharacters A)
    have hsq := TauCeti.sum_characterDegree_sq_eq_card ℂ (G := ∀ i : Fin 0, G i)
    have hcard : Nat.card (∀ i : Fin 0, G i) = 1 := by simp
    rw [hcard] at hsq
    have hpos := TauCeti.characterDegree_pos ℂ i
    have hle := Finset.single_le_sum (f := fun j ↦ TauCeti.characterDegree ℂ j ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hdeg : TauCeti.characterDegree ℂ i = 1 := by nlinarith
    rw [← hi, TauCeti.irreducibleCharacter_one, hdeg, Nat.cast_one]
  | r + 1, G, _, _, A, _ => by
    let _ : Invertible (Nat.card (G 0) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let _ : Invertible (Nat.card (∀ j : Fin r, G j.succ) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let A' : FDRep ℂ (G 0 × (∀ j : Fin r, G j.succ)) :=
      (Action.res (FGModuleCat ℂ) (depFinConsMulEquiv G).toMonoidHom).obj A
    have : Simple A' := by
      rw [FDRep.simple_iff_isIrreducible]
      exact ((depFinConsMulEquiv G).toMonoidHom.isIrreducible_comp_surjective_iff
        (depFinConsMulEquiv G).surjective A.ρ).mpr (FDRep.isIrreducible_of_simple A)
    obtain ⟨U₀, B, hU₀, hB, ⟨eAB⟩, -⟩ := FDRep.externalTensor_classification A'
    let _ := hB
    obtain ⟨U', hU'simple, ⟨eU'⟩⟩ := exists_iso_depPiExternalFDRep r B
    refine ⟨Fin.cons U₀ U', Fin.cases hU₀ hU'simple,
      FDRep.nonempty_iso_of_character_eq _ _ (funext fun f ↦ ?_)⟩
    have hf : depFinConsMulEquiv G (f 0, fun j ↦ f j.succ) = f := Fin.cons_self_tail f
    calc
      (depPiExternalFDRep (Fin.cons U₀ U')).character f
        = U₀.character (f 0) * (depPiExternalFDRep U').character (fun j ↦ f j.succ) := by
          rw [character_depPiExternalFDRep, Fin.prod_univ_succ, character_depPiExternalFDRep]
          simp
      _ = U₀.character (f 0) * B.character (fun j ↦ f j.succ) := by
          rw [congrFun (FDRep.char_iso eU') (fun j ↦ f j.succ)]
      _ = (FDRep.of (Representation.externalTensor U₀.ρ B.ρ)).character
            (f 0, fun j ↦ f j.succ) := by
          rw [FDRep.character_of, Representation.char_externalTensor]; rfl
      _ = A'.character (f 0, fun j ↦ f j.succ) :=
          congrFun (FDRep.char_iso eAB.symm) (f 0, fun j ↦ f j.succ)
      _ = A.character f := by
          change A.character (depFinConsMulEquiv G (f 0, fun j ↦ f j.succ)) = A.character f
          rw [hf]

/-- **Irreducible characters of a finite dependent direct product**
$\prod_{i : \mathrm{Fin}\,r} G_i$: every irreducible character factors uniquely as
$g \mapsto \prod_i \varphi_i(g_i)$ with $\varphi_i \in \mathrm{Irr}(G_i)$. -/
theorem mem_irreducibleCharacters_depPi_iff {r : ℕ} {G : Fin r → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)] {χ : (∀ i : Fin r, G i) → ℂ} :
    χ ∈ TauCeti.irreducibleCharacters ℂ (∀ i : Fin r, G i) ↔
      ∃ φ : ∀ i : Fin r, G i → ℂ,
        (∀ i, φ i ∈ TauCeti.irreducibleCharacters ℂ (G i)) ∧
          χ = fun g ↦ ∏ i : Fin r, φ i (g i) := by
  constructor
  · intro hχ
    obtain ⟨A, hA, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hχ
    let _ := hA
    obtain ⟨U, hU, ⟨e⟩⟩ := exists_iso_depPiExternalFDRep r A
    refine ⟨fun i ↦ (U i).character,
      fun i ↦ by have := hU i; exact FDRep.character_mem_irreducibleCharacters (U i), ?_⟩
    funext g
    rw [← congrFun (FDRep.char_iso e) g, character_depPiExternalFDRep]
  · rintro ⟨φ, hφ, rfl⟩
    choose U hUsimple hUchar using fun i ↦ exists_simple_fdRep_of_mem_irreducibleCharacters (hφ i)
    have _ : Simple (depPiExternalFDRep U) := simple_depPiExternalFDRep U hUsimple
    have heq : (fun g : ∀ i : Fin r, G i ↦ ∏ i : Fin r, φ i (g i)) =
        (depPiExternalFDRep U).character := by
      funext g; rw [character_depPiExternalFDRep]
      exact Finset.prod_congr rfl fun i _ ↦ congrFun (hUchar i).symm (g i)
    rw [heq]
    exact FDRep.character_mem_irreducibleCharacters _

/-- Factorwise uniqueness for external products of irreducible characters on
$\prod_{i : \mathrm{Fin}\,r} G_i$. -/
theorem eq_of_prod_depPi_irreducibleCharacters_eq {r : ℕ} {G : Fin r → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)] {φ ψ : ∀ i : Fin r, G i → ℂ}
    (hφ : ∀ i, φ i ∈ TauCeti.irreducibleCharacters ℂ (G i))
    (hψ : ∀ i, ψ i ∈ TauCeti.irreducibleCharacters ℂ (G i))
    (hprod : ∀ g : ∀ i : Fin r, G i, (∏ i : Fin r, φ i (g i)) = ∏ i : Fin r, ψ i (g i))
    (i : Fin r) : φ i = ψ i := by
  classical
  let _ : Fintype (G i) := Fintype.ofFinite (G i)
  let _ : Invertible (Nat.card (G i) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨U, hUsimple, hUchar⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters (hφ i)
  obtain ⟨W, hWsimple, hWchar⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters (hψ i)
  let _ := hUsimple; let _ := hWsimple
  let c₁ : ℂ := ∏ j ∈ Finset.univ.erase i, φ j 1
  let c₂ : ℂ := ∏ j ∈ Finset.univ.erase i, ψ j 1
  have hc₁ : c₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    obtain ⟨d, hdpos, heq⟩ := exists_pos_degree_of_mem_irreducibleCharacters (hφ j)
    rw [heq, Nat.cast_ne_zero]; omega
  have heval (x : G i) : c₁ * U.character x = c₂ * W.character x := by
    let g₀ : ∀ j : Fin r, G j := Function.update 1 i x
    have h := hprod g₀
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ φ j (g₀ j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ ψ j (g₀ j)) (Finset.mem_univ i)] at h
    have hi₀ : g₀ i = x := Function.update_self i x 1
    have he₁ : (∏ j ∈ Finset.univ.erase i, φ j (g₀ j)) = c₁ :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [g₀, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have he₂ : (∏ j ∈ Finset.univ.erase i, ψ j (g₀ j)) = c₂ :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [g₀, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hi₀, he₁, he₂, ← hUchar, ← hWchar] at h
    linear_combination h
  have hpair : c₁ * TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofFDRep U)
      (TauCeti.ClassFunction.ofFDRep U) =
      c₂ * TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofFDRep W)
        (TauCeti.ClassFunction.ofFDRep U) := by
    rw [TauCeti.ClassFunction.characterPairing_ofFDRep,
      TauCeti.ClassFunction.characterPairing_ofFDRep, mul_left_comm c₁, mul_left_comm c₂]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc c₁, ← mul_assoc c₂, heval x]
  rw [TauCeti.ClassFunction.characterPairing_ofFDRep_self, mul_one] at hpair
  have hWU_ne := right_ne_zero_of_mul (hpair ▸ hc₁)
  by_contra hne
  exact hWU_ne (TauCeti.ClassFunction.characterPairing_ofFDRep_eq_zero W U
    ⟨fun e ↦ hne (by rw [← hUchar, ← hWchar, FDRep.char_iso e])⟩)

/-- Character degrees of a finite dependent direct product $\prod_{i : \mathrm{Fin}\,r} G_i$ are
products $\prod_i d_i$ with $d_i \in \mathrm{cd}(G_i)$. -/
theorem mem_characterDegrees_depPi_iff {r : ℕ} {G : Fin r → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)] {d : ℕ} :
    d ∈ characterDegrees (∀ i : Fin r, G i) ↔
      ∃ f : Fin r → ℕ, (∀ i, f i ∈ characterDegrees (G i)) ∧ ∏ i : Fin r, f i = d := by
  constructor
  · rintro ⟨χ, hχ, hd⟩
    obtain ⟨φ, hφ, rfl⟩ := mem_irreducibleCharacters_depPi_iff.mp hχ
    choose f hfpos hfeq using fun i ↦ exists_pos_degree_of_mem_irreducibleCharacters (hφ i)
    refine ⟨f, fun i ↦ ⟨φ i, hφ i, hfeq i⟩, ?_⟩
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_prod, ← hd]
    exact (Finset.prod_congr rfl fun i _ ↦ hfeq i).symm
  · rintro ⟨f, hf, rfl⟩
    choose φ hφirr hφ1 using hf
    refine ⟨fun g ↦ ∏ i : Fin r, φ i (g i),
      mem_irreducibleCharacters_depPi_iff.mpr ⟨φ, hφirr, rfl⟩, ?_⟩
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ hφ1 i

/-- Specialization of `mem_irreducibleCharacters_depPi_iff` to `binarySylowGroup n`. -/
theorem mem_irreducibleCharacters_binarySylowGroup_iff {n : ℕ}
    {χ : binarySylowGroup n → ℂ} :
    χ ∈ TauCeti.irreducibleCharacters ℂ (binarySylowGroup n) ↔
      ∃ φ : ∀ i : Fin (binaryExponents n).length,
        TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2 ((binaryExponents n).get i) → ℂ,
        (∀ i : Fin (binaryExponents n).length,
          φ i ∈ TauCeti.irreducibleCharacters ℂ
            (TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2
              ((binaryExponents n).get i))) ∧
          χ = fun g ↦ ∏ i, φ i (g i) :=
  mem_irreducibleCharacters_depPi_iff
    (G := fun i : Fin (binaryExponents n).length ↦
      TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2 ((binaryExponents n).get i))

/-- Specialization of `mem_characterDegrees_depPi_iff` to `binarySylowGroup n`. -/
theorem mem_characterDegrees_binarySylowGroup_iff {n d : ℕ} :
    d ∈ characterDegrees (binarySylowGroup n) ↔
      ∃ f : Fin (binaryExponents n).length → ℕ,
        (∀ i : Fin (binaryExponents n).length,
          f i ∈ characterDegrees (sylowTwoPowGroup ((binaryExponents n).get i))) ∧
          ∏ i, f i = d :=
  mem_characterDegrees_depPi_iff

/-! ### Section 3: Multiplicative Equivalence Transport and Sylow Conjugacy Invariance -/

/-- Precomposition with `e : H₁ ≃* H₂` maps `irreducibleCharacters ℂ H₂` into
`irreducibleCharacters ℂ H₁`. -/
theorem comp_mem_irreducibleCharacters_of_mulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) {χ : H₂ → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ H₂) :
    (χ ∘ e) ∈ TauCeti.irreducibleCharacters ℂ H₁ := by
  obtain ⟨V, hV, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hχ
  let W : FDRep ℂ H₁ := (Action.res (FGModuleCat ℂ) e.toMonoidHom).obj V
  have _ : Simple W := by
    rw [FDRep.simple_iff_isIrreducible]
    exact (e.toMonoidHom.isIrreducible_comp_surjective_iff e.surjective V.ρ).mpr
      (FDRep.isIrreducible_of_simple V)
  exact FDRep.character_mem_irreducibleCharacters W

/-- Precomposition with `e : H₁ ≃* H₂` characterizes membership in `irreducibleCharacters`. -/
theorem comp_mem_irreducibleCharacters_mulEquiv_iff {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) {χ : H₂ → ℂ} :
    (χ ∘ e) ∈ TauCeti.irreducibleCharacters ℂ H₁ ↔ χ ∈ TauCeti.irreducibleCharacters ℂ H₂ :=
  ⟨fun h ↦ by
    have h' := comp_mem_irreducibleCharacters_of_mulEquiv e.symm h
    have heq : (χ ∘ e) ∘ e.symm = χ := funext fun x ↦ congrArg χ (e.apply_symm_apply x)
    rwa [heq] at h',
   comp_mem_irreducibleCharacters_of_mulEquiv e⟩

/-- Precomposition with `e : H₁ ≃* H₂` characterizes membership in `linearCharacters`. -/
theorem comp_mem_linearCharacters_mulEquiv_iff {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) {χ : H₂ → ℂ} :
    (χ ∘ e) ∈ linearCharacters H₁ ↔ χ ∈ linearCharacters H₂ := by
  simp [mem_linearCharacters_iff, comp_mem_irreducibleCharacters_mulEquiv_iff]

/-- Isomorphic groups have identical `characterDegrees`. -/
theorem characterDegrees_eq_of_mulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    characterDegrees H₁ = characterDegrees H₂ := by
  ext d
  simp only [mem_characterDegrees_iff]
  exact ⟨fun ⟨χ, hχ, hd⟩ ↦ ⟨χ ∘ e.symm,
      comp_mem_irreducibleCharacters_of_mulEquiv e.symm hχ, by simpa using hd⟩,
    fun ⟨χ, hχ, hd⟩ ↦ ⟨χ ∘ e,
      comp_mem_irreducibleCharacters_of_mulEquiv e hχ, by simpa using hd⟩⟩

/-- Precomposition with `e : H₁ ≃* H₂` transports `irreducibleConstituents` bijectively. -/
theorem comp_mem_irreducibleConstituents_mulEquiv_iff {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    [Fintype H₁] [Fintype H₂] (e : H₁ ≃* H₂) (f χ : H₂ → ℂ) :
    (χ ∘ e) ∈ TauCeti.irreducibleConstituents ℂ (f ∘ e) ↔
      χ ∈ TauCeti.irreducibleConstituents ℂ f := by
  rw [TauCeti.mem_irreducibleConstituents_iff, TauCeti.mem_irreducibleConstituents_iff,
    comp_mem_irreducibleCharacters_mulEquiv_iff, Nat.card_congr e.toEquiv]
  refine and_congr_right' (iff_of_eq (congrArg (· ≠ 0) (congrArg _ ?_)))
  exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦ by simp

/-- Bijection between `irreducibleCharacters ℂ H₂` and `irreducibleCharacters ℂ H₁` induced by
`e : H₁ ≃* H₂`. -/
def irreducibleCharactersEquivOfMulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    TauCeti.irreducibleCharacters ℂ H₂ ≃ TauCeti.irreducibleCharacters ℂ H₁ where
  toFun χ := ⟨χ.1 ∘ e, comp_mem_irreducibleCharacters_of_mulEquiv e χ.2⟩
  invFun ψ := ⟨ψ.1 ∘ e.symm, comp_mem_irreducibleCharacters_of_mulEquiv e.symm ψ.2⟩
  left_inv χ := Subtype.ext (funext fun x ↦ congrArg χ.1 (e.apply_symm_apply x))
  right_inv ψ := Subtype.ext (funext fun x ↦ congrArg ψ.1 (e.symm_apply_apply x))

/-- Bijection between `linearCharacters H₂` and `linearCharacters H₁` induced by `e : H₁ ≃* H₂`. -/
def linearCharactersEquivOfMulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    linearCharacters H₂ ≃ linearCharacters H₁ where
  toFun χ := ⟨χ.1 ∘ e, (comp_mem_linearCharacters_mulEquiv_iff e).mpr χ.2⟩
  invFun ψ := ⟨ψ.1 ∘ e.symm, (comp_mem_linearCharacters_mulEquiv_iff e.symm).mpr ψ.2⟩
  left_inv χ := Subtype.ext (funext fun x ↦ congrArg χ.1 (e.apply_symm_apply x))
  right_inv ψ := Subtype.ext (funext fun x ↦ congrArg ψ.1 (e.symm_apply_apply x))

/-- For any finite group $G$, prime $p$, and Sylow $p$-subgroups $P, Q : \mathrm{Sylow}\,p\,G$,
there exists $g \in G$ and a conjugation isomorphism $e : P \simeq^* Q$ (`e x = g * x * g⁻¹`)
commuting with restriction of every $V \in \mathrm{FDRep}_{\mathbb{C}}(G)$. -/
theorem exists_conj_mulEquiv_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G) :
    ∃ (g : G) (e : P ≃* Q),
      (∀ x : P, (e x : G) = g * (x : G) * g⁻¹) ∧
      ∀ (V : FDRep ℂ G) (x : P),
        (P.toSubgroup.resFDRep V).character x = (Q.toSubgroup.resFDRep V).character (e x) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  let e : P ≃* Q := (P.equivSMul g).trans (MulEquiv.subgroupCongr (congrArg Sylow.toSubgroup hg))
  have hcoe : ∀ x : P, (e x : G) = g * (x : G) * g⁻¹ := fun _ ↦ by cases hg; rfl
  refine ⟨g, e, hcoe, fun V x ↦ ?_⟩
  change V.character (x : G) = V.character (e x : G)
  rw [hcoe x]; exact (FDRep.char_conj V (x : G) g).symm

/-- Conjugation invariance of `characterDegrees` across all Sylow $p$-subgroups of $G$. -/
theorem characterDegrees_sylow_eq {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G) : characterDegrees P = characterDegrees Q := by
  obtain ⟨_, e, -, -⟩ := exists_conj_mulEquiv_sylow P Q
  exact characterDegrees_eq_of_mulEquiv e

/-- Transport of `branchingCoeff` along a conjugation isomorphism between subgroups. -/
theorem branchingCoeff_conj_mulEquiv {G : Type*} [Group G] [Finite G]
    {K₁ K₂ : Subgroup G} (e : K₁ ≃* K₂) (g : G)
    (hcoe : ∀ x : K₁, (e x : G) = g * (x : G) * g⁻¹) (V : FDRep ℂ G) (φ : K₂ → ℂ) :
    branchingCoeff K₁ V (φ ∘ e) = branchingCoeff K₂ V φ := by
  let _ : Fintype K₁ := Fintype.ofFinite K₁
  let _ : Fintype K₂ := Fintype.ofFinite K₂
  by_cases hφ : φ ∈ TauCeti.irreducibleCharacters ℂ K₂
  · have hφe : (φ ∘ e) ∈ TauCeti.irreducibleCharacters ℂ K₁ :=
      comp_mem_irreducibleCharacters_of_mulEquiv e hφ
    apply Nat.cast_injective (R := ℂ)
    rw [cast_branchingCoeff K₁ V hφe, cast_branchingCoeff K₂ V hφ, Nat.card_congr e.toEquiv]
    congr 1
    exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦ by
      simp only [Function.comp_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_inv]
      rw [hcoe x, FDRep.char_conj V (x : G) g]
  · have hφe : (φ ∘ e) ∉ TauCeti.irreducibleCharacters ℂ K₁ :=
      mt (comp_mem_irreducibleCharacters_mulEquiv_iff e).mp hφ
    rw [branchingCoeff_of_notMem K₁ V hφe, branchingCoeff_of_notMem K₂ V hφ]

/-- Degree-preserving bijection between the irreducible constituents of $V\downarrow_Q$ of degree
$d$ and the irreducible constituents of $V\downarrow_P$ of degree $d$ for any
$P, Q : \mathrm{Sylow}\,p\,G$. -/
noncomputable def sylowConstituentsOfDegreeEquiv {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P Q : Sylow p G) [Fintype P] [Fintype Q]
    (V : FDRep ℂ G) (d : ℂ) :
    {χ : Q → ℂ // χ ∈ TauCeti.irreducibleConstituents ℂ (Q.toSubgroup.resFDRep V).character ∧
        χ 1 = d} ≃
      {ψ : P → ℂ // ψ ∈ TauCeti.irreducibleConstituents ℂ (P.toSubgroup.resFDRep V).character ∧
          ψ 1 = d} := by
  let e := Classical.choose (Classical.choose_spec (exists_conj_mulEquiv_sylow P Q))
  have he := Classical.choose_spec (Classical.choose_spec (exists_conj_mulEquiv_sylow P Q))
  have hres : (Q.toSubgroup.resFDRep V).character ∘ e = (P.toSubgroup.resFDRep V).character :=
    funext fun x ↦ (he.2 V x).symm
  exact
    { toFun := fun χ ↦ ⟨χ.1 ∘ e,
        by rw [← hres, comp_mem_irreducibleConstituents_mulEquiv_iff]; exact χ.2.1,
        by simpa using χ.2.2⟩
      invFun := fun ψ ↦ ⟨ψ.1 ∘ e.symm, by
        have hmem := (comp_mem_irreducibleConstituents_mulEquiv_iff e
          (Q.toSubgroup.resFDRep V).character (ψ.1 ∘ e.symm)).mp
        have hcomp : (ψ.1 ∘ e.symm) ∘ e = ψ.1 :=
          funext fun x ↦ congrArg ψ.1 (e.symm_apply_apply x)
        rw [hres, hcomp] at hmem; exact hmem ψ.2.1,
        by simpa using ψ.2.2⟩
      left_inv := fun χ ↦ Subtype.ext (funext fun x ↦ congrArg χ.1 (e.apply_symm_apply x))
      right_inv := fun ψ ↦ Subtype.ext (funext fun x ↦ congrArg ψ.1 (e.symm_apply_apply x)) }

/-- The number of irreducible constituents of $V\downarrow_P$ of degree $d$ is independent of the
choice of Sylow $p$-subgroup $P : \mathrm{Sylow}\,p\,G$. -/
theorem natCard_sylowConstituents_degree_eq {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P Q : Sylow p G) [Fintype P] [Fintype Q]
    (V : FDRep ℂ G) (d : ℂ) :
    Nat.card {χ : P → ℂ |
        χ ∈ TauCeti.irreducibleConstituents ℂ (P.toSubgroup.resFDRep V).character ∧ χ 1 = d} =
      Nat.card {χ : Q → ℂ |
        χ ∈ TauCeti.irreducibleConstituents ℂ (Q.toSubgroup.resFDRep V).character ∧ χ 1 = d} :=
  Nat.card_congr (sylowConstituentsOfDegreeEquiv P Q V d).symm

/-- Existence of an irreducible constituent of $V\downarrow_P$ of degree $d$ is independent of the
choice of Sylow $p$-subgroup $P : \mathrm{Sylow}\,p\,G$. -/
theorem exists_sylowConstituent_degree_iff {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P Q : Sylow p G) [Fintype P] [Fintype Q]
    (V : FDRep ℂ G) (d : ℂ) :
    (∃ χ ∈ TauCeti.irreducibleConstituents ℂ (P.toSubgroup.resFDRep V).character, χ 1 = d) ↔
      (∃ χ ∈ TauCeti.irreducibleConstituents ℂ (Q.toSubgroup.resFDRep V).character, χ 1 = d) :=
  ⟨fun ⟨ψ, hψ, hd⟩ ↦
      let c := (sylowConstituentsOfDegreeEquiv P Q V d).symm ⟨ψ, hψ, hd⟩
      ⟨c.1, c.2.1, c.2.2⟩,
    fun ⟨χ, hχ, hd⟩ ↦
      let c := sylowConstituentsOfDegreeEquiv P Q V d ⟨χ, hχ, hd⟩
      ⟨c.1, c.2.1, c.2.2⟩⟩

/-! ### Section 4: Linear Characters of $P_{2^n}$ ($\{0, 1\}^n \simeq \mathrm{Lin}(P_{2^n})$) -/

private theorem zmodTwo_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert

/-- Multiplicative homomorphism $\phi_b : C_2 \to \mathbb{C}^\times$ labelled by
$b \in \mathbb{Z}/2\mathbb{Z}$ (`0 ↦ 1`, `1 ↦ sign`). -/
def phiTwoHom (b : ZMod 2) : Multiplicative (ZMod 2) →* ℂˣ where
  toFun x := if b = 0 then 1 else if x.toAdd = 0 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    by_cases hb : b = 0
    · simp [hb]
    · obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective x
      obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective y
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rcases zmodTwo_eq_zero_or_one u with rfl | rfl <;>
        rcases zmodTwo_eq_zero_or_one v with rfl | rfl <;>
        · rw [← ofAdd_add]; ext
          simp only [hb, ↓reduceIte, toAdd_ofAdd, zero_add, add_zero, h11, h10, Units.val_mul,
            Units.val_one, Units.val_neg]
          ring

/-- Complex linear character $\phi_b : C_2 \to \mathbb{C}$ ($b \in \mathbb{Z}/2\mathbb{Z}$). -/
def phiTwo (b : ZMod 2) (x : Multiplicative (ZMod 2)) : ℂ := (phiTwoHom b x : ℂ)

/-- At $b = 0$, `phiTwo 0` is the trivial character `1`. -/
@[simp]
theorem phiTwo_zero : phiTwo 0 = 1 := by funext x; simp [phiTwo, phiTwoHom]

/-- Evaluation of `phiTwo b` at `1` equals `1`. -/
@[simp]
theorem phiTwo_apply_one (b : ZMod 2) : phiTwo b 1 = 1 := by simp [phiTwo]

/-- Evaluation of `phiTwo b` at the generator `Multiplicative.ofAdd 1`. -/
@[simp]
theorem phiTwo_apply_ofAdd_one (b : ZMod 2) :
    phiTwo b (Multiplicative.ofAdd 1) = if b = 0 then 1 else -1 := by
  by_cases hb : b = 0 <;> simp [phiTwo, phiTwoHom, hb, show (1 : ZMod 2) ≠ 0 by decide]

/-- `phiTwo b` belongs to `linearCharacters (Multiplicative (ZMod 2))`. -/
theorem phiTwo_mem_linearCharacters (b : ZMod 2) :
    phiTwo b ∈ linearCharacters (Multiplicative (ZMod 2)) :=
  mem_linearCharacters_iff_exists_hom.mpr ⟨phiTwoHom b, rfl⟩

/-- `phiTwo b` is an irreducible character of $C_2$. -/
theorem phiTwo_mem_irreducibleCharacters (b : ZMod 2) :
    phiTwo b ∈ TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod 2)) :=
  (phiTwo_mem_linearCharacters b).1

/-- `b ↦ phiTwo b` is injective on `ZMod 2`. -/
theorem phiTwo_injective : Function.Injective phiTwo := by
  intro b₁ b₂ h
  have hev := congrFun h (Multiplicative.ofAdd 1)
  rw [phiTwo_apply_ofAdd_one, phiTwo_apply_ofAdd_one] at hev
  rcases zmodTwo_eq_zero_or_one b₁ with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one b₂ with rfl | rfl
  · rfl
  · norm_num [show (1 : ZMod 2) ≠ 0 by decide] at hev
  · norm_num [show (1 : ZMod 2) ≠ 0 by decide] at hev
  · rfl

/-- Classification of $\mathrm{Irr}(C_2) = \{\phi_0, \phi_1\}$. -/
theorem mem_irreducibleCharacters_zmodTwo_iff {ψ : Multiplicative (ZMod 2) → ℂ} :
    ψ ∈ TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod 2)) ↔
      ψ = phiTwo 0 ∨ ψ = phiTwo 1 := by
  refine ⟨fun hψ ↦ ?_, fun h ↦ h.elim (fun hr ↦ hr ▸ phiTwo_mem_irreducibleCharacters 0)
    (fun hr ↦ hr ▸ phiTwo_mem_irreducibleCharacters 1)⟩
  obtain ⟨μ, rfl⟩ := mem_linearCharacters_iff_exists_hom.mp
    ⟨hψ, apply_one_of_mem_irreducibleCharacters_zmodTwo hψ⟩
  let u : ℂˣ := μ (Multiplicative.ofAdd 1)
  have hu2 : (u : ℂ) ^ 2 = 1 := by
    rw [sq, ← Units.val_mul, ← map_mul, ← ofAdd_add, show (1 + 1 : ZMod 2) = 0 by decide,
      ofAdd_zero, map_one, Units.val_one]
  rcases sq_eq_one_iff.mp hu2 with hu | hu
  · left; funext x
    rcases zmodTwo_eq_zero_or_one x.toAdd with hx | hx
    · have hx1 : x = 1 := Multiplicative.toAdd.injective (by simpa using hx)
      rw [hx1]; simp
    · have hx1 : x = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hx
      rw [hx1, phiTwo_apply_ofAdd_one, ite_eq_left rfl]; exact hu
  · right; funext x
    rcases zmodTwo_eq_zero_or_one x.toAdd with hx | hx
    · have hx1 : x = 1 := Multiplicative.toAdd.injective (by simpa using hx)
      rw [hx1]; simp
    · have hx1 : x = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hx
      rw [hx1, phiTwo_apply_ofAdd_one, ite_eq_right (by decide)]; exact hu

/-- Recursive linear character $\mathcal{X}(i_1, \dots, i_n) : W_{2, n} \to \mathbb{C}$ of
`sylowTwoPowGroup n` (`main.tex:174`). -/
noncomputable def wreathLinearCharGroup : ∀ (n : ℕ), (Fin n → ZMod 2) → sylowTwoPowGroup n → ℂ
  | 0, _, _ => 1
  | n + 1, seq, w =>
      wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
        (wreathLinearCharGroup n (Fin.init seq)) (phiTwo (seq (Fin.last n))) w

/-- Unfolding `wreathLinearCharGroup` at $n = 0$. -/
@[simp]
theorem wreathLinearCharGroup_zero (seq : Fin 0 → ZMod 2) :
    wreathLinearCharGroup 0 seq = 1 := rfl

/-- Unfolding `wreathLinearCharGroup` at $n + 1$. -/
theorem wreathLinearCharGroup_succ (n : ℕ) (seq : Fin (n + 1) → ZMod 2) :
    wreathLinearCharGroup (n + 1) seq =
      wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
        (wreathLinearCharGroup n (Fin.init seq)) (phiTwo (seq (Fin.last n))) := rfl

/-- Linear character $\mathcal{X}(i_1, \dots, i_n) : P_{2^n} \to \mathbb{C}$ transported to
`sylowTwoPowSubgroup n`. -/
noncomputable def wreathLinearChar (n : ℕ) (seq : Fin n → ZMod 2) : sylowTwoPowSubgroup n → ℂ :=
  fun x ↦ wreathLinearCharGroup n seq ((sylowTwoPowMulEquiv n).symm x)

/-- Every `wreathLinearCharGroup n seq` belongs to `linearCharacters (sylowTwoPowGroup n)`. -/
theorem wreathLinearCharGroup_mem_linearCharacters :
    ∀ (n : ℕ) (seq : Fin n → ZMod 2),
      wreathLinearCharGroup n seq ∈
        linearCharacters (TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2 n)
  | 0, _ => one_mem_linearCharacters _
  | n + 1, seq => by
    have ih := wreathLinearCharGroup_mem_linearCharacters n (Fin.init seq)
    refine ⟨wreathExtendChar_mem_irreducibleCharacters (G := sylowTwoPowGroup n) ih.1
      (phiTwo_mem_irreducibleCharacters (seq (Fin.last n))), ?_⟩
    change wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
        (wreathLinearCharGroup n (Fin.init seq)) (phiTwo (seq (Fin.last n))) 1 = 1
    rw [wreathExtendChar_one_zmodTwo (G := sylowTwoPowGroup n) _
      (phiTwo_mem_irreducibleCharacters _), ih.2, one_pow]

/-- Every `wreathLinearCharGroup n seq` is an irreducible character of `sylowTwoPowGroup n`. -/
theorem wreathLinearCharGroup_mem_irreducibleCharacters (n : ℕ) (seq : Fin n → ZMod 2) :
    wreathLinearCharGroup n seq ∈
      TauCeti.irreducibleCharacters ℂ
        (TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2 n) :=
  (wreathLinearCharGroup_mem_linearCharacters n seq).1

/-- Evaluation of `wreathLinearCharGroup n seq` at `1` equals `1`. -/
@[simp]
theorem wreathLinearCharGroup_apply_one (n : ℕ) (seq : Fin n → ZMod 2) :
    wreathLinearCharGroup n seq 1 = 1 :=
  (wreathLinearCharGroup_mem_linearCharacters n seq).2

/-- Injectivity of `seq ↦ wreathLinearCharGroup n seq`. -/
theorem wreathLinearCharGroup_injective :
    ∀ (n : ℕ), Function.Injective (wreathLinearCharGroup n)
  | 0, s₁, s₂, _ => Subsingleton.elim s₁ s₂
  | n + 1, s₁, s₂, h => by
    have hinit : Fin.init s₁ = Fin.init s₂ := by
      refine wreathLinearCharGroup_injective n (funext fun x ↦ ?_)
      let f : ZMod 2 → sylowTwoPowGroup n := fun b ↦ if b = 0 then x else 1
      have hf := congrFun h
        (SemidirectProduct.inl f :
          TauCeti.PermutationWreathProduct (sylowTwoPowGroup n) (Multiplicative (ZMod 2)) (ZMod 2))
      rw [wreathLinearCharGroup_succ, wreathLinearCharGroup_succ] at hf
      change wreathTensorExtChar (wreathLinearCharGroup n (Fin.init s₁))
            (SemidirectProduct.inl f) * phiTwo (s₁ (Fin.last n)) 1 =
          wreathTensorExtChar (wreathLinearCharGroup n (Fin.init s₂))
            (SemidirectProduct.inl f) * phiTwo (s₂ (Fin.last n)) 1 at hf
      rw [phiTwo_apply_one, phiTwo_apply_one, mul_one, mul_one,
        wreathTensorExtChar_inl, wreathTensorExtChar_inl] at hf
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.prod_pair (by decide), Finset.prod_pair (by decide)] at hf
      simpa [f, show (1 : ZMod 2) ≠ 0 by decide, wreathLinearCharGroup_apply_one] using hf
    have hlast : s₁ (Fin.last n) = s₂ (Fin.last n) := by
      rw [wreathLinearCharGroup_succ, wreathLinearCharGroup_succ, hinit] at h
      exact phiTwo_injective ((wreathExtendChar_eq_iff (G := sylowTwoPowGroup n)
        (wreathLinearCharGroup_mem_irreducibleCharacters n (Fin.init s₂))
        (phiTwo_mem_irreducibleCharacters _) (phiTwo_mem_irreducibleCharacters _)).mp h)
    rw [← Fin.snoc_init_self s₁, ← Fin.snoc_init_self s₂, hinit, hlast]

/-- Complete classification of linear characters of `sylowTwoPowGroup n`: every
$L \in \mathrm{Lin}(W_{2, n})$ is `wreathLinearCharGroup n seq` for some `seq : Fin n → ZMod 2`. -/
theorem mem_linearCharacters_sylowTwoPowGroup_iff :
    ∀ {n : ℕ} {L : sylowTwoPowGroup n → ℂ},
      L ∈ linearCharacters (TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2 n) ↔
        ∃ seq : Fin n → ZMod 2, L = wreathLinearCharGroup n seq
  | 0, L => by
    refine ⟨fun ⟨_, hL1⟩ ↦ ⟨Fin.elim0, funext fun x ↦ ?_⟩,
      fun ⟨seq, hr⟩ ↦ hr ▸ wreathLinearCharGroup_mem_linearCharacters 0 seq⟩
    have hx : x = (1 : sylowTwoPowGroup 0) := Subsingleton.elim (α := PUnit.{1}) x 1
    rw [hx, hL1]; rfl
  | n + 1, L => by
    refine ⟨fun ⟨hL, hL1⟩ ↦ ?_,
      fun ⟨seq, hr⟩ ↦ hr ▸ wreathLinearCharGroup_mem_linearCharacters (n + 1) seq⟩
    have hL' : (L : TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
        (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈
        TauCeti.irreducibleCharacters ℂ
          (TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
            (Multiplicative (ZMod 2)) (ZMod 2)) := hL
    rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := sylowTwoPowGroup n)).mp hL' with
      ⟨φ, hφ, α, hα, heq⟩ | ⟨φ₁, hφ₁, φ₂, hφ₂, -, heq⟩
    · have h1 : wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2))
          (X := ZMod 2) φ α 1 = 1 := heq ▸ hL1
      rw [wreathExtendChar_one_zmodTwo (G := sylowTwoPowGroup n) φ hα] at h1
      obtain ⟨d, _, hφ1⟩ := exists_pos_degree_of_mem_irreducibleCharacters hφ
      rw [hφ1, ← Nat.cast_pow, Nat.cast_eq_one] at h1
      have hd1 : d = 1 := by nlinarith
      obtain ⟨seq₀, rfl⟩ := mem_linearCharacters_sylowTwoPowGroup_iff.mp
        ⟨hφ, by rw [hφ1, hd1, Nat.cast_one]⟩
      rcases mem_irreducibleCharacters_zmodTwo_iff.mp hα with rfl | rfl
      · refine ⟨Fin.snoc seq₀ 0, ?_⟩
        rw [wreathLinearCharGroup_succ, Fin.init_snoc, Fin.snoc_last]; exact heq
      · refine ⟨Fin.snoc seq₀ 1, ?_⟩
        rw [wreathLinearCharGroup_succ, Fin.init_snoc, Fin.snoc_last]; exact heq
    · have h1 : wreathIndChar (G := sylowTwoPowGroup n) φ₁ φ₂ 1 = 1 := heq ▸ hL1
      obtain ⟨d₁, _, hd1⟩ := exists_pos_degree_of_mem_irreducibleCharacters hφ₁
      obtain ⟨d₂, _, hd2⟩ := exists_pos_degree_of_mem_irreducibleCharacters hφ₂
      rw [wreathIndChar_one, hd1, hd2] at h1
      have hnat : 2 * d₁ * d₂ = 1 := by exact_mod_cast h1
      nlinarith

/-- Explicit bijection `(Fin n → ZMod 2) ≃ linearCharacters (sylowTwoPowGroup n)`. -/
noncomputable def wreathLinearCharGroupEquiv (n : ℕ) :
    (Fin n → ZMod 2) ≃
      linearCharacters (TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2 n) :=
  Equiv.ofBijective
    (fun seq ↦ ⟨wreathLinearCharGroup n seq, wreathLinearCharGroup_mem_linearCharacters n seq⟩)
    ⟨fun _ _ h ↦ wreathLinearCharGroup_injective n (congrArg Subtype.val h),
     fun ⟨_, hL⟩ ↦ let ⟨seq, hseq⟩ := mem_linearCharacters_sylowTwoPowGroup_iff.mp hL
       ⟨seq, Subtype.ext hseq.symm⟩⟩

/-- Cardinality of `linearCharacters (sylowTwoPowGroup n)` equals $2^n$. -/
theorem natCard_linearCharacters_sylowTwoPowGroup (n : ℕ) :
    Nat.card (linearCharacters
      (TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2 n)) = 2 ^ n := by
  rw [← Nat.card_congr (wreathLinearCharGroupEquiv n)]; simp

/-- Every `wreathLinearChar n seq` belongs to `linearCharacters (sylowTwoPowSubgroup n)`. -/
theorem wreathLinearChar_mem_linearCharacters (n : ℕ) (seq : Fin n → ZMod 2) :
    wreathLinearChar n seq ∈ linearCharacters (sylowTwoPowSubgroup n) :=
  (comp_mem_linearCharacters_mulEquiv_iff (sylowTwoPowMulEquiv n).symm).mpr
    (wreathLinearCharGroup_mem_linearCharacters n seq)

/-- Injectivity of `seq ↦ wreathLinearChar n seq`. -/
theorem wreathLinearChar_injective (n : ℕ) : Function.Injective (wreathLinearChar n) := fun _ _ h ↦
  wreathLinearCharGroup_injective n <| funext fun w ↦ by
    simpa [wreathLinearChar] using congrFun h (sylowTwoPowMulEquiv n w)

/-- Classification of `linearCharacters (sylowTwoPowSubgroup n)`. -/
theorem mem_linearCharacters_sylowTwoPowSubgroup_iff {n : ℕ} {L : sylowTwoPowSubgroup n → ℂ} :
    L ∈ linearCharacters (sylowTwoPowSubgroup n) ↔
      ∃ seq : Fin n → ZMod 2, L = wreathLinearChar n seq := by
  refine ⟨fun hL ↦ ?_, fun ⟨seq, hr⟩ ↦ hr ▸ wreathLinearChar_mem_linearCharacters n seq⟩
  obtain ⟨seq, hseq⟩ := mem_linearCharacters_sylowTwoPowGroup_iff.mp
    ((comp_mem_linearCharacters_mulEquiv_iff (sylowTwoPowMulEquiv n)).mpr hL)
  refine ⟨seq, funext fun x ↦ ?_⟩
  have hx := congrFun hseq ((sylowTwoPowMulEquiv n).symm x)
  simpa [wreathLinearChar] using hx

/-- Explicit bijection `(Fin n → ZMod 2) ≃ linearCharacters (sylowTwoPowSubgroup n)`. -/
noncomputable def wreathLinearCharEquiv (n : ℕ) :
    (Fin n → ZMod 2) ≃ linearCharacters (sylowTwoPowSubgroup n) :=
  (wreathLinearCharGroupEquiv n).trans
    (linearCharactersEquivOfMulEquiv (sylowTwoPowMulEquiv n).symm)

/-- Cardinality of `linearCharacters (sylowTwoPowSubgroup n)` equals $2^n$. -/
theorem natCard_linearCharacters_sylowTwoPowSubgroup (n : ℕ) :
    Nat.card (linearCharacters (sylowTwoPowSubgroup n)) = 2 ^ n := by
  rw [← Nat.card_congr (wreathLinearCharEquiv n)]; simp

/-! ### Section 5: Full $2^n$-Cycles and Nonlinear Character Vanishing (`[GN, Lemma 3.11]`) -/

/-- Recursive $2^n$-cycle element $g_n \in W_{2, n}$ defined by $g_0 = 1$ and
$g_{n + 1} = (g_n, 1; \gamma)$ (`main.tex:246`). -/
def wreathFullCycle : ∀ n : ℕ, sylowTwoPowGroup n
  | 0 => PUnit.unit
  | n + 1 =>
      (⟨fun x : ZMod 2 ↦ if x = 0 then wreathFullCycle n else 1,
        Multiplicative.ofAdd (1 : ZMod 2)⟩ :
        TauCeti.PermutationWreathProduct (sylowTwoPowGroup n) (Multiplicative (ZMod 2)) (ZMod 2))

private theorem imprimitivePermHom_wreathFullCycle_pow_two_zero {n : ℕ} {Λ : Type*}
    (φ : sylowTwoPowGroup n →* Equiv.Perm Λ) (y : Λ) :
    ((TauCeti.PermutationWreathProduct.imprimitivePermHom
        (D := sylowTwoPowGroup n) (Q := Multiplicative (ZMod 2)) (X := ZMod 2) φ
        (wreathFullCycle (n + 1) :
          TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
            (Multiplicative (ZMod 2)) (ZMod 2))) ^ 2) (0, y) =
      (0, φ (wreathFullCycle n) y) := by
  let w : TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
      (Multiplicative (ZMod 2)) (ZMod 2) := wreathFullCycle (n + 1)
  change ((TauCeti.PermutationWreathProduct.imprimitivePermHom φ w) ^ 2) (0, y) = _
  rw [sq, Equiv.Perm.mul_apply]
  simp [w, wreathFullCycle, show Multiplicative.ofAdd (1 : ZMod 2) • (0 : ZMod 2) = 1 by decide,
    show Multiplicative.ofAdd (1 : ZMod 2) • (1 : ZMod 2) = 0 by decide,
    show (1 : ZMod 2) ≠ 0 by decide]

private theorem imprimitivePermHom_wreathFullCycle_apply_zero {n : ℕ} {Λ : Type*}
    (φ : sylowTwoPowGroup n →* Equiv.Perm Λ) (y : Λ) :
    TauCeti.PermutationWreathProduct.imprimitivePermHom
      (D := sylowTwoPowGroup n) (Q := Multiplicative (ZMod 2)) (X := ZMod 2) φ
      (wreathFullCycle (n + 1) :
        TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
          (Multiplicative (ZMod 2)) (ZMod 2)) (0, y) = (1, y) := by
  let w : TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
      (Multiplicative (ZMod 2)) (ZMod 2) := wreathFullCycle (n + 1)
  change TauCeti.PermutationWreathProduct.imprimitivePermHom φ w (0, y) = (1, y)
  simp [w, wreathFullCycle, show Multiplicative.ofAdd (1 : ZMod 2) • (0 : ZMod 2) = 1 by decide,
    show (1 : ZMod 2) ≠ 0 by decide]

private theorem imprimitivePermHom_wreathFullCycle_pow_even {n : ℕ} {Λ : Type*}
    (φ : sylowTwoPowGroup n →* Equiv.Perm Λ) (k : ℕ) (y : Λ) :
    ((TauCeti.PermutationWreathProduct.imprimitivePermHom
        (D := sylowTwoPowGroup n) (Q := Multiplicative (ZMod 2)) (X := ZMod 2) φ
        (wreathFullCycle (n + 1) :
          TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
            (Multiplicative (ZMod 2)) (ZMod 2))) ^ (2 * k)) (0, y) =
      (0, (φ (wreathFullCycle n) ^ k) y) := by
  let τ := TauCeti.PermutationWreathProduct.imprimitivePermHom
    (D := sylowTwoPowGroup n) (Q := Multiplicative (ZMod 2)) (X := ZMod 2) φ
    (wreathFullCycle (n + 1) :
      TauCeti.PermutationWreathProduct (sylowTwoPowGroup n) (Multiplicative (ZMod 2)) (ZMod 2))
  change (τ ^ (2 * k)) (0, y) = (0, (φ (wreathFullCycle n) ^ k) y)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, Equiv.Perm.mul_apply, ih,
      imprimitivePermHom_wreathFullCycle_pow_two_zero, pow_succ', Equiv.Perm.mul_apply]

private theorem forall_sameCycle_iteratedCyclicWreathToPerm_wreathFullCycle :
    ∀ (n : ℕ) (y : Fin (2 ^ n)),
      (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n
        (wreathFullCycle n)).SameCycle ⟨0, Nat.two_pow_pos n⟩ y
  | 0, y => by
    have hy : y = ⟨0, Nat.two_pow_pos 0⟩ := by ext; omega
    subst hy; exact Equiv.Perm.SameCycle.refl _ _
  | n + 1, z => by
    let φ := TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n
    let τ := TauCeti.PermutationWreathProduct.imprimitivePermHom
      (D := sylowTwoPowGroup n) (Q := Multiplicative (ZMod 2)) (X := ZMod 2) φ
      (wreathFullCycle (n + 1) :
        TauCeti.PermutationWreathProduct (sylowTwoPowGroup n) (Multiplicative (ZMod 2)) (ZMod 2))
    let e := TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 n
    have hz0 : e (0, ⟨0, Nat.two_pow_pos n⟩) = ⟨0, Nat.two_pow_pos (n + 1)⟩ := by
      ext; rw [val_zmodProdFinPowEquiv_two]; simp
    obtain ⟨⟨b, y⟩, rfl⟩ := e.surjective z
    rw [← hz0]
    change (e.permCongr τ).SameCycle (e (0, ⟨0, Nat.two_pow_pos n⟩)) (e (b, y))
    rw [Equiv.Perm.sameCycle_permCongr]
    have ih := forall_sameCycle_iteratedCyclicWreathToPerm_wreathFullCycle n y
    have hpow1 : φ (wreathFullCycle n) ^ Fintype.card (Equiv.Perm (Fin (2 ^ n))) = 1 :=
      pow_card_eq_one
    have hper : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ∈
        Function.periodicPts (φ (wreathFullCycle n)) :=
      ⟨Fintype.card (Equiv.Perm (Fin (2 ^ n))), Fintype.card_pos, by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hpow1,
          Equiv.Perm.coe_one, id_eq]⟩
    obtain ⟨k, -, hk⟩ := ih.exists_pos_pow_eq_of_mem_periodicPts hper
    have h0y : τ.SameCycle (0, ⟨0, Nat.two_pow_pos n⟩) (0, y) :=
      ⟨(2 * k : ℕ), by rw [zpow_natCast, imprimitivePermHom_wreathFullCycle_pow_even, hk]⟩
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl
    · exact h0y
    · exact h0y.trans ⟨1, by rw [zpow_one]; exact imprimitivePermHom_wreathFullCycle_apply_zero φ y⟩

/-- For every $n \in \mathbb{N}$ (and in particular $1 \le n$), the permutation image of
`wreathFullCycle n` in $\mathfrak{S}_{2^n}$ has full cycle partition `{2 ^ n}`. -/
theorem parts_partition_wreathFullCycle (n : ℕ) :
    (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n
      (wreathFullCycle n)).partition.parts = {2 ^ n} := by
  rw [← Equiv.Perm.fullCycleType_def,
    Equiv.Perm.fullCycleType_of_forall_sameCycle _
      (forall_sameCycle_iteratedCyclicWreathToPerm_wreathFullCycle n), Fintype.card_fin]

/-- For $1 \le n$, `(iteratedCyclicWreathToPerm 2 n (wreathFullCycle n)).cycleType = {2 ^ n}`. -/
theorem cycleType_wreathFullCycle {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n
      (wreathFullCycle n)).cycleType = {2 ^ n} := by
  rw [← Equiv.Perm.filter_parts_partition_eq_cycleType, parts_partition_wreathFullCycle]
  have h2 : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  simp [h2]

/-- Recursive evaluation of `wreathLinearCharGroup` on `wreathFullCycle (n + 1)` (`[JK, 4.3.9]`,
`main.tex:246`). -/
theorem wreathLinearCharGroup_apply_wreathFullCycle_succ (n : ℕ) (seq : Fin (n + 1) → ZMod 2) :
    wreathLinearCharGroup (n + 1) seq (wreathFullCycle (n + 1)) =
      wreathLinearCharGroup n (Fin.init seq) (wreathFullCycle n) *
        phiTwo (seq (Fin.last n)) (Multiplicative.ofAdd 1) :=
  wreathExtendChar_apply_swap (G := sylowTwoPowGroup n)
    (wreathLinearCharGroup_mem_irreducibleCharacters n (Fin.init seq))
    (phiTwo (seq (Fin.last n))) (wreathFullCycle n)

/-- Closed-form product evaluation of `wreathLinearCharGroup n seq` on `wreathFullCycle n`. -/
theorem wreathLinearCharGroup_apply_wreathFullCycle :
    ∀ (n : ℕ) (seq : Fin n → ZMod 2),
      wreathLinearCharGroup n seq (wreathFullCycle n) =
        ∏ i : Fin n, phiTwo (seq i) (Multiplicative.ofAdd 1)
  | 0, _ => by simp
  | n + 1, seq => by
    rw [wreathLinearCharGroup_apply_wreathFullCycle_succ,
      wreathLinearCharGroup_apply_wreathFullCycle n (Fin.init seq), Fin.prod_univ_castSucc]
    rfl

/-- **`[GN, Lemma 3.11]` (`main.tex:246`)**: every nonlinear irreducible character
$\chi \in \mathrm{Irr}(P_{2^n})$ ($\chi(1) \ne 1$) vanishes on `wreathFullCycle n`. -/
theorem apply_wreathFullCycle_eq_zero_of_nonlinear :
    ∀ {n : ℕ} {χ : sylowTwoPowGroup n → ℂ},
      χ ∈ TauCeti.irreducibleCharacters ℂ
        (TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2 n) →
      χ 1 ≠ 1 → χ (wreathFullCycle n) = 0
  | 0, χ, hχ, hnl => by
    obtain ⟨seq, rfl⟩ := mem_linearCharacters_sylowTwoPowGroup_iff.mp ⟨hχ, by
      let _ : Invertible (Nat.card (sylowTwoPowGroup 0) : ℂ) :=
        invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hχ
      have hsq := TauCeti.sum_characterDegree_sq_eq_card ℂ (G := sylowTwoPowGroup 0)
      rw [natCard_sylowTwoPowGroup 0] at hsq
      have hpos := TauCeti.characterDegree_pos ℂ i
      have hle := Finset.single_le_sum (f := fun j ↦ TauCeti.characterDegree ℂ j ^ 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hdeg : TauCeti.characterDegree ℂ i = 1 := by norm_num at hsq; nlinarith
      rw [TauCeti.irreducibleCharacter_one, hdeg, Nat.cast_one]⟩
    exact absurd (wreathLinearCharGroup_apply_one 0 seq) hnl
  | n + 1, χ, hχ, hnl => by
    have hχ' : (χ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
        (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈
        TauCeti.irreducibleCharacters ℂ
          (TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
            (Multiplicative (ZMod 2)) (ZMod 2)) := hχ
    rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := sylowTwoPowGroup n)).mp hχ' with
      ⟨φ, hφ, α, hα, heq⟩ | ⟨φ₁, _, φ₂, _, -, heq⟩
    · have hφnl : φ 1 ≠ 1 := fun hφ1 ↦ hnl <| by
        have h1 : χ 1 = wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2))
            (X := ZMod 2) φ α 1 := congrFun heq 1
        rw [h1, wreathExtendChar_one_zmodTwo (G := sylowTwoPowGroup n) φ hα, hφ1, one_pow]
      have hval : χ (wreathFullCycle (n + 1)) =
          wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
            φ α ⟨fun x : ZMod 2 ↦ if x = 0 then wreathFullCycle n else 1,
              Multiplicative.ofAdd (1 : ZMod 2)⟩ := congrFun heq _
      rw [hval, wreathExtendChar_apply_swap (G := sylowTwoPowGroup n) hφ α (wreathFullCycle n),
        apply_wreathFullCycle_eq_zero_of_nonlinear hφ hφnl, zero_mul]
    · have hval : χ (wreathFullCycle (n + 1)) =
          wreathIndChar (G := sylowTwoPowGroup n) φ₁ φ₂ (wreathFullCycle (n + 1)) := congrFun heq _
      rw [hval]
      exact wreathIndChar_of_right_ne_one (G := sylowTwoPowGroup n) φ₁ φ₂
        (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)

/-- Subgroup version of `[GN, Lemma 3.11]` on `sylowTwoPowSubgroup n`. -/
theorem apply_wreathFullCycle_subgroup_eq_zero_of_nonlinear {n : ℕ}
    {χ : sylowTwoPowSubgroup n → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowSubgroup n)) (hnl : χ 1 ≠ 1) :
    χ (sylowTwoPowMulEquiv n (wreathFullCycle n)) = 0 :=
  apply_wreathFullCycle_eq_zero_of_nonlinear
    ((comp_mem_irreducibleCharacters_mulEquiv_iff (sylowTwoPowMulEquiv n)).mpr hχ)
    (by simpa using hnl)

end Papers.arxiv_2301_07580
