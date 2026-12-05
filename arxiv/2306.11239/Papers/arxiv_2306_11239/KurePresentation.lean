module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chuzhinov, Andrey Vesnin,
   "Representations of flat virtual braids by automorphisms of free group", arXiv:2306.11239,
   https://arxiv.org/abs/2306.11239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Presentation
public import Papers.arxiv_2306_11239.SemidirectDecompositions

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coxeter.Geometric.Basic
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Presentation and Coxeter Structure of the Flat Virtual Kure Braid Group

This module formalizes the presentation and Coxeter group structure of the flat virtual kure braid
group $FVK_n = \ker(\nu_n) \trianglelefteq FVB_n$ on $n$ strands, in Lean with standard axioms.

For every ordered pair of distinct strands $(i, j)$ in `Fin n` (`KurePair n`), we construct the
kure generator $x_{i,j} \in FVK_n$ by conjugating $\sigma_0$ by any virtual permutation braid
$\mathrm{ofPermRho}\ n\ \pi$ sending $(0, 1) \mapsto (i, j)$, prove that this definition is
independent of the choice of $\pi \in S_n$, establish the $S_n$-conjugation formula and all
defining relations among the $x_{i,j}$, prove via the semidirect product decomposition
$FVB_n \cong FVK_n \rtimes S'_n$ that $FVK_n$ is presented by the generators $x_{i,j}$ subject to
$$x_{i,j}^2 = 1, \qquad x_{i,j} x_{k,l} = x_{k,l} x_{i,j}, \qquad
  x_{i,k} x_{k,j} x_{i,k} = x_{k,j} x_{i,k} x_{k,j}$$
for pairwise distinct indices, and deduce that $FVK_n$ is a Coxeter group with Coxeter relations
$$x_{i,j}^2 = 1, \qquad (x_{i,j} x_{k,l})^2 = 1, \qquad (x_{i,k} x_{k,j})^3 = 1.$$
Using the standard geometric representation of Coxeter systems, we also verify that all $n(n-1)$
generators $x_{i,j}$ are pairwise distinct and that the order of $x_u x_v$ equals the corresponding
entry of `fvkCoxeterMatrix n` (in particular, $t_{i,j} = \lambda_{i,j}^2 = x_{j,i} x_{i,j}$ has
infinite order for all $i < j$).

## Main declarations

- `Papers.arxiv_2306_11239.kureX`, `Papers.arxiv_2306_11239.fvkGen`: kure braid generators
  $x_{i,j} \in FVB_n$ and their lifts in $FVK_n$.
- `Papers.arxiv_2306_11239.ofPermRho_conj_sigma_zero_eq_kureX`,
  `Papers.arxiv_2306_11239.ofPermRho_conj_kureX`, `Papers.arxiv_2306_11239.kureX_adjacent`:
  well-definedness, virtual conjugation equivariance, and agreement with $\sigma_i$ on adjacent
  strands.
- `Papers.arxiv_2306_11239.fvkPresentedEquiv`, `Papers.arxiv_2306_11239.fvkPresentation`:
  presentation of $FVK_n$ by generators $x_{i,j}$ and defining relations.
- `Papers.arxiv_2306_11239.fvkCoxeterMatrix`,
  `Papers.arxiv_2306_11239.fvkCoxeterGroupEquivPresented`,
  `Papers.arxiv_2306_11239.fvkCoxeterSystem`, `Papers.arxiv_2306_11239.instIsCoxeterGroupFVK`,
  `Papers.arxiv_2306_11239.isCoxeterGroup_FVK`: Coxeter matrix, Coxeter system, and
  `IsCoxeterGroup (FVK n)` instance.

## Source correspondence

- `main.tex` (`arXiv:2306.11239`), Section 3:
  - Presentation of $FVK_n$ (lines 693–701): `KurePair`, `kureX`, `fvkGen`, `fvkRelSet`,
    `FVKPresented`, `fvkPresentedEquiv`, `fvkPresentation`.
  - Coxeter structure of $FVK_n$ (lines 703–710): `fvkCoxeterMatrix`,
    `fvkCoxeterGroupEquivPresented`, `fvkCoxeterSystem`, `fvkGen_sq`,
    `fvkGen_mul_fvkGen_sq_eq_one`, `fvkGen_mul_fvkGen_cube_eq_one`, `isCoxeterGroup_FVK`.

## Formalization Notes

None.
-/

public section

open PaperLib.Braid
open PaperLib.Braid.FlatVirtualBraidGroup
open TauCeti.BraidGroup

namespace Papers.arxiv_2306_11239

namespace KurePair

/-- Existence of a pair of distinct strands in `Fin n` forces `2 ≤ n`. -/
theorem two_le {n : ℕ} (u : KurePair n) : 2 ≤ n := by
  have hi := u.1.1.2
  have hj := u.1.2.2
  have hne := Fin.val_ne_of_ne u.2
  omega

/-- On at most one strand (`n ≤ 1`), `KurePair n` is empty. -/
theorem isEmpty_of_le_one {n : ℕ} (hn : n ≤ 1) : IsEmpty (KurePair n) :=
  ⟨fun u ↦ by have := u.two_le; omega⟩

/-- Action of a strand permutation `π : Equiv.Perm (Fin n)` on `KurePair n` by componentwise
application `(i, j) ↦ (π i, π j)`. -/
def permEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) : KurePair n ≃ KurePair n where
  toFun u := ⟨(π u.1.1, π u.1.2), π.injective.ne u.2⟩
  invFun u := ⟨(π.symm u.1.1, π.symm u.1.2), π.symm.injective.ne u.2⟩
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp

@[simp, grind =]
theorem permEquiv_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (u : KurePair n) :
    permEquiv π u = ⟨(π u.1.1, π u.1.2), π.injective.ne u.2⟩ :=
  (rfl)

end KurePair

/-! ### 1. Kure Braid Generators `x_{i,j}` and Equivariance under `S_n` -/

section KureGenerators

private lemma perm_swap_extend {n : ℕ} (π : Equiv.Perm (Fin n)) {i j x : Fin n} (hij : i ≠ j)
    (hx : π i ≠ x) : (π * Equiv.swap j (π.symm x)) i = π i := by
  have hne : π.symm x ≠ i := fun h ↦ hx ((Equiv.symm_apply_eq π).mp h).symm
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hne.symm]

private def kurePerm {n : ℕ} (u : KurePair n) : Equiv.Perm (Fin n) :=
  let hn := u.two_le
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ u.1.1
  π₁ * Equiv.swap ⟨1, by omega⟩ (π₁.symm u.1.2)

private lemma kurePerm_zero {n : ℕ} (u : KurePair n) :
    kurePerm u ⟨0, by have := u.two_le; omega⟩ = u.1.1 := by
  have hn := u.two_le
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ u.1.1
  have h0 : π₁ ⟨0, by omega⟩ = u.1.1 := Equiv.swap_apply_left _ _
  change (π₁ * Equiv.swap ⟨1, by omega⟩ (π₁.symm u.1.2)) ⟨0, by omega⟩ = u.1.1
  rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h0.symm ▸ u.2), h0]

private lemma kurePerm_one {n : ℕ} (u : KurePair n) :
    kurePerm u ⟨1, by have := u.two_le; omega⟩ = u.1.2 := by
  simp [kurePerm]

private lemma exists_perm_triple {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∃ (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)),
      π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b ∧ π ⟨2, by omega⟩ = c := by
  have hn : 3 ≤ n := by
    simpa [hab, hac, hbc] using Finset.card_le_univ ({a, b, c} : Finset (Fin n))
  let u : KurePair n := ⟨(a, b), hab⟩
  let π₁ := kurePerm u
  have h0 : π₁ ⟨0, by omega⟩ = a := kurePerm_zero u
  have h1 : π₁ ⟨1, by omega⟩ = b := kurePerm_one u
  refine ⟨hn, π₁ * Equiv.swap ⟨2, by omega⟩ (π₁.symm c), ?_, ?_, by simp⟩
  · rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h0.symm ▸ hac), h0]
  · rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h1.symm ▸ hbc), h1]

private lemma exists_perm_quad {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ (hn : 4 ≤ n) (π : Equiv.Perm (Fin n)),
      π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b ∧ π ⟨2, by omega⟩ = c ∧ π ⟨3, by omega⟩ = d := by
  have hn : 4 ≤ n := by
    simpa [hab, hac, had, hbc, hbd, hcd] using Finset.card_le_univ ({a, b, c, d} : Finset (Fin n))
  obtain ⟨_, π₁, h0, h1, h2⟩ := exists_perm_triple hab hac hbc
  refine ⟨hn, π₁ * Equiv.swap ⟨3, by omega⟩ (π₁.symm d), ?_, ?_, ?_, by simp⟩
  · rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h0.symm ▸ had), h0]
  · rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h1.symm ▸ hbd), h1]
  · rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h2.symm ▸ hcd), h2]

/-- Kure braid generator $x_{i,j} \in FVB_n$ for `u = ⟨(i, j), hij⟩ : KurePair n`, defined by
conjugating $\sigma_0$ by the canonical virtual permutation braid sending $(0, 1) \mapsto (i, j)$.
By `ofPermRho_conj_sigma_zero_eq_kureX`, any permutation `τ : Equiv.Perm (Fin n)` sending
`0 ↦ i` and `1 ↦ j` yields the same element. -/
noncomputable def kureX {n : ℕ} (u : KurePair n) : FlatVirtualBraidGroup n :=
  ofPermRho n (kurePerm u) * FlatVirtualBraidGroup.sigma ⟨0, by have := u.two_le; omega⟩ *
    (ofPermRho n (kurePerm u))⁻¹

private lemma ofPermRho_commute_sigma_zero {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩) (h1 : σ ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    Commute (ofPermRho n σ) (FlatVirtualBraidGroup.sigma ⟨0, by omega⟩) := by
  induction hk : (TauCeti.permCoxeterSystem n).length σ generalizing σ with
  | zero =>
    rw [(TauCeti.permCoxeterSystem n).length_eq_zero_iff] at hk
    subst hk
    rw [map_one]
    exact Commute.one_left _
  | succ l ih =>
    have hσ : σ ≠ 1 := fun h ↦ by simp [h] at hk
    obtain ⟨k, hk_desc⟩ := (TauCeti.permCoxeterSystem n).exists_rightDescent_of_ne_one hσ
    have hdesc := TauCeti.isRightDescent_permCoxeterSystem_iff.mp hk_desc
    have hk2 : 2 ≤ k.1 := by
      by_contra hlt
      rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk0 | hk1
      · have hs0 : strand k = ⟨0, by omega⟩ := Fin.ext (by simp [hk0])
        have hs1 : strandSucc k = ⟨1, by omega⟩ := Fin.ext (by simp [hk0])
        rw [hs0, hs1, h0, h1, Fin.lt_def] at hdesc
        simp at hdesc
      · have hs0 : strand k = ⟨1, by omega⟩ := Fin.ext (by simp [hk1])
        rw [hs0, h1, Fin.lt_def] at hdesc
        have hlt1 : (σ (strandSucc k)).1 < 1 := hdesc
        rcases (by omega : (σ (strandSucc k)).1 = 0) with hv
        have := congrArg Fin.val (σ.injective ((Fin.ext hv).trans h0.symm))
        simp [hk1] at this
    have hlen : (TauCeti.permCoxeterSystem n).length (σ * transposition k) = l := by
      have := (TauCeti.permCoxeterSystem n).length_mul_simple σ k
      rw [CoxeterSystem.IsRightDescent] at hk_desc
      rw [TauCeti.permCoxeterSystem_simple] at this hk_desc
      omega
    have ht0 : transposition k ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;>
        exact Fin.ne_of_val_ne (by simp only [val_strand, val_strandSucc]; omega)
    have ht1 : transposition k ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
      rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;>
        exact Fin.ne_of_val_ne (by simp only [val_strand, val_strandSucc]; omega)
    have hfac : σ = (σ * transposition k) * transposition k := (mul_transposition_mul_self σ k).symm
    rw [hfac, map_mul, ofPermRho_transposition]
    exact Commute.mul_left (ih (by simp [ht0, h0]) (by simp [ht1, h1]) hlen)
      (sigma_mul_rho_comm (i := ⟨0, by omega⟩) (j := k)
        (Or.inl (by dsimp only; omega))).symm

/-- Independence of the conjugating permutation for `kureX`: for every `τ : Equiv.Perm (Fin n)`
mapping `0 ↦ u.1.1` and `1 ↦ u.1.2`, conjugating `sigma 0` by `ofPermRho n τ` equals `kureX u`. -/
theorem ofPermRho_conj_sigma_zero_eq_kureX {n : ℕ} (u : KurePair n) (τ : Equiv.Perm (Fin n))
    (h0 : τ ⟨0, by have := u.two_le; omega⟩ = u.1.1)
    (h1 : τ ⟨1, by have := u.two_le; omega⟩ = u.1.2) :
    ofPermRho n τ * FlatVirtualBraidGroup.sigma ⟨0, by have := u.two_le; omega⟩ *
      (ofPermRho n τ)⁻¹ = kureX u := by
  have hn := u.two_le
  let π := kurePerm u
  have hπ0 : π ⟨0, by omega⟩ = u.1.1 := kurePerm_zero u
  have hπ1 : π ⟨1, by omega⟩ = u.1.2 := kurePerm_one u
  have hcomm : Commute (ofPermRho n (π⁻¹ * τ)) (FlatVirtualBraidGroup.sigma ⟨0, by omega⟩) :=
    ofPermRho_commute_sigma_zero hn
      (by rw [Equiv.Perm.mul_apply, h0, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hπ0.symm)
      (by rw [Equiv.Perm.mul_apply, h1, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hπ1.symm)
  have hfac : ofPermRho n τ = ofPermRho n π * ofPermRho n (π⁻¹ * τ) := by
    rw [← map_mul, mul_inv_cancel_left]
  unfold kureX
  change ofPermRho n τ * FlatVirtualBraidGroup.sigma ⟨0, by omega⟩ * (ofPermRho n τ)⁻¹ =
    ofPermRho n π * FlatVirtualBraidGroup.sigma ⟨0, by omega⟩ * (ofPermRho n π)⁻¹
  rw [hfac, mul_inv_rev]
  calc ofPermRho n π * ofPermRho n (π⁻¹ * τ) * FlatVirtualBraidGroup.sigma ⟨0, by omega⟩ *
          ((ofPermRho n (π⁻¹ * τ))⁻¹ * (ofPermRho n π)⁻¹)
      = ofPermRho n π * (ofPermRho n (π⁻¹ * τ) * FlatVirtualBraidGroup.sigma ⟨0, by omega⟩ *
          (ofPermRho n (π⁻¹ * τ))⁻¹) * (ofPermRho n π)⁻¹ := by group
    _ = ofPermRho n π * FlatVirtualBraidGroup.sigma ⟨0, by omega⟩ * (ofPermRho n π)⁻¹ := by
          rw [hcomm.eq, mul_inv_cancel_right]

/-- Conjugating `kureX u` by `ofPermRho n π` permutes its strand indices via `π`. -/
theorem ofPermRho_conj_kureX {n : ℕ} (π : Equiv.Perm (Fin n)) (u : KurePair n) :
    ofPermRho n π * kureX u * (ofPermRho n π)⁻¹ =
      kureX ⟨(π u.1.1, π u.1.2), π.injective.ne u.2⟩ := by
  have hn := u.two_le
  let τ := kurePerm u
  have h1 : kureX u =
      ofPermRho n τ * FlatVirtualBraidGroup.sigma ⟨0, by omega⟩ * (ofPermRho n τ)⁻¹ := rfl
  have h2 : ofPermRho n π *
      (ofPermRho n τ * FlatVirtualBraidGroup.sigma ⟨0, by omega⟩ * (ofPermRho n τ)⁻¹) *
      (ofPermRho n π)⁻¹ =
      ofPermRho n (π * τ) * FlatVirtualBraidGroup.sigma ⟨0,
        by omega⟩ * (ofPermRho n (π * τ))⁻¹ := by
    rw [map_mul, mul_inv_rev]; group
  rw [h1, h2]
  exact ofPermRho_conj_sigma_zero_eq_kureX ⟨(π u.1.1, π u.1.2), π.injective.ne u.2⟩ (π * τ)
    (by simp [τ, kurePerm_zero]) (by simp [τ, kurePerm_one])

/-- Conjugating `kureX u` by a virtual crossing generator `rho r` transposes its strand indices via
`transposition r`. -/
theorem rho_conj_kureX {n : ℕ} (r : Fin (n - 1)) (u : KurePair n) :
    rho r * kureX u * rho r =
      kureX ⟨(transposition r u.1.1, transposition r u.1.2),
        (transposition r).injective.ne u.2⟩ := by
  simpa only [ofPermRho_transposition, rho_inv] using ofPermRho_conj_kureX (transposition r) u

/-- On adjacent strands `(strand i, strandSucc i)`, the kure generator $x_{i,i+1}$ coincides with
the flat crossing generator $\sigma_i$. -/
@[simp, grind =]
theorem kureX_adjacent {n : ℕ} (i : Fin (n - 1)) :
    kureX ⟨(strand i, strandSucc i), strand_ne_strandSucc i⟩ = FlatVirtualBraidGroup.sigma i := by
  have hex : ∃ π : Equiv.Perm (Fin n),
      π ⟨0, by have := i.2; omega⟩ = strand i ∧
      π ⟨1, by have := i.2; omega⟩ = strandSucc i ∧
      ofPermRho n π * FlatVirtualBraidGroup.sigma ⟨0, by have := i.2; omega⟩ *
        (ofPermRho n π)⁻¹ = FlatVirtualBraidGroup.sigma i := by
    rcases i with ⟨k, hk⟩
    induction k with
    | zero =>
      exact ⟨1, Fin.ext (by simp), Fin.ext (by simp), by simp⟩
    | succ k ih =>
      obtain ⟨π, hπ0, hπ1, hconj⟩ := ih (by omega)
      let rk : Fin (n - 1) := ⟨k, by omega⟩
      let rk1 : Fin (n - 1) := ⟨k + 1, hk⟩
      have hadj : rk.1 + 1 = rk1.1 := rfl
      refine ⟨transposition rk * transposition rk1 * π, ?_, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπ0]
        ext; rw [val_transposition_apply, val_transposition_apply]; simp only [rk, rk1, val_strand]
        split_ifs <;> omega
      · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπ1]
        ext; rw [val_transposition_apply, val_transposition_apply]
        simp only [rk, rk1, val_strandSucc]
        split_ifs <;> omega
      · rw [map_mul, map_mul, ofPermRho_transposition, ofPermRho_transposition,
          mul_inv_rev, mul_inv_rev, rho_inv, rho_inv]
        calc rho rk * rho rk1 * ofPermRho n π * FlatVirtualBraidGroup.sigma ⟨0, by omega⟩ *
              ((ofPermRho n π)⁻¹ * (rho rk1 * rho rk))
            = rho rk * rho rk1 * (ofPermRho n π * FlatVirtualBraidGroup.sigma ⟨0, by omega⟩ *
                (ofPermRho n π)⁻¹) * rho rk1 * rho rk := by group
          _ = (rho rk * rho rk1 * FlatVirtualBraidGroup.sigma rk) * rho rk1 * rho rk := by
            rw [hconj]
          _ = (FlatVirtualBraidGroup.sigma rk1 * rho rk * rho rk1) * rho rk1 * rho rk := by
              rw [mixed_rel hadj]
          _ = FlatVirtualBraidGroup.sigma rk1 * rho rk * (rho rk1 * rho rk1) * rho rk := by group
          _ = FlatVirtualBraidGroup.sigma rk1 * (rho rk * rho rk) := by
              rw [rho_mul_self, mul_one]; group
          _ = FlatVirtualBraidGroup.sigma rk1 := by rw [rho_mul_self, mul_one]
  obtain ⟨π, h0, h1, hconj⟩ := hex
  exact (ofPermRho_conj_sigma_zero_eq_kureX _ π h0 h1).symm.trans hconj

/-- Reversed adjacent kure generator formula $x_{i+1,i} = \rho_i \sigma_i \rho_i$. -/
@[simp, grind =]
theorem kureX_adjacent_rev {n : ℕ} (i : Fin (n - 1)) :
    kureX ⟨(strandSucc i, strand i), (strand_ne_strandSucc i).symm⟩ =
      rho i * FlatVirtualBraidGroup.sigma i * rho i := by
  have h := rho_conj_kureX i ⟨(strand i, strandSucc i), strand_ne_strandSucc i⟩
  rw [kureX_adjacent] at h
  simpa only [transposition_apply_strand, transposition_apply_strandSucc] using h.symm

@[simp, grind =]
theorem virtPermHom_kureX {n : ℕ} (u : KurePair n) : virtPermHom n (kureX u) = 1 := by
  simp [kureX]

@[simp, grind =]
theorem permHom_kureX {n : ℕ} (u : KurePair n) :
    FlatVirtualBraidGroup.permHom n (kureX u) = Equiv.swap u.1.1 u.1.2 := by
  have hn := u.two_le
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  have hs0 : strand i0 = ⟨0, by omega⟩ := Fin.ext (by simp [i0])
  have hs1 : strandSucc i0 = ⟨1, by omega⟩ := Fin.ext (by simp [i0])
  unfold kureX
  change FlatVirtualBraidGroup.permHom n
    (ofPermRho n (kurePerm u) * FlatVirtualBraidGroup.sigma i0 * (ofPermRho n (kurePerm u))⁻¹) = _
  rw [map_mul, map_mul, map_inv, permHom_ofPermRho, FlatVirtualBraidGroup.permHom_sigma,
    transposition_eq_swap, hs0, hs1, Equiv.Perm.inv_def]
  ext x
  simp only [Equiv.Perm.mul_apply]
  have h0 := kurePerm_zero u
  have h1 := kurePerm_one u
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs with ha hb hc hd <;> simp_all [Equiv.symm_apply_eq]

/-- Every kure generator `kureX u` lies in the flat virtual kure braid group `FVK n`. -/
theorem kureX_mem_FVK {n : ℕ} (u : KurePair n) : kureX u ∈ FVK n := by
  rw [mem_FVK, virtPermHom_kureX]

/-- Every kure generator `kureX u` is an involution (`kureX u * kureX u = 1`). -/
@[simp, grind =]
theorem kureX_mul_self {n : ℕ} (u : KurePair n) : kureX u * kureX u = 1 := by
  have hn := u.two_le
  let s0 := FlatVirtualBraidGroup.sigma (⟨0, by omega⟩ : Fin (n - 1))
  unfold kureX
  change ofPermRho n (kurePerm u) * s0 * (ofPermRho n (kurePerm u))⁻¹ *
    (ofPermRho n (kurePerm u) * s0 * (ofPermRho n (kurePerm u))⁻¹) = 1
  calc ofPermRho n (kurePerm u) * s0 * (ofPermRho n (kurePerm u))⁻¹ *
        (ofPermRho n (kurePerm u) * s0 * (ofPermRho n (kurePerm u))⁻¹)
      = ofPermRho n (kurePerm u) * (s0 * s0) * (ofPermRho n (kurePerm u))⁻¹ := by group
    _ = 1 := by rw [sigma_mul_self, mul_one, mul_inv_cancel]

/-- Every kure generator satisfies `kureX u ^ 2 = 1`. -/
@[simp, grind =]
theorem kureX_sq {n : ℕ} (u : KurePair n) : kureX u ^ 2 = 1 := by
  rw [sq, kureX_mul_self]

/-- The inverse of `kureX u` is `kureX u`. -/
@[simp, grind =]
theorem kureX_inv {n : ℕ} (u : KurePair n) : (kureX u)⁻¹ = kureX u :=
  inv_eq_of_mul_eq_one_right (kureX_mul_self u)

/-- Every kure generator `kureX u` is nontrivial in `FlatVirtualBraidGroup n`. -/
theorem kureX_ne_one {n : ℕ} (u : KurePair n) : kureX u ≠ 1 := by
  intro h
  have hp := congrArg (fun w ↦ FlatVirtualBraidGroup.permHom n w u.1.1) h
  simp only [permHom_kureX, Equiv.swap_apply_left, map_one, Equiv.Perm.one_apply] at hp
  exact u.2 hp.symm

/-- Disjoint commutation relation $x_{i,j} x_{k,l} = x_{k,l} x_{i,j}$ when all four strand indices
are pairwise distinct. -/
theorem kureX_comm {n : ℕ} {u v : KurePair n}
    (h11 : u.1.1 ≠ v.1.1) (h12 : u.1.1 ≠ v.1.2) (h21 : u.1.2 ≠ v.1.1) (h22 : u.1.2 ≠ v.1.2) :
    kureX u * kureX v = kureX v * kureX u := by
  obtain ⟨hn, π, h0, h1, h2, h3⟩ := exists_perm_quad u.2 h11 h12 h21 h22 v.2
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let i2 : Fin (n - 1) := ⟨2, by omega⟩
  have hbase : kureX ⟨(strand i0, strandSucc i0), strand_ne_strandSucc i0⟩ *
      kureX ⟨(strand i2, strandSucc i2), strand_ne_strandSucc i2⟩ =
      kureX ⟨(strand i2, strandSucc i2), strand_ne_strandSucc i2⟩ *
      kureX ⟨(strand i0, strandSucc i0), strand_ne_strandSucc i0⟩ := by
    rw [kureX_adjacent, kureX_adjacent]
    exact sigma_mul_sigma_comm (Or.inl (by simp [i0, i2]))
  have hconj := congrArg (MulAut.conj (ofPermRho n π)) hbase
  simp only [map_mul, MulAut.conj_apply, ofPermRho_conj_kureX] at hconj
  have hs0 : strand i0 = ⟨0, by omega⟩ := Fin.ext (by simp [i0])
  have hs1 : strandSucc i0 = ⟨1, by omega⟩ := Fin.ext (by simp [i0])
  have hs2 : strand i2 = ⟨2, by omega⟩ := Fin.ext (by simp [i2])
  have hs3 : strandSucc i2 = ⟨3, by omega⟩ := Fin.ext (by simp [i2])
  have hu : (⟨(π (strand i0), π (strandSucc i0)), π.injective.ne (strand_ne_strandSucc i0)⟩ :
      KurePair n) = u :=
    Subtype.ext (Prod.ext ((congrArg π hs0).trans h0) ((congrArg π hs1).trans h1))
  have hv : (⟨(π (strand i2), π (strandSucc i2)), π.injective.ne (strand_ne_strandSucc i2)⟩ :
      KurePair n) = v :=
    Subtype.ext (Prod.ext ((congrArg π hs2).trans h2) ((congrArg π hs3).trans h3))
  rwa [hu, hv] at hconj

/-- Braid relation $x_{i,k} x_{k,j} x_{i,k} = x_{k,j} x_{i,k} x_{k,j}$ for pairwise distinct strand
indices `i`, `j`, `k`. -/
theorem kureX_braid {n : ℕ} {i j k : Fin n} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    kureX ⟨(i, k), hik⟩ * kureX ⟨(k, j), hkj⟩ * kureX ⟨(i, k), hik⟩ =
      kureX ⟨(k, j), hkj⟩ * kureX ⟨(i, k), hik⟩ * kureX ⟨(k, j), hkj⟩ := by
  obtain ⟨hn, π, h0, h1, h2⟩ := exists_perm_triple hik hij hkj
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let i1 : Fin (n - 1) := ⟨1, by omega⟩
  have hadj : i0.1 + 1 = i1.1 := rfl
  have hbase : kureX ⟨(strand i0, strandSucc i0), strand_ne_strandSucc i0⟩ *
      kureX ⟨(strand i1, strandSucc i1), strand_ne_strandSucc i1⟩ *
      kureX ⟨(strand i0, strandSucc i0), strand_ne_strandSucc i0⟩ =
      kureX ⟨(strand i1, strandSucc i1), strand_ne_strandSucc i1⟩ *
      kureX ⟨(strand i0, strandSucc i0), strand_ne_strandSucc i0⟩ *
      kureX ⟨(strand i1, strandSucc i1), strand_ne_strandSucc i1⟩ := by
    rw [kureX_adjacent, kureX_adjacent]
    exact FlatVirtualBraidGroup.sigma_braid (Or.inl hadj)
  have hconj := congrArg (MulAut.conj (ofPermRho n π)) hbase
  simp only [map_mul, MulAut.conj_apply, ofPermRho_conj_kureX] at hconj
  have hs0 : strand i0 = ⟨0, by omega⟩ := Fin.ext (by simp [i0])
  have hs1 : strandSucc i0 = ⟨1, by omega⟩ := Fin.ext (by simp [i0])
  have hs1' : strand i1 = ⟨1, by omega⟩ := Fin.ext (by simp [i1])
  have hs2 : strandSucc i1 = ⟨2, by omega⟩ := Fin.ext (by simp [i1])
  have hu : (⟨(π (strand i0), π (strandSucc i0)), π.injective.ne (strand_ne_strandSucc i0)⟩ :
      KurePair n) = ⟨(i, k), hik⟩ :=
    Subtype.ext (Prod.ext ((congrArg π hs0).trans h0) ((congrArg π hs1).trans h1))
  have hv : (⟨(π (strand i1), π (strandSucc i1)), π.injective.ne (strand_ne_strandSucc i1)⟩ :
      KurePair n) = ⟨(k, j), hkj⟩ :=
    Subtype.ext (Prod.ext ((congrArg π hs1').trans h1) ((congrArg π hs2).trans h2))
  rwa [hu, hv] at hconj

/-- Factorization of the pure flat virtual braid generator $\lambda_{i,j}$ ($i < j$) as the virtual
transposition `ofPermRho n (Equiv.swap i j)` times $x_{i,j}$. -/
theorem lambda_eq_ofPermRho_swap_mul_kureX {n : ℕ} (i j : Fin n) (hij : i < j) :
    lambda i j hij = ofPermRho n (Equiv.swap i j) * kureX ⟨(i, j), hij.ne⟩ := by
  have hd_eq : ∃ d : ℕ, j.1 = i.1 + 1 + d := ⟨j.1 - i.1 - 1, by have := Fin.lt_def.mp hij; omega⟩
  obtain ⟨d, hd⟩ := hd_eq
  induction d generalizing j with
  | zero =>
    have hadj : j.1 = i.1 + 1 := by omega
    rw [lambda_adjacent i j hij hadj]
    let r : Fin (n - 1) := ⟨i.1, by have := j.2; omega⟩
    have hsr : strand r = i := Fin.ext (by simp [r])
    have hssr : strandSucc r = j := Fin.ext (by simp [r, hadj])
    have hsw : Equiv.swap i j = transposition r := by
      rw [transposition_eq_swap, hsr, hssr]
    have hkp : (⟨(i, j), hij.ne⟩ : KurePair n) =
        ⟨(strand r, strandSucc r), strand_ne_strandSucc r⟩ :=
      Subtype.ext (Prod.ext hsr.symm hssr.symm)
    rw [hsw, ofPermRho_transposition, hkp, kureX_adjacent]
  | succ d ih =>
    have hstep : i.1 + 1 < j.1 := by omega
    let j' : Fin n := ⟨j.1 - 1, by have := j.2; omega⟩
    have hij' : i < j' := Fin.lt_def.mpr (by simp [j']; omega)
    let r : Fin (n - 1) := ⟨j.1 - 1, by have := j.2; omega⟩
    rw [lambda_step i j hij hstep, ih j' hij' (by simp [j']; omega)]
    have htr : transposition r = Equiv.swap j' j := by
      have h1 : strand r = j' := Fin.ext (by simp [r, j'])
      have h2 : strandSucc r = j := Fin.ext (by simp [r]; omega)
      rw [transposition_eq_swap, h1, h2]
    have hri : transposition r i = i := by
      rw [htr, Equiv.swap_apply_of_ne_of_ne hij'.ne hij.ne]
    have hrj' : transposition r j' = j := by
      rw [htr, Equiv.swap_apply_left]
    have hsw : transposition r * Equiv.swap i j' * transposition r = Equiv.swap i j := by
      rw [Equiv.mul_swap_eq_swap_mul, mul_assoc, transposition_mul_self, mul_one, hri, hrj']
    calc rho r * (ofPermRho n (Equiv.swap i j') * kureX ⟨(i, j'), hij'.ne⟩) * rho r
        = (ofPermRho n (transposition r) * ofPermRho n (Equiv.swap i j') *
            ofPermRho n (transposition r)) * (rho r * kureX ⟨(i, j'), hij'.ne⟩ * rho r) := by
          rw [ofPermRho_transposition]
          calc rho r * (ofPermRho n (Equiv.swap i j') * kureX ⟨(i, j'), hij'.ne⟩) * rho r
              = rho r * ofPermRho n (Equiv.swap i j') * (rho r * rho r) *
                  kureX ⟨(i, j'), hij'.ne⟩ * rho r := by rw [rho_mul_self, mul_one]; group
            _ = _ := by group
      _ = ofPermRho n (Equiv.swap i j) * kureX ⟨(i, j), hij.ne⟩ := by
          rw [← map_mul, ← map_mul, hsw, rho_conj_kureX]
          congr 2
          exact Subtype.ext (Prod.ext hri hrj')

/-- Expression of the kernel element $t_{i,j} = \lambda_{i,j}^2$ as the product $x_{j,i} x_{i,j}$ of
opposite kure braid generators. -/
theorem tElem_eq_kureX_mul_kureX {n : ℕ} (i j : Fin n) (hij : i < j) :
    tElem i j hij = kureX ⟨(j, i), hij.ne'⟩ * kureX ⟨(i, j), hij.ne⟩ := by
  rw [tElem_def, sq, lambda_eq_ofPermRho_swap_mul_kureX]
  have hconj := ofPermRho_conj_kureX (Equiv.swap i j) ⟨(i, j), hij.ne⟩
  have hkp : (⟨(Equiv.swap i j i, Equiv.swap i j j),
      (Equiv.swap i j).injective.ne hij.ne⟩ : KurePair n) = ⟨(j, i), hij.ne'⟩ :=
    Subtype.ext (Prod.ext (Equiv.swap_apply_left i j) (Equiv.swap_apply_right i j))
  rw [hkp, ← map_inv, Equiv.swap_inv] at hconj
  calc ofPermRho n (Equiv.swap i j) * kureX ⟨(i, j), hij.ne⟩ *
        (ofPermRho n (Equiv.swap i j) * kureX ⟨(i, j), hij.ne⟩)
      = (ofPermRho n (Equiv.swap i j) * kureX ⟨(i, j), hij.ne⟩ *
          ofPermRho n (Equiv.swap i j)) *
          (ofPermRho n (Equiv.swap i j) * ofPermRho n (Equiv.swap i j)) *
          kureX ⟨(i, j), hij.ne⟩ := by
        rw [← map_mul, Equiv.swap_mul_self, map_one, mul_one]
        group
    _ = kureX ⟨(j, i), hij.ne'⟩ * kureX ⟨(i, j), hij.ne⟩ := by
        rw [hconj, ← map_mul, Equiv.swap_mul_self, map_one, mul_one]

/-- Kure braid generator $x_{i,j}$ viewed as an element of the subgroup `FVK n`. -/
noncomputable def fvkGen {n : ℕ} (u : KurePair n) : FVK n :=
  ⟨kureX u, kureX_mem_FVK u⟩

/-- Definitional formula for `fvkGen u`. -/
lemma fvkGen_def {n : ℕ} (u : KurePair n) : fvkGen u = ⟨kureX u, kureX_mem_FVK u⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_fvkGen {n : ℕ} (u : KurePair n) :
    (fvkGen u : FlatVirtualBraidGroup n) = kureX u :=
  (rfl)

/-- Every generator `fvkGen u` of `FVK n` is an involution (`fvkGen u * fvkGen u = 1`). -/
@[simp, grind =]
theorem fvkGen_mul_self {n : ℕ} (u : KurePair n) : fvkGen u * fvkGen u = 1 := by
  ext; simp

/-- Every generator `fvkGen u` satisfies `fvkGen u ^ 2 = 1`. -/
@[simp, grind =]
theorem fvkGen_sq {n : ℕ} (u : KurePair n) : fvkGen u ^ 2 = 1 := by
  rw [sq, fvkGen_mul_self]

/-- The inverse of `fvkGen u` in `FVK n` is `fvkGen u`. -/
@[simp, grind =]
theorem fvkGen_inv {n : ℕ} (u : KurePair n) : (fvkGen u)⁻¹ = fvkGen u :=
  inv_eq_of_mul_eq_one_right (fvkGen_mul_self u)

/-- Every generator `fvkGen u` is nontrivial in `FVK n`. -/
theorem fvkGen_ne_one {n : ℕ} (u : KurePair n) : fvkGen u ≠ 1 :=
  fun h ↦ kureX_ne_one u (congrArg Subtype.val h)

/-- Disjoint commutation relation `fvkGen u * fvkGen v = fvkGen v * fvkGen u` in `FVK n`. -/
theorem fvkGen_comm {n : ℕ} {u v : KurePair n}
    (h11 : u.1.1 ≠ v.1.1) (h12 : u.1.1 ≠ v.1.2) (h21 : u.1.2 ≠ v.1.1) (h22 : u.1.2 ≠ v.1.2) :
    fvkGen u * fvkGen v = fvkGen v * fvkGen u :=
  Subtype.ext (kureX_comm h11 h12 h21 h22)

/-- Braid relation $x_{i,k} x_{k,j} x_{i,k} = x_{k,j} x_{i,k} x_{k,j}$ in `FVK n` for pairwise
distinct strand indices `i`, `j`, `k`. -/
theorem fvkGen_braid {n : ℕ} {i j k : Fin n} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    fvkGen ⟨(i, k), hik⟩ * fvkGen ⟨(k, j), hkj⟩ * fvkGen ⟨(i, k), hik⟩ =
      fvkGen ⟨(k, j), hkj⟩ * fvkGen ⟨(i, k), hik⟩ * fvkGen ⟨(k, j), hkj⟩ :=
  Subtype.ext (kureX_braid hik hkj hij)

end KureGenerators

/-! ### 2. Group Presentation of `FVK_n` -/

section Presentation

/-- Membership characterization for `fvkRelSet n`. -/
theorem mem_fvkRelSet_iff {n : ℕ} {r : FreeGroup (KurePair n)} :
    r ∈ fvkRelSet n ↔
      (∃ u : KurePair n, r = FreeGroup.of u ^ 2) ∨
      (∃ u v : KurePair n,
        u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2 ∧
          r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹) ∨
      (∃ (i j k : Fin n) (hik : i ≠ k) (hkj : k ≠ j),
        i ≠ j ∧
          r = FreeGroup.of ⟨(i, k), hik⟩ * FreeGroup.of ⟨(k, j), hkj⟩ *
                FreeGroup.of ⟨(i, k), hik⟩ *
              (FreeGroup.of ⟨(k, j), hkj⟩ * FreeGroup.of ⟨(i, k), hik⟩ *
                FreeGroup.of ⟨(k, j), hkj⟩)⁻¹) := by
  rw [fvkRelSet_def]; rfl

private lemma fvkPresented_of_mul_self {n : ℕ} (u : KurePair n) :
    (PresentedGroup.of (rels := fvkRelSet n) u) * PresentedGroup.of u = 1 := by
  have hmem : FreeGroup.of u ^ 2 ∈ fvkRelSet n := mem_fvkRelSet_iff.mpr (Or.inl ⟨u, rfl⟩)
  have h1 := PresentedGroup.one_of_mem hmem
  rwa [sq, map_mul] at h1

private lemma fvkPresented_of_comm {n : ℕ} {u v : KurePair n}
    (h11 : u.1.1 ≠ v.1.1) (h12 : u.1.1 ≠ v.1.2) (h21 : u.1.2 ≠ v.1.1) (h22 : u.1.2 ≠ v.1.2) :
    (PresentedGroup.of (rels := fvkRelSet n) u) * PresentedGroup.of v =
      PresentedGroup.of v * PresentedGroup.of u :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (mem_fvkRelSet_iff.mpr (Or.inr (Or.inl ⟨u, v, h11, h12, h21, h22, rfl⟩)))

private lemma fvkPresented_of_braid {n : ℕ} {i j k : Fin n}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    (PresentedGroup.of (rels := fvkRelSet n) ⟨(i, k), hik⟩) * PresentedGroup.of ⟨(k, j), hkj⟩ *
        PresentedGroup.of ⟨(i, k), hik⟩ =
      PresentedGroup.of ⟨(k, j), hkj⟩ * PresentedGroup.of ⟨(i, k), hik⟩ *
        PresentedGroup.of ⟨(k, j), hkj⟩ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (mem_fvkRelSet_iff.mpr (Or.inr (Or.inr ⟨i, j, k, hik, hkj, hij, rfl⟩)))

private lemma mapsTo_fvkRelSet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (fvkRelSet n).MapsTo (FreeGroup.map (KurePair.permEquiv π)) (fvkRelSet n) := by
  intro r hr
  rw [mem_fvkRelSet_iff] at hr ⊢
  rcases hr with ⟨u, rfl⟩ | ⟨u, v, h11, h12, h21, h22, rfl⟩ | ⟨i, j, k, hik, hkj, hij, rfl⟩
  · exact Or.inl ⟨KurePair.permEquiv π u, by simp⟩
  · refine Or.inr (Or.inl ⟨KurePair.permEquiv π u, KurePair.permEquiv π v,
      π.injective.ne h11, π.injective.ne h12, π.injective.ne h21, π.injective.ne h22, ?_⟩)
    simp
  · refine Or.inr (Or.inr ⟨π i, π j, π k,
      π.injective.ne hik, π.injective.ne hkj, π.injective.ne hij, ?_⟩)
    simp

private def permHomFVKPresented {n : ℕ} (π : Equiv.Perm (Fin n)) :
    FVKPresented n →* FVKPresented n :=
  PresentedGroup.map (FreeGroup.map (KurePair.permEquiv π)) (mapsTo_fvkRelSet π)

private lemma permHomFVKPresented_one (n : ℕ) :
    permHomFVKPresented (1 : Equiv.Perm (Fin n)) = MonoidHom.id (FVKPresented n) := by
  apply PresentedGroup.ext
  intro u
  rfl

private lemma permHomFVKPresented_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    permHomFVKPresented (π₁ * π₂) =
      (permHomFVKPresented π₁).comp (permHomFVKPresented π₂) := by
  apply PresentedGroup.ext
  intro u
  rfl

/-- Action of `Equiv.Perm (Fin n)` by group automorphisms on `FVKPresented n`, permuting the
generators `PresentedGroup.of ⟨(i, j), hij⟩ ↦ PresentedGroup.of ⟨(π i, π j), _⟩`. -/
def permActFVKPresented (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (FVKPresented n) where
  toFun π := MonoidHom.toMulEquiv (permHomFVKPresented π) (permHomFVKPresented π⁻¹)
    (by rw [← permHomFVKPresented_mul, inv_mul_cancel, permHomFVKPresented_one])
    (by rw [← permHomFVKPresented_mul, mul_inv_cancel, permHomFVKPresented_one])
  map_one' := MulEquiv.ext fun x ↦ DFunLike.congr_fun (permHomFVKPresented_one n) x
  map_mul' π₁ π₂ := MulEquiv.ext fun x ↦ DFunLike.congr_fun (permHomFVKPresented_mul π₁ π₂) x

@[simp, grind =]
theorem permActFVKPresented_of {n : ℕ} (π : Equiv.Perm (Fin n)) (u : KurePair n) :
    permActFVKPresented n π (PresentedGroup.of u) =
      PresentedGroup.of ⟨(π u.1.1, π u.1.2), π.injective.ne u.2⟩ :=
  (rfl)

private lemma semidirect_inr_mul_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (g : G) (x : N) :
    (SemidirectProduct.inr g : N ⋊[φ] G) * SemidirectProduct.inl x =
      SemidirectProduct.inl (φ g x) * SemidirectProduct.inr g :=
  SemidirectProduct.ext (by simp) (by simp)

private def toPresentedSemidirect (n : ℕ) :
    FlatVirtualBraidGroup n →* FVKPresented n ⋊[permActFVKPresented n] Equiv.Perm (Fin n) :=
  FlatVirtualBraidGroup.lift
    (fun i ↦ SemidirectProduct.inl (PresentedGroup.of
      ⟨(strand i, strandSucc i), strand_ne_strandSucc i⟩))
    (fun i ↦ SemidirectProduct.inr (transposition i))
    (fun i ↦ by rw [← map_mul, fvkPresented_of_mul_self, map_one])
    (fun {i j} hij ↦ by
      simp only [← map_mul]
      congr 1
      refine fvkPresented_of_comm ?_ ?_ ?_ ?_ <;>
        exact Fin.ne_of_val_ne (by simp; omega))
    (fun {i j} hij ↦ by
      simp only [← map_mul]
      congr 1
      have hmid : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
      have hkp : (⟨(strand j, strandSucc j), strand_ne_strandSucc j⟩ : KurePair n) =
          ⟨(strandSucc i, strandSucc j), hmid ▸ strand_ne_strandSucc j⟩ :=
        Subtype.ext (Prod.ext hmid rfl)
      rw [hkp]
      exact fvkPresented_of_braid (strand_ne_strandSucc i)
        (hmid ▸ strand_ne_strandSucc j) (strand_ne_strandSucc_of_succ hij))
    (fun i ↦ by rw [← map_mul, transposition_mul_self, map_one])
    (fun hij ↦ by
      simp only [← map_mul]
      congr 1
      apply ofPermRho_injective n
      simp only [map_mul, ofPermRho_transposition]
      exact rho_mul_rho_comm (Or.inl (by omega)))
    (fun hij ↦ by simp only [← map_mul]; rw [transposition_braid (Or.inl hij)])
    (fun {i j} hij ↦ by
      have htj : transposition j (strand i) = strand i := by
        ext; rw [val_transposition_apply]; simp only [val_strand]; split_ifs <;> omega
      have htj' : transposition j (strandSucc i) = strandSucc i := by
        ext; rw [val_transposition_apply]; simp only [val_strandSucc]; split_ifs <;> omega
      have hkp : (⟨(transposition j (strand i), transposition j (strandSucc i)),
          (transposition j).injective.ne (strand_ne_strandSucc i)⟩ : KurePair n) =
          ⟨(strand i, strandSucc i), strand_ne_strandSucc i⟩ :=
        Subtype.ext (Prod.ext htj htj')
      rw [semidirect_inr_mul_inl, permActFVKPresented_of, hkp])
    (fun {i j} hij ↦ by
      let σ := transposition i * transposition j
      have htr : σ (strand i) = strand j := by
        ext; rw [Equiv.Perm.mul_apply, val_transposition_apply, val_transposition_apply]
        simp only [val_strand]; split_ifs <;> omega
      have htr' : σ (strandSucc i) = strandSucc j := by
        ext; rw [Equiv.Perm.mul_apply, val_transposition_apply, val_transposition_apply]
        simp only [val_strandSucc]; split_ifs <;> omega
      have hkp : (⟨(σ (strand i), σ (strandSucc i)), σ.injective.ne (strand_ne_strandSucc i)⟩ :
          KurePair n) = ⟨(strand j, strandSucc j), strand_ne_strandSucc j⟩ :=
        Subtype.ext (Prod.ext htr htr')
      rw [← map_mul, semidirect_inr_mul_inl, permActFVKPresented_of, hkp, map_mul, mul_assoc])

private lemma fvkGen_lift_rel {n : ℕ} (r : FreeGroup (KurePair n)) (hr : r ∈ fvkRelSet n) :
    FreeGroup.lift (fvkGen (n := n)) r = 1 := by
  rw [mem_fvkRelSet_iff] at hr
  rcases hr with ⟨u, rfl⟩ | ⟨u, v, h11, h12, h21, h22, rfl⟩ | ⟨i, j, k, hik, hkj, hij, rfl⟩ <;>
    simp only [map_pow, map_mul, map_inv, FreeGroup.lift_apply_of]
  · exact fvkGen_sq u
  · exact mul_inv_eq_one.mpr (fvkGen_comm h11 h12 h21 h22)
  · exact mul_inv_eq_one.mpr (fvkGen_braid hik hkj hij)

private noncomputable def toFVK (n : ℕ) : FVKPresented n →* FVK n :=
  PresentedGroup.toGroup (fun r hr ↦ fvkGen_lift_rel r hr)

@[simp]
private lemma toFVK_of {n : ℕ} (u : KurePair n) :
    toFVK n (PresentedGroup.of u) = fvkGen u :=
  PresentedGroup.toGroup.of (rels := fvkRelSet n) (fun r hr ↦ fvkGen_lift_rel r hr)

private noncomputable def fromPresentedSemidirect (n : ℕ) :
    FVKPresented n ⋊[permActFVKPresented n] Equiv.Perm (Fin n) →* FlatVirtualBraidGroup n :=
  SemidirectProduct.lift ((FVK n).subtype.comp (toFVK n)) (ofPermRho n) fun π ↦ by
    apply PresentedGroup.ext
    intro u
    simp [ofPermRho_conj_kureX]

private lemma toPresentedSemidirect_comp_ofPermRho (n : ℕ) :
    (toPresentedSemidirect n).comp (ofPermRho n) = SemidirectProduct.inr :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple, ofPermRho_transposition,
      toPresentedSemidirect, lift_rho]

private lemma rightHom_comp_toPresentedSemidirect (n : ℕ) :
    SemidirectProduct.rightHom.comp (toPresentedSemidirect n) = virtPermHom n := by
  apply FlatVirtualBraidGroup.hom_ext <;> intro i <;> simp [toPresentedSemidirect]

/-- Group isomorphism `FVKPresented n ⋊ Equiv.Perm (Fin n) ≃* FlatVirtualBraidGroup n` identifying
the flat virtual braid group with the semidirect product of the presented group `FVKPresented n` and
the symmetric group `Equiv.Perm (Fin n)`. -/
noncomputable def fvbEquivPresentedSemidirect (n : ℕ) :
    FVKPresented n ⋊[permActFVKPresented n] Equiv.Perm (Fin n) ≃* FlatVirtualBraidGroup n :=
  MonoidHom.toMulEquiv (fromPresentedSemidirect n) (toPresentedSemidirect n)
    (by
      apply SemidirectProduct.hom_ext
      · apply PresentedGroup.ext
        intro u
        have hn := u.two_le
        let i0 : Fin (n - 1) := ⟨0, by omega⟩
        let π := kurePerm u
        have hπ : toPresentedSemidirect n (ofPermRho n π) = SemidirectProduct.inr π :=
          DFunLike.congr_fun (toPresentedSemidirect_comp_ofPermRho n) π
        have hs0 : toPresentedSemidirect n (FlatVirtualBraidGroup.sigma i0) =
            SemidirectProduct.inl (PresentedGroup.of
              ⟨(strand i0, strandSucc i0), strand_ne_strandSucc i0⟩) := by
          simp [toPresentedSemidirect]
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromPresentedSemidirect,
          SemidirectProduct.lift_inl, toFVK_of, Subgroup.coe_subtype, coe_fvkGen]
        unfold kureX
        change toPresentedSemidirect n
          (ofPermRho n π * FlatVirtualBraidGroup.sigma i0 * (ofPermRho n π)⁻¹) = _
        rw [map_mul, map_mul, map_inv, hπ, hs0, ← map_inv, ← SemidirectProduct.inl_aut,
          permActFVKPresented_of]
        have hs0_val : strand i0 = ⟨0, by omega⟩ := Fin.ext (by simp [i0])
        have hs1_val : strandSucc i0 = ⟨1, by omega⟩ := Fin.ext (by simp [i0])
        congr 2
        exact Subtype.ext (Prod.ext ((congrArg π hs0_val).trans (kurePerm_zero u))
          ((congrArg π hs1_val).trans (kurePerm_one u)))
      · apply MonoidHom.ext
        intro π
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromPresentedSemidirect,
          SemidirectProduct.lift_inr]
        exact DFunLike.congr_fun (toPresentedSemidirect_comp_ofPermRho n) π)
    (by
      apply FlatVirtualBraidGroup.hom_ext <;> intro i <;>
        simp [fromPresentedSemidirect, toPresentedSemidirect])

/-- Explicit group isomorphism `FVKPresented n ≃* FVK n` sending each generator
`PresentedGroup.of u` to `fvkGen u = ⟨kureX u, kureX_mem_FVK u⟩` for every `n : ℕ`. -/
noncomputable def fvkPresentedEquiv (n : ℕ) : FVKPresented n ≃* FVK n :=
  let fromFVK : FVK n →* FVKPresented n :=
    { toFun := fun w ↦ (toPresentedSemidirect n (w : FlatVirtualBraidGroup n)).left
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have ha : (toPresentedSemidirect n (a : FlatVirtualBraidGroup n)).right = 1 := by
          have hr := DFunLike.congr_fun (rightHom_comp_toPresentedSemidirect n)
            (a : FlatVirtualBraidGroup n)
          simpa only [MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right,
            mem_FVK.mp a.2] using hr
        rw [Subgroup.coe_mul, map_mul, SemidirectProduct.mul_left, ha, map_one,
          MulAut.one_apply] }
  MonoidHom.toMulEquiv (toFVK n) fromFVK
    (by
      apply PresentedGroup.ext
      intro u
      have hinl : kureX u =
          fvbEquivPresentedSemidirect n (SemidirectProduct.inl (PresentedGroup.of u)) := by
        simp [fvbEquivPresentedSemidirect, fromPresentedSemidirect]
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toFVK_of]
      change (toPresentedSemidirect n (kureX u)).left = PresentedGroup.of u
      have hsymm : toPresentedSemidirect n =
          (fvbEquivPresentedSemidirect n).symm.toMonoidHom := rfl
      rw [hinl, DFunLike.congr_fun hsymm, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
        SemidirectProduct.left_inl])
    (by
      apply MonoidHom.ext
      intro w
      have hr : (toPresentedSemidirect n (w : FlatVirtualBraidGroup n)).right = 1 := by
        have h := DFunLike.congr_fun (rightHom_comp_toPresentedSemidirect n)
          (w : FlatVirtualBraidGroup n)
        simpa only [MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right,
          mem_FVK.mp w.2] using h
      have hinl : SemidirectProduct.inl (fromFVK w) =
          toPresentedSemidirect n (w : FlatVirtualBraidGroup n) :=
        SemidirectProduct.ext rfl hr.symm
      apply Subtype.ext
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have hl : (toFVK n (fromFVK w) : FlatVirtualBraidGroup n) =
          fromPresentedSemidirect n (SemidirectProduct.inl (fromFVK w)) := by
        simp [fromPresentedSemidirect]
      rw [hl, hinl]
      exact (fvbEquivPresentedSemidirect n).apply_symm_apply (w : FlatVirtualBraidGroup n))

@[simp, grind =]
theorem fvkPresentedEquiv_of {n : ℕ} (u : KurePair n) :
    fvkPresentedEquiv n (PresentedGroup.of u) = fvkGen u :=
  toFVK_of u

@[simp, grind =]
theorem fvkPresentedEquiv_symm_fvkGen {n : ℕ} (u : KurePair n) :
    (fvkPresentedEquiv n).symm (fvkGen u) = PresentedGroup.of u := by
  rw [← fvkPresentedEquiv_of, MulEquiv.symm_apply_apply]

/-- The kure generators `fvkGen u` (`u : KurePair n`) generate the flat virtual kure braid group
`FVK n`. -/
theorem closure_range_fvkGen (n : ℕ) :
    Subgroup.closure (Set.range (fvkGen (n := n))) = ⊤ := by
  have hfn : (fvkGen (n := n)) = fvkPresentedEquiv n ∘ PresentedGroup.of :=
    funext fun u ↦ (fvkPresentedEquiv_of u).symm
  rw [hfn, Set.range_comp, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure,
    PresentedGroup.closure_range_of, Subgroup.map_top]
  exact MonoidHom.range_eq_top.2 (fvkPresentedEquiv n).surjective

/-- As a subgroup of `FlatVirtualBraidGroup n`, `FVK n` is the subgroup generated by all kure braid
generators `kureX u` (`u : KurePair n`). -/
theorem FVK_eq_closure_range_kureX (n : ℕ) :
    FVK n = Subgroup.closure (Set.range (kureX (n := n))) := by
  have hval : Set.range (kureX (n := n)) = (FVK n).subtype '' Set.range (fvkGen (n := n)) := by
    rw [← Set.range_comp]
    rfl
  rw [hval, ← MonoidHom.map_closure, closure_range_fvkGen, Subgroup.map_top,
    Subgroup.range_subtype]

/-- Data-level group presentation `Group.Presentation (FVK n) (KurePair n)` of the flat virtual
kure braid group $FVK_n$ with generator family `fvkGen` and relator set `fvkRelSet n`. -/
noncomputable def fvkPresentation (n : ℕ) : Group.Presentation (FVK n) (KurePair n) where
  val := fvkGen
  closure_eq_top := closure_range_fvkGen n
  rel := fvkRelSet n
  lift_ker_eq_normalClosure := by
    have hlift : FreeGroup.lift (fvkGen (n := n)) =
        (fvkPresentedEquiv n).toMonoidHom.comp (PresentedGroup.mk (fvkRelSet n)) :=
      FreeGroup.ext_hom _ _ fun u ↦ by
        rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        exact (fvkPresentedEquiv_of u).symm
    ext x
    rw [MonoidHom.mem_ker]
    change FreeGroup.lift (fvkGen (n := n)) x = 1 ↔ _
    rw [hlift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      map_eq_one_iff _ (fvkPresentedEquiv n).injective, PresentedGroup.mk_eq_one_iff]

@[simp]
theorem fvkPresentation_val {n : ℕ} : (fvkPresentation n).val = fvkGen (n := n) :=
  (rfl)

@[simp]
theorem fvkPresentation_rel {n : ℕ} : (fvkPresentation n).rel = fvkRelSet n :=
  (rfl)

end Presentation

/-! ### 3. Coxeter Matrix and Coxeter Group Structure of `FVK_n` -/

section CoxeterStructure

/-- Coxeter matrix of the flat virtual kure braid group $FVK_n$ indexed by `KurePair n`:
diagonal entries `1`, disjoint four-index entries `2`, chained three-index entries
($(i, k)$ and $(k, j)$ with $i \ne j$) equal to `3`, and all remaining off-diagonal entries `0`
(representing $\infty$, i.e., no relation). -/
def fvkCoxeterMatrix (n : ℕ) : CoxeterMatrix (KurePair n) where
  M := Matrix.of fun u v : KurePair n ↦
    if u = v then 1
    else if u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2 then 2
    else if (u.1.2 = v.1.1 ∧ u.1.1 ≠ v.1.2) ∨ (v.1.2 = u.1.1 ∧ v.1.1 ≠ u.1.2) then 3
    else 0
  isSymm := by
    ext u v
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have heq : (v = u) ↔ (u = v) := eq_comm
    have h2 : (v.1.1 ≠ u.1.1 ∧ v.1.1 ≠ u.1.2 ∧ v.1.2 ≠ u.1.1 ∧ v.1.2 ≠ u.1.2) ↔
        (u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2) := by
      simp only [ne_comm]; tauto
    have h3 : ((v.1.2 = u.1.1 ∧ v.1.1 ≠ u.1.2) ∨ (u.1.2 = v.1.1 ∧ u.1.1 ≠ v.1.2)) ↔
        ((u.1.2 = v.1.1 ∧ u.1.1 ≠ v.1.2) ∨ (v.1.2 = u.1.1 ∧ v.1.1 ≠ u.1.2)) := or_comm
    simp only [heq, h2, h3]
  diagonal u := by simp
  off_diagonal u v huv := by
    simp only [Matrix.of_apply, huv, ↓reduceIte]
    split_ifs <;> decide

/-- Explicit entry formula for `fvkCoxeterMatrix n`. -/
theorem fvkCoxeterMatrix_apply {n : ℕ} (u v : KurePair n) :
    fvkCoxeterMatrix n u v =
      if u = v then 1
      else if u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2 then 2
      else if (u.1.2 = v.1.1 ∧ u.1.1 ≠ v.1.2) ∨ (v.1.2 = u.1.1 ∧ v.1.1 ≠ u.1.2) then 3
      else 0 :=
  (rfl)

/-- Entry `2` of `fvkCoxeterMatrix n` on disjoint ordered pairs of strands. -/
theorem fvkCoxeterMatrix_eq_two {n : ℕ} {u v : KurePair n}
    (h11 : u.1.1 ≠ v.1.1) (h12 : u.1.1 ≠ v.1.2) (h21 : u.1.2 ≠ v.1.1) (h22 : u.1.2 ≠ v.1.2) :
    fvkCoxeterMatrix n u v = 2 := by
  have huv : u ≠ v := fun h ↦ h11 (congrArg (fun x : KurePair n ↦ x.1.1) h)
  rw [fvkCoxeterMatrix_apply, ite_eq_right huv, ite_eq_left ⟨h11, h12, h21, h22⟩]

/-- Entry `3` of `fvkCoxeterMatrix n` on chained ordered pairs `(i, k)` and `(k, j)` (`i ≠ j`). -/
theorem fvkCoxeterMatrix_eq_three {n : ℕ} {u v : KurePair n}
    (h : (u.1.2 = v.1.1 ∧ u.1.1 ≠ v.1.2) ∨ (v.1.2 = u.1.1 ∧ v.1.1 ≠ u.1.2)) :
    fvkCoxeterMatrix n u v = 3 := by
  have huv : u ≠ v := by
    rintro rfl
    rcases h with ⟨heq, _⟩ | ⟨heq, _⟩ <;> exact u.2 heq.symm
  have hnot2 : ¬ (u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2) := by
    rintro ⟨_, _, h21, _⟩
    rcases h with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact h21 heq
    · exact absurd heq.symm ‹u.1.1 ≠ v.1.2›
  rw [fvkCoxeterMatrix_apply, ite_eq_right huv, ite_eq_right hnot2, ite_eq_left h]

/-- Entry `0` (representing $\infty$) of `fvkCoxeterMatrix n` on opposite pairs `(i, j)` and
`(j, i)`. -/
@[simp, grind =]
theorem fvkCoxeterMatrix_swap {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    fvkCoxeterMatrix n ⟨(i, j), hij⟩ ⟨(j, i), hij.symm⟩ = 0 := by
  have huv : (⟨(i, j), hij⟩ : KurePair n) ≠ ⟨(j, i), hij.symm⟩ :=
    fun h ↦ hij (congrArg (fun x : KurePair n ↦ x.1.1) h)
  rw [fvkCoxeterMatrix_apply, ite_eq_right huv]
  simp

/-- The Coxeter relator set of `fvkCoxeterMatrix n` and `fvkRelSet n` have the exact same normal
closure in `FreeGroup (KurePair n)`. -/
theorem normalClosure_relationsSet_fvkCoxeterMatrix (n : ℕ) :
    Subgroup.normalClosure (fvkCoxeterMatrix n).relationsSet =
      Subgroup.normalClosure (fvkRelSet n) := by
  refine le_antisymm ?_ ?_
  · refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
    rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    rcases hr with ⟨⟨u, v⟩, rfl⟩
    change (PresentedGroup.of (rels := fvkRelSet n) u * PresentedGroup.of v) ^
      fvkCoxeterMatrix n u v = 1
    rw [fvkCoxeterMatrix_apply]
    by_cases huv : u = v
    · subst huv
      simp [fvkPresented_of_mul_self]
    rw [ite_eq_right huv]
    by_cases h2 : u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2
    · rw [ite_eq_left h2, sq, mul_assoc, ← mul_assoc (PresentedGroup.of v),
        ← fvkPresented_of_comm h2.1 h2.2.1 h2.2.2.1 h2.2.2.2, mul_assoc,
        fvkPresented_of_mul_self, mul_one, fvkPresented_of_mul_self]
    rw [ite_eq_right h2]
    by_cases h3 : (u.1.2 = v.1.1 ∧ u.1.1 ≠ v.1.2) ∨ (v.1.2 = u.1.1 ∧ v.1.1 ≠ u.1.2)
    · rw [ite_eq_left h3]
      rcases h3 with ⟨hmid, hij⟩ | ⟨hmid, hji⟩
      · have hu : u = ⟨(u.1.1, u.1.2), u.2⟩ := rfl
        have hv : v = ⟨(u.1.2, v.1.2), hmid.symm ▸ v.2⟩ :=
          Subtype.ext (Prod.ext hmid.symm rfl)
        have hbr := fvkPresented_of_braid u.2 (hmid.symm ▸ v.2) hij
        rw [← hu, ← hv] at hbr
        calc (PresentedGroup.of (rels := fvkRelSet n) u * PresentedGroup.of v) ^ 3
            = (PresentedGroup.of u * PresentedGroup.of v * PresentedGroup.of u) *
                (PresentedGroup.of v * PresentedGroup.of u * PresentedGroup.of v) := by
              simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = (PresentedGroup.of u * PresentedGroup.of v * PresentedGroup.of u) *
                (PresentedGroup.of u * PresentedGroup.of v * PresentedGroup.of u) := by
              rw [hbr]
          _ = 1 := by
              simp only [mul_assoc, ← mul_assoc (PresentedGroup.of u) (PresentedGroup.of u),
                fvkPresented_of_mul_self, one_mul,
                ← mul_assoc (PresentedGroup.of v) (PresentedGroup.of v)]
      · have hv : v = ⟨(v.1.1, v.1.2), v.2⟩ := rfl
        have hu : u = ⟨(v.1.2, u.1.2), hmid.symm ▸ u.2⟩ :=
          Subtype.ext (Prod.ext hmid.symm rfl)
        have hbr := fvkPresented_of_braid v.2 (hmid.symm ▸ u.2) hji
        rw [← hv, ← hu] at hbr
        calc (PresentedGroup.of (rels := fvkRelSet n) u * PresentedGroup.of v) ^ 3
            = (PresentedGroup.of u * PresentedGroup.of v * PresentedGroup.of u) *
                (PresentedGroup.of v * PresentedGroup.of u * PresentedGroup.of v) := by
              simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = (PresentedGroup.of v * PresentedGroup.of u * PresentedGroup.of v) *
                (PresentedGroup.of v * PresentedGroup.of u * PresentedGroup.of v) := by
              rw [← hbr]
          _ = 1 := by
              simp only [mul_assoc, ← mul_assoc (PresentedGroup.of v) (PresentedGroup.of v),
                fvkPresented_of_mul_self, one_mul,
                ← mul_assoc (PresentedGroup.of u) (PresentedGroup.of u)]
    · rw [ite_eq_right h3, pow_zero]
  · refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
    rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    let cs := (fvkCoxeterMatrix n).toCoxeterSystem
    rw [mem_fvkRelSet_iff] at hr
    rcases hr with ⟨u, rfl⟩ | ⟨u, v, h11, h12, h21, h22, rfl⟩ | ⟨i, j, k, hik, hkj, hij, rfl⟩
    · simp only [map_pow]
      change cs.simple u ^ 2 = 1
      exact cs.simple_sq u
    · simp only [map_mul, map_inv]
      change cs.simple u * cs.simple v * (cs.simple v * cs.simple u)⁻¹ = 1
      have hm : fvkCoxeterMatrix n u v = 2 := fvkCoxeterMatrix_eq_two h11 h12 h21 h22
      calc cs.simple u * cs.simple v * (cs.simple v * cs.simple u)⁻¹
          = (cs.simple u * cs.simple v) ^ fvkCoxeterMatrix n u v := by
            rw [hm, mul_inv_rev, cs.inv_simple, cs.inv_simple, sq, mul_assoc]
        _ = 1 := cs.simple_mul_simple_pow u v
    · simp only [map_mul, map_inv]
      let u : KurePair n := ⟨(i, k), hik⟩
      let v : KurePair n := ⟨(k, j), hkj⟩
      change cs.simple u * cs.simple v * cs.simple u *
        (cs.simple v * cs.simple u * cs.simple v)⁻¹ = 1
      have hm : fvkCoxeterMatrix n u v = 3 := fvkCoxeterMatrix_eq_three (Or.inl ⟨rfl, hij⟩)
      calc cs.simple u * cs.simple v * cs.simple u *
            (cs.simple v * cs.simple u * cs.simple v)⁻¹
          = (cs.simple u * cs.simple v) ^ fvkCoxeterMatrix n u v := by
            rw [hm, mul_inv_rev, mul_inv_rev, cs.inv_simple, cs.inv_simple]
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = 1 := cs.simple_mul_simple_pow u v

/-- Group isomorphism `(fvkCoxeterMatrix n).Group ≃* FVKPresented n` identifying the Coxeter group
of `fvkCoxeterMatrix n` with `FVKPresented n`. -/
def fvkCoxeterGroupEquivPresented (n : ℕ) : (fvkCoxeterMatrix n).Group ≃* FVKPresented n :=
  QuotientGroup.quotientMulEquivOfEq (normalClosure_relationsSet_fvkCoxeterMatrix n)

@[simp, grind =]
theorem fvkCoxeterGroupEquivPresented_simple {n : ℕ} (u : KurePair n) :
    fvkCoxeterGroupEquivPresented n ((fvkCoxeterMatrix n).simple u) = PresentedGroup.of u :=
  (rfl)

@[simp, grind =]
theorem fvkCoxeterGroupEquivPresented_symm_of {n : ℕ} (u : KurePair n) :
    (fvkCoxeterGroupEquivPresented n).symm (PresentedGroup.of u) = (fvkCoxeterMatrix n).simple u :=
  (rfl)

/-- Canonical Coxeter system on the flat virtual kure braid group `FVK n` with Coxeter matrix
`fvkCoxeterMatrix n` and simple reflections `simple u = fvkGen u`. -/
noncomputable def fvkCoxeterSystem (n : ℕ) : CoxeterSystem (fvkCoxeterMatrix n) (FVK n) :=
  ⟨((fvkCoxeterGroupEquivPresented n).trans (fvkPresentedEquiv n)).symm⟩

@[simp, grind =]
theorem fvkCoxeterSystem_simple {n : ℕ} (u : KurePair n) :
    (fvkCoxeterSystem n).simple u = fvkGen u :=
  fvkPresentedEquiv_of u

/-- Disjoint Coxeter relation $(x_{i,j} x_{k,l})^2 = 1$ in `FVK n` when all four strand indices are
pairwise distinct. -/
theorem fvkGen_mul_fvkGen_sq_eq_one {n : ℕ} {u v : KurePair n}
    (h11 : u.1.1 ≠ v.1.1) (h12 : u.1.1 ≠ v.1.2) (h21 : u.1.2 ≠ v.1.1) (h22 : u.1.2 ≠ v.1.2) :
    (fvkGen u * fvkGen v) ^ 2 = 1 := by
  have hm := fvkCoxeterMatrix_eq_two h11 h12 h21 h22
  simpa only [fvkCoxeterSystem_simple, hm] using
    (fvkCoxeterSystem n).simple_mul_simple_pow u v

/-- Disjoint Coxeter relation $(x_{i,j} x_{k,l})^2 = 1$ in `FlatVirtualBraidGroup n` when all four
strand indices are pairwise distinct. -/
theorem kureX_mul_kureX_sq_eq_one {n : ℕ} {u v : KurePair n}
    (h11 : u.1.1 ≠ v.1.1) (h12 : u.1.1 ≠ v.1.2) (h21 : u.1.2 ≠ v.1.1) (h22 : u.1.2 ≠ v.1.2) :
    (kureX u * kureX v) ^ 2 = 1 :=
  congrArg Subtype.val (fvkGen_mul_fvkGen_sq_eq_one h11 h12 h21 h22)

/-- Chained Coxeter relation $(x_{i,k} x_{k,j})^3 = 1$ in `FVK n` for pairwise distinct strand
indices `i`, `j`, `k`. -/
theorem fvkGen_mul_fvkGen_cube_eq_one {n : ℕ} {i j k : Fin n}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    (fvkGen ⟨(i, k), hik⟩ * fvkGen ⟨(k, j), hkj⟩) ^ 3 = 1 := by
  let u : KurePair n := ⟨(i, k), hik⟩
  let v : KurePair n := ⟨(k, j), hkj⟩
  have hm : fvkCoxeterMatrix n u v = 3 := fvkCoxeterMatrix_eq_three (Or.inl ⟨rfl, hij⟩)
  simpa only [fvkCoxeterSystem_simple, hm] using
    (fvkCoxeterSystem n).simple_mul_simple_pow u v

/-- Chained Coxeter relation $(x_{i,k} x_{k,j})^3 = 1$ in `FlatVirtualBraidGroup n` for pairwise
distinct strand indices `i`, `j`, `k`. -/
theorem kureX_mul_kureX_cube_eq_one {n : ℕ} {i j k : Fin n}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    (kureX ⟨(i, k), hik⟩ * kureX ⟨(k, j), hkj⟩) ^ 3 = 1 :=
  congrArg Subtype.val (fvkGen_mul_fvkGen_cube_eq_one hik hkj hij)

/-- Coxeter group instance on the flat virtual kure braid group $FVK_n$ for every $n$. -/
instance instIsCoxeterGroupFVK (n : ℕ) : IsCoxeterGroup (FVK n) :=
  ⟨KurePair n, fvkCoxeterMatrix n, ⟨fvkCoxeterSystem n⟩⟩

/-- The flat virtual kure braid group $FVK_n$ is a Coxeter group for every $n$. -/
theorem isCoxeterGroup_FVK (n : ℕ) : IsCoxeterGroup (FVK n) :=
  instIsCoxeterGroupFVK n

/-- All $n(n-1)$ kure generators `fvkGen u` (`u : KurePair n`) are pairwise distinct in `FVK n`. -/
theorem fvkGen_injective (n : ℕ) : Function.Injective (fvkGen (n := n)) := by
  have h : (fvkGen (n := n)) = (fvkCoxeterSystem n).simple :=
    funext fun u ↦ (fvkCoxeterSystem_simple u).symm
  rw [h]
  exact (fvkCoxeterSystem n).simple_injective

/-- All $n(n-1)$ kure generators `kureX u` (`u : KurePair n`) are pairwise distinct in
`FlatVirtualBraidGroup n`. -/
theorem kureX_injective (n : ℕ) : Function.Injective (kureX (n := n)) :=
  Subtype.val_injective.comp (fvkGen_injective n)

/-- The order of the product `fvkGen u * fvkGen v` in `FVK n` equals `fvkCoxeterMatrix n u v`
(where `0` denotes infinite order). -/
theorem orderOf_fvkGen_mul_fvkGen {n : ℕ} (u v : KurePair n) :
    orderOf (fvkGen u * fvkGen v) = fvkCoxeterMatrix n u v := by
  rw [← fvkCoxeterSystem_simple, ← fvkCoxeterSystem_simple]
  exact (fvkCoxeterSystem n).orderOf_simple_mul_simple u v

/-- The order of the product `kureX u * kureX v` in `FlatVirtualBraidGroup n` equals
`fvkCoxeterMatrix n u v` (where `0` denotes infinite order). -/
theorem orderOf_kureX_mul_kureX {n : ℕ} (u v : KurePair n) :
    orderOf (kureX u * kureX v) = fvkCoxeterMatrix n u v := by
  rw [← coe_fvkGen, ← coe_fvkGen, ← Subgroup.coe_mul, Subgroup.orderOf_coe,
    orderOf_fvkGen_mul_fvkGen]

/-- Every pure-and-kure generator $t_{i,j} = \lambda_{i,j}^2$ ($i < j$) has infinite order in
`FlatVirtualBraidGroup n`. -/
theorem orderOf_tElem {n : ℕ} (i j : Fin n) (hij : i < j) :
    orderOf (tElem i j hij) = 0 := by
  rw [tElem_eq_kureX_mul_kureX, orderOf_kureX_mul_kureX, fvkCoxeterMatrix_swap]

end CoxeterStructure

end Papers.arxiv_2306_11239
