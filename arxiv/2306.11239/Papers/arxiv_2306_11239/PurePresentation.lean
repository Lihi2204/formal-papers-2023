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

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.GroupTheory.Presentation
public import Mathlib.GroupTheory.PresentedGroup
public import Papers.arxiv_2306_11239.SemidirectDecompositions

import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Presentation of $FVP_n$, Cyclic Structure for $n = 2$, and Normal Closure of $G_n$

This module formalizes the presentation of the flat virtual pure braid group $FVP_n$ on the
generators $\lambda_{i,j}$ ($1 \le i < j \le n$), the infinite cyclic structure of $FVP_2$ and
$X_2$, and the identification of $X_n$ as the normal closure of $G_n$ in $FVP_n$, in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2306_11239.fvpPresentedEquiv`, `Papers.arxiv_2306_11239.fvpPresentation`:
  presentation of $FVP_n$ on $\lambda_{i,j}$, explicit group isomorphism
  `FVPPresented n ≃* FVP n`, and `Group.Presentation (FVP n) (PurePair n)`.
- `Papers.arxiv_2306_11239.fvpTwoEquivInt`, `Papers.arxiv_2306_11239.xTwoEquivInt`,
  `Papers.arxiv_2306_11239.XSubgroup_two_eq_zpowers`: cyclic structure of $FVP_2 \cong \mathbb{Z}$
  and $X_2 = \langle t_{0,1} \rangle \cong \mathbb{Z}$.
- `Papers.arxiv_2306_11239.normalClosure_GSubgroup_eq_subgroupOf_XSubgroup`,
  `Papers.arxiv_2306_11239.map_normalClosure_GSubgroup_eq_XSubgroup`: normal closure of $G_n$ in
  $FVP_n$ coincides with $X_n$.

## Source correspondence

- `main.tex` (`arXiv:2306.11239`):
  - Section 3: `mem_fvpRelSet_iff`, `fvpPresentedEquiv`,
    `fvpPresentation`.
  - Section 3: `normalClosure_GSubgroup_eq_subgroupOf_XSubgroup`,
    `map_normalClosure_GSubgroup_eq_XSubgroup`.
  - Section 3 (`\label{theorem2.5}` rank-2 structure): `fvpTwoEquivInt`, `XSubgroup_two_eq_zpowers`,
    `xTwoEquivInt`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open PaperLib.Braid
open PaperLib.Braid.FlatVirtualBraidGroup
open TauCeti.BraidGroup

namespace Papers.arxiv_2306_11239

/-! ### 1. Presentation of $FVP_n$ on $\lambda_{i,j}$ -/

section FVPPresentation

/-- Membership characterization for `fvpRelSet n`. -/
theorem mem_fvpRelSet_iff {n : ℕ} {r : FreeGroup (PurePair n)} :
    r ∈ fvpRelSet n ↔
      (∃ u v : PurePair n,
        u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2 ∧
        r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹) ∨
      (∃ (k i j : Fin n) (hki : k < i) (hij : i < j),
        r = FreeGroup.of ⟨(k, i), hki⟩ * FreeGroup.of ⟨(k, j), hki.trans hij⟩ *
              FreeGroup.of ⟨(i, j), hij⟩ *
            (FreeGroup.of ⟨(i, j), hij⟩ * FreeGroup.of ⟨(k, j), hki.trans hij⟩ *
              FreeGroup.of ⟨(k, i), hki⟩)⁻¹) := by
  rw [fvpRelSet_def]; rfl

/-- Distant generators in `FVPPresented n` with four distinct strand indices commute. -/
theorem fvpPresented_comm {n : ℕ} (u v : PurePair n)
    (h11 : u.1.1 ≠ v.1.1) (h12 : u.1.1 ≠ v.1.2) (h21 : u.1.2 ≠ v.1.1) (h22 : u.1.2 ≠ v.1.2) :
    (PresentedGroup.of u : FVPPresented n) * PresentedGroup.of v =
      PresentedGroup.of v * PresentedGroup.of u :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (mem_fvpRelSet_iff.mpr (Or.inl ⟨u, v, h11, h12, h21, h22, rfl⟩))

/-- Ordered triples `k < i < j` satisfy the triangle relation in `FVPPresented n`. -/
theorem fvpPresented_triangle {n : ℕ} (k i j : Fin n) (hki : k < i) (hij : i < j) :
    (PresentedGroup.of ⟨(k, i), hki⟩ : FVPPresented n) *
        PresentedGroup.of ⟨(k, j), hki.trans hij⟩ * PresentedGroup.of ⟨(i, j), hij⟩ =
      PresentedGroup.of ⟨(i, j), hij⟩ *
        PresentedGroup.of ⟨(k, j), hki.trans hij⟩ * PresentedGroup.of ⟨(k, i), hki⟩ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (mem_fvpRelSet_iff.mpr (Or.inr ⟨k, i, j, hki, hij, rfl⟩))

/-- Signed pure generator in `FVPPresented n` associated to an ordered pair of distinct strands:
`of (i, j)` when `i < j`, and `(of (j, i))⁻¹` when `j < i`. -/
def signedGen {n : ℕ} {i j : Fin n} (h : i ≠ j) : FVPPresented n :=
  if hij : i < j then PresentedGroup.of ⟨(i, j), hij⟩
  else (PresentedGroup.of ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) h.symm⟩)⁻¹

theorem signedGen_congr {n : ℕ} {i j : Fin n} (h₁ h₂ : i ≠ j) :
    signedGen h₁ = signedGen h₂ := (rfl)

@[simp]
theorem signedGen_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    signedGen hij.ne = (PresentedGroup.of ⟨(i, j), hij⟩ : FVPPresented n) := by
  unfold signedGen
  split_ifs
  rfl

@[simp]
theorem signedGen_of_gt {n : ℕ} {i j : Fin n} (hji : j < i) :
    signedGen hji.ne' = (PresentedGroup.of ⟨(j, i), hji⟩ : FVPPresented n)⁻¹ := by
  unfold signedGen
  split_ifs with h
  · exact absurd (h.trans hji) (lt_irrefl _)
  · rfl

@[simp]
theorem signedGen_inv {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (signedGen h)⁻¹ = signedGen h.symm := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [signedGen_of_lt hij, signedGen_of_gt hij]
  · exact absurd rfl h
  · rw [signedGen_of_gt hji, signedGen_of_lt hji, inv_inv]

/-- Signed pure generators on disjoint strand pairs commute in `FVPPresented n`. -/
theorem signedGen_comm {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    signedGen hab * signedGen hcd = signedGen hcd * signedGen hab := by
  rcases lt_trichotomy a b with hab' | rfl | hba'
  · rcases lt_trichotomy c d with hcd' | rfl | hdc'
    · rw [signedGen_of_lt hab', signedGen_of_lt hcd']
      exact fvpPresented_comm ⟨(a, b), hab'⟩ ⟨(c, d), hcd'⟩ hac had hbc hbd
    · exact absurd rfl hcd
    · rw [signedGen_of_lt hab', signedGen_of_gt hdc']
      exact (Commute.inv_right
        (fvpPresented_comm ⟨(a, b), hab'⟩ ⟨(d, c), hdc'⟩ had hac hbd hbc)).eq
  · exact absurd rfl hab
  · rcases lt_trichotomy c d with hcd' | rfl | hdc'
    · rw [signedGen_of_gt hba', signedGen_of_lt hcd']
      exact (Commute.inv_left
        (fvpPresented_comm ⟨(b, a), hba'⟩ ⟨(c, d), hcd'⟩ hbc hbd hac had)).eq
    · exact absurd rfl hcd
    · rw [signedGen_of_gt hba', signedGen_of_gt hdc']
      exact (Commute.inv_inv
        (fvpPresented_comm ⟨(b, a), hba'⟩ ⟨(d, c), hdc'⟩ hbd hbc had hac)).eq

/-- Signed pure generators satisfy the triangle relation for every triple of pairwise distinct
strands `a, b, c`. -/
theorem signedGen_triangle {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    signedGen hab * signedGen hac * signedGen hbc =
      signedGen hbc * signedGen hac * signedGen hab := by
  rcases lt_trichotomy a b with hab' | rfl | hba'
  · rcases lt_trichotomy b c with hbc' | rfl | hcb'
    · rw [signedGen_of_lt hab', signedGen_of_lt (hab'.trans hbc'), signedGen_of_lt hbc']
      exact fvpPresented_triangle a b c hab' hbc'
    · exact absurd rfl hbc
    · rcases lt_trichotomy a c with hac' | rfl | hca'
      · rw [signedGen_of_lt hab', signedGen_of_lt hac', signedGen_of_gt hcb']
        have h := fvpPresented_triangle a c b hac' hcb'
        calc _ = (PresentedGroup.of ⟨(c, b), hcb'⟩)⁻¹ *
            (PresentedGroup.of ⟨(c, b), hcb'⟩ * PresentedGroup.of ⟨(a, b), hac'.trans hcb'⟩ *
              PresentedGroup.of ⟨(a, c), hac'⟩) *
            (PresentedGroup.of ⟨(c, b), hcb'⟩)⁻¹ := by group
          _ = _ := by rw [← h]; group
      · exact absurd rfl hac
      · rw [signedGen_of_lt hab', signedGen_of_gt hca', signedGen_of_gt hcb']
        have h := fvpPresented_triangle c a b hca' hab'
        calc _ = (PresentedGroup.of ⟨(c, b), hca'.trans hab'⟩)⁻¹ *
            ((PresentedGroup.of ⟨(c, a), hca'⟩)⁻¹ *
              (PresentedGroup.of ⟨(c, a), hca'⟩ * PresentedGroup.of ⟨(c, b), hca'.trans hab'⟩ *
                PresentedGroup.of ⟨(a, b), hab'⟩)) *
            (PresentedGroup.of ⟨(c, a), hca'⟩)⁻¹ *
            (PresentedGroup.of ⟨(c, b), hca'.trans hab'⟩)⁻¹ := by group
          _ = _ := by rw [h]; group
  · exact absurd rfl hab
  · rcases lt_trichotomy a c with hac' | rfl | hca'
    · rw [signedGen_of_gt hba', signedGen_of_lt hac', signedGen_of_lt (hba'.trans hac')]
      have h := fvpPresented_triangle b a c hba' hac'
      calc _ = (PresentedGroup.of ⟨(b, a), hba'⟩)⁻¹ *
          (PresentedGroup.of ⟨(a, c), hac'⟩ * PresentedGroup.of ⟨(b, c), hba'.trans hac'⟩ *
            PresentedGroup.of ⟨(b, a), hba'⟩) *
          (PresentedGroup.of ⟨(b, a), hba'⟩)⁻¹ := by group
        _ = _ := by rw [← h]; group
    · exact absurd rfl hac
    · rcases lt_trichotomy b c with hbc' | rfl | hcb'
      · rw [signedGen_of_gt hba', signedGen_of_gt hca', signedGen_of_lt hbc']
        have h := fvpPresented_triangle b c a hbc' hca'
        calc _ = (PresentedGroup.of ⟨(b, a), hbc'.trans hca'⟩)⁻¹ *
            (PresentedGroup.of ⟨(c, a), hca'⟩)⁻¹ *
            (PresentedGroup.of ⟨(b, c), hbc'⟩ * PresentedGroup.of ⟨(b, a), hbc'.trans hca'⟩ *
              PresentedGroup.of ⟨(c, a), hca'⟩) *
            (PresentedGroup.of ⟨(c, a), hca'⟩)⁻¹ *
            (PresentedGroup.of ⟨(b, a), hbc'.trans hca'⟩)⁻¹ := by group
          _ = _ := by rw [h]; group
      · exact absurd rfl hbc
      · rw [signedGen_of_gt hba', signedGen_of_gt (hcb'.trans hba'), signedGen_of_gt hcb']
        have h := fvpPresented_triangle c b a hcb' hba'
        calc _ = (PresentedGroup.of ⟨(c, b), hcb'⟩ *
            PresentedGroup.of ⟨(c, a), hcb'.trans hba'⟩ *
            PresentedGroup.of ⟨(b, a), hba'⟩)⁻¹ := by group
          _ = _ := by rw [h]; group

/-- Endomorphism of `FVPPresented n` induced by a strand permutation `π : Equiv.Perm (Fin n)`,
mapping `of (i, j)` to `signedGen (π.injective.ne hij.ne)`. -/
def fvpPermHom {n : ℕ} (π : Equiv.Perm (Fin n)) : FVPPresented n →* FVPPresented n :=
  PresentedGroup.toGroup (f := fun u : PurePair n ↦ signedGen (π.injective.ne u.2.ne)) <| by
    intro r hr
    rcases mem_fvpRelSet_iff.mp hr with
      (⟨u, v, h11, h12, h21, h22, rfl⟩ | ⟨k, i, j, hki, hij, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact mul_inv_eq_one.mpr (signedGen_comm _ _
        (π.injective.ne h11) (π.injective.ne h12) (π.injective.ne h21) (π.injective.ne h22))
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact mul_inv_eq_one.mpr (signedGen_triangle
        (π.injective.ne hki.ne) (π.injective.ne (hki.trans hij).ne) (π.injective.ne hij.ne))

@[simp]
theorem fvpPermHom_of {n : ℕ} (π : Equiv.Perm (Fin n)) (u : PurePair n) :
    fvpPermHom π (PresentedGroup.of u) = signedGen (π.injective.ne u.2.ne) :=
  PresentedGroup.toGroup.of _

@[simp]
theorem fvpPermHom_signedGen {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : i ≠ j) :
    fvpPermHom π (signedGen h) = signedGen (π.injective.ne h) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [signedGen_of_lt hij, fvpPermHom_of]
  · exact absurd rfl h
  · rw [signedGen_of_gt hji, map_inv, fvpPermHom_of, signedGen_inv]

@[simp]
theorem fvpPermHom_one (n : ℕ) : fvpPermHom (1 : Equiv.Perm (Fin n)) = MonoidHom.id _ := by
  ext ⟨⟨i, j⟩, hij⟩; simp [signedGen_of_lt hij]

theorem fvpPermHom_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    fvpPermHom (π₁ * π₂) = (fvpPermHom π₁).comp (fvpPermHom π₂) := by
  ext u; simp

/-- Group action homomorphism `Equiv.Perm (Fin n) →* MulAut (FVPPresented n)` permuting the strand
indices of the signed pure generators. -/
def fvpPermAct (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (FVPPresented n) where
  toFun π :=
    { toFun := fvpPermHom π
      invFun := fvpPermHom π⁻¹
      left_inv := fun x ↦ by
        simpa [inv_mul_cancel] using (DFunLike.congr_fun (fvpPermHom_mul π⁻¹ π) x).symm
      right_inv := fun x ↦ by
        simpa [mul_inv_cancel] using (DFunLike.congr_fun (fvpPermHom_mul π π⁻¹) x).symm
      map_mul' := (fvpPermHom π).map_mul }
  map_one' := by ext x; exact DFunLike.congr_fun (fvpPermHom_one n) x
  map_mul' π₁ π₂ := by ext x; exact DFunLike.congr_fun (fvpPermHom_mul π₁ π₂) x

@[simp]
theorem fvpPermAct_apply_of {n : ℕ} (π : Equiv.Perm (Fin n)) (u : PurePair n) :
    fvpPermAct n π (PresentedGroup.of u) = signedGen (π.injective.ne u.2.ne) :=
  fvpPermHom_of π u

@[simp]
theorem fvpPermAct_apply_signedGen {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : i ≠ j) :
    fvpPermAct n π (signedGen h) = signedGen (π.injective.ne h) :=
  fvpPermHom_signedGen π h

/-- Signed pure flat virtual braid element in `FlatVirtualBraidGroup n` for distinct strands
`i ≠ j`: `lambda i j hij` if `i < j`, and `(lambda j i hji)⁻¹` if `j < i`. -/
def signedLambda {n : ℕ} {i j : Fin n} (h : i ≠ j) : FlatVirtualBraidGroup n :=
  if hij : i < j then lambda i j hij
  else (lambda j i (lt_of_le_of_ne (not_lt.mp hij) h.symm))⁻¹

@[simp]
theorem signedLambda_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    signedLambda hij.ne = lambda i j hij := by
  unfold signedLambda; split_ifs; rfl

@[simp]
theorem signedLambda_of_gt {n : ℕ} {i j : Fin n} (hji : j < i) :
    signedLambda hji.ne' = (lambda j i hji)⁻¹ := by
  unfold signedLambda; split_ifs with h
  · exact absurd (h.trans hji) (lt_irrefl _)
  · rfl

@[simp]
theorem signedLambda_inv {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (signedLambda h)⁻¹ = signedLambda h.symm := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [signedLambda_of_lt hij, signedLambda_of_gt hij]
  · exact absurd rfl h
  · rw [signedLambda_of_gt hji, signedLambda_of_lt hji, inv_inv]

private lemma lambda_congr {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (hi : i₁ = i₂) (hj : j₁ = j₂) : lambda i₁ j₁ h₁ = lambda i₂ j₂ h₂ := by
  subst hi hj; rfl

private lemma transposition_apply_eq_self {n : ℕ} (k : Fin (n - 1)) (x : Fin n)
    (h1 : x.1 ≠ k.1) (h2 : x.1 ≠ k.1 + 1) : transposition k x = x := by
  apply Fin.ext; rw [val_transposition_apply]; split_ifs <;> omega

private lemma transposition_apply_of_eq_left {n : ℕ} (k : Fin (n - 1)) (x : Fin n)
    (h : x.1 = k.1) : transposition k x = strandSucc k := by
  rw [Fin.ext (by simpa [val_strand] using h : x.1 = (strand k).1), transposition_apply_strand]

private lemma transposition_apply_of_eq_right {n : ℕ} (k : Fin (n - 1)) (x : Fin n)
    (h : x.1 = k.1 + 1) : transposition k x = strand k := by
  rw [Fin.ext (by simpa [val_strandSucc] using h : x.1 = (strandSucc k).1),
    transposition_apply_strandSucc]

private lemma rho_mul_lambda_mul_rho_of_gt {n : ℕ} (r : Fin (n - 1)) (i j : Fin n) (hij : i < j)
    (hj : j.1 < r.1) : rho r * lambda i j hij * rho r = lambda i j hij := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + 1 + d :=
    ⟨j.1 - i.1 - 1, by have := Fin.lt_def.mp hij; omega⟩
  induction d generalizing j with
  | zero =>
    have hadj : j.1 = i.1 + 1 := by omega
    rw [lambda_adjacent i j hij hadj]
    let ik : Fin (n - 1) := ⟨i.1, by have := j.2; omega⟩
    have hdist : r.1 + 1 < ik.1 ∨ ik.1 + 1 < r.1 := Or.inr (by simp [ik]; omega)
    calc rho r * (rho ik * FlatVirtualBraidGroup.sigma ik) * rho r
        = rho ik * (rho r * FlatVirtualBraidGroup.sigma ik) * rho r := by
          rw [← mul_assoc, rho_mul_rho_comm hdist]; group
      _ = rho ik * FlatVirtualBraidGroup.sigma ik * (rho r * rho r) := by
          rw [← sigma_mul_rho_comm hdist.symm]; group
      _ = rho ik * FlatVirtualBraidGroup.sigma ik := by rw [rho_mul_self, mul_one]
  | succ d ih =>
    have hstep : i.1 + 1 < j.1 := by omega
    let j' : Fin n := ⟨j.1 - 1, by omega⟩
    let r' : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
    have hij' : i < j' := Fin.lt_def.mpr (by simp [j']; omega)
    have hdist : r.1 + 1 < r'.1 ∨ r'.1 + 1 < r.1 := Or.inr (by simp [r']; omega)
    rw [lambda_step i j hij hstep]
    change rho r * (rho r' * lambda i j' hij' * rho r') * rho r = _
    calc rho r * (rho r' * lambda i j' hij' * rho r') * rho r
        = (rho r * rho r') * lambda i j' hij' * (rho r' * rho r) := by group
      _ = (rho r' * rho r) * lambda i j' hij' * (rho r * rho r') := by
          rw [rho_mul_rho_comm hdist, rho_mul_rho_comm hdist.symm]
      _ = rho r' * lambda i j' hij' * rho r' := by
          rw [show (rho r' * rho r) * lambda i j' hij' * (rho r * rho r') =
            rho r' * (rho r * lambda i j' hij' * rho r) * rho r' by group,
            ih j' hij' (by simp [j']; omega) (by simp [j']; omega)]

/-- Conjugating `lambda i j hij` by `rho k` in `FlatVirtualBraidGroup n` permutes the strand
indices `(i, j)` via `transposition k`. -/
theorem rho_mul_lambda_mul_rho {n : ℕ} (k : Fin (n - 1)) (i j : Fin n) (hij : i < j) :
    rho k * lambda i j hij * rho k =
      signedLambda ((transposition k).injective.ne hij.ne) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + 1 + d :=
    ⟨j.1 - i.1 - 1, by have := Fin.lt_def.mp hij; omega⟩
  induction d generalizing i j with
  | zero =>
    have hadj : j.1 = i.1 + 1 := by omega
    rw [lambda_adjacent i j hij hadj]
    let ik : Fin (n - 1) := ⟨i.1, by have := j.2; omega⟩
    have hi_eq : i = strand ik := Fin.ext (by simp [ik])
    have hj_eq : j = strandSucc ik := Fin.ext (by simp [ik, hadj])
    change rho k * (rho ik * FlatVirtualBraidGroup.sigma ik) * rho k = _
    by_cases hki : k.1 = i.1
    · have hkik : ik = k := Fin.ext hki.symm
      rw [hkik] at hi_eq hj_eq ⊢
      have hti : transposition k i = j := by rw [hi_eq, hj_eq, transposition_apply_strand]
      have htj : transposition k j = i := by rw [hi_eq, hj_eq, transposition_apply_strandSucc]
      have hgt : transposition k j < transposition k i := by rw [hti, htj]; exact hij
      rw [signedLambda_of_gt hgt, lambda_congr hgt hij htj hti, lambda_adjacent i j hij hadj]
      change rho k * (rho k * FlatVirtualBraidGroup.sigma k) * rho k =
        (rho ik * FlatVirtualBraidGroup.sigma ik)⁻¹
      rw [hkik, ← mul_assoc (rho k), rho_mul_self, one_mul, mul_inv_rev,
        FlatVirtualBraidGroup.sigma_inv, rho_inv]
    · by_cases hk_pred : k.1 + 1 = i.1
      · have hti : transposition k i = strand k := transposition_apply_of_eq_right k i hk_pred.symm
        have htj : transposition k j = j := transposition_apply_eq_self k j (by omega) (by omega)
        have hlt : transposition k i < transposition k j := by
          rw [Fin.lt_def, hti, htj, val_strand]; omega
        have hstep : (transposition k i).1 + 1 < (transposition k j).1 := by
          rw [hti, htj, val_strand]; omega
        rw [signedLambda_of_lt hlt, lambda_step _ _ hlt hstep]
        have hidx1 : (⟨(transposition k j).1 - 1, by omega⟩ : Fin (n - 1)) = ik :=
          Fin.ext (by simp [htj, ik, hadj])
        have hadj2 : (⟨(transposition k j).1 - 1, by omega⟩ : Fin n).1 =
            (transposition k i).1 + 1 := by simp [htj, hti, hadj, hk_pred]
        have hidx2 : (⟨(transposition k i).1, by omega⟩ : Fin (n - 1)) = k :=
          Fin.ext (by simp [hti])
        rw [lambda_adjacent _ _ _ hadj2, hidx1, hidx2]
        have hmix : FlatVirtualBraidGroup.sigma ik =
            rho k * rho ik * FlatVirtualBraidGroup.sigma k * rho ik * rho k := by
          calc FlatVirtualBraidGroup.sigma ik =
                (FlatVirtualBraidGroup.sigma ik * rho k * rho ik) * rho ik * rho k := by
                simp only [mul_assoc, rho_mul_self, mul_one]
            _ = rho k * rho ik * FlatVirtualBraidGroup.sigma k * rho ik * rho k := by
                rw [← mixed_rel hk_pred]
        calc rho k * (rho ik * FlatVirtualBraidGroup.sigma ik) * rho k
            = (rho k * rho ik * rho k) * rho ik * FlatVirtualBraidGroup.sigma k *
                rho ik * (rho k * rho k) := by
              rw [hmix]; group
          _ = rho ik * rho k * (rho ik * rho ik) * FlatVirtualBraidGroup.sigma k * rho ik := by
              rw [rho_braid (Or.inl hk_pred), rho_mul_self]; group
          _ = rho ik * (rho k * FlatVirtualBraidGroup.sigma k) * rho ik := by
              rw [rho_mul_self]; group
      · by_cases hk_succ : i.1 + 1 = k.1
        · have hti : transposition k i = i := transposition_apply_eq_self k i (by omega) (by omega)
          have htj : transposition k j = strandSucc k :=
            transposition_apply_of_eq_left k j (by omega)
          have hlt : transposition k i < transposition k j := by
            rw [Fin.lt_def, hti, htj, val_strandSucc]; omega
          have hstep : (transposition k i).1 + 1 < (transposition k j).1 := by
            rw [hti, htj, val_strandSucc]; omega
          rw [signedLambda_of_lt hlt, lambda_step _ _ hlt hstep]
          have hidx1 : (⟨(transposition k j).1 - 1, by omega⟩ : Fin (n - 1)) = k :=
            Fin.ext (by simp [htj])
          have hadj2 : (⟨(transposition k j).1 - 1, by omega⟩ : Fin n).1 =
              (transposition k i).1 + 1 := by simp [htj, hti, hk_succ]
          have hidx2 : (⟨(transposition k i).1, by omega⟩ : Fin (n - 1)) = ik :=
            Fin.ext (by simp [hti, ik])
          rw [lambda_adjacent _ _ _ hadj2, hidx1, hidx2]
        · have hdist : k.1 + 1 < ik.1 ∨ ik.1 + 1 < k.1 := by simp only [ik]; omega
          have hti : transposition k i = i := transposition_apply_eq_self k i (by omega) (by omega)
          have htj : transposition k j = j := transposition_apply_eq_self k j (by omega) (by omega)
          have hlt : transposition k i < transposition k j := by rw [hti, htj]; exact hij
          rw [signedLambda_of_lt hlt, lambda_congr hlt hij hti htj, lambda_adjacent i j hij hadj]
          calc rho k * (rho ik * FlatVirtualBraidGroup.sigma ik) * rho k
              = rho ik * (rho k * FlatVirtualBraidGroup.sigma ik) * rho k := by
                rw [← mul_assoc, rho_mul_rho_comm hdist]; group
            _ = rho ik * FlatVirtualBraidGroup.sigma ik * (rho k * rho k) := by
                rw [← sigma_mul_rho_comm hdist.symm]; group
            _ = rho ik * FlatVirtualBraidGroup.sigma ik := by rw [rho_mul_self, mul_one]
  | succ d ih =>
    have hstep : i.1 + 1 < j.1 := by omega
    let j' : Fin n := ⟨j.1 - 1, by omega⟩
    let r : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
    have hij' : i < j' := Fin.lt_def.mpr (by simp [j']; omega)
    have hd' : j'.1 = i.1 + 1 + d := by simp [j']; omega
    rw [lambda_step i j hij hstep]
    change rho k * (rho r * lambda i j' hij' * rho r) * rho k = _
    by_cases hkr : k.1 = r.1
    · have hkeq : r = k := Fin.ext hkr.symm
      rw [hkeq]
      have hti : transposition k i = i :=
        transposition_apply_eq_self k i (by simp only [r] at hkr; omega)
          (by simp only [r] at hkr; omega)
      have htj : transposition k j = j' := by
        rw [transposition_apply_of_eq_right k j (by simp only [r] at hkr; omega)]
        exact Fin.ext (by simp [j']; simp only [r] at hkr; omega)
      have hlt : transposition k i < transposition k j := by rw [hti, htj]; exact hij'
      rw [signedLambda_of_lt hlt, lambda_congr hlt hij' hti htj]
      calc rho k * (rho k * lambda i j' hij' * rho k) * rho k
          = (rho k * rho k) * lambda i j' hij' * (rho k * rho k) := by group
        _ = lambda i j' hij' := by simp only [rho_mul_self, one_mul, mul_one]
    · by_cases hk_adj : k.1 + 1 = r.1 ∨ r.1 + 1 = k.1
      · rcases hk_adj with hk_lt | hr_lt
        · by_cases hd0 : d = 0
          · subst hd0
            have hki : k.1 = i.1 := by simp only [r] at hk_lt; omega
            have hti : transposition k i = j' := by
              rw [transposition_apply_of_eq_left k i hki.symm]
              exact Fin.ext (by simp [j']; simp only [r] at hk_lt; omega)
            have htj : transposition k j = j :=
              transposition_apply_eq_self k j (by simp only [r] at hk_lt; omega)
                (by simp only [r] at hk_lt; omega)
            have hlt : transposition k i < transposition k j := by
              rw [Fin.lt_def, hti, htj]; simp [j']; omega
            have hadj_kj : (transposition k j).1 = (transposition k i).1 + 1 := by
              rw [hti, htj]; simp [j']; omega
            have hadj_ij' : j'.1 = i.1 + 1 := by simp [j']; omega
            have hidx_i : (⟨i.1, by omega⟩ : Fin (n - 1)) = k := Fin.ext hki.symm
            have hidx_ti : (⟨(transposition k i).1, by omega⟩ : Fin (n - 1)) = r :=
              Fin.ext (by simp [hti, j', r])
            rw [signedLambda_of_lt hlt, lambda_adjacent _ _ hlt hadj_kj,
              lambda_adjacent i j' hij' hadj_ij', hidx_i, hidx_ti]
            calc rho k * (rho r * (rho k * FlatVirtualBraidGroup.sigma k) * rho r) * rho k
                = (rho k * rho r * rho k) * FlatVirtualBraidGroup.sigma k * rho r * rho k := by
                  group
              _ = rho r * (rho k * rho r * FlatVirtualBraidGroup.sigma k) * rho r * rho k := by
                  rw [rho_braid (Or.inl hk_lt)]; group
              _ = rho r * FlatVirtualBraidGroup.sigma r * rho k * (rho r * rho r) * rho k := by
                  rw [mixed_rel hk_lt]; group
              _ = rho r * FlatVirtualBraidGroup.sigma r := by
                  simp only [rho_mul_self, mul_one, mul_assoc]
          · obtain ⟨d', rfl⟩ : ∃ d' : ℕ, d = d' + 1 := ⟨d - 1, by omega⟩
            let j'' : Fin n := ⟨j.1 - 2, by omega⟩
            have hij'' : i < j'' := Fin.lt_def.mpr (by simp [j'']; omega)
            have hstep' : i.1 + 1 < j'.1 := by simp [j']; omega
            have hti : transposition k i = i :=
              transposition_apply_eq_self k i (by simp only [r] at hk_lt; omega)
                (by simp only [r] at hk_lt; omega)
            have htj : transposition k j = j :=
              transposition_apply_eq_self k j (by simp only [r] at hk_lt; omega)
                (by simp only [r] at hk_lt; omega)
            have hlt : transposition k i < transposition k j := by rw [hti, htj]; exact hij
            have hidx_k : (⟨j'.1 - 1, by omega⟩ : Fin (n - 1)) = k :=
              Fin.ext (by simp [j', r] at hk_lt ⊢; omega)
            have hj''_eq : (⟨j'.1 - 1, by omega⟩ : Fin n) = j'' :=
              Fin.ext (by simp [j', j'']; omega)
            rw [signedLambda_of_lt hlt, lambda_congr hlt hij hti htj,
              lambda_step i j' hij' hstep', hidx_k, lambda_congr _ hij'' rfl hj''_eq]
            have hcomm : rho r * lambda i j'' hij'' * rho r = lambda i j'' hij'' :=
              rho_mul_lambda_mul_rho_of_gt r i j'' hij'' (by simp [j'', r]; omega)
            rw [lambda_step i j hij hstep]
            change _ = rho r * lambda i j' hij' * rho r
            rw [lambda_step i j' hij' hstep', hidx_k, lambda_congr _ hij'' rfl hj''_eq]
            calc rho k * (rho r * (rho k * lambda i j'' hij'' * rho k) * rho r) * rho k
                = (rho k * rho r * rho k) * lambda i j'' hij'' * (rho k * rho r * rho k) := by group
              _ = rho r * (rho k * (rho r * lambda i j'' hij'' * rho r) * rho k) * rho r := by
                  rw [rho_braid (Or.inl hk_lt)]; group
              _ = rho r * (rho k * lambda i j'' hij'' * rho k) * rho r := by rw [hcomm]
        · have hti : transposition k i = i :=
            transposition_apply_eq_self k i (by simp only [r] at hr_lt; omega)
              (by simp only [r] at hr_lt; omega)
          have htj : transposition k j = strandSucc k :=
            transposition_apply_of_eq_left k j (by simp only [r] at hr_lt; omega)
          have hlt : transposition k i < transposition k j := by
            rw [Fin.lt_def, hti, htj, val_strandSucc]; simp only [r] at hr_lt; omega
          have hstep_new : (transposition k i).1 + 1 < (transposition k j).1 := by
            rw [hti, htj, val_strandSucc]; simp only [r] at hr_lt; omega
          have hidx_k : (⟨(transposition k j).1 - 1, by omega⟩ : Fin (n - 1)) = k :=
            Fin.ext (by simp [htj])
          have hj_eq : (⟨(transposition k j).1 - 1, by omega⟩ : Fin n) = j :=
            Fin.ext (by simp [htj]; simp only [r] at hr_lt; omega)
          rw [signedLambda_of_lt hlt, lambda_step _ _ hlt hstep_new, hidx_k,
            lambda_congr _ hij hti hj_eq, lambda_step i j hij hstep]
      · have hdist : k.1 + 1 < r.1 ∨ r.1 + 1 < k.1 := by omega
        have hkj : transposition k j = j :=
          transposition_apply_eq_self k j (by simp only [r] at hdist; omega)
            (by simp only [r] at hdist; omega)
        have hkj' : transposition k j' = j' :=
          transposition_apply_eq_self k j' (by simp only [j']; simp only [r] at hdist; omega)
            (by simp only [j']; simp only [r] at hdist; omega)
        have hlt_ki_j' : transposition k i < j' := by
          rw [Fin.lt_def, val_transposition_apply]; simp only [j']; simp only [r] at hdist
          split_ifs <;> omega
        have hlt_ki_kj : transposition k i < transposition k j := by
          rw [hkj]; exact hlt_ki_j'.trans (Fin.lt_def.mpr (by simp [j']; omega))
        have hlt_ki_kj' : transposition k i < transposition k j' := by rw [hkj']; exact hlt_ki_j'
        have hstep_new : (transposition k i).1 + 1 < (transposition k j).1 := by
          rw [hkj]; have := Fin.lt_def.mp hlt_ki_j'; simp only [j'] at this; omega
        have hidx_r : (⟨(transposition k j).1 - 1, by omega⟩ : Fin (n - 1)) = r :=
          Fin.ext (by simp [hkj, r])
        have hj'_eq : (⟨(transposition k j).1 - 1, by omega⟩ : Fin n) = transposition k j' :=
          Fin.ext (by simp [hkj, hkj', j'])
        rw [signedLambda_of_lt hlt_ki_kj, lambda_step _ _ hlt_ki_kj hstep_new, hidx_r,
          lambda_congr _ hlt_ki_kj' rfl hj'_eq]
        calc rho k * (rho r * lambda i j' hij' * rho r) * rho k
            = (rho k * rho r) * lambda i j' hij' * (rho r * rho k) := by group
          _ = (rho r * rho k) * lambda i j' hij' * (rho k * rho r) := by
              rw [rho_mul_rho_comm hdist, rho_mul_rho_comm hdist.symm]
          _ = rho r * lambda (transposition k i) (transposition k j') hlt_ki_kj' * rho r := by
              rw [show (rho r * rho k) * lambda i j' hij' * (rho k * rho r) =
                rho r * (rho k * lambda i j' hij' * rho k) * rho r by group,
                ih i j' hij' hd', signedLambda_of_lt hlt_ki_kj']

/-- Conjugating `lambda a b hab` by `ofPermRho n π` permutes the strand indices `(a, b)` via `π`. -/
theorem ofPermRho_mul_lambda_mul_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : a < b) :
    ofPermRho n π * lambda a b hab * (ofPermRho n π)⁻¹ =
      signedLambda (π.injective.ne hab.ne) := by
  obtain ⟨ω, rfl⟩ := (TauCeti.permCoxeterSystem n).wordProd_surjective π
  induction ω with
  | nil => simp [signedLambda_of_lt hab]
  | cons k ω ih =>
    rw [TauCeti.permCoxeterSystem_wordProd, List.map_cons, List.prod_cons, map_mul,
      ofPermRho_transposition, mul_inv_rev, rho_inv]
    set τ := (ω.map transposition).prod
    rw [TauCeti.permCoxeterSystem_wordProd] at ih
    calc rho k * ofPermRho n τ * lambda a b hab * ((ofPermRho n τ)⁻¹ * rho k)
        = rho k * (ofPermRho n τ * lambda a b hab * (ofPermRho n τ)⁻¹) * rho k := by group
      _ = rho k * signedLambda (τ.injective.ne hab.ne) * rho k := by rw [ih]
      _ = signedLambda ((transposition k * τ).injective.ne hab.ne) := by
          rcases lt_trichotomy (τ a) (τ b) with hlt | heq | hgt
          · rw [signedLambda_of_lt hlt, rho_mul_lambda_mul_rho k (τ a) (τ b) hlt]; rfl
          · exact absurd heq (τ.injective.ne hab.ne)
          · rw [signedLambda_of_gt hgt]
            calc rho k * (lambda (τ b) (τ a) hgt)⁻¹ * rho k
                = (rho k * lambda (τ b) (τ a) hgt * rho k)⁻¹ := by
                  rw [mul_inv_rev, mul_inv_rev, rho_inv, mul_assoc]
              _ = signedLambda ((transposition k * τ).injective.ne hab.ne) := by
                  rw [rho_mul_lambda_mul_rho k (τ b) (τ a) hgt, signedLambda_inv]; rfl

/-- Every `lambda` generator satisfies the distant commutation relation in
`FlatVirtualBraidGroup n`. -/
theorem lambda_comm {n : ℕ} (u v : PurePair n)
    (h11 : u.1.1 ≠ v.1.1) (h12 : u.1.1 ≠ v.1.2) (h21 : u.1.2 ≠ v.1.1) (h22 : u.1.2 ≠ v.1.2) :
    lambda u.1.1 u.1.2 u.2 * lambda v.1.1 v.1.2 v.2 =
      lambda v.1.1 v.1.2 v.2 * lambda u.1.1 u.1.2 u.2 := by
  have hn : 4 ≤ n := by
    have hcard : ({u.1.1, u.1.2, v.1.1, v.1.2} : Finset (Fin n)).card = 4 := by
      have hu := u.2.ne; have hv := v.2.ne
      simp [Finset.card_insert_of_notMem, hu, hv, h11, h12, h21, h22]
    have hle := Finset.card_le_univ ({u.1.1, u.1.2, v.1.1, v.1.2} : Finset (Fin n))
    rwa [hcard, Fintype.card_fin] at hle
  let f : Fin 4 → Fin n
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨2, by omega⟩
    | ⟨3, _⟩ => ⟨3, by omega⟩
  let g : Fin 4 → Fin n
    | ⟨0, _⟩ => u.1.1
    | ⟨1, _⟩ => u.1.2
    | ⟨2, _⟩ => v.1.1
    | ⟨3, _⟩ => v.1.2
  have hf : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [f, Fin.ext_iff] at hab ⊢
  have hg : Function.Injective g := by
    have hu := u.2.ne; have hv := v.2.ne
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [g] at hab <;> first
      | rfl | exact absurd hab hu | exact absurd hab hu.symm | exact absurd hab hv
      | exact absurd hab hv.symm | exact absurd hab h11 | exact absurd hab h11.symm
      | exact absurd hab h12 | exact absurd hab h12.symm | exact absurd hab h21
      | exact absurd hab h21.symm | exact absurd hab h22 | exact absurd hab h22.symm
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let s0 : Fin n := ⟨0, by omega⟩; let s1 : Fin n := ⟨1, by omega⟩
  let s2 : Fin n := ⟨2, by omega⟩; let s3 : Fin n := ⟨3, by omega⟩
  have hlt01 : s0 < s1 := Fin.lt_def.mpr (by simp [s0, s1])
  have hlt23 : s2 < s3 := Fin.lt_def.mpr (by simp [s2, s3])
  have hbase : lambda s0 s1 hlt01 * lambda s2 s3 hlt23 =
      lambda s2 s3 hlt23 * lambda s0 s1 hlt01 := by
    rw [lambda_adjacent s0 s1 hlt01 rfl, lambda_adjacent s2 s3 hlt23 rfl]
    let i0 : Fin (n - 1) := ⟨0, by omega⟩; let i2 : Fin (n - 1) := ⟨2, by omega⟩
    change (rho i0 * FlatVirtualBraidGroup.sigma i0) * (rho i2 * FlatVirtualBraidGroup.sigma i2) =
      (rho i2 * FlatVirtualBraidGroup.sigma i2) * (rho i0 * FlatVirtualBraidGroup.sigma i0)
    have hdist : i0.1 + 1 < i2.1 ∨ i2.1 + 1 < i0.1 := Or.inl (by simp [i0, i2])
    calc (rho i0 * FlatVirtualBraidGroup.sigma i0) * (rho i2 * FlatVirtualBraidGroup.sigma i2)
        = (rho i0 * rho i2) *
            (FlatVirtualBraidGroup.sigma i0 * FlatVirtualBraidGroup.sigma i2) := by
          rw [mul_assoc (rho i0), ← mul_assoc (FlatVirtualBraidGroup.sigma i0),
            sigma_mul_rho_comm hdist]; group
      _ = rho i2 * (rho i0 * FlatVirtualBraidGroup.sigma i2) *
            FlatVirtualBraidGroup.sigma i0 := by
          rw [rho_mul_rho_comm hdist,
            FlatVirtualBraidGroup.sigma_mul_sigma_comm hdist]; group
      _ = (rho i2 * FlatVirtualBraidGroup.sigma i2) *
            (rho i0 * FlatVirtualBraidGroup.sigma i0) := by
          rw [← sigma_mul_rho_comm hdist.symm]; group
  have hu_eq : signedLambda (π.injective.ne hlt01.ne) = lambda u.1.1 u.1.2 u.2 := by
    have h0 : π s0 = u.1.1 := hπ ⟨0, by decide⟩; have h1 : π s1 = u.1.2 := hπ ⟨1, by decide⟩
    have hlt : π s0 < π s1 := by rw [h0, h1]; exact u.2
    rw [signedLambda_of_lt hlt, lambda_congr hlt u.2 h0 h1]
  have hv_eq : signedLambda (π.injective.ne hlt23.ne) = lambda v.1.1 v.1.2 v.2 := by
    have h2 : π s2 = v.1.1 := hπ ⟨2, by decide⟩; have h3 : π s3 = v.1.2 := hπ ⟨3, by decide⟩
    have hlt : π s2 < π s3 := by rw [h2, h3]; exact v.2
    rw [signedLambda_of_lt hlt, lambda_congr hlt v.2 h2 h3]
  rw [← hu_eq, ← hv_eq, ← ofPermRho_mul_lambda_mul_inv π s0 s1 hlt01,
    ← ofPermRho_mul_lambda_mul_inv π s2 s3 hlt23]
  calc _ = ofPermRho n π * (lambda s0 s1 hlt01 * lambda s2 s3 hlt23) * (ofPermRho n π)⁻¹ := by group
    _ = _ := by rw [hbase]; group

/-- Ordered triples `k < i < j` satisfy the triangle relation on `lambda` in
`FlatVirtualBraidGroup n`. -/
theorem lambda_triangle {n : ℕ} (k i j : Fin n) (hki : k < i) (hij : i < j) :
    lambda k i hki * lambda k j (hki.trans hij) * lambda i j hij =
      lambda i j hij * lambda k j (hki.trans hij) * lambda k i hki := by
  have hn : 3 ≤ n := by
    have := Fin.lt_def.mp hki; have := Fin.lt_def.mp hij; have := j.2; omega
  let s0 : Fin n := ⟨0, by omega⟩; let s1 : Fin n := ⟨1, by omega⟩; let s2 : Fin n := ⟨2, by omega⟩
  have hlt01 : s0 < s1 := Fin.lt_def.mpr (by simp [s0, s1])
  have hlt02 : s0 < s2 := Fin.lt_def.mpr (by simp [s0, s2])
  have hlt12 : s1 < s2 := Fin.lt_def.mpr (by simp [s1, s2])
  let f : Fin 3 → Fin n | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2
  let g : Fin 3 → Fin n | ⟨0, _⟩ => k | ⟨1, _⟩ => i | ⟨2, _⟩ => j
  have hf : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [f, s0, s1, s2, Fin.ext_iff] at hab ⊢
  have hg : Function.Injective g := by
    have h1 := hki.ne; have h2 := hij.ne; have h3 := (hki.trans hij).ne
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [g] at hab <;> first
      | rfl | exact absurd hab h1 | exact absurd hab h1.symm
      | exact absurd hab h2 | exact absurd hab h2.symm
      | exact absurd hab h3 | exact absurd hab h3.symm
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have hbase : lambda s0 s1 hlt01 * lambda s0 s2 hlt02 * lambda s1 s2 hlt12 =
      lambda s1 s2 hlt12 * lambda s0 s2 hlt02 * lambda s0 s1 hlt01 := by
    let r0 : Fin (n - 1) := ⟨0, by omega⟩; let r1 : Fin (n - 1) := ⟨1, by omega⟩
    rw [lambda_adjacent s0 s1 hlt01 rfl, lambda_adjacent s1 s2 hlt12 rfl,
      lambda_step s0 s2 hlt02 (by simp [s0, s2]), lambda_adjacent _ _ _ rfl]
    change (rho r0 * FlatVirtualBraidGroup.sigma r0) *
        (rho r1 * (rho r0 * FlatVirtualBraidGroup.sigma r0) * rho r1) *
        (rho r1 * FlatVirtualBraidGroup.sigma r1) =
      (rho r1 * FlatVirtualBraidGroup.sigma r1) *
        (rho r1 * (rho r0 * FlatVirtualBraidGroup.sigma r0) * rho r1) *
        (rho r0 * FlatVirtualBraidGroup.sigma r0)
    have h01 : r0.1 + 1 = r1.1 := rfl
    have hpush_r1 : FlatVirtualBraidGroup.sigma r0 * rho r1 =
        rho r1 * rho r0 * FlatVirtualBraidGroup.sigma r1 * rho r0 := by
      calc FlatVirtualBraidGroup.sigma r0 * rho r1 =
            (FlatVirtualBraidGroup.sigma r0 * rho r1 * rho r0) * rho r0 := by
            simp only [mul_assoc, rho_mul_self, mul_one]
        _ = rho r1 * rho r0 * FlatVirtualBraidGroup.sigma r1 * rho r0 := by
            rw [← mixed_rel_rev h01]
    have hm1 : FlatVirtualBraidGroup.sigma r1 =
        rho r0 * rho r1 * FlatVirtualBraidGroup.sigma r0 * rho r1 * rho r0 := by
      calc FlatVirtualBraidGroup.sigma r1 =
            (FlatVirtualBraidGroup.sigma r1 * rho r0 * rho r1) * rho r1 * rho r0 := by
            simp only [mul_assoc, rho_mul_self, mul_one]
        _ = rho r0 * rho r1 * FlatVirtualBraidGroup.sigma r0 * rho r1 * rho r0 := by
            rw [← mixed_rel h01]
    have hlhs :
        (rho r0 * FlatVirtualBraidGroup.sigma r0) *
            (rho r1 * (rho r0 * FlatVirtualBraidGroup.sigma r0) * rho r1) *
            (rho r1 * FlatVirtualBraidGroup.sigma r1) =
          rho r0 * rho r1 * rho r0 *
            (FlatVirtualBraidGroup.sigma r1 * FlatVirtualBraidGroup.sigma r0 *
              FlatVirtualBraidGroup.sigma r1) := by
      calc _ = rho r0 * (FlatVirtualBraidGroup.sigma r0 * rho r1) * rho r0 *
              FlatVirtualBraidGroup.sigma r0 * (rho r1 * rho r1) *
              FlatVirtualBraidGroup.sigma r1 := by
            group
        _ = rho r0 * rho r1 * rho r0 * FlatVirtualBraidGroup.sigma r1 * (rho r0 * rho r0) *
              FlatVirtualBraidGroup.sigma r0 * FlatVirtualBraidGroup.sigma r1 := by
            rw [hpush_r1, rho_mul_self, mul_one]; group
        _ = rho r0 * rho r1 * rho r0 *
              (FlatVirtualBraidGroup.sigma r1 * FlatVirtualBraidGroup.sigma r0 *
                FlatVirtualBraidGroup.sigma r1) := by
            rw [rho_mul_self]; group
    have hrhs :
        (rho r1 * FlatVirtualBraidGroup.sigma r1) *
            (rho r1 * (rho r0 * FlatVirtualBraidGroup.sigma r0) * rho r1) *
            (rho r0 * FlatVirtualBraidGroup.sigma r0) =
          rho r1 * rho r0 * rho r1 *
            (FlatVirtualBraidGroup.sigma r0 * FlatVirtualBraidGroup.sigma r1 *
              FlatVirtualBraidGroup.sigma r0) := by
      calc _ = (rho r1 * rho r0 * rho r1) * FlatVirtualBraidGroup.sigma r0 *
              (rho r1 * rho r0 * rho r1) * rho r0 * FlatVirtualBraidGroup.sigma r0 *
              rho r1 * rho r0 * FlatVirtualBraidGroup.sigma r0 := by rw [hm1]; group
        _ = (rho r1 * rho r0 * rho r1) * FlatVirtualBraidGroup.sigma r0 * rho r0 * rho r1 *
              (rho r0 * rho r0) * FlatVirtualBraidGroup.sigma r0 * rho r1 * rho r0 *
              FlatVirtualBraidGroup.sigma r0 := by rw [rho_braid (Or.inr h01)]; group
        _ = (rho r1 * rho r0 * rho r1) * FlatVirtualBraidGroup.sigma r0 *
              (rho r0 * rho r1 * FlatVirtualBraidGroup.sigma r0) *
              rho r1 * rho r0 * FlatVirtualBraidGroup.sigma r0 := by rw [rho_mul_self]; group
        _ = (rho r1 * rho r0 * rho r1) * FlatVirtualBraidGroup.sigma r0 *
              FlatVirtualBraidGroup.sigma r1 * rho r0 * (rho r1 * rho r1) *
              rho r0 * FlatVirtualBraidGroup.sigma r0 := by rw [mixed_rel h01]; group
        _ = (rho r1 * rho r0 * rho r1) * FlatVirtualBraidGroup.sigma r0 *
              FlatVirtualBraidGroup.sigma r1 * (rho r0 * rho r0) *
              FlatVirtualBraidGroup.sigma r0 := by
            rw [rho_mul_self, mul_one]; group
        _ = rho r1 * rho r0 * rho r1 *
              (FlatVirtualBraidGroup.sigma r0 * FlatVirtualBraidGroup.sigma r1 *
                FlatVirtualBraidGroup.sigma r0) := by
            rw [rho_mul_self]; group
    rw [hlhs, hrhs, rho_braid (Or.inl h01), FlatVirtualBraidGroup.sigma_braid (Or.inl h01)]
  have h01_eq : signedLambda (π.injective.ne hlt01.ne) = lambda k i hki := by
    have h0 : π s0 = k := hπ ⟨0, by decide⟩; have h1 : π s1 = i := hπ ⟨1, by decide⟩
    have hlt : π s0 < π s1 := by rw [h0, h1]; exact hki
    rw [signedLambda_of_lt hlt, lambda_congr hlt hki h0 h1]
  have h02_eq : signedLambda (π.injective.ne hlt02.ne) = lambda k j (hki.trans hij) := by
    have h0 : π s0 = k := hπ ⟨0, by decide⟩; have h2 : π s2 = j := hπ ⟨2, by decide⟩
    have hlt : π s0 < π s2 := by rw [h0, h2]; exact hki.trans hij
    rw [signedLambda_of_lt hlt, lambda_congr hlt (hki.trans hij) h0 h2]
  have h12_eq : signedLambda (π.injective.ne hlt12.ne) = lambda i j hij := by
    have h1 : π s1 = i := hπ ⟨1, by decide⟩; have h2 : π s2 = j := hπ ⟨2, by decide⟩
    have hlt : π s1 < π s2 := by rw [h1, h2]; exact hij
    rw [signedLambda_of_lt hlt, lambda_congr hlt hij h1 h2]
  rw [← h01_eq, ← h02_eq, ← h12_eq, ← ofPermRho_mul_lambda_mul_inv π s0 s1 hlt01,
    ← ofPermRho_mul_lambda_mul_inv π s0 s2 hlt02, ← ofPermRho_mul_lambda_mul_inv π s1 s2 hlt12]
  calc _ = ofPermRho n π * (lambda s0 s1 hlt01 * lambda s0 s2 hlt02 * lambda s1 s2 hlt12) *
          (ofPermRho n π)⁻¹ := by group
    _ = _ := by rw [hbase]; group

/-- Canonical group homomorphism `FVPPresented n →* FVP n` mapping each generator `of (i, j)` to
`⟨lambda i j hij, lambda_mem_FVP i j hij⟩`. -/
noncomputable def fvpPresentedToFVP (n : ℕ) : FVPPresented n →* FVP n :=
  PresentedGroup.toGroup
    (f := fun u : PurePair n ↦ ⟨lambda u.1.1 u.1.2 u.2, lambda_mem_FVP u.1.1 u.1.2 u.2⟩) <| by
    intro r hr
    rcases mem_fvpRelSet_iff.mp hr with
      (⟨u, v, h11, h12, h21, h22, rfl⟩ | ⟨k, i, j, hki, hij, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      apply Subtype.ext
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one] using
        mul_inv_eq_one.mpr (lambda_comm u v h11 h12 h21 h22)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      apply Subtype.ext
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one] using
        mul_inv_eq_one.mpr (lambda_triangle k i j hki hij)

@[simp]
theorem coe_fvpPresentedToFVP_of {n : ℕ} (u : PurePair n) :
    (fvpPresentedToFVP n (PresentedGroup.of u) : FlatVirtualBraidGroup n) =
      lambda u.1.1 u.1.2 u.2 := by
  change ((PresentedGroup.toGroup _ (PresentedGroup.of u) : FVP n) : FlatVirtualBraidGroup n) = _
  rw [PresentedGroup.toGroup.of]

@[simp]
theorem coe_fvpPresentedToFVP_signedGen {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (fvpPresentedToFVP n (signedGen h) : FlatVirtualBraidGroup n) = signedLambda h := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [signedGen_of_lt hij, signedLambda_of_lt hij, coe_fvpPresentedToFVP_of]
  · exact absurd rfl h
  · rw [signedGen_of_gt hji, signedLambda_of_gt hji, map_inv, Subgroup.coe_inv,
      coe_fvpPresentedToFVP_of]

/-- Homomorphism `FVPPresented n ⋊[fvpPermAct n] Equiv.Perm (Fin n) →* FlatVirtualBraidGroup n`
combining `fvpPresentedToFVP n` and `ofPermRho n`. -/
noncomputable def semidirectToFVB (n : ℕ) :
    FVPPresented n ⋊[fvpPermAct n] Equiv.Perm (Fin n) →* FlatVirtualBraidGroup n :=
  SemidirectProduct.lift ((FVP n).subtype.comp (fvpPresentedToFVP n)) (ofPermRho n) fun π ↦ by
    ext ⟨⟨i, j⟩, hij⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
      fvpPermAct_apply_of, coe_fvpPresentedToFVP_signedGen, MulAut.conj_apply,
      coe_fvpPresentedToFVP_of]
    exact (ofPermRho_mul_lambda_mul_inv π i j hij).symm

/-- Homomorphism `FlatVirtualBraidGroup n →* FVPPresented n ⋊[fvpPermAct n] Equiv.Perm (Fin n)`
mapping `rho i ↦ (1, transposition i)` and
`sigma i ↦ ((of (strand i, strandSucc i))⁻¹, transposition i)`. -/
def fvbToSemidirect (n : ℕ) :
    FlatVirtualBraidGroup n →* FVPPresented n ⋊[fvpPermAct n] Equiv.Perm (Fin n) :=
  let gAdj : Fin (n - 1) → FVPPresented n :=
    fun i ↦ PresentedGroup.of ⟨(strand i, strandSucc i), Fin.lt_def.mpr (by simp)⟩
  let fs : Fin (n - 1) → FVPPresented n ⋊[fvpPermAct n] Equiv.Perm (Fin n) :=
    fun i ↦ ⟨(gAdj i)⁻¹, transposition i⟩
  let fr : Fin (n - 1) → FVPPresented n ⋊[fvpPermAct n] Equiv.Perm (Fin n) :=
    fun i ↦ ⟨1, transposition i⟩
  FlatVirtualBraidGroup.lift fs fr
    (fun i ↦ by
      refine SemidirectProduct.ext ?_ (by simp [fs])
      simp only [fs, SemidirectProduct.mul_left, SemidirectProduct.one_left, map_inv,
        gAdj, fvpPermAct_apply_of]
      have hgt : transposition i (strandSucc i) < transposition i (strand i) := by
        rw [transposition_apply_strand, transposition_apply_strandSucc]
        exact Fin.lt_def.mpr (by simp)
      rw [signedGen_of_gt hgt]
      have hp : (⟨(transposition i (strandSucc i), transposition i (strand i)), hgt⟩ :
          PurePair n) = ⟨(strand i, strandSucc i), Fin.lt_def.mpr (by simp)⟩ :=
        Subtype.ext (Prod.ext (transposition_apply_strandSucc i) (transposition_apply_strand i))
      rw [hp, inv_inv, inv_mul_cancel])
    (fun {i j} hij ↦ by
      have h13 : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
      have h14 : strand i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
      have h23 : strandSucc i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
      have h24 : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
      have hti_j : transposition i (strand j) = strand j :=
        transposition_apply_eq_self i (strand j) (by simp; omega) (by simp; omega)
      have hti_sj : transposition i (strandSucc j) = strandSucc j :=
        transposition_apply_eq_self i (strandSucc j) (by simp; omega) (by simp; omega)
      have htj_i : transposition j (strand i) = strand i :=
        transposition_apply_eq_self j (strand i) (by simp; omega) (by simp; omega)
      have htj_si : transposition j (strandSucc i) = strandSucc i :=
        transposition_apply_eq_self j (strandSucc i) (by simp; omega) (by simp; omega)
      refine SemidirectProduct.ext ?_
        (by simpa only [fs, SemidirectProduct.mul_right] using
          transposition_mul_transposition_comm (Or.inl (by omega)))
      simp only [fs, SemidirectProduct.mul_left, map_inv, gAdj, fvpPermAct_apply_of]
      have hlt1 : transposition i (strand j) < transposition i (strandSucc j) := by
        rw [hti_j, hti_sj]; exact Fin.lt_def.mpr (by simp)
      have hlt2 : transposition j (strand i) < transposition j (strandSucc i) := by
        rw [htj_i, htj_si]; exact Fin.lt_def.mpr (by simp)
      rw [signedGen_of_lt hlt1, signedGen_of_lt hlt2,
        show (⟨(transposition i (strand j), transposition i (strandSucc j)), hlt1⟩ : PurePair n) =
          ⟨(strand j, strandSucc j), Fin.lt_def.mpr (by simp)⟩ from
          Subtype.ext (Prod.ext hti_j hti_sj),
        show (⟨(transposition j (strand i), transposition j (strandSucc i)), hlt2⟩ : PurePair n) =
          ⟨(strand i, strandSucc i), Fin.lt_def.mpr (by simp)⟩ from
          Subtype.ext (Prod.ext htj_i htj_si)]
      exact (Commute.inv_inv (fvpPresented_comm _ _ h13 h14 h23 h24)).eq)
    (fun {i j} hij ↦ by
      have hlt_is : strand i < strandSucc j := Fin.lt_def.mpr (by simp; omega)
      have hlt_ij : strand i < strand j := Fin.lt_def.mpr (by simp; omega)
      have hlt_jj : strand j < strandSucc j := Fin.lt_def.mpr (by simp)
      have hji_eq : strandSucc i = strand j := (strand_eq_strandSucc_of_succ hij).symm
      refine SemidirectProduct.ext ?_
        (by simpa only [fs, SemidirectProduct.mul_right] using transposition_braid (Or.inl hij))
      simp only [fs, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_inv, gAdj,
        fvpPermAct_apply_of]
      have hti_j : transposition i (strand j) = strand i := by
        rw [← hji_eq, transposition_apply_strandSucc]
      have hti_sj : transposition i (strandSucc j) = strandSucc j :=
        transposition_apply_eq_self i (strandSucc j) (by simp; omega) (by simp; omega)
      have htj_i : transposition j (strand i) = strand i :=
        transposition_apply_eq_self j (strand i) (by simp; omega) (by simp; omega)
      have htj_si : transposition j (strandSucc i) = strandSucc j := by
        rw [hji_eq, transposition_apply_strand]
      have htij_i : (transposition i * transposition j) (strand i) = strandSucc i := by
        rw [Equiv.Perm.mul_apply, htj_i, transposition_apply_strand]
      have htij_si : (transposition i * transposition j) (strandSucc i) = strandSucc j := by
        rw [Equiv.Perm.mul_apply, htj_si, hti_sj]
      have htji_j : (transposition j * transposition i) (strand j) = strand i := by
        rw [Equiv.Perm.mul_apply, hti_j, htj_i]
      have htji_sj : (transposition j * transposition i) (strandSucc j) = strand j := by
        rw [Equiv.Perm.mul_apply, hti_sj, transposition_apply_strandSucc]
      have hlt1 : transposition i (strand j) < transposition i (strandSucc j) := by
        rw [hti_j, hti_sj]; exact hlt_is
      have hlt2 : (transposition i * transposition j) (strand i) <
          (transposition i * transposition j) (strandSucc i) := by
        rw [htij_i, htij_si, hji_eq]; exact hlt_jj
      have hlt3 : transposition j (strand i) < transposition j (strandSucc i) := by
        rw [htj_i, htj_si]; exact hlt_is
      have hlt4 : (transposition j * transposition i) (strand j) <
          (transposition j * transposition i) (strandSucc j) := by
        rw [htji_j, htji_sj]; exact hlt_ij
      rw [signedGen_of_lt hlt1, signedGen_of_lt hlt2, signedGen_of_lt hlt3, signedGen_of_lt hlt4]
      rw [show (⟨(strand i, strandSucc i), Fin.lt_def.mpr (by simp)⟩ : PurePair n) =
            ⟨(strand i, strand j), hlt_ij⟩ from Subtype.ext (Prod.ext rfl hji_eq),
          show (⟨(transposition i (strand j), transposition i (strandSucc j)), hlt1⟩ : PurePair n) =
            ⟨(strand i, strandSucc j), hlt_is⟩ from Subtype.ext (Prod.ext hti_j hti_sj),
          show (⟨((transposition i * transposition j) (strand i),
            (transposition i * transposition j) (strandSucc i)), hlt2⟩ : PurePair n) =
            ⟨(strand j, strandSucc j), hlt_jj⟩ from
            Subtype.ext (Prod.ext (htij_i.trans hji_eq) htij_si),
          show (⟨(transposition j (strand i), transposition j (strandSucc i)), hlt3⟩ : PurePair n) =
            ⟨(strand i, strandSucc j), hlt_is⟩ from Subtype.ext (Prod.ext htj_i htj_si),
          show (⟨((transposition j * transposition i) (strand j),
            (transposition j * transposition i) (strandSucc j)), hlt4⟩ : PurePair n) =
            ⟨(strand i, strand j), hlt_ij⟩ from Subtype.ext (Prod.ext htji_j htji_sj)]
      have htri := fvpPresented_triangle (strand i) (strand j) (strandSucc j) hlt_ij hlt_jj
      calc _ = (PresentedGroup.of ⟨(strand j, strandSucc j), hlt_jj⟩ *
          PresentedGroup.of ⟨(strand i, strandSucc j), hlt_is⟩ *
          PresentedGroup.of ⟨(strand i, strand j), hlt_ij⟩)⁻¹ := by group
        _ = _ := by rw [← htri]; group)
    (fun i ↦ SemidirectProduct.ext (by simp [fr]) (by simp [fr]))
    (fun {i j} hij ↦ SemidirectProduct.ext (by simp [fr])
      (by simpa only [fr, SemidirectProduct.mul_right] using
        transposition_mul_transposition_comm (Or.inl (by omega))))
    (fun {i j} hij ↦ SemidirectProduct.ext (by simp [fr])
      (by simpa only [fr, SemidirectProduct.mul_right] using transposition_braid (Or.inl hij)))
    (fun {i j} hij ↦ by
      have hdist : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 := by omega
      have htj_i : transposition j (strand i) = strand i :=
        transposition_apply_eq_self j (strand i) (by simp; omega) (by simp; omega)
      have htj_si : transposition j (strandSucc i) = strandSucc i :=
        transposition_apply_eq_self j (strandSucc i) (by simp; omega) (by simp; omega)
      refine SemidirectProduct.ext ?_
        (by simpa only [fs, fr, SemidirectProduct.mul_right] using
          transposition_mul_transposition_comm hdist)
      simp only [fs, fr, SemidirectProduct.mul_left, map_one, mul_one, one_mul, map_inv,
        gAdj, fvpPermAct_apply_of]
      have hlt : transposition j (strand i) < transposition j (strandSucc i) := by
        rw [htj_i, htj_si]; exact Fin.lt_def.mpr (by simp)
      rw [signedGen_of_lt hlt,
        show (⟨(transposition j (strand i), transposition j (strandSucc i)), hlt⟩ : PurePair n) =
          ⟨(strand i, strandSucc i), Fin.lt_def.mpr (by simp)⟩ from
          Subtype.ext (Prod.ext htj_i htj_si)])
    (fun {i j} hij ↦ by
      have hji_eq : strandSucc i = strand j := (strand_eq_strandSucc_of_succ hij).symm
      have htj_i : transposition j (strand i) = strand i :=
        transposition_apply_eq_self j (strand i) (by simp; omega) (by simp; omega)
      have hti_sj : transposition i (strandSucc j) = strandSucc j :=
        transposition_apply_eq_self i (strandSucc j) (by simp; omega) (by simp; omega)
      have htij_i : (transposition i * transposition j) (strand i) = strand j := by
        rw [Equiv.Perm.mul_apply, htj_i, transposition_apply_strand, hji_eq]
      have htij_si : (transposition i * transposition j) (strandSucc i) = strandSucc j := by
        rw [Equiv.Perm.mul_apply, hji_eq, transposition_apply_strand, hti_sj]
      refine SemidirectProduct.ext ?_
        (by simpa only [fs, fr, SemidirectProduct.mul_right] using transposition_braid (Or.inl hij))
      simp only [fs, fr, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        map_one, mul_one, one_mul, map_inv, gAdj, fvpPermAct_apply_of]
      have hlt : (transposition i * transposition j) (strand i) <
          (transposition i * transposition j) (strandSucc i) := by
        rw [htij_i, htij_si]; exact Fin.lt_def.mpr (by simp)
      rw [signedGen_of_lt hlt,
        show (⟨((transposition i * transposition j) (strand i),
          (transposition i * transposition j) (strandSucc i)), hlt⟩ : PurePair n) =
          ⟨(strand j, strandSucc j), Fin.lt_def.mpr (by simp)⟩ from
          Subtype.ext (Prod.ext htij_i htij_si)])

@[simp]
theorem fvbToSemidirect_rho {n : ℕ} (i : Fin (n - 1)) :
    fvbToSemidirect n (rho i) = ⟨1, transposition i⟩ := by rw [fvbToSemidirect, lift_rho]

@[simp]
theorem fvbToSemidirect_sigma {n : ℕ} (i : Fin (n - 1)) :
    fvbToSemidirect n (FlatVirtualBraidGroup.sigma i) =
      ⟨(PresentedGroup.of ⟨(strand i, strandSucc i), Fin.lt_def.mpr (by simp)⟩)⁻¹,
        transposition i⟩ := by rw [fvbToSemidirect, FlatVirtualBraidGroup.lift_sigma]

@[simp]
theorem fvbToSemidirect_ofPermRho {n : ℕ} (π : Equiv.Perm (Fin n)) :
    fvbToSemidirect n (ofPermRho n π) = SemidirectProduct.inr π := by
  have h : (fvbToSemidirect n).comp (ofPermRho n) = SemidirectProduct.inr :=
    (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
      rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple,
        ofPermRho_transposition, fvbToSemidirect_rho]; rfl
  exact DFunLike.congr_fun h π

theorem fvbToSemidirect_lambda {n : ℕ} (i j : Fin n) (hij : i < j) :
    fvbToSemidirect n (lambda i j hij) = ⟨PresentedGroup.of ⟨(i, j), hij⟩, 1⟩ := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + 1 + d :=
    ⟨j.1 - i.1 - 1, by have := Fin.lt_def.mp hij; omega⟩
  induction d generalizing i j with
  | zero =>
    have hadj : j.1 = i.1 + 1 := by omega
    rw [lambda_adjacent i j hij hadj, map_mul, fvbToSemidirect_rho, fvbToSemidirect_sigma]
    let ik : Fin (n - 1) := ⟨i.1, by have := j.2; omega⟩
    change (⟨1, transposition ik⟩ : FVPPresented n ⋊[fvpPermAct n] Equiv.Perm (Fin n)) *
      ⟨(PresentedGroup.of ⟨(strand ik, strandSucc ik), Fin.lt_def.mpr (by simp)⟩)⁻¹,
        transposition ik⟩ = ⟨PresentedGroup.of ⟨(i, j), hij⟩, 1⟩
    refine SemidirectProduct.ext ?_ (by simp)
    simp only [SemidirectProduct.mul_left, one_mul, map_inv, fvpPermAct_apply_of]
    have hgt : transposition ik (strandSucc ik) < transposition ik (strand ik) := by
      rw [transposition_apply_strand, transposition_apply_strandSucc]
      exact Fin.lt_def.mpr (by simp)
    rw [signedGen_of_gt hgt, inv_inv]
    congr 1
    exact Subtype.ext (Prod.ext (by ext; simp [ik]) (by ext; simp [ik, hadj]))
  | succ d ih =>
    have hstep : i.1 + 1 < j.1 := by omega
    let j' : Fin n := ⟨j.1 - 1, by omega⟩; let r : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
    have hij' : i < j' := Fin.lt_def.mpr (by simp [j']; omega)
    rw [lambda_step i j hij hstep, map_mul, map_mul, fvbToSemidirect_rho]
    change (⟨1, transposition r⟩ : FVPPresented n ⋊[fvpPermAct n] Equiv.Perm (Fin n)) *
      fvbToSemidirect n (lambda i j' hij') * ⟨1, transposition r⟩ = _
    rw [ih i j' hij' (by simp [j']; omega)]
    refine SemidirectProduct.ext ?_ (by simp)
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, one_mul, mul_one,
      map_one, fvpPermAct_apply_of]
    have hri : transposition r i = i :=
      transposition_apply_eq_self r i (by simp [r]; omega) (by simp [r]; omega)
    have hrj' : transposition r j' = j := by
      rw [transposition_apply_of_eq_left r j' (by simp [j', r])]; exact Fin.ext (by simp [r]; omega)
    have hlt : transposition r i < transposition r j' := by rw [hri, hrj']; exact hij
    rw [signedGen_of_lt hlt]; congr 1; exact Subtype.ext (Prod.ext hri hrj')

/-- Group isomorphism `FVPPresented n ⋊[fvpPermAct n] Equiv.Perm (Fin n) ≃* FlatVirtualBraidGroup n`
exhibiting $FVB_n$ as the semidirect product of the presented pure group with $S'_n$. -/
noncomputable def fvbSemidirectEquiv (n : ℕ) :
    FVPPresented n ⋊[fvpPermAct n] Equiv.Perm (Fin n) ≃* FlatVirtualBraidGroup n :=
  MonoidHom.toMulEquiv (semidirectToFVB n) (fvbToSemidirect n)
    (SemidirectProduct.hom_ext
      (PresentedGroup.ext fun ⟨⟨i, j⟩, hij⟩ ↦ by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.id_apply,
          semidirectToFVB, SemidirectProduct.lift_inl, MonoidHom.comp_apply, Subgroup.coe_subtype,
          coe_fvpPresentedToFVP_of, fvbToSemidirect_lambda]; rfl)
      (by ext π : 1; simp [semidirectToFVB]))
    (FlatVirtualBraidGroup.hom_ext
      (fun i ↦ by
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, fvbToSemidirect_sigma]
        change (fvpPresentedToFVP n
            (PresentedGroup.of ⟨(strand i, strandSucc i), Fin.lt_def.mpr (by simp)⟩)⁻¹ :
            FlatVirtualBraidGroup n) * ofPermRho n (transposition i) =
          FlatVirtualBraidGroup.sigma i
        rw [map_inv, Subgroup.coe_inv, coe_fvpPresentedToFVP_of, lambda_strand_strandSucc,
          ofPermRho_transposition, mul_inv_rev, FlatVirtualBraidGroup.sigma_inv, rho_inv,
          mul_assoc, rho_mul_self, mul_one])
      (fun i ↦ by simp [semidirectToFVB]))

@[simp]
theorem right_fvbToSemidirect {n : ℕ} (w : FlatVirtualBraidGroup n) :
    (fvbToSemidirect n w).right = FlatVirtualBraidGroup.permHom n w :=
  DFunLike.congr_fun
    (FlatVirtualBraidGroup.hom_ext
      (fun _ ↦ by simp [FlatVirtualBraidGroup.permHom_sigma])
      (fun _ ↦ by simp [permHom_rho]) :
      SemidirectProduct.rightHom.comp (fvbToSemidirect n) = FlatVirtualBraidGroup.permHom n) w

/-- Explicit group isomorphism `FVPPresented n ≃* FVP n` identifying the presentation on
$\lambda_{i,j}$ ($1 \le i < j \le n$) modulo distant commutation and triangle relations with the
flat virtual pure braid group $FVP_n = \ker(\pi_n)$. -/
noncomputable def fvpPresentedEquiv (n : ℕ) : FVPPresented n ≃* FVP n :=
  MulEquiv.ofBijective (fvpPresentedToFVP n) ⟨fun x y hxy ↦ by
    have hsemi : semidirectToFVB n (SemidirectProduct.inl x) =
        semidirectToFVB n (SemidirectProduct.inl y) := by
      simp only [semidirectToFVB, SemidirectProduct.lift_inl]
      exact congrArg Subtype.val hxy
    exact congrArg SemidirectProduct.left ((fvbSemidirectEquiv n).injective hsemi),
    fun ⟨w, hw⟩ ↦ by
      rw [mem_FVP] at hw
      refine ⟨(fvbToSemidirect n w).left, Subtype.ext ?_⟩
      have h1 : semidirectToFVB n (fvbToSemidirect n w) = w :=
        (fvbSemidirectEquiv n).apply_symm_apply w
      have h2 : fvbToSemidirect n w = SemidirectProduct.inl (fvbToSemidirect n w).left :=
        SemidirectProduct.ext rfl (by simp [right_fvbToSemidirect, hw])
      rw [h2] at h1
      simpa [semidirectToFVB] using h1⟩

@[simp, grind =]
theorem coe_fvpPresentedEquiv_of {n : ℕ} (i j : Fin n) (hij : i < j) :
    (fvpPresentedEquiv n (PresentedGroup.of ⟨(i, j), hij⟩) : FlatVirtualBraidGroup n) =
      lambda i j hij :=
  coe_fvpPresentedToFVP_of ⟨(i, j), hij⟩

@[simp, grind =]
theorem fvpPresentedEquiv_symm_lambda {n : ℕ} (i j : Fin n) (hij : i < j) :
    (fvpPresentedEquiv n).symm ⟨lambda i j hij, lambda_mem_FVP i j hij⟩ =
      PresentedGroup.of ⟨(i, j), hij⟩ :=
  (fvpPresentedEquiv n).injective <| by
    rw [MulEquiv.apply_symm_apply]; ext; exact (coe_fvpPresentedEquiv_of i j hij).symm

/-- Data-level group presentation `Group.Presentation (FVP n) (PurePair n)` of the flat virtual
pure braid group $FVP_n$ on `PurePair n` modulo `fvpRelSet n`. -/
noncomputable def fvpPresentation (n : ℕ) : Group.Presentation (FVP n) (PurePair n) where
  val u := ⟨lambda u.1.1 u.1.2 u.2, lambda_mem_FVP u.1.1 u.1.2 u.2⟩
  closure_eq_top := by
    have hfn :
        (fun u : PurePair n ↦
          (⟨lambda u.1.1 u.1.2 u.2, lambda_mem_FVP u.1.1 u.1.2 u.2⟩ : FVP n)) =
          fvpPresentedEquiv n ∘ PresentedGroup.of :=
      funext fun u ↦ by
        apply Subtype.ext
        exact (coe_fvpPresentedEquiv_of u.1.1 u.1.2 u.2).symm
    rw [hfn, Set.range_comp, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure,
      PresentedGroup.closure_range_of, Subgroup.map_top]
    exact MonoidHom.range_eq_top.2 (fvpPresentedEquiv n).surjective
  rel := fvpRelSet n
  lift_ker_eq_normalClosure := by
    have hlift :
        FreeGroup.lift
            (fun u : PurePair n ↦
              (⟨lambda u.1.1 u.1.2 u.2, lambda_mem_FVP u.1.1 u.1.2 u.2⟩ : FVP n)) =
          (fvpPresentedEquiv n).toMonoidHom.comp (PresentedGroup.mk (fvpRelSet n)) :=
      FreeGroup.ext_hom _ _ fun u ↦ by
        rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        apply Subtype.ext
        exact (coe_fvpPresentedEquiv_of u.1.1 u.1.2 u.2).symm
    ext x
    rw [MonoidHom.mem_ker]
    change FreeGroup.lift
        (fun u : PurePair n ↦ (⟨lambda u.1.1 u.1.2 u.2, lambda_mem_FVP u.1.1 u.1.2 u.2⟩ : FVP n))
        x = 1 ↔ _
    rw [hlift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      map_eq_one_iff _ (fvpPresentedEquiv n).injective, PresentedGroup.mk_eq_one_iff]

end FVPPresentation

/-! ### 2. Infinite Cyclic Structure of $FVP_2$ and $X_2$ -/

section RankTwo

private lemma purePair_two_unique (u : PurePair 2) : u = ⟨(0, 1), by decide⟩ := by
  rcases u with ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma fvpRelSet_two_eq_empty : fvpRelSet 2 = ∅ := by
  ext r
  rw [mem_fvpRelSet_iff]
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro (⟨u, v, h11, -⟩ | ⟨k, i, j, hki, hij, -⟩)
  · rw [purePair_two_unique u, purePair_two_unique v] at h11; exact h11 rfl
  · have := Fin.lt_def.mp hki; have := Fin.lt_def.mp hij; have := j.2; omega

/-- Explicit isomorphism `FVP 2 ≃* Multiplicative ℤ` mapping the unique pure generator
$\lambda_{0,1} = \rho_0 \sigma_0$ to `Multiplicative.ofAdd 1`. -/
noncomputable def fvpTwoEquivInt : FVP 2 ≃* Multiplicative ℤ :=
  let toInt : FVPPresented 2 →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
      (by rw [fvpRelSet_two_eq_empty]; rintro _ ⟨⟩)
  let fromInt : Multiplicative ℤ →* FVPPresented 2 :=
    { toFun := fun z ↦
        (PresentedGroup.of ⟨(0, 1), by decide⟩ : FVPPresented 2) ^ Multiplicative.toAdd z
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, zpow_add] }
  (fvpPresentedEquiv 2).symm.trans <| MonoidHom.toMulEquiv toInt fromInt
    (PresentedGroup.ext fun u ↦ by rw [purePair_two_unique u]; simp [toInt, fromInt])
    (by
      ext : 1
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromInt, MonoidHom.coe_mk,
        OneHom.coe_mk, map_zpow, toInt, PresentedGroup.toGroup.of]
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])

@[simp, grind =]
theorem fvpTwoEquivInt_lambda :
    fvpTwoEquivInt ⟨lambda 0 1 (by decide), lambda_mem_FVP 0 1 (by decide)⟩ =
      Multiplicative.ofAdd (1 : ℤ) := by
  simp [fvpTwoEquivInt, fvpPresentedEquiv_symm_lambda]

theorem fvpTwoEquivInt_symm_ofAdd (m : ℤ) :
    (fvpTwoEquivInt.symm (Multiplicative.ofAdd m) : FlatVirtualBraidGroup 2) =
      (lambda 0 1 (by decide)) ^ m := by
  change ((fvpTwoEquivInt.symm (Multiplicative.ofAdd m) : FVP 2) : FlatVirtualBraidGroup 2) =
    (((⟨lambda 0 1 (by decide), lambda_mem_FVP 0 1 (by decide)⟩ : FVP 2) ^ m : FVP 2) :
      FlatVirtualBraidGroup 2)
  congr 1; apply fvpTwoEquivInt.injective
  rw [MulEquiv.apply_symm_apply, map_zpow, fvpTwoEquivInt_lambda, ← ofAdd_zsmul, smul_eq_mul,
    mul_one]

/-- On $2$ strands, $X_2 = FVP_2 \cap FVK_2$ is generated by $t_{0,1} = \lambda_{0,1}^2$. -/
theorem XSubgroup_two_eq_zpowers :
    XSubgroup 2 = Subgroup.zpowers (tElem (0 : Fin 2) 1 (by decide)) := by
  apply le_antisymm
  · intro w hw
    rw [XSubgroup_def, Subgroup.mem_inf] at hw; rcases hw with ⟨hw_fvp, hw_fvk⟩
    set m := Multiplicative.toAdd (fvpTwoEquivInt ⟨w, hw_fvp⟩)
    have hwm : w = (lambda 0 1 (by decide)) ^ m := by
      have h := fvpTwoEquivInt_symm_ofAdd m
      rwa [ofAdd_toAdd, MulEquiv.symm_apply_apply] at h
    have hnu : (Equiv.swap (0 : Fin 2) 1) ^ m = 1 := by
      rwa [mem_FVK, hwm, map_zpow, virtPermHom_lambda] at hw_fvk
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [Subgroup.mem_zpowers_iff]; refine ⟨k, ?_⟩
      rw [hwm, hk, tElem_def, show k + k = 2 * k by omega, zpow_mul, zpow_two, ← sq]
    · exfalso
      rw [hk, zpow_add, zpow_one, zpow_mul] at hnu
      have hsq : (Equiv.swap (0 : Fin 2) 1) ^ (2 : ℤ) = 1 := Equiv.swap_mul_self 0 1
      rw [hsq, one_zpow, one_mul] at hnu
      exact absurd (DFunLike.congr_fun hnu (0 : Fin 2)) (by decide)
  · exact Subgroup.zpowers_le.mpr (tElem_mem_XSubgroup 0 1 (by decide))

/-- Explicit group isomorphism `XSubgroup 2 ≃* Multiplicative ℤ` mapping the generator
$t_{0,1} = \lambda_{0,1}^2$ to `Multiplicative.ofAdd 1`. -/
noncomputable def xTwoEquivInt : XSubgroup 2 ≃* Multiplicative ℤ := by
  have hinj : Function.Injective (fun m : ℤ ↦ (tElem (0 : Fin 2) 1 (by decide)) ^ m) := by
    intro a b hab
    have hsub : (⟨lambda 0 1 (by decide), lambda_mem_FVP 0 1 (by decide)⟩ : FVP 2) ^ (2 * a) =
        ⟨lambda 0 1 (by decide), lambda_mem_FVP 0 1 (by decide)⟩ ^ (2 * b) := by
      ext; simpa [tElem_def, zpow_mul, zpow_two, sq] using hab
    have hmap := congrArg (fun x ↦ Multiplicative.toAdd (fvpTwoEquivInt x)) hsub
    simp only [map_zpow, fvpTwoEquivInt_lambda, ← ofAdd_zsmul, smul_eq_mul, mul_one,
      toAdd_ofAdd] at hmap; omega
  let toZPow : Multiplicative ℤ →* XSubgroup 2 :=
    { toFun := fun m ↦ ⟨(tElem 0 1 (by decide)) ^ Multiplicative.toAdd m, by
        rw [XSubgroup_two_eq_zpowers]; exact Subgroup.zpow_mem_zpowers _ _⟩
      map_one' := by ext; simp
      map_mul' := fun x y ↦ by ext; simp [toAdd_mul, zpow_add] }
  refine (MulEquiv.ofBijective toZPow ⟨fun x y hxy ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩).symm
  · exact Multiplicative.toAdd.injective (hinj (congrArg Subtype.val hxy))
  · rw [XSubgroup_two_eq_zpowers, Subgroup.mem_zpowers_iff] at hw
    obtain ⟨k, rfl⟩ := hw; exact ⟨Multiplicative.ofAdd k, rfl⟩

@[simp, grind =]
theorem xTwoEquivInt_tElem :
    xTwoEquivInt ⟨tElem 0 1 (by decide), tElem_mem_XSubgroup 0 1 (by decide)⟩ =
      Multiplicative.ofAdd (1 : ℤ) := by
  apply xTwoEquivInt.symm.injective; rw [MulEquiv.symm_apply_apply]; apply Subtype.ext
  exact (zpow_one (tElem (0 : Fin 2) 1 (by decide))).symm

end RankTwo

/-! ### 3. Normal Closure of $G_n$ in $FVP_n$ Equals $X_n$ -/

section NormalClosureGSubgroup

/-- Homomorphism `FVPPresented n →* Equiv.Perm (Fin n)` mapping every generator
$\lambda_{i,j}$ to the transposition `(i j)`, matching $\nu_n|_{FVP_n}$. -/
def fvpNuPresented (n : ℕ) : FVPPresented n →* Equiv.Perm (Fin n) :=
  PresentedGroup.toGroup (f := fun u : PurePair n ↦ Equiv.swap u.1.1 u.1.2) <| by
    intro r hr
    rcases mem_fvpRelSet_iff.mp hr with
      (⟨u, v, h11, h12, h21, h22, rfl⟩ | ⟨k, i, j, hki, hij, rfl⟩) <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of] <;> apply mul_inv_eq_one.mpr <;> ext x
    · have hu := u.2.ne; have hv := v.2.ne
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
    · have h1 := hki.ne; have h2 := hij.ne; have h3 := (hki.trans hij).ne
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all

theorem permNu_fvpPresentedEquiv {n : ℕ} (x : FVPPresented n) :
    virtPermHom n (fvpPresentedEquiv n x : FlatVirtualBraidGroup n) = fvpNuPresented n x := by
  refine DFunLike.congr_fun (PresentedGroup.ext ?_ :
    (virtPermHom n).comp ((FVP n).subtype.comp (fvpPresentedEquiv n).toMonoidHom) =
      fvpNuPresented n) x
  rintro ⟨⟨i, j⟩, hij⟩
  simp [fvpNuPresented]

private lemma ker_fvpNuPresented_le_normalClosure (n : ℕ) :
    (fvpNuPresented n).ker ≤
      (Subgroup.normalClosure (GSubgroup n : Set (FVP n))).comap
        (fvpPresentedEquiv n).toMonoidHom := by
  let N : Subgroup (FVPPresented n) :=
    (Subgroup.normalClosure (GSubgroup n : Set (FVP n))).comap (fvpPresentedEquiv n).toMonoidHom
  have hN_norm : N.Normal := Subgroup.Normal.comap inferInstance _
  let Q := FVPPresented n ⧸ N
  let qGen : ∀ i j : Fin n, i < j → Q := fun i j hij ↦
    QuotientGroup.mk (PresentedGroup.of ⟨(i, j), hij⟩)
  have hq_sq : ∀ (i j : Fin n) (hij : i < j), qGen i j hij * qGen i j hij = 1 := fun i j hij ↦ by
    change QuotientGroup.mk (PresentedGroup.of ⟨(i, j), hij⟩ ^ 2) = (1 : Q)
    rw [QuotientGroup.eq_one_iff]; simp only [N, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    apply Subgroup.subset_normalClosure
    rw [show fvpPresentedEquiv n (PresentedGroup.of ⟨(i, j), hij⟩ ^ 2) =
      ⟨tElem i j hij, tElem_mem_FVP i j hij⟩ by ext; simp [tElem_def]]
    exact tElem_mem_GSubgroup i j hij
  have hq_inv : ∀ (i j : Fin n) (hij : i < j), (qGen i j hij)⁻¹ = qGen i j hij :=
    fun i j hij ↦ inv_eq_of_mul_eq_one_right (hq_sq i j hij)
  have hq_d : ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
      qGen i k (hij.trans hjk) = qGen j k hjk * qGen i j hij * qGen j k hjk := by
    intro i j k hij hjk
    have hd_mem : (PresentedGroup.of ⟨(j, k), hjk⟩)⁻¹ * (PresentedGroup.of ⟨(i, j), hij⟩)⁻¹ *
        PresentedGroup.of ⟨(j, k), hjk⟩ * PresentedGroup.of ⟨(i, k), hij.trans hjk⟩ ∈ N := by
      simp only [N, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
      apply Subgroup.subset_normalClosure
      rw [show fvpPresentedEquiv n
          ((PresentedGroup.of ⟨(j, k), hjk⟩)⁻¹ * (PresentedGroup.of ⟨(i, j), hij⟩)⁻¹ *
            PresentedGroup.of ⟨(j, k), hjk⟩ * PresentedGroup.of ⟨(i, k), hij.trans hjk⟩) =
          ⟨dElem i j k hij hjk, dElem_mem_FVP i j k hij hjk⟩ by ext; simp [dElem_def]]
      exact dElem_mem_GSubgroup i j k hij hjk
    have hq1 : (qGen j k hjk)⁻¹ * (qGen i j hij)⁻¹ * qGen j k hjk *
        qGen i k (hij.trans hjk) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hd_mem
    calc qGen i k (hij.trans hjk)
        = (qGen j k hjk)⁻¹ * qGen i j hij * qGen j k hjk *
            ((qGen j k hjk)⁻¹ * (qGen i j hij)⁻¹ * qGen j k hjk *
              qGen i k (hij.trans hjk)) := by group
      _ = qGen j k hjk * qGen i j hij * qGen j k hjk := by rw [hq1, mul_one, hq_inv]
  have hq_e : ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
      qGen i k (hij.trans hjk) = qGen i j hij * qGen j k hjk * qGen i j hij := by
    intro i j k hij hjk
    have he_mem : (PresentedGroup.of ⟨(j, k), hjk⟩)⁻¹ * (PresentedGroup.of ⟨(i, j), hij⟩)⁻¹ *
        PresentedGroup.of ⟨(i, k), hij.trans hjk⟩ * PresentedGroup.of ⟨(i, j), hij⟩ ∈ N := by
      simp only [N, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
      apply Subgroup.subset_normalClosure
      rw [show fvpPresentedEquiv n
          ((PresentedGroup.of ⟨(j, k), hjk⟩)⁻¹ * (PresentedGroup.of ⟨(i, j), hij⟩)⁻¹ *
            PresentedGroup.of ⟨(i, k), hij.trans hjk⟩ * PresentedGroup.of ⟨(i, j), hij⟩) =
          ⟨eElem i j k hij hjk, eElem_mem_FVP i j k hij hjk⟩ by ext; simp [eElem_def]]
      exact eElem_mem_GSubgroup i j k hij hjk
    have hq1 : (qGen j k hjk)⁻¹ * (qGen i j hij)⁻¹ * qGen i k (hij.trans hjk) *
        qGen i j hij = 1 :=
      (QuotientGroup.eq_one_iff _).mpr he_mem
    calc qGen i k (hij.trans hjk)
        = qGen i j hij * qGen j k hjk *
            ((qGen j k hjk)⁻¹ * (qGen i j hij)⁻¹ * qGen i k (hij.trans hjk) * qGen i j hij) *
            (qGen i j hij)⁻¹ := by group
      _ = qGen i j hij * qGen j k hjk * qGen i j hij := by rw [hq1, mul_one, hq_inv]
  let sQ : Fin (n - 1) → Q := fun a ↦ qGen (strand a) (strandSucc a) (Fin.lt_def.mpr (by simp))
  have hsQ_sq : ∀ a : Fin (n - 1), sQ a * sQ a = 1 := fun a ↦ hq_sq _ _ _
  have hsQ_braid : ∀ {a b : Fin (n - 1)}, a.1 + 1 = b.1 →
      sQ a * sQ b * sQ a = sQ b * sQ a * sQ b := fun {a b} hab ↦ by
    have hji_eq : strandSucc a = strand b := (strand_eq_strandSucc_of_succ hab).symm
    have hlt_ij : strand a < strand b := Fin.lt_def.mpr (by simp; omega)
    have hlt_jk : strand b < strandSucc b := Fin.lt_def.mpr (by simp)
    have hsQa : sQ a = qGen (strand a) (strand b) hlt_ij := by
      simp only [sQ, qGen]; congr 2; exact Subtype.ext (Prod.ext rfl hji_eq)
    rw [hsQa]
    exact (hq_e (strand a) (strand b) (strandSucc b) hlt_ij hlt_jk).symm.trans
      (hq_d (strand a) (strand b) (strandSucc b) hlt_ij hlt_jk)
  have hsQ_comm : ∀ {a b : Fin (n - 1)}, a.1 + 1 < b.1 → sQ a * sQ b = sQ b * sQ a := by
    intro a b hab
    have h13 : strand a ≠ strand b := Fin.ne_of_val_ne (by simp; omega)
    have h14 : strand a ≠ strandSucc b := Fin.ne_of_val_ne (by simp; omega)
    have h23 : strandSucc a ≠ strand b := Fin.ne_of_val_ne (by simp; omega)
    have h24 : strandSucc a ≠ strandSucc b := Fin.ne_of_val_ne (by simp; omega)
    let pa : PurePair n := ⟨(strand a, strandSucc a), Fin.lt_def.mpr (by simp)⟩
    let pb : PurePair n := ⟨(strand b, strandSucc b), Fin.lt_def.mpr (by simp)⟩
    change QuotientGroup.mk (PresentedGroup.of pa * PresentedGroup.of pb) =
      QuotientGroup.mk (PresentedGroup.of pb * PresentedGroup.of pa)
    congr 1
    exact fvpPresented_comm pa pb h13 h14 h23 h24
  let permToQ : Equiv.Perm (Fin n) →* Q :=
    (TauCeti.permCoxeterSystem n).lift ⟨sQ, fun a b ↦ by
      rcases eq_or_ne a b with rfl | hab
      · simp [hsQ_sq]
      · by_cases hadj : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a
        · rw [TauCeti.coxeterMatrixA_eq_three hadj]
          have h3 : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → (sQ i * sQ j) ^ 3 = 1 := by
            intro i j hij
            calc (sQ i * sQ j) ^ 3
                = (sQ i * sQ j * sQ i) * (sQ j * sQ i * sQ j) := by
                  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
              _ = (sQ j * sQ i * sQ j) * (sQ j * sQ i * sQ j) := by rw [hsQ_braid hij]
              _ = sQ j * (sQ i * (sQ j * sQ j) * sQ i) * sQ j := by simp only [mul_assoc]
              _ = 1 := by rw [hsQ_sq, mul_one, hsQ_sq, mul_one, hsQ_sq]
          rcases hadj with hab' | hba
          · exact h3 hab'
          · rw [← show (sQ b * sQ a)⁻¹ = sQ a * sQ b by
              rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (hsQ_sq b),
                inv_eq_of_mul_eq_one_right (hsQ_sq a)], inv_pow, h3 hba, inv_one]
        · have h2 : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a := by
            have := fun h : a.1 = b.1 ↦ hab (Fin.ext h); omega
          rw [TauCeti.coxeterMatrixA_eq_two h2]
          have hcomm : sQ a * sQ b = sQ b * sQ a :=
            h2.elim (fun h ↦ hsQ_comm (by omega)) (fun h ↦ (hsQ_comm (by omega)).symm)
          rw [pow_two, mul_assoc, ← mul_assoc (sQ b), ← hcomm, mul_assoc, hsQ_sq, mul_one, hsQ_sq]⟩
  have hcomp_swap : ∀ (i j : Fin n) (hij : i < j),
      permToQ (Equiv.swap i j) = qGen i j hij := by
    intro i j hij
    obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + 1 + d :=
      ⟨j.1 - i.1 - 1, by have := Fin.lt_def.mp hij; omega⟩
    induction d generalizing i j with
    | zero =>
      have hadj : j.1 = i.1 + 1 := by omega
      let a : Fin (n - 1) := ⟨i.1, by have := j.2; omega⟩
      have hswap : Equiv.swap i j = transposition a := by
        rw [transposition_eq_swap]
        congr 1
        · exact Fin.ext (by simp [a])
        · exact Fin.ext (by simp [a, hadj])
      rw [hswap, show permToQ (transposition a) = sQ a by
        simpa [permToQ] using (TauCeti.permCoxeterSystem n).lift_apply_simple _ a]
      simp only [sQ, qGen]; congr 2
      exact Subtype.ext (Prod.ext (Fin.ext (by simp [a])) (Fin.ext (by simp [a, hadj])))
    | succ d ih =>
      let j' : Fin n := ⟨j.1 - 1, by omega⟩; let r : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
      have hij' : i < j' := Fin.lt_def.mpr (by simp [j']; omega)
      have hj'j : j' < j := Fin.lt_def.mpr (by simp [j']; omega)
      have hswap_conj : Equiv.swap i j = Equiv.swap j' j * Equiv.swap i j' * Equiv.swap j' j := by
        have h := Equiv.mul_swap_eq_swap_mul (Equiv.swap j' j) i j'
        have h1 : Equiv.swap j' j * Equiv.swap i j' * Equiv.swap j' j =
            Equiv.swap (Equiv.swap j' j i) (Equiv.swap j' j j') := by
          rw [h, mul_assoc, Equiv.swap_mul_self, mul_one]
        rw [Equiv.swap_apply_of_ne_of_ne hij'.ne hij.ne, Equiv.swap_apply_left] at h1
        exact h1.symm
      rw [hswap_conj, map_mul, map_mul, ih i j' hij' (by simp [j']; omega)]
      have hq_r : permToQ (Equiv.swap j' j) = qGen j' j hj'j := by
        rw [show Equiv.swap j' j = transposition r by
          rw [transposition_eq_swap]
          congr 1
          · exact Fin.ext (by simp [j', r])
          · exact Fin.ext (by simp [r]; omega),
          show permToQ (transposition r) = sQ r by
            simpa [permToQ] using (TauCeti.permCoxeterSystem n).lift_apply_simple _ r]
        simp only [sQ, qGen]; congr 2
        exact Subtype.ext (Prod.ext (Fin.ext (by simp [r, j'])) (Fin.ext (by simp [r]; omega)))
      rw [hq_r, ← hq_d i j' j hij' hj'j]
  have hsec : permToQ.comp (fvpNuPresented n) = QuotientGroup.mk' N :=
    PresentedGroup.ext fun ⟨⟨i, j⟩, hij⟩ ↦ by
      simp only [MonoidHom.comp_apply, fvpNuPresented, PresentedGroup.toGroup.of]
      exact hcomp_swap i j hij
  intro x hx; rw [MonoidHom.mem_ker] at hx
  exact (QuotientGroup.eq_one_iff x).mp (by rw [← QuotientGroup.mk'_apply, ← hsec,
    MonoidHom.comp_apply, hx, map_one])

/-- The normal closure of $G_n$ in $FVP_n$ coincides with $X_n = FVP_n \cap FVK_n$ viewed as a
subgroup of $FVP_n$. -/
theorem normalClosure_GSubgroup_eq_subgroupOf_XSubgroup (n : ℕ) :
    Subgroup.normalClosure (GSubgroup n : Set (FVP n)) = (XSubgroup n).subgroupOf (FVP n) := by
  apply le_antisymm
  · have hnorm : ((XSubgroup n).subgroupOf (FVP n)).Normal := Subgroup.normal_subgroupOf
    exact Subgroup.normalClosure_le_normal (GSubgroup_le_subgroupOf_XSubgroup n)
  · intro p hp
    rw [Subgroup.mem_subgroupOf, XSubgroup_def, Subgroup.mem_inf] at hp
    rcases hp with ⟨_, hp_fvk⟩; rw [mem_FVK] at hp_fvk
    have hx_ker : (fvpPresentedEquiv n).symm p ∈ (fvpNuPresented n).ker := by
      rw [MonoidHom.mem_ker, ← permNu_fvpPresentedEquiv, MulEquiv.apply_symm_apply]; exact hp_fvk
    simpa using ker_fvpNuPresented_le_normalClosure n hx_ker

/-- Pushing the normal closure of $G_n$ in $FVP_n$ into $FVB_n$ recovers $X_n$. -/
theorem map_normalClosure_GSubgroup_eq_XSubgroup (n : ℕ) :
    (Subgroup.normalClosure (GSubgroup n : Set (FVP n))).map (FVP n).subtype = XSubgroup n := by
  rw [normalClosure_GSubgroup_eq_subgroupOf_XSubgroup, Subgroup.map_subgroupOf_eq_of_le]
  rw [XSubgroup_def]; exact inf_le_left

end NormalClosureGSubgroup

end Papers.arxiv_2306_11239
