module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gillen, Jonathan Michala,
   "Characterizing Rothe Diagrams", arXiv:2303.11392, https://arxiv.org/abs/2303.11392. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DoubleSchubert.FinitaryPerm
public import PaperLib.Combinatorics.Permutation.SchubertPolynomial.RotheDiagram
public import Mathlib.Data.PNat.Interval
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

/-!
# Foundations of Rothe Diagrams, Death Rays, Lehmer Codes, and the Southwest Rule

This module formalizes the foundational objects and Sections 1 and 2.1 of Ben Gillen and
Jonathan Michala, *Characterizing Rothe Diagrams* (`arXiv:2303.11392`), built over the finitary
symmetric group on $\mathbb{Z}^+ = \mathbb{N}^+$:

1. **Finitary permutations on $\mathbb{N}^+$** (`FinitaryPosPerm`): bridges `posPermEquivSymmInf`
   to `Combinatorics.DoubleSchubert.SymmInf` and `posPermToSymmZ` into
   `Combinatorics.IntPerm.symmPos`, plus concrete benchmark permutations `perm152869347`,
   `perm231`, and `perm251463`.
2. **Bubble and Rothe diagrams** (`BubbleDiagram`, `rotheDiagram`, `IsRotheDiagram`): finite
   subsets of $\mathbb{N}^+ \times \mathbb{N}^+$, diagram transposition `transpose`, the bridge to
   `Combinatorics.IntPerm.InRotheDiagram`, and the death ray characterizations of Rothe bubbles.
3. **Lehmer codes and row counts** (`rowCount`, `rowCountFinsupp`): identification of the row-count
   sequence of $\mathbb{D}(w)$ with the Lehmer code of $w$, injectivity of `rotheDiagram`, and
   unique realization for every finitely supported sequence in $\mathbb{N}^{\infty}$.
4. **Southwest rule and concrete benchmark diagrams** (`IsSouthwest`): proof that every Rothe
   diagram is southwest, together with exact computations for $\mathbb{D}(152869347)$,
   $\mathbb{D}(231)$, and the two non-Rothe diagrams $D_1$ and $D_2$.

## Main declarations

- `Papers.arxiv_2303_11392.FinitaryPosPerm`, `posPermEquivSymmInf`, `posPermToSymmZ`,
  `mem_symmPos_posPermToSymmZ`, `exists_pos_forall_apply_eq_self`, `ofFinPerm`,
  `perm152869347`, `perm231`, `perm251463`.
- `Papers.arxiv_2303_11392.BubbleDiagram`, `transpose`, `rotheDiagram`, `mem_rotheDiagram_iff`,
  `mem_rotheDiagram_iff_exists_inv`, `mem_rotheDiagram_iff_inRotheDiagram`,
  `rotheDiagram_transpose`, `IsRotheDiagram`.
- `Papers.arxiv_2303_11392.IsDeathRayOrigin`, `mem_rotheDiagram_iff_deathRayOrigin`,
  `mem_rotheDiagram_iff_not_hit_by_deathRay`.
- `Papers.arxiv_2303_11392.rowCount`, `rowCount_transpose`, `rowCountFinsupp`,
  `rowCount_rotheDiagram_eq_lehmerCode`, `rowCountFinsupp_rotheDiagram`, `rotheDiagram_injective`,
  `existsUnique_rotheDiagram_of_rowCount`.
- `Papers.arxiv_2303_11392.IsSouthwest`, `isSouthwest_iff`, `isSouthwest_transpose`,
  `isSouthwest_rotheDiagram`, `exRothe152869347`, `rotheDiagram_perm152869347`, `exRothe231`,
  `rotheDiagram_perm231`, `exD1`, `exD2`, `isSouthwest_exD1`, `not_isSouthwest_exD2`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1: `FinitaryPosPerm`,
  `BubbleDiagram`, `rotheDiagram`, `rowCount`, `rowCountFinsupp`,
  `existsUnique_rotheDiagram_of_rowCount`, `perm152869347`, `exRothe152869347`, `perm231`,
  `exRothe231`, `exD1`, `exD2`.
- Section 2: `IsDeathRayOrigin`, `mem_rotheDiagram_iff_deathRayOrigin`,
  `mem_rotheDiagram_iff_not_hit_by_deathRay`.
- Section 2.1: `IsSouthwest`, `isSouthwest_rotheDiagram`, `isSouthwest_exD1`,
  `not_isSouthwest_exD2`.
- Section 4: `perm251463`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11392

open PaperLib

section FinitaryPosPerm

/-- The finitary symmetric group $\mathfrak{S}_\infty$ on $\mathbb{Z}^+ = \mathbb{N}^+$. -/
abbrev FinitaryPosPerm : Type := Equiv.Perm.finitary ℕ+

private lemma finite_compl_fixedBy_permCongr {α β : Type*} (e : α ≃ β)
    {σ : Equiv.Perm α} (hσ : (MulAction.fixedBy α σ)ᶜ.Finite) :
    (MulAction.fixedBy β (e.permCongr σ))ᶜ.Finite := by
  refine (hσ.image e).subset fun b hb ↦ ?_
  refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
  intro hfix
  apply hb
  change e (σ (e.symm b)) = b
  rw [show σ (e.symm b) = e.symm b from hfix, e.apply_symm_apply]

/-- Conjugation along `OrderIso.pnatIsoNat : ℕ+ ≃o ℕ` gives a group isomorphism between
`FinitaryPosPerm` and `Combinatorics.DoubleSchubert.SymmInf`. -/
@[expose] def posPermEquivSymmInf : FinitaryPosPerm ≃* Combinatorics.DoubleSchubert.SymmInf where
  toFun w := ⟨OrderIso.pnatIsoNat.toEquiv.permCongrHom w.1, by
    exact Equiv.Perm.mem_finitary.mpr
      (finite_compl_fixedBy_permCongr OrderIso.pnatIsoNat.toEquiv
        (Equiv.Perm.mem_finitary.mp w.2))⟩
  invFun w := ⟨OrderIso.pnatIsoNat.toEquiv.symm.permCongrHom w.1, by
    exact Equiv.Perm.mem_finitary.mpr
      (finite_compl_fixedBy_permCongr OrderIso.pnatIsoNat.toEquiv.symm
        (Equiv.Perm.mem_finitary.mp w.2))⟩
  left_inv w := Subtype.ext (OrderIso.pnatIsoNat.toEquiv.permCongr.left_inv w.1)
  right_inv w := Subtype.ext (OrderIso.pnatIsoNat.toEquiv.permCongr.right_inv w.1)
  map_mul' u v := Subtype.ext (OrderIso.pnatIsoNat.toEquiv.permCongrHom.map_mul u.1 v.1)

@[simp, grind =]
theorem posPermEquivSymmInf_apply (w : FinitaryPosPerm) (k : ℕ) :
    ((posPermEquivSymmInf w : Combinatorics.DoubleSchubert.SymmInf) : Equiv.Perm ℕ) k =
      (w.1 k.succPNat).natPred :=
  rfl

@[simp, grind =]
theorem posPermEquivSymmInf_symm_apply_perm (w : FinitaryPosPerm) (k : ℕ) :
    ((posPermEquivSymmInf w : Combinatorics.DoubleSchubert.SymmInf) : Equiv.Perm ℕ).symm k =
      (w.1.symm k.succPNat).natPred :=
  rfl

/-- Evaluation of `w : FinitaryPosPerm` in `ℕ` expressed via `posPermEquivSymmInf`. -/
theorem val_apply_eq_posPermEquivSymmInf (w : FinitaryPosPerm) (i : ℕ+) :
    (w.1 i : ℕ) =
      ((posPermEquivSymmInf w : Combinatorics.DoubleSchubert.SymmInf) : Equiv.Perm ℕ)
        i.natPred + 1 := by
  rw [posPermEquivSymmInf_apply, PNat.succPNat_natPred, PNat.natPred_add_one]

/-- Evaluation of `w : FinitaryPosPerm` in `ℕ+` expressed via `posPermEquivSymmInf`. -/
theorem apply_eq_succPNat_posPermEquivSymmInf (w : FinitaryPosPerm) (i : ℕ+) :
    w.1 i =
      (((posPermEquivSymmInf w : Combinatorics.DoubleSchubert.SymmInf) : Equiv.Perm ℕ)
        i.natPred).succPNat :=
  PNat.eq (val_apply_eq_posPermEquivSymmInf w i)

private def posIntEquivPNat : ℕ+ ≃ {k : ℤ // 0 < k} where
  toFun n := ⟨(n : ℤ), Int.natCast_pos.mpr n.pos⟩
  invFun k := ⟨k.1.toNat, by have := k.2; omega⟩
  left_inv n := PNat.eq (by simp)
  right_inv k := Subtype.ext (by simp [Int.toNat_of_nonneg k.2.le])

/-- Group embedding of `FinitaryPosPerm` into `Equiv.Perm ℤ`, extending by the identity on
$\mathbb{Z}_{\le 0}$. -/
def posPermToSymmZ : FinitaryPosPerm →* Equiv.Perm ℤ where
  toFun w := w.1.extendDomain posIntEquivPNat
  map_one' := Equiv.Perm.extendDomain_refl posIntEquivPNat
  map_mul' u v := by
    ext k
    by_cases hk : 0 < k
    · let p : ℕ+ := ⟨k.toNat, by omega⟩
      have hp : (p : ℤ) = k := by simp [p, Int.toNat_of_nonneg hk.le]
      change Equiv.Perm.extendDomain (u.1 * v.1) posIntEquivPNat k =
        Equiv.Perm.extendDomain u.1 posIntEquivPNat
          (Equiv.Perm.extendDomain v.1 posIntEquivPNat k)
      rw [← hp]
      have hp1 : (posIntEquivPNat p : ℤ) = (p : ℤ) := rfl
      rw [← hp1, Equiv.Perm.extendDomain_apply_image, Equiv.Perm.extendDomain_apply_image,
        Equiv.Perm.extendDomain_apply_image]
      rfl
    · change Equiv.Perm.extendDomain (u.1 * v.1) posIntEquivPNat k =
        Equiv.Perm.extendDomain u.1 posIntEquivPNat
          (Equiv.Perm.extendDomain v.1 posIntEquivPNat k)
      rw [Equiv.Perm.extendDomain_apply_not_subtype _ posIntEquivPNat hk,
        Equiv.Perm.extendDomain_apply_not_subtype _ posIntEquivPNat hk,
        Equiv.Perm.extendDomain_apply_not_subtype _ posIntEquivPNat hk]

@[simp, grind =]
theorem posPermToSymmZ_apply_pnat (w : FinitaryPosPerm) (i : ℕ+) :
    posPermToSymmZ w (i : ℤ) = (w.1 i : ℤ) :=
  Equiv.Perm.extendDomain_apply_image w.1 posIntEquivPNat i

@[simp, grind =]
theorem posPermToSymmZ_apply_nonpos (w : FinitaryPosPerm) {k : ℤ} (hk : k ≤ 0) :
    posPermToSymmZ w k = k :=
  Equiv.Perm.extendDomain_apply_not_subtype w.1 posIntEquivPNat (not_lt.mpr hk)

@[simp, grind =]
theorem posPermToSymmZ_symm_apply_pnat (w : FinitaryPosPerm) (q : ℕ+) :
    (posPermToSymmZ w).symm (q : ℤ) = (w.1.symm q : ℤ) :=
  Equiv.Perm.extendDomain_apply_image w.1.symm posIntEquivPNat q

/-- The embedding `posPermToSymmZ` is injective. -/
theorem posPermToSymmZ_injective : Function.Injective posPermToSymmZ := by
  intro u v huv
  ext i
  have h := congrArg (fun σ : Equiv.Perm ℤ ↦ σ (i : ℤ)) huv
  simp only [posPermToSymmZ_apply_pnat, Nat.cast_inj, PNat.coe_inj] at h
  exact PNat.eq (congrArg PNat.val h)

/-- Every permutation in the image of `posPermToSymmZ` belongs to
`Combinatorics.IntPerm.symmPos`. -/
theorem mem_symmPos_posPermToSymmZ (w : FinitaryPosPerm) :
    posPermToSymmZ w ∈ Combinatorics.IntPerm.symmPos := by
  rw [Combinatorics.IntPerm.mem_symmPos_iff, Combinatorics.IntPerm.mem_symmZ_iff]
  refine ⟨((Equiv.Perm.mem_finitary.mp w.2).image (fun i : ℕ+ ↦ (i : ℤ))).subset
      fun k hk ↦ ?_, fun k hk ↦ posPermToSymmZ_apply_nonpos w hk⟩
  have hpos : 0 < k := by
    by_contra hle
    exact hk (posPermToSymmZ_apply_nonpos w (not_lt.mp hle))
  let p : ℕ+ := ⟨k.toNat, by omega⟩
  have hp : (p : ℤ) = k := by simp [p, Int.toNat_of_nonneg hpos.le]
  refine ⟨p, ?_, hp⟩
  intro hfix
  apply hk
  have hk2 : posPermToSymmZ w (p : ℤ) = (p : ℤ) := by
    rw [posPermToSymmZ_apply_pnat]
    exact congrArg (fun i : ℕ+ ↦ (i : ℤ)) hfix
  rwa [hp] at hk2

/-- Every finitary permutation on $\mathbb{N}^+$ fixes all elements from some `N : ℕ+` onward. -/
theorem exists_pos_forall_apply_eq_self (w : FinitaryPosPerm) :
    ∃ N : ℕ+, ∀ i : ℕ+, N ≤ i → w.1 i = i := by
  have : NoMaxOrder ℕ+ := ⟨fun a ↦ ⟨a + 1, PNat.lt_add_right a 1⟩⟩
  exact TauCeti.eventually_eq_self_of_finite_compl_fixedBy (Equiv.Perm.mem_finitary.mp w.2)

private def pnatFinEmbedding (n : ℕ) : Fin n ↪ ℕ+ where
  toFun i := i.val.succPNat
  inj' _ _ h := Fin.ext (Nat.succPNat_injective h)

/-- Canonical embedding of `Equiv.Perm (Fin n)` into `FinitaryPosPerm`, sending `k + 1 ↦ σ k + 1`
and fixing all `i > n`. -/
def ofFinPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : FinitaryPosPerm :=
  ⟨Equiv.Perm.viaFintypeEmbedding σ (pnatFinEmbedding n), Equiv.Perm.mem_finitary.mpr <|
    (Set.finite_range (pnatFinEmbedding n)).subset fun i hi ↦ by
      by_contra hnot
      exact hi (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ (pnatFinEmbedding n) hnot)⟩

theorem ofFinPerm_apply_succPNat {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (ofFinPerm n σ).1 k.val.succPNat = (σ k).val.succPNat :=
  Equiv.Perm.viaFintypeEmbedding_apply_image σ (pnatFinEmbedding n) k

theorem ofFinPerm_symm_apply_succPNat {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (ofFinPerm n σ).1.symm k.val.succPNat = (σ.symm k).val.succPNat :=
  (Equiv.symm_apply_eq _).mpr (by rw [ofFinPerm_apply_succPNat, Equiv.apply_symm_apply])

theorem ofFinPerm_apply_of_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ+} (hi : n < (i : ℕ)) :
    (ofFinPerm n σ).1 i = i := by
  refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ (pnatFinEmbedding n) ?_
  rintro ⟨k, hk⟩
  have hval := congrArg PNat.val hk
  change k.val + 1 = (i : ℕ) at hval
  omega

theorem ofFinPerm_symm_apply_of_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ+} (hi : n < (i : ℕ)) :
    (ofFinPerm n σ).1.symm i = i :=
  (Equiv.symm_apply_eq _).mpr (ofFinPerm_apply_of_gt σ hi).symm

private def fin9Fun152869347 : Fin 9 → Fin 9
  | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 7 | 4 => 5 | 5 => 8 | 6 => 2 | 7 => 3 | 8 => 6

private def fin9Inv152869347 : Fin 9 → Fin 9
  | 0 => 0 | 1 => 2 | 2 => 6 | 3 => 7 | 4 => 1 | 5 => 4 | 6 => 8 | 7 => 3 | 8 => 5

private def permFin152869347 : Equiv.Perm (Fin 9) :=
  ⟨fin9Fun152869347, fin9Inv152869347, by decide, by decide⟩

/-- The benchmark permutation $w = 152869347 \in \mathfrak{S}_\infty$ fixing all $i \ge 10$. -/
def perm152869347 : FinitaryPosPerm := ofFinPerm 9 permFin152869347

@[simp] theorem perm152869347_apply_1 : perm152869347.1 1 = 1 :=
  ofFinPerm_apply_succPNat permFin152869347 0
@[simp] theorem perm152869347_apply_2 : perm152869347.1 2 = 5 :=
  ofFinPerm_apply_succPNat permFin152869347 1
@[simp] theorem perm152869347_apply_3 : perm152869347.1 3 = 2 :=
  ofFinPerm_apply_succPNat permFin152869347 2
@[simp] theorem perm152869347_apply_4 : perm152869347.1 4 = 8 :=
  ofFinPerm_apply_succPNat permFin152869347 3
@[simp] theorem perm152869347_apply_5 : perm152869347.1 5 = 6 :=
  ofFinPerm_apply_succPNat permFin152869347 4
@[simp] theorem perm152869347_apply_6 : perm152869347.1 6 = 9 :=
  ofFinPerm_apply_succPNat permFin152869347 5
@[simp] theorem perm152869347_apply_7 : perm152869347.1 7 = 3 :=
  ofFinPerm_apply_succPNat permFin152869347 6
@[simp] theorem perm152869347_apply_8 : perm152869347.1 8 = 4 :=
  ofFinPerm_apply_succPNat permFin152869347 7
@[simp] theorem perm152869347_apply_9 : perm152869347.1 9 = 7 :=
  ofFinPerm_apply_succPNat permFin152869347 8

@[simp] theorem perm152869347_apply_ge {i : ℕ+} (hi : 10 ≤ i) : perm152869347.1 i = i :=
  ofFinPerm_apply_of_gt permFin152869347 hi

@[simp] theorem perm152869347_symm_apply_1 : perm152869347.1.symm 1 = 1 :=
  ofFinPerm_symm_apply_succPNat permFin152869347 0
@[simp] theorem perm152869347_symm_apply_2 : perm152869347.1.symm 2 = 3 :=
  ofFinPerm_symm_apply_succPNat permFin152869347 1
@[simp] theorem perm152869347_symm_apply_3 : perm152869347.1.symm 3 = 7 :=
  ofFinPerm_symm_apply_succPNat permFin152869347 2
@[simp] theorem perm152869347_symm_apply_4 : perm152869347.1.symm 4 = 8 :=
  ofFinPerm_symm_apply_succPNat permFin152869347 3
@[simp] theorem perm152869347_symm_apply_5 : perm152869347.1.symm 5 = 2 :=
  ofFinPerm_symm_apply_succPNat permFin152869347 4
@[simp] theorem perm152869347_symm_apply_6 : perm152869347.1.symm 6 = 5 :=
  ofFinPerm_symm_apply_succPNat permFin152869347 5
@[simp] theorem perm152869347_symm_apply_7 : perm152869347.1.symm 7 = 9 :=
  ofFinPerm_symm_apply_succPNat permFin152869347 6
@[simp] theorem perm152869347_symm_apply_8 : perm152869347.1.symm 8 = 4 :=
  ofFinPerm_symm_apply_succPNat permFin152869347 7
@[simp] theorem perm152869347_symm_apply_9 : perm152869347.1.symm 9 = 6 :=
  ofFinPerm_symm_apply_succPNat permFin152869347 8

@[simp] theorem perm152869347_symm_apply_ge {i : ℕ+} (hi : 10 ≤ i) :
    perm152869347.1.symm i = i :=
  ofFinPerm_symm_apply_of_gt permFin152869347 hi

private def fin3Fun231 : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 0
private def fin3Inv231 : Fin 3 → Fin 3 | 0 => 2 | 1 => 0 | 2 => 1

private def permFin231 : Equiv.Perm (Fin 3) :=
  ⟨fin3Fun231, fin3Inv231, by decide, by decide⟩

/-- The permutation $w = 231 \in \mathfrak{S}_\infty$ ($1 \mapsto 2, 2 \mapsto 3, 3 \mapsto 1$),
fixing all $i \ge 4$. -/
def perm231 : FinitaryPosPerm := ofFinPerm 3 permFin231

@[simp] theorem perm231_apply_1 : perm231.1 1 = 2 := ofFinPerm_apply_succPNat permFin231 0
@[simp] theorem perm231_apply_2 : perm231.1 2 = 3 := ofFinPerm_apply_succPNat permFin231 1
@[simp] theorem perm231_apply_3 : perm231.1 3 = 1 := ofFinPerm_apply_succPNat permFin231 2

@[simp] theorem perm231_apply_ge {i : ℕ+} (hi : 4 ≤ i) : perm231.1 i = i :=
  ofFinPerm_apply_of_gt permFin231 hi

@[simp] theorem perm231_symm_apply_1 : perm231.1.symm 1 = 3 :=
  ofFinPerm_symm_apply_succPNat permFin231 0
@[simp] theorem perm231_symm_apply_2 : perm231.1.symm 2 = 1 :=
  ofFinPerm_symm_apply_succPNat permFin231 1
@[simp] theorem perm231_symm_apply_3 : perm231.1.symm 3 = 2 :=
  ofFinPerm_symm_apply_succPNat permFin231 2

@[simp] theorem perm231_symm_apply_ge {i : ℕ+} (hi : 4 ≤ i) : perm231.1.symm i = i :=
  ofFinPerm_symm_apply_of_gt permFin231 hi

private def fin6Fun251463 : Fin 6 → Fin 6
  | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 3 | 4 => 5 | 5 => 2

private def fin6Inv251463 : Fin 6 → Fin 6
  | 0 => 2 | 1 => 0 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 4

private def permFin251463 : Equiv.Perm (Fin 6) :=
  ⟨fin6Fun251463, fin6Inv251463, by decide, by decide⟩

/-- The permutation $w = 251463 \in \mathfrak{S}_\infty$ fixing all $i \ge 7$. -/
def perm251463 : FinitaryPosPerm := ofFinPerm 6 permFin251463

@[simp] theorem perm251463_apply_1 : perm251463.1 1 = 2 :=
  ofFinPerm_apply_succPNat permFin251463 0
@[simp] theorem perm251463_apply_2 : perm251463.1 2 = 5 :=
  ofFinPerm_apply_succPNat permFin251463 1
@[simp] theorem perm251463_apply_3 : perm251463.1 3 = 1 :=
  ofFinPerm_apply_succPNat permFin251463 2
@[simp] theorem perm251463_apply_4 : perm251463.1 4 = 4 :=
  ofFinPerm_apply_succPNat permFin251463 3
@[simp] theorem perm251463_apply_5 : perm251463.1 5 = 6 :=
  ofFinPerm_apply_succPNat permFin251463 4
@[simp] theorem perm251463_apply_6 : perm251463.1 6 = 3 :=
  ofFinPerm_apply_succPNat permFin251463 5

@[simp] theorem perm251463_apply_ge {i : ℕ+} (hi : 7 ≤ i) : perm251463.1 i = i :=
  ofFinPerm_apply_of_gt permFin251463 hi

@[simp] theorem perm251463_symm_apply_1 : perm251463.1.symm 1 = 3 :=
  ofFinPerm_symm_apply_succPNat permFin251463 0
@[simp] theorem perm251463_symm_apply_2 : perm251463.1.symm 2 = 1 :=
  ofFinPerm_symm_apply_succPNat permFin251463 1
@[simp] theorem perm251463_symm_apply_3 : perm251463.1.symm 3 = 6 :=
  ofFinPerm_symm_apply_succPNat permFin251463 2
@[simp] theorem perm251463_symm_apply_4 : perm251463.1.symm 4 = 4 :=
  ofFinPerm_symm_apply_succPNat permFin251463 3
@[simp] theorem perm251463_symm_apply_5 : perm251463.1.symm 5 = 2 :=
  ofFinPerm_symm_apply_succPNat permFin251463 4
@[simp] theorem perm251463_symm_apply_6 : perm251463.1.symm 6 = 5 :=
  ofFinPerm_symm_apply_succPNat permFin251463 5

@[simp] theorem perm251463_symm_apply_ge {i : ℕ+} (hi : 7 ≤ i) : perm251463.1.symm i = i :=
  ofFinPerm_symm_apply_of_gt permFin251463 hi

end FinitaryPosPerm

section BubbleAndRotheDiagrams

/-- A finite bubble diagram $D \subset \mathbb{Z}^+ \times \mathbb{Z}^+$. -/
abbrev BubbleDiagram : Type := Finset (ℕ+ × ℕ+)

/-- Transposition of a bubble diagram, swapping row and column coordinates. -/
@[expose] def transpose (D : BubbleDiagram) : BubbleDiagram := D.image Prod.swap

theorem transpose_def (D : BubbleDiagram) : transpose D = D.image Prod.swap := rfl

@[simp, grind =]
theorem mem_transpose_iff {D : BubbleDiagram} {p : ℕ+ × ℕ+} :
    p ∈ transpose D ↔ p.swap ∈ D := by
  simp only [transpose, Finset.mem_image]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ by simpa using hq,
    fun hp ↦ ⟨p.swap, hp, Prod.swap_swap p⟩⟩

theorem mem_transpose_mk_iff {D : BubbleDiagram} {i j : ℕ+} :
    (i, j) ∈ transpose D ↔ (j, i) ∈ D :=
  mem_transpose_iff

@[simp]
theorem transpose_transpose (D : BubbleDiagram) : transpose (transpose D) = D := by
  ext p; simp

/-- Transposition on bubble diagrams is injective. -/
theorem transpose_injective : Function.Injective transpose :=
  Function.LeftInverse.injective transpose_transpose

@[simp]
theorem transpose_empty : transpose (∅ : BubbleDiagram) = ∅ := rfl

private noncomputable def posPermBound (w : FinitaryPosPerm) : ℕ+ :=
  Classical.choose (exists_pos_forall_apply_eq_self w)

private theorem apply_eq_self_of_posPermBound_le {w : FinitaryPosPerm} {i : ℕ+}
    (hi : posPermBound w ≤ i) : w.1 i = i :=
  Classical.choose_spec (exists_pos_forall_apply_eq_self w) i hi

private lemma lt_bound_of_in_rothe {w : FinitaryPosPerm} {N : ℕ+}
    (hN : ∀ x : ℕ+, N ≤ x → w.1 x = x) {i q : ℕ+} (hq : q < w.1 i) (hi : i < w.1.symm q) :
    i < N ∧ q < N := by
  have hsymm : ∀ x : ℕ+, N ≤ x → w.1.symm x = x := fun x hx ↦
    (Equiv.symm_apply_eq w.1).mpr (hN x hx).symm
  have hlt_map : ∀ x : ℕ+, x < N → w.1 x < N := fun x hx ↦ by
    by_contra! hge
    exact hx.not_ge ((w.1.injective (hN (w.1 x) hge)).symm ▸ hge)
  have hlt_symm_map : ∀ x : ℕ+, x < N → w.1.symm x < N := fun x hx ↦ by
    by_contra! hge
    exact hx.not_ge ((w.1.symm.injective (hsymm (w.1.symm x) hge)).symm ▸ hge)
  refine ⟨by_contra fun hni ↦ ?_, by_contra fun hnq ↦ ?_⟩
  · have hni' : N ≤ i := not_lt.mp hni
    rw [hN i hni'] at hq
    rcases lt_or_ge q N with hqN | hNq
    · exact absurd (hi.trans (hlt_symm_map q hqN)) hni'.not_gt
    · rw [hsymm q hNq] at hi
      exact hq.not_gt hi
  · have hnq' : N ≤ q := not_lt.mp hnq
    rw [hsymm q hnq'] at hi
    rcases lt_or_ge i N with hiN | hNi
    · exact absurd (lt_trans hq (hlt_map i hiN)) (not_lt.mpr hnq')
    · rw [hN i hNi] at hq
      exact hq.not_gt hi

/-- The Rothe diagram $\mathbb{D}(w) = \{(i, q) \in \mathbb{N}^+ \times \mathbb{N}^+ \mid
q < w(i) \wedge i < w^{-1}(q)\}$ of a finitary permutation $w \in \mathfrak{S}_\infty$. -/
noncomputable def rotheDiagram (w : FinitaryPosPerm) : BubbleDiagram :=
  (Finset.Ico 1 (posPermBound w) ×ˢ Finset.Ico 1 (posPermBound w)).filter fun p ↦
    p.2 < w.1 p.1 ∧ p.1 < w.1.symm p.2

@[simp, grind =]
theorem mem_rotheDiagram_iff {w : FinitaryPosPerm} {i q : ℕ+} :
    (i, q) ∈ rotheDiagram w ↔ q < w.1 i ∧ i < w.1.symm q := by
  simp only [rotheDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  refine ⟨fun h ↦ h.2, fun ⟨hq, hi⟩ ↦ ?_⟩
  have hbd := lt_bound_of_in_rothe (fun x hx ↦ apply_eq_self_of_posPermBound_le hx) hq hi
  exact ⟨⟨⟨bot_le, hbd.1⟩, ⟨bot_le, hbd.2⟩⟩, hq, hi⟩

theorem mem_rotheDiagram_prod_iff {w : FinitaryPosPerm} {p : ℕ+ × ℕ+} :
    p ∈ rotheDiagram w ↔ p.2 < w.1 p.1 ∧ p.1 < w.1.symm p.2 :=
  mem_rotheDiagram_iff

/-- Inversion characterization of membership in `rotheDiagram w`: $(i, q) \in \mathbb{D}(w)$ iff
there exists $j > i$ with $q = w_j < w_i$. -/
theorem mem_rotheDiagram_iff_exists_inv (w : FinitaryPosPerm) (i q : ℕ+) :
    (i, q) ∈ rotheDiagram w ↔ ∃ j : ℕ+, i < j ∧ q = w.1 j ∧ w.1 j < w.1 i := by
  rw [mem_rotheDiagram_iff]
  refine ⟨fun ⟨hq, hi⟩ ↦ ⟨w.1.symm q, hi, (w.1.apply_symm_apply q).symm, by simpa using hq⟩,
    fun ⟨j, hij, hqj, hwj⟩ ↦ ?_⟩
  subst hqj
  exact ⟨hwj, by simpa using hij⟩

/-- Compatibility of `rotheDiagram` with `Combinatorics.IntPerm.InRotheDiagram` via
`posPermToSymmZ`. -/
theorem mem_rotheDiagram_iff_inRotheDiagram (w : FinitaryPosPerm) (i q : ℕ+) :
    (i, q) ∈ rotheDiagram w ↔ Combinatorics.IntPerm.InRotheDiagram (posPermToSymmZ w) i q := by
  rw [mem_rotheDiagram_iff, Combinatorics.IntPerm.inRotheDiagram_iff,
    posPermToSymmZ_apply_pnat, posPermToSymmZ_symm_apply_pnat,
    Int.ofNat_lt, Int.ofNat_lt, PNat.coe_lt_coe, PNat.coe_lt_coe]

/-- Transposing the Rothe diagram of $w$ yields the Rothe diagram of $w^{-1}$. -/
theorem rotheDiagram_transpose (w : FinitaryPosPerm) :
    transpose (rotheDiagram w) = rotheDiagram w⁻¹ := by
  ext ⟨i, q⟩
  simp only [mem_transpose_iff, Prod.swap_prod_mk, mem_rotheDiagram_iff]
  exact and_comm

@[simp]
theorem rotheDiagram_one : rotheDiagram (1 : FinitaryPosPerm) = ∅ := by
  ext ⟨i, q⟩
  simp only [mem_rotheDiagram_iff, OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq,
    Finset.notMem_empty, iff_false, not_and, not_lt]
  intro h
  change (1 : Equiv.Perm ℕ+).symm q ≤ i
  change (1 : Equiv.Perm ℕ+)⁻¹ q ≤ i
  rw [inv_one, Equiv.Perm.coe_one, id_eq]
  exact h.le

/-- Any cell in the Rothe diagram of a permutation fixing $[N, \infty)$ lies in
$[1, N) \times [1, N)$. -/
theorem rotheDiagram_subset_Ico_product {w : FinitaryPosPerm} {N : ℕ+}
    (hN : ∀ i : ℕ+, N ≤ i → w.1 i = i) :
    rotheDiagram w ⊆ Finset.Ico 1 N ×ˢ Finset.Ico 1 N := by
  intro ⟨i, q⟩ hp
  rw [mem_rotheDiagram_iff] at hp
  have hbd := lt_bound_of_in_rothe hN hp.1 hp.2
  exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨bot_le, hbd.1⟩,
    Finset.mem_Ico.mpr ⟨bot_le, hbd.2⟩⟩

/-- Explicit Rothe diagram formula for `ofFinPerm n σ` as a finite image over `Fin n × Fin n`. -/
theorem rotheDiagram_ofFinPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    rotheDiagram (ofFinPerm n σ) =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦
        p.2 < σ p.1 ∧ p.1 < σ.symm p.2).image
        fun p ↦ (p.1.val.succPNat, p.2.val.succPNat) := by
  ext ⟨i, q⟩
  simp only [mem_rotheDiagram_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.ext_iff]
  constructor
  · rintro ⟨hq, hi⟩
    have hbd := lt_bound_of_in_rothe
      (N := n.succPNat) (fun x hx ↦ ofFinPerm_apply_of_gt σ hx) hq hi
    have h1 : (i : ℕ) < n + 1 := by
      simpa [Nat.succPNat_coe] using (PNat.coe_lt_coe i n.succPNat).mpr hbd.1
    have h2 : (q : ℕ) < n + 1 := by
      simpa [Nat.succPNat_coe] using (PNat.coe_lt_coe q n.succPNat).mpr hbd.2
    have hipos := i.pos
    have hqpos := q.pos
    let a : Fin n := ⟨i.natPred, by rw [PNat.natPred]; omega⟩
    let b : Fin n := ⟨q.natPred, by rw [PNat.natPred]; omega⟩
    have ha : a.val.succPNat = i := PNat.succPNat_natPred i
    have hb : b.val.succPNat = q := PNat.succPNat_natPred q
    refine ⟨(a, b), ⟨?_, ?_⟩, ha, hb⟩
    · rw [← ha, ofFinPerm_apply_succPNat, ← hb, Nat.succPNat_lt_succPNat] at hq
      exact hq
    · rw [← hb, ofFinPerm_symm_apply_succPNat, ← ha, Nat.succPNat_lt_succPNat] at hi
      exact hi
  · rintro ⟨⟨a, b⟩, ⟨hq, hi⟩, rfl, rfl⟩
    rw [ofFinPerm_apply_succPNat, ofFinPerm_symm_apply_succPNat,
      Nat.succPNat_lt_succPNat, Nat.succPNat_lt_succPNat]
    exact ⟨hq, hi⟩

/-- Predicate asserting that a finite bubble diagram $D$ is the Rothe diagram of some
permutation $w \in \mathfrak{S}_\infty$. -/
@[expose] def IsRotheDiagram (D : BubbleDiagram) : Prop :=
  ∃ w : FinitaryPosPerm, D = rotheDiagram w

theorem isRotheDiagram_iff {D : BubbleDiagram} :
    IsRotheDiagram D ↔ ∃ w : FinitaryPosPerm, D = rotheDiagram w :=
  Iff.rfl

@[simp]
theorem isRotheDiagram_rotheDiagram (w : FinitaryPosPerm) :
    IsRotheDiagram (rotheDiagram w) :=
  ⟨w, rfl⟩

theorem isRotheDiagram_empty : IsRotheDiagram (∅ : BubbleDiagram) :=
  ⟨1, rotheDiagram_one.symm⟩

theorem IsRotheDiagram.transpose {D : BubbleDiagram} (h : IsRotheDiagram D) :
    IsRotheDiagram (transpose D) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w⁻¹, rotheDiagram_transpose w⟩

end BubbleAndRotheDiagrams

section DeathRays

/-- A cell $(a, b) \in \mathbb{N}^+ \times \mathbb{N}^+$ is a death ray origin for $w$ if
$w(a) = b$. -/
@[expose] def IsDeathRayOrigin (w : FinitaryPosPerm) (a b : ℕ+) : Prop :=
  w.1 a = b

theorem isDeathRayOrigin_def (w : FinitaryPosPerm) (a b : ℕ+) :
    IsDeathRayOrigin w a b ↔ w.1 a = b :=
  Iff.rfl

@[simp, grind =]
theorem isDeathRayOrigin_iff {w : FinitaryPosPerm} {a b : ℕ+} :
    IsDeathRayOrigin w a b ↔ w.1 a = b :=
  Iff.rfl

/-- Death ray origin characterization of Rothe diagram cells: $(i, q) \in \mathbb{D}(w)$ iff
it lies strictly to the left of a death ray origin in row $i$ and strictly below a death ray
origin in column $q$. -/
theorem mem_rotheDiagram_iff_deathRayOrigin (w : FinitaryPosPerm) (i q : ℕ+) :
    (i, q) ∈ rotheDiagram w ↔
      (∃ a : ℕ+, IsDeathRayOrigin w i a ∧ q < a) ∧
        (∃ j : ℕ+, IsDeathRayOrigin w j q ∧ i < j) := by
  rw [mem_rotheDiagram_iff]
  refine ⟨fun ⟨hq, hi⟩ ↦ ⟨⟨w.1 i, rfl, hq⟩, ⟨w.1.symm q, w.1.apply_symm_apply q, hi⟩⟩,
    fun ⟨⟨a, ha, hqa⟩, ⟨j, hj, hij⟩⟩ ↦ ?_⟩
  rw [isDeathRayOrigin_iff] at ha hj
  refine ⟨ha ▸ hqa, ?_⟩
  have hj' : j = w.1.symm q := (Equiv.eq_symm_apply w.1).mpr hj
  exact hj' ▸ hij

/-- Death-ray striking characterization: $(i, q) \in \mathbb{D}(w)$ iff no death ray origin
$(a, w(a))$ strikes $(i, q)$ upward along column $q$ or rightward along row $i$. -/
theorem mem_rotheDiagram_iff_not_hit_by_deathRay (w : FinitaryPosPerm) (i q : ℕ+) :
    (i, q) ∈ rotheDiagram w ↔
      ¬ ∃ a : ℕ+, (a ≤ i ∧ w.1 a = q) ∨ (a = i ∧ w.1 a ≤ q) := by
  rw [mem_rotheDiagram_iff]
  refine ⟨fun ⟨hq, hi⟩ ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · rcases ha with ⟨hai, rfl⟩ | ⟨rfl, hwa⟩
    · simp only [Equiv.symm_apply_apply] at hi
      exact hi.not_ge hai
    · exact hq.not_ge hwa
  · by_contra hle
    exact h ⟨i, Or.inr ⟨rfl, not_lt.mp hle⟩⟩
  · by_contra hle
    exact h ⟨w.1.symm q, Or.inl ⟨not_lt.mp hle, w.1.apply_symm_apply q⟩⟩

end DeathRays

section LehmerCodeAndRowCounts

/-- The number of bubbles in row $i \in \mathbb{N}^+$ of a bubble diagram $D$. -/
@[expose] def rowCount (D : BubbleDiagram) (i : ℕ+) : ℕ :=
  (D.filter (·.1 = i)).card

theorem rowCount_def (D : BubbleDiagram) (i : ℕ+) :
    rowCount D i = (D.filter (·.1 = i)).card :=
  rfl

/-- Row counts of `transpose D` equal column counts of `D`. -/
theorem rowCount_transpose (D : BubbleDiagram) (j : ℕ+) :
    rowCount (transpose D) j = (D.filter (·.2 = j)).card := by
  rw [rowCount_def]
  refine Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, mem_transpose_iff] at hp ⊢
    exact ⟨hp.1, by simpa using hp.2⟩
  · simp only [Finset.mem_filter] at hq
    exact ⟨q.swap, Finset.mem_filter.mpr
      ⟨mem_transpose_iff.mpr (by simpa using hq.1), by simpa using hq.2⟩, Prod.swap_swap q⟩

/-- The row-count sequence of a bubble diagram $D$ packaged as a finitely supported function
$\mathbb{N}_0 \to_0 \mathbb{N}_0$ sending $k \mapsto \mathrm{rowCount}\,D\,(k + 1)$. -/
@[expose] def rowCountFinsupp (D : BubbleDiagram) : ℕ →₀ ℕ where
  support := (D.image Prod.fst).image PNat.natPred
  toFun k := rowCount D k.succPNat
  mem_support_toFun k := by
    simp only [Finset.mem_image, ne_eq, rowCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · rintro ⟨i, ⟨p, hpD, rfl⟩, rfl⟩ h
      exact h hpD (PNat.succPNat_natPred p.1).symm
    · intro hne
      push Not at hne
      obtain ⟨p, hpD, hpk⟩ := hne
      exact ⟨p.1, ⟨p, hpD, rfl⟩, by rw [hpk, Nat.natPred_succPNat]⟩

@[simp, grind =]
theorem rowCountFinsupp_apply (D : BubbleDiagram) (k : ℕ) :
    rowCountFinsupp D k = rowCount D k.succPNat :=
  rfl

/-- The number of bubbles in row $i$ of $\mathbb{D}(w)$ equals the $(i - 1)$-th entry of the
Lehmer code of `posPermEquivSymmInf w`. -/
theorem rowCount_rotheDiagram_eq_lehmerCode (w : FinitaryPosPerm) (i : ℕ+) :
    rowCount (rotheDiagram w) i =
      Combinatorics.DoubleSchubert.lehmerCode (posPermEquivSymmInf w) i.natPred := by
  rw [rowCount_def, Combinatorics.DoubleSchubert.lehmerCode_apply]
  refine Finset.card_bij (fun p _ ↦ (p.1.natPred, (w.1.symm p.2).natPred))
    (fun ⟨a, q⟩ hp ↦ ?_) (fun ⟨a₁, q₁⟩ _ ⟨a₂, q₂⟩ _ h ↦ ?_) (fun ⟨u, v⟩ hp ↦ ?_)
  · simp only [Finset.mem_filter, mem_rotheDiagram_iff] at hp
    rcases hp with ⟨⟨hq, ha⟩, rfl⟩
    refine Finset.mem_filter.mpr ⟨Combinatorics.DoubleSchubert.mem_inversionFinset_iff.mpr
      ⟨PNat.natPred_lt_natPred.mpr ha, ?_⟩, rfl⟩
    rw [posPermEquivSymmInf_apply, posPermEquivSymmInf_apply, PNat.succPNat_natPred,
      PNat.succPNat_natPred, w.1.apply_symm_apply]
    exact PNat.natPred_lt_natPred.mpr hq
  · simp only [Prod.mk.injEq, PNat.natPred_inj] at h
    exact Prod.ext h.1 (w.1.symm.injective h.2)
  · simp only [Finset.mem_filter, Combinatorics.DoubleSchubert.mem_inversionFinset_iff] at hp
    rcases hp with ⟨⟨huv, hwv⟩, rfl⟩
    rw [posPermEquivSymmInf_apply, posPermEquivSymmInf_apply, PNat.natPred_lt_natPred,
      PNat.succPNat_natPred] at hwv
    refine ⟨(i, w.1 v.succPNat), Finset.mem_filter.mpr ⟨mem_rotheDiagram_iff.mpr
      ⟨hwv, ?_⟩, rfl⟩, ?_⟩
    · exact PNat.natPred_lt_natPred.mp (by simpa using huv)
    · simp

/-- Identification of the row-count vector of $\mathbb{D}(w)$ with the Lehmer code of
`posPermEquivSymmInf w`. -/
theorem rowCountFinsupp_rotheDiagram (w : FinitaryPosPerm) :
    rowCountFinsupp (rotheDiagram w) =
      Combinatorics.DoubleSchubert.lehmerCode (posPermEquivSymmInf w) := by
  ext k
  rw [rowCountFinsupp_apply, rowCount_rotheDiagram_eq_lehmerCode, Nat.natPred_succPNat]

/-- Different finitary permutations have different Rothe diagrams. -/
theorem rotheDiagram_injective : Function.Injective rotheDiagram := by
  intro u v huv
  have h := congrArg rowCountFinsupp huv
  rw [rowCountFinsupp_rotheDiagram, rowCountFinsupp_rotheDiagram] at h
  exact posPermEquivSymmInf.injective (Combinatorics.DoubleSchubert.lehmerCode_injective h)

/-- Lehmer's bijection for diagrams: for every finitely supported sequence
$a : \mathbb{N}_0 \to_0 \mathbb{N}_0$, there is a unique Rothe diagram with row counts $a$. -/
theorem existsUnique_rotheDiagram_of_rowCount (a : ℕ →₀ ℕ) :
    ∃! D : BubbleDiagram, IsRotheDiagram D ∧ rowCountFinsupp D = a := by
  let w : FinitaryPosPerm :=
    posPermEquivSymmInf.symm (Combinatorics.DoubleSchubert.lehmerCodeEquiv.symm a)
  refine ⟨rotheDiagram w, ⟨isRotheDiagram_rotheDiagram w, ?_⟩, fun D hD ↦ ?_⟩
  · rw [rowCountFinsupp_rotheDiagram, MulEquiv.apply_symm_apply,
      Combinatorics.DoubleSchubert.lehmerCode_lehmerCodeEquiv_symm]
  · obtain ⟨⟨w', rfl⟩, hrow⟩ := hD
    have hrow' : rowCountFinsupp (rotheDiagram w') = rowCountFinsupp (rotheDiagram w) := by
      rw [hrow, rowCountFinsupp_rotheDiagram, MulEquiv.apply_symm_apply,
        Combinatorics.DoubleSchubert.lehmerCode_lehmerCodeEquiv_symm]
    rw [rowCountFinsupp_rotheDiagram, rowCountFinsupp_rotheDiagram] at hrow'
    have hw : w' = w :=
      posPermEquivSymmInf.injective (Combinatorics.DoubleSchubert.lehmerCode_injective hrow')
    rw [hw]

end LehmerCodeAndRowCounts

section SouthwestAndExamples

/-- A bubble diagram $D \subset \mathbb{N}^+ \times \mathbb{N}^+$ satisfies the southwest rule if
whenever $(i, j) \in D$ and $(i', j') \in D$, the cell $(\min(i, i'), \min(j, j'))$ also lies
in $D$. -/
@[expose] def IsSouthwest (D : BubbleDiagram) : Prop :=
  ∀ ⦃i j i' j' : ℕ+⦄, (i, j) ∈ D → (i', j') ∈ D → (min i i', min j j') ∈ D

@[simp, grind =]
theorem isSouthwest_iff {D : BubbleDiagram} :
    IsSouthwest D ↔ ∀ ⦃i j i' j' : ℕ+⦄, (i, j) ∈ D → (i', j') ∈ D → (min i i', min j j') ∈ D :=
  Iff.rfl

/-- The southwest rule is invariant under diagram transposition. -/
theorem isSouthwest_transpose {D : BubbleDiagram} :
    IsSouthwest (transpose D) ↔ IsSouthwest D := by
  refine ⟨fun h i j i' j' hij hij' ↦ ?_, fun h i j i' j' hij hij' ↦ ?_⟩
  · have := h (mem_transpose_mk_iff.mpr hij) (mem_transpose_mk_iff.mpr hij')
    exact mem_transpose_mk_iff.mp this
  · exact mem_transpose_mk_iff.mpr (h (mem_transpose_mk_iff.mp hij) (mem_transpose_mk_iff.mp hij'))

theorem IsSouthwest.transpose {D : BubbleDiagram} (h : IsSouthwest D) :
    IsSouthwest (transpose D) :=
  isSouthwest_transpose.mpr h

/-- Every Rothe diagram satisfies the southwest rule. -/
theorem isSouthwest_rotheDiagram (w : FinitaryPosPerm) : IsSouthwest (rotheDiagram w) := by
  intro i j i' j' hij hij'
  rw [mem_rotheDiagram_iff] at hij hij' ⊢
  refine ⟨?_, ?_⟩
  · rcases min_cases i i' with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; exact lt_of_le_of_lt (min_le_left j j') hij.1
    · rw [hmin]; exact lt_of_le_of_lt (min_le_right j j') hij'.1
  · rcases min_cases j j' with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; exact lt_of_le_of_lt (min_le_left i i') hij.2
    · rw [hmin]; exact lt_of_le_of_lt (min_le_right i i') hij'.2

/-- The explicit 12-bubble Rothe diagram $\mathbb{D}(152869347)$. -/
@[expose] def exRothe152869347 : BubbleDiagram :=
  {(2, 2), (2, 3), (2, 4), (4, 3), (4, 4), (4, 6), (4, 7), (5, 3), (5, 4), (6, 3), (6, 4), (6, 7)}

/-- Verification that `rotheDiagram perm152869347` equals `exRothe152869347`. -/
theorem rotheDiagram_perm152869347 : rotheDiagram perm152869347 = exRothe152869347 := by
  rw [perm152869347, rotheDiagram_ofFinPerm]
  decide

/-- The explicit 2-bubble Rothe diagram $\mathbb{D}(231) = \{(1, 1), (2, 1)\}$. -/
@[expose] def exRothe231 : BubbleDiagram := {(1, 1), (2, 1)}

/-- Verification that `rotheDiagram perm231` equals `exRothe231`. -/
theorem rotheDiagram_perm231 : rotheDiagram perm231 = exRothe231 := by
  rw [perm231, rotheDiagram_ofFinPerm]
  decide

/-- The non-Rothe benchmark diagram $D_1 = \{(1, 1), (2, 2)\}$. -/
@[expose] def exD1 : BubbleDiagram := {(1, 1), (2, 2)}

/-- The non-Rothe benchmark diagram $D_2 = \{(1, 2), (2, 1)\}$. -/
@[expose] def exD2 : BubbleDiagram := {(1, 2), (2, 1)}

/-- The diagram $D_1$ satisfies the southwest rule. -/
theorem isSouthwest_exD1 : IsSouthwest exD1 := by
  intro i j i' j' hij hij'
  simp only [exD1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hij hij' ⊢
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The diagram $D_2$ fails the southwest rule because $(1, 1) \notin D_2$. -/
theorem not_isSouthwest_exD2 : ¬ IsSouthwest exD2 := by
  intro h
  have hmem := h (by simp [exD2] : (1, 2) ∈ exD2) (by simp [exD2] : (2, 1) ∈ exD2)
  simp [exD2] at hmem

/-- The diagram $D_1$ is not a Rothe diagram, as it shares the row counts of $\mathbb{D}(231)$
without equaling $\mathbb{D}(231)$. -/
theorem not_isRotheDiagram_exD1 : ¬ IsRotheDiagram exD1 := by
  rintro ⟨w, hw⟩
  have hrow : rowCountFinsupp exD1 = rowCountFinsupp exRothe231 := by
    ext k
    rcases lt_or_ge k 2 with hk | hk
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
    · have hk' : (3 : ℕ) ≤ k + 1 := by omega
      simp only [rowCountFinsupp_apply, rowCount_def]
      have hf1 : exD1.filter (·.1 = k.succPNat) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p hp hpk ↦ by
          simp only [exD1, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · have : (1 : ℕ) = k + 1 := congrArg PNat.val hpk; omega
          · have : (2 : ℕ) = k + 1 := congrArg PNat.val hpk; omega
      have hf2 : exRothe231.filter (·.1 = k.succPNat) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p hp hpk ↦ by
          simp only [exRothe231, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · have : (1 : ℕ) = k + 1 := congrArg PNat.val hpk; omega
          · have : (2 : ℕ) = k + 1 := congrArg PNat.val hpk; omega
      rw [hf1, hf2]
  obtain ⟨D, _, huniq⟩ := existsUnique_rotheDiagram_of_rowCount (rowCountFinsupp exRothe231)
  have h1 : exD1 = D := huniq exD1 ⟨⟨w, hw⟩, hrow⟩
  have h2 : exRothe231 = D := huniq exRothe231 ⟨⟨perm231, rotheDiagram_perm231.symm⟩, rfl⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- The diagram $D_2$ is not a Rothe diagram, as it violates the southwest rule. -/
theorem not_isRotheDiagram_exD2 : ¬ IsRotheDiagram exD2 := by
  rintro ⟨w, hw⟩
  exact not_isSouthwest_exD2 (hw ▸ isSouthwest_rotheDiagram w)

end SouthwestAndExamples

end Papers.arxiv_2303_11392
