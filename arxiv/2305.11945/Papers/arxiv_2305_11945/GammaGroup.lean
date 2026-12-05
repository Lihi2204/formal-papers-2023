module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# The Group `\Gamma_n^4`: Presentation, Dihedral Action, and Universal Property

This module formalizes the presentation, dihedral `D_4` action, and universal mapping property of
the group `\Gamma_n^4` from Section 3 of *The photography method: solving pentagon equation*
(`arXiv:2305.11945`).

For each `n : ℕ`, `\Gamma_n^4` is presented by generators `d_{(ijkl)}` indexed by ordered
quadruples of pairwise distinct elements of `Fin n`, subject to four families of relations:
1. Involution: `d_{(ijkl)}^2 = 1`;
2. Far commutativity: `d_{(ijkl)} d_{(stuv)} = d_{(stuv)} d_{(ijkl)}` whenever
   `|\{i,j,k,l\} \cap \{s,t,u,v\}| < 3`;
3. Pentagon relation: `d_{(ijkl)} d_{(ijlm)} d_{(jklm)} d_{(ijkm)} d_{(iklm)} = 1` for
   pairwise distinct `i, j, k, l, m`;
4. Dihedral `D_4` symmetry: `d_{(ijkl)}` is invariant under the canonical action of
   `DihedralGroup 4` on cyclic quadruples `(i, j, k, l)`.

## Main declarations

- `DistinctQuad`: ordered quadruples `(i, j, k, l)` of pairwise distinct indices in `Fin n`.
- `DistinctQuad.support`, `DistinctQuad.card_support`: the underlying 4-element `Finset (Fin n)`.
- `DistinctQuad.symmKJIL` .. `DistinctQuad.symmLIJK`: the seven non-identity dihedral `D_4`
  symmetries of a quadruple.
- `DistinctQuad.instMulActionDihedralGroup`: left action `MulAction (DihedralGroup 4)
  (DistinctQuad n)` with `r 1` acting as `symmJKLI` and `sr 0` acting as `symmKJIL`.
- `DistinctPent`: ordered 5-tuples `(i, j, k, l, m)` of pairwise distinct indices in `Fin n`.
- `Gamma4RelPred`, `Gamma4Rel`: the defining relators of `\Gamma_n^4` on
  `FreeGroup (DistinctQuad n)`.
- `Gamma4`: the presented group `\Gamma_n^4 := PresentedGroup (Gamma4Rel n)`.
- `dQuad`: the canonical generator `d_{(ijkl)} : Gamma4 n`.
- `Gamma4.lift`, `Gamma4.lift_dQuad`, `Gamma4.ext`: universal property of `Gamma4 n`.
- `dQuad_sq`, `dQuad_comm_of_card_inter_lt_three`, `dQuad_pentagon`, `dQuad_symm_*`,
  `dQuad_dihedral_smul`: the four defining relation families and dihedral invariance in `Gamma4 n`.
- `subsingleton_gamma4_of_lt_four`: triviality of `Gamma4 n` when `n < 4`.

## Source correspondence

- Definition `\ref{def-n-4}` (Section 3, lines 743–756): `DistinctQuad`, `Gamma4Rel`,
  `Gamma4`, `dQuad`, `dQuad_sq`, `dQuad_comm_of_card_inter_lt_three`, `dQuad_pentagon`,
  `dQuad_symm_*`, and `dQuad_dihedral_smul`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_11945

@[expose] public section

section DistinctQuad

/-- An ordered quadruple `(i, j, k, l)` of pairwise distinct elements of `Fin n`. -/
@[ext]
structure DistinctQuad (n : ℕ) where
  /-- First vertex index of the ordered quadruple. -/
  i : Fin n
  /-- Second vertex index of the ordered quadruple. -/
  j : Fin n
  /-- Third vertex index of the ordered quadruple. -/
  k : Fin n
  /-- Fourth vertex index of the ordered quadruple. -/
  l : Fin n
  /-- Distinctness of the first and second indices. -/
  hij : i ≠ j
  /-- Distinctness of the first and third indices. -/
  hik : i ≠ k
  /-- Distinctness of the first and fourth indices. -/
  hil : i ≠ l
  /-- Distinctness of the second and third indices. -/
  hjk : j ≠ k
  /-- Distinctness of the second and fourth indices. -/
  hjl : j ≠ l
  /-- Distinctness of the third and fourth indices. -/
  hkl : k ≠ l

namespace DistinctQuad

variable {n : ℕ}

/-- The underlying 4-element subset `{i, j, k, l} ⊆ Fin n` of a `DistinctQuad n`. -/
def support (q : DistinctQuad n) : Finset (Fin n) :=
  {q.i, q.j, q.k, q.l}

/-- Unfolding lemma for `DistinctQuad.support`. -/
@[simp, grind =]
theorem support_def (q : DistinctQuad n) :
    q.support = {q.i, q.j, q.k, q.l} :=
  rfl

/-- The underlying subset of a `DistinctQuad n` has cardinality `4`. -/
theorem card_support (q : DistinctQuad n) : q.support.card = 4 := by
  have hi : q.i ∉ ({q.j, q.k, q.l} : Finset (Fin n)) := by
    simp [q.hij, q.hik, q.hil]
  have hj : q.j ∉ ({q.k, q.l} : Finset (Fin n)) := by
    simp [q.hjk, q.hjl]
  have hk : q.k ∉ ({q.l} : Finset (Fin n)) := by
    simp [q.hkl]
  rw [support_def, Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj,
    Finset.card_insert_of_notMem hk, Finset.card_singleton]

/-- Dihedral reflection `(i, j, k, l) ↦ (k, j, i, l)`. -/
def symmKJIL (q : DistinctQuad n) : DistinctQuad n where
  i := q.k
  j := q.j
  k := q.i
  l := q.l
  hij := q.hjk.symm
  hik := q.hik.symm
  hil := q.hkl
  hjk := q.hij.symm
  hjl := q.hjl
  hkl := q.hil

/-- Dihedral reflection `(i, j, k, l) ↦ (i, l, k, j)`. -/
def symmILKJ (q : DistinctQuad n) : DistinctQuad n where
  i := q.i
  j := q.l
  k := q.k
  l := q.j
  hij := q.hil
  hik := q.hik
  hil := q.hij
  hjk := q.hkl.symm
  hjl := q.hjl.symm
  hkl := q.hjk.symm

/-- Dihedral half-turn rotation `(i, j, k, l) ↦ (k, l, i, j)`. -/
def symmKLIJ (q : DistinctQuad n) : DistinctQuad n where
  i := q.k
  j := q.l
  k := q.i
  l := q.j
  hij := q.hkl
  hik := q.hik.symm
  hil := q.hjk.symm
  hjk := q.hil.symm
  hjl := q.hjl.symm
  hkl := q.hij

/-- Dihedral quarter-turn rotation `(i, j, k, l) ↦ (j, k, l, i)`. -/
def symmJKLI (q : DistinctQuad n) : DistinctQuad n where
  i := q.j
  j := q.k
  k := q.l
  l := q.i
  hij := q.hjk
  hik := q.hjl
  hil := q.hij.symm
  hjk := q.hkl
  hjl := q.hik.symm
  hkl := q.hil.symm

/-- Dihedral reflection `(i, j, k, l) ↦ (j, i, l, k)`. -/
def symmJILK (q : DistinctQuad n) : DistinctQuad n where
  i := q.j
  j := q.i
  k := q.l
  l := q.k
  hij := q.hij.symm
  hik := q.hjl
  hil := q.hjk
  hjk := q.hil
  hjl := q.hik
  hkl := q.hkl.symm

/-- Dihedral reversal `(i, j, k, l) ↦ (l, k, j, i)`. -/
def symmLKJI (q : DistinctQuad n) : DistinctQuad n where
  i := q.l
  j := q.k
  k := q.j
  l := q.i
  hij := q.hkl.symm
  hik := q.hjl.symm
  hil := q.hil.symm
  hjk := q.hjk.symm
  hjl := q.hik.symm
  hkl := q.hij.symm

/-- Dihedral three-quarter-turn rotation `(i, j, k, l) ↦ (l, i, j, k)`. -/
def symmLIJK (q : DistinctQuad n) : DistinctQuad n where
  i := q.l
  j := q.i
  k := q.j
  l := q.k
  hij := q.hil.symm
  hik := q.hjl.symm
  hil := q.hkl.symm
  hjk := q.hij
  hjl := q.hik
  hkl := q.hjk

/-- Rotational part `r a` of the `DihedralGroup 4` action on `DistinctQuad n`, with `r 1`
acting as `symmJKLI : (i, j, k, l) ↦ (j, k, l, i)`. -/
def rotQuad (a : ZMod 4) (q : DistinctQuad n) : DistinctQuad n :=
  match a.val with
  | 0 => q
  | 1 => q.symmJKLI
  | 2 => q.symmKLIJ
  | _ => q.symmLIJK

/-- Reflection part `sr a` of the `DihedralGroup 4` action on `DistinctQuad n`, with `sr 0`
acting as `symmKJIL : (i, j, k, l) ↦ (k, j, i, l)`. -/
def reflQuad (a : ZMod 4) (q : DistinctQuad n) : DistinctQuad n :=
  match a.val with
  | 0 => q.symmKJIL
  | 1 => q.symmLKJI
  | 2 => q.symmILKJ
  | _ => q.symmJILK

/-- Action of `DihedralGroup 4` on `DistinctQuad n`. -/
def dihedralSmul (g : DihedralGroup 4) (q : DistinctQuad n) : DistinctQuad n :=
  match g with
  | .r a => rotQuad a q
  | .sr a => reflQuad a q

/-- Left action of `DihedralGroup 4` on ordered quadruples `DistinctQuad n`. -/
instance instMulActionDihedralGroup : MulAction (DihedralGroup 4) (DistinctQuad n) where
  smul := dihedralSmul
  one_smul _ := rfl
  mul_smul g h q := by
    cases g with
    | r a =>
      cases h with
      | r b =>
        rw [DihedralGroup.r_mul_r]
        fin_cases a <;> fin_cases b <;> ext <;> rfl
      | sr b =>
        rw [DihedralGroup.r_mul_sr]
        fin_cases a <;> fin_cases b <;> ext <;> rfl
    | sr a =>
      cases h with
      | r b =>
        rw [DihedralGroup.sr_mul_r]
        fin_cases a <;> fin_cases b <;> ext <;> rfl
      | sr b =>
        rw [DihedralGroup.sr_mul_sr]
        fin_cases a <;> fin_cases b <;> ext <;> rfl

/-- `DihedralGroup.r 1` acts on `DistinctQuad n` by the quarter-turn rotation `symmJKLI`. -/
@[simp]
theorem dihedral_r_one_smul (q : DistinctQuad n) :
    (DihedralGroup.r 1 : DihedralGroup 4) • q = q.symmJKLI :=
  rfl

/-- `DihedralGroup.sr 0` acts on `DistinctQuad n` by the reflection `symmKJIL`. -/
@[simp]
theorem dihedral_sr_zero_smul (q : DistinctQuad n) :
    (DihedralGroup.sr 0 : DihedralGroup 4) • q = q.symmKJIL :=
  rfl

/-- Dihedral reflection `symmKJIL` preserves the underlying 4-element support. -/
theorem support_symmKJIL (q : DistinctQuad n) : q.symmKJIL.support = q.support := by
  ext x
  simp only [support_def, symmKJIL, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Dihedral reflection `symmILKJ` preserves the underlying 4-element support. -/
theorem support_symmILKJ (q : DistinctQuad n) : q.symmILKJ.support = q.support := by
  ext x
  simp only [support_def, symmILKJ, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Dihedral half-turn rotation `symmKLIJ` preserves the underlying 4-element support. -/
theorem support_symmKLIJ (q : DistinctQuad n) : q.symmKLIJ.support = q.support := by
  ext x
  simp only [support_def, symmKLIJ, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Dihedral quarter-turn rotation `symmJKLI` preserves the underlying 4-element support. -/
theorem support_symmJKLI (q : DistinctQuad n) : q.symmJKLI.support = q.support := by
  ext x
  simp only [support_def, symmJKLI, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Dihedral reflection `symmJILK` preserves the underlying 4-element support. -/
theorem support_symmJILK (q : DistinctQuad n) : q.symmJILK.support = q.support := by
  ext x
  simp only [support_def, symmJILK, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Dihedral reversal `symmLKJI` preserves the underlying 4-element support. -/
theorem support_symmLKJI (q : DistinctQuad n) : q.symmLKJI.support = q.support := by
  ext x
  simp only [support_def, symmLKJI, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Dihedral three-quarter-turn rotation `symmLIJK` preserves the underlying 4-element support. -/
theorem support_symmLIJK (q : DistinctQuad n) : q.symmLIJK.support = q.support := by
  ext x
  simp only [support_def, symmLIJK, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Every element of `DihedralGroup 4` preserves the underlying 4-element support of `q`. -/
theorem support_dihedral_smul (g : DihedralGroup 4) (q : DistinctQuad n) :
    (g • q).support = q.support := by
  change (dihedralSmul g q).support = q.support
  cases g with
  | r a =>
    fin_cases a
    · rfl
    · exact support_symmJKLI q
    · exact support_symmKLIJ q
    · exact support_symmLIJK q
  | sr a =>
    fin_cases a
    · exact support_symmKJIL q
    · exact support_symmLKJI q
    · exact support_symmILKJ q
    · exact support_symmJILK q

/-- There are no `DistinctQuad n` instances when `n < 4`. -/
theorem isEmpty_of_lt_four (hn : n < 4) : IsEmpty (DistinctQuad n) where
  false q := by
    have h4 : q.support.card = 4 := q.card_support
    have hle : q.support.card ≤ n := by
      simpa using Finset.card_le_univ q.support
    omega

/-- The standard quadruple `(0, 1, 2, 3)` in `Fin n` when `4 ≤ n`. -/
def stdQuad (hn : 4 ≤ n) : DistinctQuad n where
  i := ⟨0, by omega⟩
  j := ⟨1, by omega⟩
  k := ⟨2, by omega⟩
  l := ⟨3, by omega⟩
  hij := by simp [Fin.ext_iff]
  hik := by simp [Fin.ext_iff]
  hil := by simp [Fin.ext_iff]
  hjk := by simp [Fin.ext_iff]
  hjl := by simp [Fin.ext_iff]
  hkl := by simp [Fin.ext_iff]

end DistinctQuad

/-- An ordered 5-tuple `(i, j, k, l, m)` of pairwise distinct elements of `Fin n`, indexing an
instance of the pentagon relation in `\Gamma_n^4`. -/
@[ext]
structure DistinctPent (n : ℕ) where
  /-- First vertex index of the ordered 5-tuple. -/
  i : Fin n
  /-- Second vertex index of the ordered 5-tuple. -/
  j : Fin n
  /-- Third vertex index of the ordered 5-tuple. -/
  k : Fin n
  /-- Fourth vertex index of the ordered 5-tuple. -/
  l : Fin n
  /-- Fifth vertex index of the ordered 5-tuple. -/
  m : Fin n
  /-- Distinctness of `i` and `j`. -/
  hij : i ≠ j
  /-- Distinctness of `i` and `k`. -/
  hik : i ≠ k
  /-- Distinctness of `i` and `l`. -/
  hil : i ≠ l
  /-- Distinctness of `i` and `m`. -/
  him : i ≠ m
  /-- Distinctness of `j` and `k`. -/
  hjk : j ≠ k
  /-- Distinctness of `j` and `l`. -/
  hjl : j ≠ l
  /-- Distinctness of `j` and `m`. -/
  hjm : j ≠ m
  /-- Distinctness of `k` and `l`. -/
  hkl : k ≠ l
  /-- Distinctness of `k` and `m`. -/
  hkm : k ≠ m
  /-- Distinctness of `l` and `m`. -/
  hlm : l ≠ m

namespace DistinctPent

variable {n : ℕ}

/-- The quadruple `(i, j, k, l)` obtained by omitting `m`. -/
def quadIJKL (p : DistinctPent n) : DistinctQuad n where
  i := p.i
  j := p.j
  k := p.k
  l := p.l
  hij := p.hij
  hik := p.hik
  hil := p.hil
  hjk := p.hjk
  hjl := p.hjl
  hkl := p.hkl

/-- The quadruple `(i, j, l, m)` obtained by omitting `k`. -/
def quadIJLM (p : DistinctPent n) : DistinctQuad n where
  i := p.i
  j := p.j
  k := p.l
  l := p.m
  hij := p.hij
  hik := p.hil
  hil := p.him
  hjk := p.hjl
  hjl := p.hjm
  hkl := p.hlm

/-- The quadruple `(j, k, l, m)` obtained by omitting `i`. -/
def quadJKLM (p : DistinctPent n) : DistinctQuad n where
  i := p.j
  j := p.k
  k := p.l
  l := p.m
  hij := p.hjk
  hik := p.hjl
  hil := p.hjm
  hjk := p.hkl
  hjl := p.hkm
  hkl := p.hlm

/-- The quadruple `(i, j, k, m)` obtained by omitting `l`. -/
def quadIJKM (p : DistinctPent n) : DistinctQuad n where
  i := p.i
  j := p.j
  k := p.k
  l := p.m
  hij := p.hij
  hik := p.hik
  hil := p.him
  hjk := p.hjk
  hjl := p.hjm
  hkl := p.hkm

/-- The quadruple `(i, k, l, m)` obtained by omitting `j`. -/
def quadIKLM (p : DistinctPent n) : DistinctQuad n where
  i := p.i
  j := p.k
  k := p.l
  l := p.m
  hij := p.hik
  hik := p.hil
  hil := p.him
  hjk := p.hkl
  hjl := p.hkm
  hkl := p.hlm

end DistinctPent

end DistinctQuad

section Gamma4Presentation

/-- Inductive predicate generating the defining relators of `\Gamma_n^4`:
1. Involution `d_{(ijkl)}^2 = 1`;
2. Far commutativity `[d_{(ijkl)}, d_{(stuv)}] = 1` when `|{i,j,k,l} ∩ {s,t,u,v}| < 3`;
3. Pentagon relation `d_{(ijkl)} d_{(ijlm)} d_{(jklm)} d_{(ijkm)} d_{(iklm)} = 1` for
   pairwise distinct `i, j, k, l, m`;
4. Dihedral `D_4` symmetry `d_{(ijkl)} = d_{(kjil)} = d_{(ilkj)} = d_{(klij)} = d_{(jkli)} =
   d_{(jilk)} = d_{(lkji)} = d_{(lijk)}`. -/
inductive Gamma4RelPred (n : ℕ) : FreeGroup (DistinctQuad n) → Prop where
  /-- Involution relator `d_{(ijkl)}^2`. -/
  | inv (q : DistinctQuad n) :
      Gamma4RelPred n (FreeGroup.of q ^ 2)
  /-- Far commutativity commutator relator `[d_{(ijkl)}, d_{(stuv)}]`. -/
  | comm (q r : DistinctQuad n) (h : (q.support ∩ r.support).card < 3) :
      Gamma4RelPred n (FreeGroup.of q * FreeGroup.of r * (FreeGroup.of q)⁻¹ * (FreeGroup.of r)⁻¹)
  /-- Pentagon relator `d_{(ijkl)} d_{(ijlm)} d_{(jklm)} d_{(ijkm)} d_{(iklm)}`. -/
  | pentagon (p : DistinctPent n) :
      Gamma4RelPred n (FreeGroup.of p.quadIJKL * FreeGroup.of p.quadIJLM *
        FreeGroup.of p.quadJKLM * FreeGroup.of p.quadIJKM * FreeGroup.of p.quadIKLM)
  /-- Dihedral symmetry relator `d_{(ijkl)} d_{(kjil)}^{-1}`. -/
  | symm_kjil (q : DistinctQuad n) :
      Gamma4RelPred n (FreeGroup.of q * (FreeGroup.of q.symmKJIL)⁻¹)
  /-- Dihedral symmetry relator `d_{(ijkl)} d_{(ilkj)}^{-1}`. -/
  | symm_ilkj (q : DistinctQuad n) :
      Gamma4RelPred n (FreeGroup.of q * (FreeGroup.of q.symmILKJ)⁻¹)
  /-- Dihedral symmetry relator `d_{(ijkl)} d_{(klij)}^{-1}`. -/
  | symm_klij (q : DistinctQuad n) :
      Gamma4RelPred n (FreeGroup.of q * (FreeGroup.of q.symmKLIJ)⁻¹)
  /-- Dihedral symmetry relator `d_{(ijkl)} d_{(jkli)}^{-1}`. -/
  | symm_jkli (q : DistinctQuad n) :
      Gamma4RelPred n (FreeGroup.of q * (FreeGroup.of q.symmJKLI)⁻¹)
  /-- Dihedral symmetry relator `d_{(ijkl)} d_{(jilk)}^{-1}`. -/
  | symm_jilk (q : DistinctQuad n) :
      Gamma4RelPred n (FreeGroup.of q * (FreeGroup.of q.symmJILK)⁻¹)
  /-- Dihedral symmetry relator `d_{(ijkl)} d_{(lkji)}^{-1}`. -/
  | symm_lkji (q : DistinctQuad n) :
      Gamma4RelPred n (FreeGroup.of q * (FreeGroup.of q.symmLKJI)⁻¹)
  /-- Dihedral symmetry relator `d_{(ijkl)} d_{(lijk)}^{-1}`. -/
  | symm_lijk (q : DistinctQuad n) :
      Gamma4RelPred n (FreeGroup.of q * (FreeGroup.of q.symmLIJK)⁻¹)

/-- The set of defining relators of `\Gamma_n^4` in `FreeGroup (DistinctQuad n)`. -/
def Gamma4Rel (n : ℕ) : Set (FreeGroup (DistinctQuad n)) :=
  {r | Gamma4RelPred n r}

/-- The group `\Gamma_n^4` generated by symbols `d_{(ijkl)}` indexed by ordered quadruples
of pairwise distinct elements of `Fin n`, modulo involution, far commutativity, the pentagon
relation, and dihedral `D_4` symmetry. -/
abbrev Gamma4 (n : ℕ) : Type :=
  PresentedGroup (Gamma4Rel n)

/-- Canonical generator `d_{(ijkl)}` in `Gamma4 n` associated to `q : DistinctQuad n`. -/
def dQuad {n : ℕ} (q : DistinctQuad n) : Gamma4 n :=
  PresentedGroup.of q

/-- Universal property of `Gamma4 n`: any assignment `f : DistinctQuad n → G` into a group `G`
satisfying involution, far commutativity, the pentagon relation, and the seven dihedral `D_4`
symmetries extends uniquely to a group homomorphism `Gamma4 n →* G`. -/
def Gamma4.lift {n : ℕ} {G : Type*} [Group G]
    (f : DistinctQuad n → G)
    (hinv : ∀ q : DistinctQuad n, f q ^ 2 = 1)
    (hcomm : ∀ q r : DistinctQuad n, (q.support ∩ r.support).card < 3 → f q * f r = f r * f q)
    (hpent : ∀ {i j k l m : Fin n}
      (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
      (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
      (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m),
      f ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ *
      f ⟨i, j, l, m, hij, hil, him, hjl, hjm, hlm⟩ *
      f ⟨j, k, l, m, hjk, hjl, hjm, hkl, hkm, hlm⟩ *
      f ⟨i, j, k, m, hij, hik, him, hjk, hjm, hkm⟩ *
      f ⟨i, k, l, m, hik, hil, him, hkl, hkm, hlm⟩ = 1)
    (hkjil : ∀ q : DistinctQuad n, f q.symmKJIL = f q)
    (hilkj : ∀ q : DistinctQuad n, f q.symmILKJ = f q)
    (hklij : ∀ q : DistinctQuad n, f q.symmKLIJ = f q)
    (hjkli : ∀ q : DistinctQuad n, f q.symmJKLI = f q)
    (hjilk : ∀ q : DistinctQuad n, f q.symmJILK = f q)
    (hlkji : ∀ q : DistinctQuad n, f q.symmLKJI = f q)
    (hlijk : ∀ q : DistinctQuad n, f q.symmLIJK = f q) :
    Gamma4 n →* G :=
  PresentedGroup.toGroup (f := f) fun r hr => by
    change Gamma4RelPred n r at hr
    cases hr with
    | inv q =>
        simp [hinv q]
    | comm q s h =>
        simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        rw [hcomm q s h]
        group
    | pentagon p =>
        simp only [map_mul, FreeGroup.lift_apply_of]
        exact hpent p.hij p.hik p.hil p.him p.hjk p.hjl p.hjm p.hkl p.hkm p.hlm
    | symm_kjil q =>
        simp [hkjil q]
    | symm_ilkj q =>
        simp [hilkj q]
    | symm_klij q =>
        simp [hklij q]
    | symm_jkli q =>
        simp [hjkli q]
    | symm_jilk q =>
        simp [hjilk q]
    | symm_lkji q =>
        simp [hlkji q]
    | symm_lijk q =>
        simp [hlijk q]

/-- Evaluating `Gamma4.lift` on a canonical generator `dQuad q` recovers `f q`. -/
@[simp]
theorem Gamma4.lift_dQuad {n : ℕ} {G : Type*} [Group G]
    (f : DistinctQuad n → G)
    (hinv : ∀ q : DistinctQuad n, f q ^ 2 = 1)
    (hcomm : ∀ q r : DistinctQuad n, (q.support ∩ r.support).card < 3 → f q * f r = f r * f q)
    (hpent : ∀ {i j k l m : Fin n}
      (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
      (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
      (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m),
      f ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ *
      f ⟨i, j, l, m, hij, hil, him, hjl, hjm, hlm⟩ *
      f ⟨j, k, l, m, hjk, hjl, hjm, hkl, hkm, hlm⟩ *
      f ⟨i, j, k, m, hij, hik, him, hjk, hjm, hkm⟩ *
      f ⟨i, k, l, m, hik, hil, him, hkl, hkm, hlm⟩ = 1)
    (hkjil : ∀ q : DistinctQuad n, f q.symmKJIL = f q)
    (hilkj : ∀ q : DistinctQuad n, f q.symmILKJ = f q)
    (hklij : ∀ q : DistinctQuad n, f q.symmKLIJ = f q)
    (hjkli : ∀ q : DistinctQuad n, f q.symmJKLI = f q)
    (hjilk : ∀ q : DistinctQuad n, f q.symmJILK = f q)
    (hlkji : ∀ q : DistinctQuad n, f q.symmLKJI = f q)
    (hlijk : ∀ q : DistinctQuad n, f q.symmLIJK = f q)
    (q : DistinctQuad n) :
    Gamma4.lift f hinv hcomm hpent hkjil hilkj hklij hjkli hjilk hlkji hlijk (dQuad q) = f q :=
  PresentedGroup.toGroup.of _

/-- Two group homomorphisms out of `Gamma4 n` agree if they agree on every generator `dQuad q`. -/
@[ext]
theorem Gamma4.ext {n : ℕ} {G : Type*} [Group G] {φ ψ : Gamma4 n →* G}
    (h : ∀ q : DistinctQuad n, φ (dQuad q) = ψ (dQuad q)) : φ = ψ :=
  PresentedGroup.ext h

/-- Relation (1): every generator `d_{(ijkl)}` of `Gamma4 n` is an involution
(`d_{(ijkl)}^2 = 1`). -/
@[simp]
theorem dQuad_sq {n : ℕ} (q : DistinctQuad n) : dQuad q ^ 2 = 1 := by
  have h : PresentedGroup.mk (Gamma4Rel n) (FreeGroup.of q ^ 2) = 1 :=
    PresentedGroup.one_of_mem (rels := Gamma4Rel n) (Gamma4RelPred.inv q)
  simpa [dQuad, PresentedGroup.of] using h

/-- Every generator `d_{(ijkl)}` of `Gamma4 n` is self-inverse. -/
@[simp]
theorem dQuad_inv {n : ℕ} (q : DistinctQuad n) : (dQuad q)⁻¹ = dQuad q := by
  rw [inv_eq_iff_mul_eq_one, ← sq, dQuad_sq]

/-- Product of `dQuad q` with itself is `1`. -/
@[simp]
theorem dQuad_mul_self {n : ℕ} (q : DistinctQuad n) : dQuad q * dQuad q = 1 := by
  rw [← sq, dQuad_sq]

/-- Relation (2) (far commutativity): `dQuad q` and `dQuad r` commute whenever their supports
share fewer than `3` elements. -/
theorem dQuad_comm_of_card_inter_lt_three {n : ℕ} {q r : DistinctQuad n}
    (h : (q.support ∩ r.support).card < 3) :
    dQuad q * dQuad r = dQuad r * dQuad q := by
  have hmk : PresentedGroup.mk (Gamma4Rel n)
      (FreeGroup.of q * FreeGroup.of r * (FreeGroup.of q)⁻¹ * (FreeGroup.of r)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (rels := Gamma4Rel n) (Gamma4RelPred.comm q r h)
  have hrel : dQuad q * dQuad r * (dQuad q)⁻¹ * (dQuad r)⁻¹ = 1 := by
    simpa [dQuad, PresentedGroup.of] using hmk
  calc
    dQuad q * dQuad r
        = (dQuad q * dQuad r * (dQuad q)⁻¹ * (dQuad r)⁻¹) * (dQuad r * dQuad q) := by group
    _ = 1 * (dQuad r * dQuad q) := by rw [hrel]
    _ = dQuad r * dQuad q := one_mul _

/-- Relation (3) (pentagon relation) in `DistinctPent` form. -/
theorem dQuad_pentagon_of_distinctPent {n : ℕ} (p : DistinctPent n) :
    dQuad p.quadIJKL * dQuad p.quadIJLM * dQuad p.quadJKLM *
      dQuad p.quadIJKM * dQuad p.quadIKLM = 1 := by
  have hmk : PresentedGroup.mk (Gamma4Rel n)
      (FreeGroup.of p.quadIJKL * FreeGroup.of p.quadIJLM *
        FreeGroup.of p.quadJKLM * FreeGroup.of p.quadIJKM * FreeGroup.of p.quadIKLM) = 1 :=
    PresentedGroup.one_of_mem (rels := Gamma4Rel n) (Gamma4RelPred.pentagon p)
  simpa [dQuad, PresentedGroup.of] using hmk

/-- Relation (3) (pentagon relation): for any five pairwise distinct indices `i, j, k, l, m`,
`d_{(ijkl)} d_{(ijlm)} d_{(jklm)} d_{(ijkm)} d_{(iklm)} = 1`. -/
theorem dQuad_pentagon {n : ℕ} {i j k l m : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    dQuad ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ *
    dQuad ⟨i, j, l, m, hij, hil, him, hjl, hjm, hlm⟩ *
    dQuad ⟨j, k, l, m, hjk, hjl, hjm, hkl, hkm, hlm⟩ *
    dQuad ⟨i, j, k, m, hij, hik, him, hjk, hjm, hkm⟩ *
    dQuad ⟨i, k, l, m, hik, hil, him, hkl, hkm, hlm⟩ = 1 :=
  dQuad_pentagon_of_distinctPent
    ⟨i, j, k, l, m, hij, hik, hil, him, hjk, hjl, hjm, hkl, hkm, hlm⟩

/-- Relation (4a): dihedral symmetry `d_{(kjil)} = d_{(ijkl)}`. -/
@[simp]
theorem dQuad_symm_kjil {n : ℕ} (q : DistinctQuad n) : dQuad q.symmKJIL = dQuad q := by
  have hmk : PresentedGroup.mk (Gamma4Rel n) (FreeGroup.of q * (FreeGroup.of q.symmKJIL)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (rels := Gamma4Rel n) (Gamma4RelPred.symm_kjil q)
  have hrel : dQuad q * (dQuad q.symmKJIL)⁻¹ = 1 := by
    simpa [dQuad, PresentedGroup.of] using hmk
  exact (mul_inv_eq_one.mp hrel).symm

/-- Relation (4b): dihedral symmetry `d_{(ilkj)} = d_{(ijkl)}`. -/
@[simp]
theorem dQuad_symm_ilkj {n : ℕ} (q : DistinctQuad n) : dQuad q.symmILKJ = dQuad q := by
  have hmk : PresentedGroup.mk (Gamma4Rel n) (FreeGroup.of q * (FreeGroup.of q.symmILKJ)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (rels := Gamma4Rel n) (Gamma4RelPred.symm_ilkj q)
  have hrel : dQuad q * (dQuad q.symmILKJ)⁻¹ = 1 := by
    simpa [dQuad, PresentedGroup.of] using hmk
  exact (mul_inv_eq_one.mp hrel).symm

/-- Relation (4c): dihedral symmetry `d_{(klij)} = d_{(ijkl)}`. -/
@[simp]
theorem dQuad_symm_klij {n : ℕ} (q : DistinctQuad n) : dQuad q.symmKLIJ = dQuad q := by
  have hmk : PresentedGroup.mk (Gamma4Rel n) (FreeGroup.of q * (FreeGroup.of q.symmKLIJ)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (rels := Gamma4Rel n) (Gamma4RelPred.symm_klij q)
  have hrel : dQuad q * (dQuad q.symmKLIJ)⁻¹ = 1 := by
    simpa [dQuad, PresentedGroup.of] using hmk
  exact (mul_inv_eq_one.mp hrel).symm

/-- Relation (4d): dihedral symmetry `d_{(jkli)} = d_{(ijkl)}`. -/
@[simp]
theorem dQuad_symm_jkli {n : ℕ} (q : DistinctQuad n) : dQuad q.symmJKLI = dQuad q := by
  have hmk : PresentedGroup.mk (Gamma4Rel n) (FreeGroup.of q * (FreeGroup.of q.symmJKLI)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (rels := Gamma4Rel n) (Gamma4RelPred.symm_jkli q)
  have hrel : dQuad q * (dQuad q.symmJKLI)⁻¹ = 1 := by
    simpa [dQuad, PresentedGroup.of] using hmk
  exact (mul_inv_eq_one.mp hrel).symm

/-- Relation (4e): dihedral symmetry `d_{(jilk)} = d_{(ijkl)}`. -/
@[simp]
theorem dQuad_symm_jilk {n : ℕ} (q : DistinctQuad n) : dQuad q.symmJILK = dQuad q := by
  have hmk : PresentedGroup.mk (Gamma4Rel n) (FreeGroup.of q * (FreeGroup.of q.symmJILK)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (rels := Gamma4Rel n) (Gamma4RelPred.symm_jilk q)
  have hrel : dQuad q * (dQuad q.symmJILK)⁻¹ = 1 := by
    simpa [dQuad, PresentedGroup.of] using hmk
  exact (mul_inv_eq_one.mp hrel).symm

/-- Relation (4f): dihedral symmetry `d_{(lkji)} = d_{(ijkl)}`. -/
@[simp]
theorem dQuad_symm_lkji {n : ℕ} (q : DistinctQuad n) : dQuad q.symmLKJI = dQuad q := by
  have hmk : PresentedGroup.mk (Gamma4Rel n) (FreeGroup.of q * (FreeGroup.of q.symmLKJI)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (rels := Gamma4Rel n) (Gamma4RelPred.symm_lkji q)
  have hrel : dQuad q * (dQuad q.symmLKJI)⁻¹ = 1 := by
    simpa [dQuad, PresentedGroup.of] using hmk
  exact (mul_inv_eq_one.mp hrel).symm

/-- Relation (4g): dihedral symmetry `d_{(lijk)} = d_{(ijkl)}`. -/
@[simp]
theorem dQuad_symm_lijk {n : ℕ} (q : DistinctQuad n) : dQuad q.symmLIJK = dQuad q := by
  have hmk : PresentedGroup.mk (Gamma4Rel n) (FreeGroup.of q * (FreeGroup.of q.symmLIJK)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (rels := Gamma4Rel n) (Gamma4RelPred.symm_lijk q)
  have hrel : dQuad q * (dQuad q.symmLIJK)⁻¹ = 1 := by
    simpa [dQuad, PresentedGroup.of] using hmk
  exact (mul_inv_eq_one.mp hrel).symm

/-- Relation (4) in `DihedralGroup 4` action form: `dQuad (g • q) = dQuad q` for every
`g : DihedralGroup 4`. -/
@[simp]
theorem dQuad_dihedral_smul {n : ℕ} (g : DihedralGroup 4) (q : DistinctQuad n) :
    dQuad (g • q) = dQuad q := by
  change dQuad (DistinctQuad.dihedralSmul g q) = dQuad q
  cases g with
  | r a =>
    fin_cases a
    · rfl
    · exact dQuad_symm_jkli q
    · exact dQuad_symm_klij q
    · exact dQuad_symm_lijk q
  | sr a =>
    fin_cases a
    · exact dQuad_symm_kjil q
    · exact dQuad_symm_lkji q
    · exact dQuad_symm_ilkj q
    · exact dQuad_symm_jilk q

/-- For `n < 4`, `Gamma4 n` has no generators and is therefore a subsingleton (trivial group). -/
theorem subsingleton_gamma4_of_lt_four {n : ℕ} (hn : n < 4) : Subsingleton (Gamma4 n) where
  allEq x y := by
    have hempty : IsEmpty (DistinctQuad n) := DistinctQuad.isEmpty_of_lt_four hn
    have heq_one : ∀ z : Gamma4 n, z = 1 := by
      intro z
      refine PresentedGroup.induction_on (C := fun u : Gamma4 n => u = 1) z fun w => ?_
      induction w with
      | of q => exact False.elim (hempty.false q)
      | one => rfl
      | inv_of q => exact False.elim (hempty.false q)
      | mul _ _ ih₁ ih₂ => rw [map_mul, ih₁, ih₂, one_mul]
    exact (heq_one x).trans (heq_one y).symm

end Gamma4Presentation

end

end Papers.arxiv_2305_11945
