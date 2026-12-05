module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Order.Hom.Basic

import Mathlib.Tactic.FinCases

/-!
# Poset of Localization Regions, Simplices, and Paths

Formalization of Section 2.1 of *Where Charged Sectors are Localizable:
A Viewpoint from Covariant Cohomology* (`arXiv:2306.08449`), under standard Lean axioms.

## Main declarations

* `Simplex`, `Simplex.supp`, `Simplex.face`, `Simplex.degen`, `Simplex.face_face_eq`
* `Simplex1`, `Simplex2`, `simplexZeroEquiv`, `simplexOneEquiv`, `simplexTwoEquiv`
* `CausalPath`, `CausalPath.comp`, `CausalPath.rev`, `CausalPath.padLeft`, `CausalPath.padRight`,
  `CausalPath.InSet`, `CausalPath.ElemDeform`, `CausalPath.Homotopic`
* `DisjointPaths`, `CausalPoset`, `CausalSymmetry`,
  `CausalPoset.exists_disjoint_paths_of_perp_endpoints`
-/

@[expose] public section

namespace Papers.arxiv_2306_08449

universe u v

/-! ### Singular simplices on a poset -/

/-- A singular $n$-simplex on a poset `K` is an order-preserving map from nonempty subsets
of `Fin (n + 1)` to `K`. -/
abbrev Simplex (K : Type*) [PartialOrder K] (n : ℕ) :=
  { S : Finset (Fin (n + 1)) // S.Nonempty } →o K

namespace Simplex
variable {K : Type*} [PartialOrder K]

/-- The support `|x|` of an $n$-simplex `x`. -/
def supp {n : ℕ} (x : Simplex K n) : K := x ⟨Finset.univ, Finset.univ_nonempty⟩
theorem supp_def {n : ℕ} (x : Simplex K n) : x.supp = x ⟨Finset.univ, Finset.univ_nonempty⟩ := rfl
theorem apply_le_supp {n : ℕ} (x : Simplex K n)
    (S : { S : Finset (Fin (n + 1)) // S.Nonempty }) : x S ≤ x.supp :=
  x.monotone (Finset.subset_univ S.1)

/-- The `i`-th face map `∂_i` on singular simplices, induced by `Fin.succAbove i`. -/
def face {n : ℕ} (i : Fin (n + 2)) (x : Simplex K (n + 1)) : Simplex K n where
  toFun S := x ⟨S.1.image (Fin.succAbove i), S.2.image (Fin.succAbove i)⟩
  monotone' _ _ hST := x.monotone (Finset.image_subset_image hST)
@[simp] theorem face_apply {n : ℕ} (i : Fin (n + 2)) (x : Simplex K (n + 1))
    (S : { S : Finset (Fin (n + 1)) // S.Nonempty }) :
    (x.face i) S = x ⟨S.1.image (Fin.succAbove i), S.2.image (Fin.succAbove i)⟩ := rfl
theorem supp_face_le {n : ℕ} (i : Fin (n + 2)) (x : Simplex K (n + 1)) :
    (x.face i).supp ≤ x.supp := x.apply_le_supp _

/-- The `i`-th degeneracy map `σ_i` on singular simplices, induced by `Fin.predAbove i`. -/
def degen {n : ℕ} (i : Fin (n + 1)) (x : Simplex K n) : Simplex K (n + 1) where
  toFun S := x ⟨S.1.image (Fin.predAbove i), S.2.image (Fin.predAbove i)⟩
  monotone' _ _ hST := x.monotone (Finset.image_subset_image hST)
@[simp] theorem degen_apply {n : ℕ} (i : Fin (n + 1)) (x : Simplex K n)
    (S : { S : Finset (Fin (n + 2)) // S.Nonempty }) :
    (x.degen i) S = x ⟨S.1.image (Fin.predAbove i), S.2.image (Fin.predAbove i)⟩ := rfl
@[simp] theorem supp_degen {n : ℕ} (i : Fin (n + 1)) (x : Simplex K n) :
    (x.degen i).supp = x.supp := by
  simp only [supp_def, degen_apply]; congr 1; ext k; simp [Fin.predAbove_surjective i k]

private theorem succAbove_succAbove_of_le {n : ℕ} {i j : Fin (n + 2)} (h : j ≤ i)
    (k : Fin (n + 1)) :
    i.succ.succAbove (j.succAbove k) = j.castSucc.succAbove (i.succAbove k) := by
  have hj : j.val ≤ i.val := h
  ext; simp only [Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- Simplicial identity `∂_j ∂_{i+1} x = ∂_i ∂_j x` for `j ≤ i`. -/
theorem face_face_eq {n : ℕ} {i j : Fin (n + 2)} (h : j ≤ i) (x : Simplex K (n + 2)) :
    (x.face i.succ).face j = (x.face j.castSucc).face i := by
  ext S; simp only [face_apply]; congr 1; ext m; simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨i.succAbove b, ⟨b, hb, rfl⟩, (succAbove_succAbove_of_le h b).symm⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨j.succAbove b, ⟨b, hb, rfl⟩, succAbove_succAbove_of_le h b⟩
end Simplex

/-! ### Low-dimensional simplices (`Simplex1`, `Simplex2`) and equivalences -/

/-- A 1-simplex in `K` with faces `d0 = ∂₀ b`, `d1 = ∂₁ b` below support `supp = |b|`. -/
@[ext] structure Simplex1 (K : Type*) [PartialOrder K] where
  /-- Target vertex `∂₀ b`. -/ d0 : K
  /-- Source vertex `∂₁ b`. -/ d1 : K
  /-- Support `|b|`. -/ supp : K
  /-- `d0 ≤ supp`. -/ d0_le : d0 ≤ supp
  /-- `d1 ≤ supp`. -/ d1_le : d1 ≤ supp

namespace Simplex1
variable {K : Type*} [PartialOrder K]
/-- The reverse 1-simplex `b̄` swapping `d0` and `d1` with the same support. -/
@[reducible] def rev (b : Simplex1 K) : Simplex1 K := ⟨b.d1, b.d0, b.supp, b.d1_le, b.d0_le⟩
@[simp] theorem rev_d0 (b : Simplex1 K) : b.rev.d0 = b.d1 := rfl
@[simp] theorem rev_d1 (b : Simplex1 K) : b.rev.d1 = b.d0 := rfl
@[simp] theorem rev_supp (b : Simplex1 K) : b.rev.supp = b.supp := rfl
@[simp] theorem rev_rev (b : Simplex1 K) : b.rev.rev = b := by ext <;> rfl
/-- The degenerate 1-simplex `σ₀(o) = (o, o; o)`. -/
@[reducible] def degen (o : K) : Simplex1 K := ⟨o, o, o, le_rfl, le_rfl⟩
@[simp] theorem degen_d0 (o : K) : (degen o).d0 = o := rfl
@[simp] theorem degen_d1 (o : K) : (degen o).d1 = o := rfl
@[simp] theorem degen_supp (o : K) : (degen o).supp = o := rfl
@[simp] theorem rev_degen (o : K) : (degen o).rev = degen o := rfl
/-- A degenerate 1-simplex at `o` with enlarged support `a` (`o ≤ a`). -/
@[reducible] def degenWith (o a : K) (h : o ≤ a) : Simplex1 K := ⟨o, o, a, h, h⟩
@[simp] theorem degenWith_d0 (o a : K) (h : o ≤ a) : (degenWith o a h).d0 = o := rfl
@[simp] theorem degenWith_d1 (o a : K) (h : o ≤ a) : (degenWith o a h).d1 = o := rfl
@[simp] theorem degenWith_supp (o a : K) (h : o ≤ a) : (degenWith o a h).supp = a := rfl
@[simp] theorem rev_degenWith (o a : K) (h : o ≤ a) :
    (degenWith o a h).rev = degenWith o a h := rfl
/-- Predicate expressing that a 1-simplex is degenerate (`∂₁ b = ∂₀ b`). -/
def IsDegenerate (b : Simplex1 K) : Prop := b.d1 = b.d0
theorem isDegenerate_iff (b : Simplex1 K) : b.IsDegenerate ↔ b.d1 = b.d0 := Iff.rfl
theorem isDegenerate_degen (o : K) : (degen o).IsDegenerate := rfl
theorem isDegenerate_degenWith (o a : K) (h : o ≤ a) :
    (degenWith o a h).IsDegenerate := rfl
theorem isDegenerate_rev {b : Simplex1 K} : b.rev.IsDegenerate ↔ b.IsDegenerate := eq_comm
end Simplex1

/-- A 2-simplex in `K`, given by its three 1-faces `d0, d1, d2` below `supp = |c|`. -/
@[ext] structure Simplex2 (K : Type*) [PartialOrder K] where
  /-- Face `∂₀ c`. -/ d0 : Simplex1 K
  /-- Face `∂₁ c`. -/ d1 : Simplex1 K
  /-- Face `∂₂ c`. -/ d2 : Simplex1 K
  /-- Support `|c|`. -/ supp : K
  /-- `d0.supp ≤ supp`. -/ d0_le : d0.supp ≤ supp
  /-- `d1.supp ≤ supp`. -/ d1_le : d1.supp ≤ supp
  /-- `d2.supp ≤ supp`. -/ d2_le : d2.supp ≤ supp
  /-- `∂₀(∂₀ c) = ∂₀(∂₁ c)`. -/ d0_d0 : d0.d0 = d1.d0
  /-- `∂₁(∂₀ c) = ∂₀(∂₂ c)`. -/ d1_d0 : d0.d1 = d2.d0
  /-- `∂₁(∂₁ c) = ∂₁(∂₂ c)`. -/ d1_d1 : d1.d1 = d2.d1

namespace Simplex2
variable {K : Type*} [PartialOrder K]
/-- Reversal of a 2-simplex, reversing all 1-faces and swapping `d0` with `d2`. -/
@[reducible] def rev (c : Simplex2 K) : Simplex2 K where
  d0 := c.d2.rev; d1 := c.d1.rev; d2 := c.d0.rev; supp := c.supp
  d0_le := c.d2_le; d1_le := c.d1_le; d2_le := c.d0_le
  d0_d0 := c.d1_d1.symm; d1_d0 := c.d1_d0.symm; d1_d1 := c.d0_d0.symm
@[simp] theorem rev_d0 (c : Simplex2 K) : c.rev.d0 = c.d2.rev := rfl
@[simp] theorem rev_d1 (c : Simplex2 K) : c.rev.d1 = c.d1.rev := rfl
@[simp] theorem rev_d2 (c : Simplex2 K) : c.rev.d2 = c.d0.rev := rfl
@[simp] theorem rev_supp (c : Simplex2 K) : c.rev.supp = c.supp := rfl
@[simp] theorem rev_rev (c : Simplex2 K) : c.rev.rev = c := by ext <;> simp
/-- Degenerate 2-simplex with `d0 = b`, `d1 = b'`, `d2 = b'` for degenerate `b` at `b'.d0`. -/
@[reducible] def mkDegenSupport {b b' : Simplex1 K} (hb : b.IsDegenerate) (hbd : b.d0 = b'.d0)
    (hsupp : b.supp ≤ b'.supp) : Simplex2 K :=
  ⟨b, b', b', b'.supp, hsupp, le_rfl, le_rfl, hbd, hb.trans hbd, rfl⟩
/-- Degenerate 2-simplex with `d0 = b`, `d1 = b`, `d2 = (b.d1, b.d1; |b|)`. -/
@[reducible] def mkDegenRight (b : Simplex1 K) : Simplex2 K :=
  ⟨b, b, Simplex1.degenWith b.d1 b.supp b.d1_le, b.supp, le_rfl, le_rfl, le_rfl, rfl, rfl, rfl⟩
/-- Degenerate 2-simplex with `d0 = σ₀(b.d0)`, `d1 = b`, `d2 = b`. -/
@[reducible] def mkDegenLeft (b : Simplex1 K) : Simplex2 K :=
  ⟨Simplex1.degen b.d0, b, b, b.supp, b.d0_le, le_rfl, le_rfl, rfl, rfl, rfl⟩
/-- Degenerate 2-simplex with `d0 = b`, `d1 = b`, `d2 = σ₀(b.d1)`. -/
@[reducible] def mkDegenStart (b : Simplex1 K) : Simplex2 K :=
  ⟨b, b, Simplex1.degen b.d1, b.supp, le_rfl, le_rfl, b.d1_le, rfl, rfl, rfl⟩
/-- 2-simplex witnessing `b * b̄ ~ σ₀(b.d0)`. -/
@[reducible] def mkRevRight (b : Simplex1 K) : Simplex2 K :=
  ⟨b, Simplex1.degen b.d0, b.rev, b.supp, le_rfl, b.d0_le, le_rfl, rfl, rfl, rfl⟩
/-- 2-simplex witnessing `b̄ * b ~ σ₀(b.d1)`. -/
@[reducible] def mkRevLeft (b : Simplex1 K) : Simplex2 K :=
  ⟨b.rev, Simplex1.degen b.d1, b, b.supp, le_rfl, b.d1_le, le_rfl, rfl, rfl, rfl⟩
end Simplex2

section SimplexEquiv
variable {K : Type*} [PartialOrder K]

/-- Equivalence between `Simplex K 0` and `K`. -/
def simplexZeroEquiv : Simplex K 0 ≃ K where
  toFun x := x.supp
  invFun a := ⟨fun _ => a, fun _ _ _ => le_rfl⟩
  left_inv x := by
    ext S
    have hS : S = ⟨Finset.univ, Finset.univ_nonempty⟩ := by
      apply Subtype.ext; ext k; rcases S.2 with ⟨j, hj⟩; fin_cases k; fin_cases j; simpa using hj
    simp [Simplex.supp_def, hS]
  right_inv _ := rfl
@[simp] theorem simplexZeroEquiv_apply (x : Simplex K 0) : simplexZeroEquiv x = x.supp := rfl
@[simp] theorem simplexZeroEquiv_symm_apply (a : K)
    (S : { S : Finset (Fin 1) // S.Nonempty }) : (simplexZeroEquiv.symm a) S = a := rfl

/-- Equivalence between `Simplex K 1` and `Simplex1 K`. -/
def simplexOneEquiv : Simplex K 1 ≃ Simplex1 K where
  toFun x :=
    { d0 := x ⟨{1}, Finset.singleton_nonempty 1⟩, d1 := x ⟨{0}, Finset.singleton_nonempty 0⟩
      supp := x.supp, d0_le := x.apply_le_supp _, d1_le := x.apply_le_supp _ }
  invFun b :=
    { toFun S := if (0 : Fin 2) ∈ S.1 then (if (1 : Fin 2) ∈ S.1 then b.supp else b.d1) else b.d0
      monotone' S T hST := by
        have hsub : S.1 ⊆ T.1 := hST
        by_cases h0S : (0 : Fin 2) ∈ S.1 <;> by_cases h1S : (1 : Fin 2) ∈ S.1
        · simp [h0S, h1S, hsub h0S, hsub h1S]
        · by_cases h1T : (1 : Fin 2) ∈ T.1 <;> simp [h0S, h1S, hsub h0S, h1T, b.d1_le]
        · by_cases h0T : (0 : Fin 2) ∈ T.1 <;> simp [h0S, hsub h1S, h0T, b.d0_le]
        · exfalso; rcases S.2 with ⟨k, hk⟩; fin_cases k <;> contradiction }
  left_inv x := by
    ext S; dsimp only [DFunLike.coe, OrderHom.instFunLike]; simp only [OrderHom.toFun_eq_coe]
    split_ifs with h0 h1
    · simp only [Simplex.supp_def]; congr 1; apply Subtype.ext; ext k; fin_cases k <;> simp [*]
    · congr 1; apply Subtype.ext; ext k; fin_cases k <;> simp [*]
    · have : (1 : Fin 2) ∈ S.1 := by rcases S.2 with ⟨k, hk⟩; fin_cases k <;> simp_all
      congr 1; apply Subtype.ext; ext k; fin_cases k <;> simp [*]
  right_inv b := by
    ext <;> dsimp only [Simplex.supp, DFunLike.coe, OrderHom.instFunLike] <;> simp

@[simp] theorem simplexOneEquiv_apply_d0 (x : Simplex K 1) :
    (simplexOneEquiv x).d0 = (x.face 0).supp := by
  dsimp only [simplexOneEquiv, Simplex.supp, Simplex.face]; congr 1
@[simp] theorem simplexOneEquiv_apply_d1 (x : Simplex K 1) :
    (simplexOneEquiv x).d1 = (x.face 1).supp := by
  dsimp only [simplexOneEquiv, Simplex.supp, Simplex.face]; congr 1
@[simp] theorem simplexOneEquiv_apply_supp (x : Simplex K 1) :
    (simplexOneEquiv x).supp = x.supp := rfl

/-- Equivalence between `Simplex K 2` and `Simplex2 K`. -/
def simplexTwoEquiv : Simplex K 2 ≃ Simplex2 K where
  toFun x :=
    { d0 := simplexOneEquiv (x.face 0), d1 := simplexOneEquiv (x.face 1)
      d2 := simplexOneEquiv (x.face 2), supp := x.supp
      d0_le := x.supp_face_le 0, d1_le := x.supp_face_le 1, d2_le := x.supp_face_le 2
      d0_d0 := by
        rw [simplexOneEquiv_apply_d0, simplexOneEquiv_apply_d0]
        exact congrArg _ (Simplex.face_face_eq (i := (0 : Fin 2)) (j := 0) le_rfl x).symm
      d1_d0 := by
        rw [simplexOneEquiv_apply_d1, simplexOneEquiv_apply_d0]
        exact congrArg _ (Simplex.face_face_eq (i := (1 : Fin 2)) (j := 0) (Fin.zero_le 1) x).symm
      d1_d1 := by
        rw [simplexOneEquiv_apply_d1, simplexOneEquiv_apply_d1]
        exact congrArg _ (Simplex.face_face_eq (i := (1 : Fin 2)) (j := 1) le_rfl x).symm }
  invFun c :=
    { toFun S :=
        if (0 : Fin 3) ∈ S.1 then
          if (1 : Fin 3) ∈ S.1 then (if (2 : Fin 3) ∈ S.1 then c.supp else c.d2.supp)
          else (if (2 : Fin 3) ∈ S.1 then c.d1.supp else c.d1.d1)
        else
          if (1 : Fin 3) ∈ S.1 then (if (2 : Fin 3) ∈ S.1 then c.d0.supp else c.d0.d1)
          else c.d0.d0
      monotone' S T hST := by
        have hsub : S.1 ⊆ T.1 := hST
        by_cases h0S : (0 : Fin 3) ∈ S.1 <;> by_cases h1S : (1 : Fin 3) ∈ S.1 <;>
          by_cases h2S : (2 : Fin 3) ∈ S.1 <;> simp only [h0S, h1S, h2S, ↓reduceIte]
        all_goals first
        | (exfalso; rcases S.2 with ⟨k, hk⟩; fin_cases k <;> contradiction)
        | by_cases h0T : (0 : Fin 3) ∈ T.1 <;> by_cases h1T : (1 : Fin 3) ∈ T.1 <;>
            by_cases h2T : (2 : Fin 3) ∈ T.1 <;> simp only [h0T, h1T, h2T, ↓reduceIte] <;> first
            | exact absurd (hsub h0S) h0T | exact absurd (hsub h1S) h1T
            | exact absurd (hsub h2S) h2T | exact le_rfl | exact c.d0_le | exact c.d1_le
            | exact c.d2_le | exact c.d0.d0_le | exact c.d0.d1_le | exact c.d1.d1_le
            | exact c.d0.d0_le.trans c.d0_le | exact c.d0.d1_le.trans c.d0_le
            | exact c.d1.d1_le.trans c.d1_le | exact c.d0_d0 ▸ c.d1.d0_le
            | exact c.d1_d0 ▸ c.d2.d0_le | exact c.d1_d1 ▸ c.d2.d1_le }
  left_inv x := by
    ext S; dsimp only [simplexOneEquiv, Simplex.supp, Simplex.face,
      DFunLike.coe, OrderHom.instFunLike, EquivLike.coe, Equiv.instEquivLike]
    simp only [OrderHom.toFun_eq_coe]; split_ifs with h0 h1 h2 h2' h1' h2''
    all_goals
      congr 1; apply Subtype.ext; ext k
      try (have : (2 : Fin 3) ∈ S.1 := by rcases S.2 with ⟨m, hm⟩; fin_cases m <;> simp_all)
      fin_cases k <;> simp_all [Fin.succAbove]
  right_inv c := by
    ext <;> dsimp only [simplexOneEquiv, Simplex.supp, Simplex.face,
      DFunLike.coe, OrderHom.instFunLike] <;> simp [Fin.succAbove, c.d0_d0, c.d1_d0, c.d1_d1]

@[simp] theorem simplexTwoEquiv_apply_d0 (x : Simplex K 2) :
    (simplexTwoEquiv x).d0 = simplexOneEquiv (x.face 0) := rfl
@[simp] theorem simplexTwoEquiv_apply_d1 (x : Simplex K 2) :
    (simplexTwoEquiv x).d1 = simplexOneEquiv (x.face 1) := rfl
@[simp] theorem simplexTwoEquiv_apply_d2 (x : Simplex K 2) :
    (simplexTwoEquiv x).d2 = simplexOneEquiv (x.face 2) := rfl
@[simp] theorem simplexTwoEquiv_apply_supp (x : Simplex K 2) :
    (simplexTwoEquiv x).supp = x.supp := rfl
end SimplexEquiv

/-! ### Simplicial paths, homotopy, and disjoint paths -/

/-- A simplicial path `p : a → o` in `K` is a non-empty composable sequence `b_n * ... * b_1`
of 1-simplices with `∂₁ b₁ = a` and `∂₀ b_n = o`. -/
inductive CausalPath (K : Type u) [PartialOrder K] : K → K → Type u where
  | single (b : Simplex1 K) : CausalPath K b.d1 b.d0
  | step {a : K} (b : Simplex1 K) (p : CausalPath K a b.d1) : CausalPath K a b.d0

namespace CausalPath
section Basic
variable {K : Type u} [PartialOrder K]

/-- Re-index a path along equalities of its source and target endpoints. -/
def cast {a a' o o' : K} (ha : a = a') (ho : o = o')
    (p : CausalPath K a o) : CausalPath K a' o' := ha ▸ ho ▸ p
@[simp] theorem cast_eq_self {a o : K} (ha : a = a) (ho : o = o)
    (p : CausalPath K a o) : p.cast ha ho = p := rfl
theorem map_cast {α : Type*} (f : ∀ {a o : K}, CausalPath K a o → α)
    {a a' o o' : K} (ha : a = a') (ho : o = o') (p : CausalPath K a o) :
    f (p.cast ha ho) = f p := by subst ha ho; rfl

/-- Number of 1-simplices in a path. -/
def length : {a o : K} → CausalPath K a o → ℕ
  | _, _, .single _ => 1
  | _, _, .step _ p => p.length + 1
@[simp] theorem length_single (b : Simplex1 K) : (single b).length = 1 := rfl
@[simp] theorem length_step {a : K} (b : Simplex1 K) (p : CausalPath K a b.d1) :
    (step b p).length = p.length + 1 := rfl
theorem length_pos {a o : K} (p : CausalPath K a o) : 0 < p.length := by cases p <;> simp
@[simp] theorem length_cast {a a' o o' : K} (ha : a = a') (ho : o = o')
    (p : CausalPath K a o) : (p.cast ha ho).length = p.length := map_cast _ ha ho p

/-- Composition `q * p : a → o'` of paths `q : o → o'` and `p : a → o`. -/
def comp : {a o o' : K} → CausalPath K o o' → CausalPath K a o → CausalPath K a o'
  | _, _, _, .single b, p => step b p
  | _, _, _, .step b q, p => step b (comp q p)
@[simp] theorem comp_single {a : K} (b : Simplex1 K) (p : CausalPath K a b.d1) :
    comp (single b) p = step b p := rfl
@[simp] theorem comp_step {a o : K} (b : Simplex1 K) (q : CausalPath K o b.d1)
    (p : CausalPath K a o) : comp (step b q) p = step b (comp q p) := rfl
theorem comp_assoc {a o₁ o₂ o₃ : K} (r : CausalPath K o₂ o₃) (q : CausalPath K o₁ o₂)
    (p : CausalPath K a o₁) : comp (comp r q) p = comp r (comp q p) := by
  induction r with | single _ => rfl | step _ _ ih => simp [ih]
@[simp] theorem length_comp {a o o' : K} (q : CausalPath K o o') (p : CausalPath K a o) :
    (comp q p).length = q.length + p.length := by
  induction q with | single _ => simp; omega | step _ _ ih => simp [ih]; omega

/-- Reverse path `p̄ : o → a`. -/
def rev : {a o : K} → CausalPath K a o → CausalPath K o a
  | _, _, .single b => single b.rev
  | _, _, .step b p => comp (rev p) (single b.rev)
@[simp] theorem rev_single (b : Simplex1 K) : (single b).rev = single b.rev := rfl
@[simp] theorem rev_step {a : K} (b : Simplex1 K) (p : CausalPath K a b.d1) :
    (step b p).rev = comp p.rev (single b.rev) := rfl
theorem rev_comp {a o o' : K} (q : CausalPath K o o') (p : CausalPath K a o) :
    (comp q p).rev = comp p.rev q.rev := by
  induction q with | single _ => rfl | step _ _ ih => simp [ih, comp_assoc]
@[simp] theorem rev_rev {a o : K} (p : CausalPath K a o) : p.rev.rev = p := by
  induction p with | single _ => rfl | step _ _ ih => rw [rev_step, rev_comp, ih, rev_single]; rfl
@[simp] theorem length_rev {a o : K} (p : CausalPath K a o) : p.rev.length = p.length := by
  induction p with | single _ => rfl | step _ _ ih => simp [ih]
theorem rev_cast {a a' o o' : K} (ha : a = a') (ho : o = o') (p : CausalPath K a o) :
    (p.cast ha ho).rev = p.rev.cast ho ha := by subst ha ho; rfl

/-- Prepend `k` degenerate 1-simplices `σ₀(a)` at the start of `p : a → o`. -/
def padLeft : ℕ → {a o : K} → CausalPath K a o → CausalPath K a o
  | 0, _, _, p => p
  | k + 1, a, _, p => comp (padLeft k p) (single (Simplex1.degen a))
@[simp] theorem padLeft_zero {a o : K} (p : CausalPath K a o) : padLeft 0 p = p := rfl
@[simp] theorem padLeft_succ (k : ℕ) {a o : K} (p : CausalPath K a o) :
    padLeft (k + 1) p = comp (padLeft k p) (single (Simplex1.degen a)) := rfl
@[simp] theorem length_padLeft (k : ℕ) {a o : K} (p : CausalPath K a o) :
    (padLeft k p).length = p.length + k := by
  induction k with | zero => simp | succ _ ih => rw [padLeft_succ, length_comp, ih]; rfl
theorem padLeft_comp (k : ℕ) {a o o' : K} (q : CausalPath K o o') (p : CausalPath K a o) :
    padLeft k (comp q p) = comp q (padLeft k p) := by
  induction k with | zero => rfl | succ _ ih => rw [padLeft_succ, padLeft_succ, ih, comp_assoc]

/-- Append `k` degenerate 1-simplices `σ₀(o)` at the target of `p : a → o`. -/
def padRight : ℕ → {a o : K} → CausalPath K a o → CausalPath K a o
  | 0, _, _, p => p
  | k + 1, _, o, p => step (Simplex1.degen o) (padRight k p)
@[simp] theorem padRight_zero {a o : K} (p : CausalPath K a o) : padRight 0 p = p := rfl
@[simp] theorem padRight_succ (k : ℕ) {a o : K} (p : CausalPath K a o) :
    padRight (k + 1) p = step (Simplex1.degen o) (padRight k p) := rfl
@[simp] theorem length_padRight (k : ℕ) {a o : K} (p : CausalPath K a o) :
    (padRight k p).length = p.length + k := by
  induction k with | zero => simp | succ _ ih => rw [padRight_succ, length_step, ih, Nat.add_assoc]
theorem padRight_comp (k : ℕ) {a o o' : K} (q : CausalPath K o o') (p : CausalPath K a o) :
    padRight k (comp q p) = comp (padRight k q) p := by
  induction k with | zero => rfl | succ _ ih => rw [padRight_succ, padRight_succ, ih, comp_step]
theorem rev_padLeft (k : ℕ) {a o : K} (p : CausalPath K a o) :
    (padLeft k p).rev = padRight k p.rev := by
  induction k with | zero => rfl | succ _ ih => rw [padLeft_succ, rev_comp, ih, rev_single]; rfl
theorem rev_padRight (k : ℕ) {a o : K} (p : CausalPath K a o) :
    (padRight k p).rev = padLeft k p.rev := by
  induction k with | zero => rfl | succ _ ih => rw [padRight_succ, rev_step, ih, padLeft_succ]

/-- Predicate that every 1-simplex in `p` has its support in `S`. -/
def InSet (S : Set K) : {a o : K} → CausalPath K a o → Prop
  | _, _, .single b => b.supp ∈ S
  | _, _, .step b p => b.supp ∈ S ∧ InSet S p
@[simp] theorem inSet_single (S : Set K) (b : Simplex1 K) :
    (single b).InSet S ↔ b.supp ∈ S := Iff.rfl
@[simp] theorem inSet_step (S : Set K) {a : K} (b : Simplex1 K) (p : CausalPath K a b.d1) :
    (step b p).InSet S ↔ b.supp ∈ S ∧ p.InSet S := Iff.rfl
@[simp] theorem inSet_cast (S : Set K) {a a' o o' : K} (ha : a = a') (ho : o = o')
    (p : CausalPath K a o) : (p.cast ha ho).InSet S ↔ p.InSet S := iff_of_eq (map_cast _ ha ho p)
@[simp] theorem inSet_comp (S : Set K) {a o o' : K} (q : CausalPath K o o')
    (p : CausalPath K a o) : (comp q p).InSet S ↔ q.InSet S ∧ p.InSet S := by
  induction q with | single _ => simp | step _ _ ih => simp [ih, and_assoc]
@[simp] theorem inSet_rev (S : Set K) {a o : K} (p : CausalPath K a o) :
    p.rev.InSet S ↔ p.InSet S := by
  induction p with | single _ => rfl | step _ _ ih => simp [ih, and_comm]
theorem inSet_mono {S T : Set K} (hST : S ⊆ T) {a o : K} {p : CausalPath K a o} :
    p.InSet S → p.InSet T := by
  induction p with | single _ => exact (hST ·) | step _ _ ih => exact fun h => ⟨hST h.1, ih h.2⟩
theorem inSet_padLeft {S : Set K} {k : ℕ} {a o : K} {p : CausalPath K a o}
    (ha : a ∈ S) (hp : p.InSet S) : (padLeft k p).InSet S := by
  induction k with | zero => exact hp | succ _ ih => rw [padLeft_succ, inSet_comp]; exact ⟨ih, ha⟩
theorem inSet_padRight {S : Set K} {k : ℕ} {a o : K} {p : CausalPath K a o}
    (ho : o ∈ S) (hp : p.InSet S) : (padRight k p).InSet S := by
  induction k with | zero => exact hp | succ _ ih => rw [padRight_succ, inSet_step]; exact ⟨ho, ih⟩
end Basic
end CausalPath

/-- The length-2 boundary path `∂₀ c * ∂₂ c` of a 2-simplex `c`, matching `∂₁ c`. -/
def Simplex2.pairPath {K : Type u} [PartialOrder K] (c : Simplex2 K) :
    CausalPath K c.d1.d1 c.d1.d0 :=
  (CausalPath.step c.d0 ((CausalPath.single c.d2).cast rfl c.d1_d0.symm)).cast
    c.d1_d1.symm c.d0_d0

namespace Simplex2
variable {K : Type u} [PartialOrder K]
@[simp] theorem length_pairPath (c : Simplex2 K) : c.pairPath.length = 2 := by simp [pairPath]
@[simp] theorem inSet_pairPath (c : Simplex2 K) (S : Set K) :
    c.pairPath.InSet S ↔ c.d0.supp ∈ S ∧ c.d2.supp ∈ S := by simp [pairPath]
theorem rev_pairPath (c : Simplex2 K) : c.pairPath.rev = c.rev.pairPath := by
  rcases c with ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, _, _, _, _, h1, h2, h3⟩
  dsimp at h1 h2 h3; subst h1 h2 h3; rfl
end Simplex2

namespace CausalPath
section Homotopy
variable {K : Type u} [PartialOrder K]

/-- An elementary deformation replaces `∂₁ c` anywhere in a path by `∂₀ c * ∂₂ c` for some
2-simplex `c`, or vice versa. -/
inductive ElemDeform : {a o : K} → CausalPath K a o → CausalPath K a o → Prop where
  | single_expand (c : Simplex2 K) : ElemDeform (single c.d1) c.pairPath
  | single_contract (c : Simplex2 K) : ElemDeform c.pairPath (single c.d1)
  | step_expand {a : K} (c : Simplex2 K) (p : CausalPath K a c.d1.d1) :
      ElemDeform (step c.d1 p) (comp c.pairPath p)
  | step_contract {a : K} (c : Simplex2 K) (p : CausalPath K a c.d1.d1) :
      ElemDeform (comp c.pairPath p) (step c.d1 p)
  | step_tail {a : K} (b : Simplex1 K) {p q : CausalPath K a b.d1} :
      ElemDeform p q → ElemDeform (step b p) (step b q)

theorem ElemDeform.symm {a o : K} {p q : CausalPath K a o} (h : ElemDeform p q) :
    ElemDeform q p := by
  induction h with
  | single_expand c => exact single_contract c | single_contract c => exact single_expand c
  | step_expand c p => exact step_contract c p | step_contract c p => exact step_expand c p
  | step_tail b _ ih => exact step_tail b ih
theorem ElemDeform.comp_left {a o o' : K} {q q' : CausalPath K o o'}
    (h : ElemDeform q q') (p : CausalPath K a o) : ElemDeform (comp q p) (comp q' p) := by
  induction h with
  | single_expand c => exact step_expand c p | single_contract c => exact step_contract c p
  | step_expand c r => simpa [comp_assoc] using step_expand c (comp r p)
  | step_contract c r => simpa [comp_assoc] using step_contract c (comp r p)
  | step_tail b _ ih => exact step_tail b (ih p)
theorem ElemDeform.comp_right {a o o' : K} (q : CausalPath K o o')
    {p p' : CausalPath K a o} (h : ElemDeform p p') : ElemDeform (comp q p) (comp q p') := by
  induction q with | single b => exact step_tail b h | step b _ ih => exact step_tail b (ih h)
theorem ElemDeform.rev {a o : K} {p q : CausalPath K a o} (h : ElemDeform p q) :
    ElemDeform p.rev q.rev := by
  induction h with
  | single_expand c => simpa [Simplex2.rev_pairPath] using single_expand c.rev
  | single_contract c => simpa [Simplex2.rev_pairPath] using single_contract c.rev
  | step_expand c p =>
    rw [rev_step, rev_comp, Simplex2.rev_pairPath]; exact comp_right p.rev (single_expand c.rev)
  | step_contract c p =>
    rw [rev_step, rev_comp, Simplex2.rev_pairPath]; exact comp_right p.rev (single_contract c.rev)
  | step_tail b _ ih => rw [rev_step, rev_step]; exact comp_left ih (single b.rev)

/-- Path homotopy: equivalence relation generated by elementary deformations. -/
def Homotopic {a o : K} (p q : CausalPath K a o) : Prop := Relation.EqvGen ElemDeform p q
theorem homotopic_def {a o : K} (p q : CausalPath K a o) :
    Homotopic p q ↔ Relation.EqvGen ElemDeform p q := Iff.rfl

private theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ {x y : α}, r x y → s (f x) (f y)) {x y : α}
    (h : Relation.EqvGen r x y) : Relation.EqvGen s (f x) (f y) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (hf h) | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

namespace Homotopic
theorem refl {a o : K} (p : CausalPath K a o) : Homotopic p p := Relation.EqvGen.refl p
theorem symm {a o : K} {p q : CausalPath K a o} (h : Homotopic p q) : Homotopic q p :=
  Relation.EqvGen.symm _ _ h
theorem trans {a o : K} {p q r : CausalPath K a o}
    (hpq : Homotopic p q) (hqr : Homotopic q r) : Homotopic p r :=
  Relation.EqvGen.trans _ _ _ hpq hqr
theorem of_elemDeform {a o : K} {p q : CausalPath K a o} (h : ElemDeform p q) :
    Homotopic p q := Relation.EqvGen.rel _ _ h
theorem step {a : K} (b : Simplex1 K) {p q : CausalPath K a b.d1} (h : Homotopic p q) :
    Homotopic (CausalPath.step b p) (CausalPath.step b q) :=
  eqvGen_map (CausalPath.step b) (ElemDeform.step_tail b) h
theorem comp_left {a o o' : K} {q q' : CausalPath K o o'} (h : Homotopic q q')
    (p : CausalPath K a o) : Homotopic (CausalPath.comp q p) (CausalPath.comp q' p) :=
  eqvGen_map (fun r => CausalPath.comp r p) (fun hr => hr.comp_left p) h
theorem comp_right {a o o' : K} (q : CausalPath K o o') {p p' : CausalPath K a o}
    (h : Homotopic p p') : Homotopic (CausalPath.comp q p) (CausalPath.comp q p') :=
  eqvGen_map (CausalPath.comp q) (ElemDeform.comp_right q) h
theorem comp {a o o' : K} {q q' : CausalPath K o o'} {p p' : CausalPath K a o}
    (hq : Homotopic q q') (hp : Homotopic p p') :
    Homotopic (CausalPath.comp q p) (CausalPath.comp q' p') :=
  trans (hq.comp_left p) (hp.comp_right q')
theorem rev {a o : K} {p q : CausalPath K a o} (h : Homotopic p q) : Homotopic p.rev q.rev :=
  eqvGen_map CausalPath.rev ElemDeform.rev h
theorem single_degen_comp {a o : K} (p : CausalPath K a o) :
    Homotopic (CausalPath.step (Simplex1.degen o) p) p := by
  cases p with
  | single b => exact symm (of_elemDeform (.single_expand (.mkDegenLeft b)))
  | step b p => exact symm (of_elemDeform (.step_expand (.mkDegenLeft b) p))
theorem comp_single_degen {a o : K} (p : CausalPath K a o) :
    Homotopic (CausalPath.comp p (single (Simplex1.degen a))) p := by
  induction p with
  | single b => exact symm (of_elemDeform (.single_expand (.mkDegenStart b)))
  | step b p ih => rw [comp_step]; exact step b ih
theorem padLeft {k : ℕ} {a o : K} {p q : CausalPath K a o} (h : Homotopic p q) :
    Homotopic (CausalPath.padLeft k p) (CausalPath.padLeft k q) := by
  induction k with | zero => exact h | succ _ ih => exact comp_left ih _
theorem padRight {k : ℕ} {a o : K} {p q : CausalPath K a o} (h : Homotopic p q) :
    Homotopic (CausalPath.padRight k p) (CausalPath.padRight k q) := by
  induction k with | zero => exact h | succ _ ih => exact step _ ih
theorem padLeft_homotopic (k : ℕ) {a o : K} (p : CausalPath K a o) :
    Homotopic (CausalPath.padLeft k p) p := by
  induction k with
  | zero => exact refl p | succ _ ih => exact (comp_left ih _).trans (comp_single_degen p)
theorem padRight_homotopic (k : ℕ) {a o : K} (p : CausalPath K a o) :
    Homotopic (CausalPath.padRight k p) p := by
  induction k with
  | zero => exact refl p | succ _ ih => exact (step _ ih).trans (single_degen_comp p)
theorem single_rev_comp (b : Simplex1 K) :
    Homotopic (CausalPath.step b (single b.rev)) (single (Simplex1.degen b.d0)) :=
  symm (of_elemDeform (.single_expand (.mkRevRight b)))
theorem rev_comp_single (b : Simplex1 K) :
    Homotopic (CausalPath.step b.rev (single b)) (single (Simplex1.degen b.d1)) :=
  symm (of_elemDeform (.single_expand (.mkRevLeft b)))
theorem comp_rev {a o : K} (p : CausalPath K a o) :
    Homotopic (CausalPath.comp p p.rev) (single (Simplex1.degen o)) := by
  induction p with
  | single b => exact single_rev_comp b
  | step b p ih =>
    rw [rev_step, comp_step, ← comp_assoc]
    exact ((step b (comp_left ih _)).trans (step b (single_degen_comp _))).trans (single_rev_comp b)
theorem rev_comp {a o : K} (p : CausalPath K a o) :
    Homotopic (CausalPath.comp p.rev p) (single (Simplex1.degen a)) := by simpa using comp_rev p.rev
end Homotopic
end Homotopy
end CausalPath

/-- Two equal-length paths are step-by-step causally disjoint under `perp` if corresponding
1-simplices have `perp`-related supports. -/
inductive DisjointPaths {K : Type u} [PartialOrder K] (perp : K → K → Prop) :
    ∀ {a₁ a₂ c₁ c₂ : K}, CausalPath K a₁ a₂ → CausalPath K c₁ c₂ → Prop where
  | single {b d : Simplex1 K} (h : perp b.supp d.supp) :
      DisjointPaths perp (CausalPath.single b) (CausalPath.single d)
  | step {a₁ c₁ : K} {b d : Simplex1 K}
      {p : CausalPath K a₁ b.d1} {q : CausalPath K c₁ d.d1}
      (h : perp b.supp d.supp) (hpq : DisjointPaths perp p q) :
      DisjointPaths perp (CausalPath.step b p) (CausalPath.step d q)

namespace DisjointPaths
variable {K : Type u} [PartialOrder K] {perp : K → K → Prop}
theorem symm (hsymm : ∀ {x y : K}, perp x y → perp y x) {a₁ a₂ c₁ c₂ : K}
    {p : CausalPath K a₁ a₂} {q : CausalPath K c₁ c₂} (hpq : DisjointPaths perp p q) :
    DisjointPaths perp q p := by
  induction hpq with | single h => exact single (hsymm h) | step h _ ih => exact step (hsymm h) ih
theorem length_eq {a₁ a₂ c₁ c₂ : K}
    {p : CausalPath K a₁ a₂} {q : CausalPath K c₁ c₂} (hpq : DisjointPaths perp p q) :
    p.length = q.length := by induction hpq with | single _ => rfl | step _ _ ih => simp [ih]
theorem comp {a₁ a₂ a₃ c₁ c₂ c₃ : K} {q₁ : CausalPath K a₂ a₃} {q₂ : CausalPath K c₂ c₃}
    {p₁ : CausalPath K a₁ a₂} {p₂ : CausalPath K c₁ c₂}
    (hq : DisjointPaths perp q₁ q₂) (hp : DisjointPaths perp p₁ p₂) :
    DisjointPaths perp (q₁.comp p₁) (q₂.comp p₂) := by
  induction hq with | single h => exact step h hp | step h _ ih => exact step h (ih hp)
theorem rev {a₁ a₂ c₁ c₂ : K} {p : CausalPath K a₁ a₂} {q : CausalPath K c₁ c₂}
    (hpq : DisjointPaths perp p q) : DisjointPaths perp p.rev q.rev := by
  induction hpq with | single h => exact single h | step h _ ih => exact comp ih (single h)
theorem exists_const_left {o a b : K} (q : CausalPath K a b) (hq : q.InSet { x | perp o x }) :
    ∃ p : CausalPath K o o, DisjointPaths perp p q := by
  induction q with
  | single _ => exact ⟨CausalPath.single (Simplex1.degen o), single hq⟩
  | step _ _ ih => obtain ⟨p, hpq⟩ := ih hq.2; exact ⟨.step (Simplex1.degen o) p, step hq.1 hpq⟩
theorem exists_const_right {o a b : K} (p : CausalPath K a b) (hp : p.InSet { x | perp x o }) :
    ∃ q : CausalPath K o o, DisjointPaths perp p q := by
  induction p with
  | single _ => exact ⟨CausalPath.single (Simplex1.degen o), single hp⟩
  | step _ _ ih => obtain ⟨q, hpq⟩ := ih hp.2; exact ⟨.step (Simplex1.degen o) q, step hp.1 hpq⟩
end DisjointPaths

/-! ### Causal poset axioms K1–K7 and symmetry action -/

/-- A causal poset `(K, ≤)` satisfying axioms **K1**–**K4**, **K6**, and **K7**. -/
class CausalPoset (K : Type*) extends PartialOrder K where
  /-- `K` is non-empty. -/ nonempty : Nonempty K
  /-- Strict inclusion relation `⊂`. -/ strictRel : K → K → Prop
  /-- Strict inclusion implies `≤`. -/ strictRel_le : ∀ {o a : K}, strictRel o a → o ≤ a
  /-- Strict inclusion implies `≠`. -/ strictRel_ne : ∀ {o a : K}, strictRel o a → o ≠ a
  /-- Causal disjointness relation `⊥`. -/ perp : K → K → Prop
  /-- Symmetry of causal disjointness. -/ perp_symm : ∀ {o a : K}, perp o a → perp a o
  /-- Irreflexivity of causal disjointness. -/ perp_irrefl : ∀ o : K, ¬ perp o o
  /-- **K1**: every element lies strictly between two elements. -/
  k1 : ∀ o : K, ∃ o_hat o_tilde : K, strictRel o_hat o ∧ strictRel o o_tilde
  /-- **K2**: downward compatibility of causal disjointness with `≤`. -/
  k2 : ∀ {o o_hat a : K}, perp o a → o_hat ≤ o → perp o_hat a
  /-- **K3**: causal completeness `o^{⊥⊥} = ↓o`. -/
  k3 : ∀ o a : K, (∀ c : K, perp c o → perp c a) ↔ a ≤ o
  /-- **K4**: existence of common causal complements after optional shrinking. -/
  k4 : ∀ o a : K, (perp o a → ∃ c : K, perp c o ∧ perp c a) ∧
    (¬ perp o a → ∃ o_tilde : K, strictRel o_tilde o ∧ ∃ c : K, perp c o_tilde ∧ perp c a)
  /-- **K6 (total)**: `K` is pathwise connected. -/
  k6_total : ∀ a o : K, Nonempty (CausalPath K a o)
  /-- **K6 (complement)**: every causal complement `o^⊥` is pathwise connected. -/
  k6_complement : ∀ o a a_tilde : K,
    perp a o → perp a_tilde o → ∃ p : CausalPath K a a_tilde, p.InSet { x | perp x o }
  /-- **K7**: `K` is simply connected (`π₁(K) = 1`). -/
  k7 : ∀ {a o : K} (p q : CausalPath K a o), CausalPath.Homotopic p q

namespace CausalPoset
variable {K : Type*} [CausalPoset K]

theorem perp_right_mono {o a a_hat : K} (h : perp o a) (ha : a_hat ≤ a) : perp o a_hat :=
  perp_symm (k2 (perp_symm h) ha)

/-- Every element `o ∈ K` has a non-empty causal complement `o^⊥`. -/
theorem exists_perp (o : K) : ∃ a : K, perp o a := by
  by_contra h; push Not at h
  obtain ⟨_, o_tilde, _, ho⟩ := k1 o
  have hle : o_tilde ≤ o := (k3 o o_tilde).mp fun c hc => False.elim (h c (perp_symm hc))
  exact strictRel_ne ho (le_antisymm (strictRel_le ho) hle)

/-- Combined form of **K4**: for any `o, a`, there exist `o_tilde ≤ o` and `c` causally disjoint
from both `o_tilde` and `a`. -/
theorem exists_common_perp_shrink (o a : K) :
    ∃ o_tilde ≤ o, ∃ c : K, perp c o_tilde ∧ perp c a := by
  by_cases h : perp o a
  · exact ⟨o, le_rfl, (k4 o a).1 h⟩
  · obtain ⟨o_tilde, ho, c, hc⟩ := (k4 o a).2 h; exact ⟨o_tilde, strictRel_le ho, c, hc⟩

/-- Roberts' path-splitting lemma: two pairs of causally disjoint endpoints `(a₁ ⊥ c₁)` and
`(a₂ ⊥ c₂)` can be joined by equal-length step-by-step causally disjoint paths. -/
theorem exists_disjoint_paths_of_perp_endpoints {a₁ a₂ c₁ c₂ : K}
    (h₁ : perp a₁ c₁) (h₂ : perp a₂ c₂) :
    ∃ (p : CausalPath K a₁ a₂) (q : CausalPath K c₁ c₂), DisjointPaths perp p q := by
  obtain ⟨o, ho, d, hdo, hda₂⟩ := exists_common_perp_shrink a₁ a₂
  obtain ⟨q₁, hq₁⟩ := k6_complement o c₁ d (perp_symm (k2 h₁ ho)) hdo
  obtain ⟨p₂, hp₂⟩ := k6_complement d o a₂ (perp_symm hdo) (perp_symm hda₂)
  obtain ⟨q₃, hq₃⟩ := k6_complement a₂ d c₂ hda₂ (perp_symm h₂)
  obtain ⟨p₁, hpq₁⟩ := DisjointPaths.exists_const_left q₁
    (CausalPath.inSet_mono (fun _ hx => perp_symm hx) hq₁)
  obtain ⟨q₂, hpq₂⟩ := DisjointPaths.exists_const_right p₂ hp₂
  obtain ⟨p₃, hpq₃⟩ := DisjointPaths.exists_const_left q₃
    (CausalPath.inSet_mono (fun _ hx => perp_symm hx) hq₃)
  exact ⟨p₃.comp (p₂.comp (p₁.comp (CausalPath.single ⟨o, a₁, a₁, ho, le_rfl⟩))),
    q₃.comp (q₂.comp (q₁.comp (CausalPath.single (Simplex1.degen c₁)))),
    hpq₃.comp (hpq₂.comp (hpq₁.comp (DisjointPaths.single h₁)))⟩
end CausalPoset

/-- Every causal poset is non-empty as a scoped typeclass instance. -/
scoped instance (priority := 100) instNonemptyCausalPoset (K : Type*) [CausalPoset K] :
    Nonempty K :=
  CausalPoset.nonempty

/-- Symmetry action of a monoid `P` on a causal poset `K` (**K5**). -/
class CausalSymmetry (K P : Type*) [CausalPoset K] [Monoid P] extends MulAction P K where
  /-- Order compatibility. -/ smul_mono : ∀ (g : P) {a o : K}, a ≤ o → g • a ≤ g • o
  /-- Strict inclusion compatibility (**K5**). -/
  smul_strict : ∀ (g : P) {a o : K},
    CausalPoset.strictRel a o → CausalPoset.strictRel (g • a) (g • o)
  /-- Causal disjointness compatibility (**K5**). -/
  smul_perp : ∀ (g : P) {a o : K}, CausalPoset.perp a o → CausalPoset.perp (g • a) (g • o)

section SymmetryActions
variable {K : Type u} {P : Type v} [CausalPoset K] [Monoid P] [CausalSymmetry K P]

/-- Action of `P` on singular $n$-simplices. -/
scoped instance instMulActionSimplex {n : ℕ} : MulAction P (Simplex K n) where
  smul g x := ⟨fun S => g • x S, fun _ _ hST => CausalSymmetry.smul_mono g (x.monotone hST)⟩
  one_smul x := by ext S; exact one_smul P (x S)
  mul_smul g h x := by ext S; exact mul_smul g h (x S)
@[simp] theorem Simplex.smul_apply {n : ℕ} (g : P) (x : Simplex K n)
    (S : { S : Finset (Fin (n + 1)) // S.Nonempty }) : (g • x) S = g • x S := rfl
@[simp] theorem Simplex.smul_supp {n : ℕ} (g : P) (x : Simplex K n) :
    (g • x).supp = g • x.supp := rfl
@[simp] theorem Simplex.smul_face {n : ℕ} (g : P) (i : Fin (n + 2)) (x : Simplex K (n + 1)) :
    (g • x).face i = g • x.face i := rfl
@[simp] theorem Simplex.smul_degen {n : ℕ} (g : P) (i : Fin (n + 1)) (x : Simplex K n) :
    (g • x).degen i = g • x.degen i := rfl

/-- Action of `P` on 1-simplices. -/
scoped instance instMulActionSimplex1 : MulAction P (Simplex1 K) where
  smul g b := ⟨g • b.d0, g • b.d1, g • b.supp,
    CausalSymmetry.smul_mono g b.d0_le, CausalSymmetry.smul_mono g b.d1_le⟩
  one_smul b := by ext <;> exact one_smul P _
  mul_smul g h b := by ext <;> exact mul_smul g h _
@[simp] theorem Simplex1.smul_d0 (g : P) (b : Simplex1 K) : (g • b).d0 = g • b.d0 := rfl
@[simp] theorem Simplex1.smul_d1 (g : P) (b : Simplex1 K) : (g • b).d1 = g • b.d1 := rfl
@[simp] theorem Simplex1.smul_supp (g : P) (b : Simplex1 K) : (g • b).supp = g • b.supp := rfl
@[simp] theorem Simplex1.smul_rev (g : P) (b : Simplex1 K) : (g • b).rev = g • b.rev := rfl
@[simp] theorem Simplex1.smul_degen (g : P) (o : K) : g • degen o = degen (g • o) := rfl
@[simp] theorem Simplex1.smul_degenWith (g : P) (o a : K) (h : o ≤ a) :
    g • degenWith o a h = degenWith (g • o) (g • a) (CausalSymmetry.smul_mono g h) := rfl

/-- Action of `P` on 2-simplices. -/
scoped instance instMulActionSimplex2 : MulAction P (Simplex2 K) where
  smul g c :=
    { d0 := g • c.d0, d1 := g • c.d1, d2 := g • c.d2, supp := g • c.supp
      d0_le := CausalSymmetry.smul_mono g c.d0_le, d1_le := CausalSymmetry.smul_mono g c.d1_le
      d2_le := CausalSymmetry.smul_mono g c.d2_le, d0_d0 := congrArg (g • ·) c.d0_d0
      d1_d0 := congrArg (g • ·) c.d1_d0, d1_d1 := congrArg (g • ·) c.d1_d1 }
  one_smul c := by ext <;> exact one_smul P _
  mul_smul g h c := by ext <;> exact mul_smul g h _
@[simp] theorem Simplex2.smul_d0 (g : P) (c : Simplex2 K) : (g • c).d0 = g • c.d0 := rfl
@[simp] theorem Simplex2.smul_d1 (g : P) (c : Simplex2 K) : (g • c).d1 = g • c.d1 := rfl
@[simp] theorem Simplex2.smul_d2 (g : P) (c : Simplex2 K) : (g • c).d2 = g • c.d2 := rfl
@[simp] theorem Simplex2.smul_supp (g : P) (c : Simplex2 K) : (g • c).supp = g • c.supp := rfl
@[simp] theorem Simplex2.smul_rev (g : P) (c : Simplex2 K) : (g • c).rev = g • c.rev := rfl

/-- Action of `P` on simplicial paths `p : a → o`, yielding `g • p : g • a → g • o`. -/
def CausalPath.smul (g : P) : {a o : K} → CausalPath K a o → CausalPath K (g • a) (g • o)
  | _, _, .single b => CausalPath.single (g • b)
  | _, _, .step b p => CausalPath.step (g • b) (smul g p)
@[simp] theorem CausalPath.smul_single (g : P) (b : Simplex1 K) :
    CausalPath.smul g (CausalPath.single b) = CausalPath.single (g • b) := rfl
@[simp] theorem CausalPath.smul_step (g : P) {a : K} (b : Simplex1 K)
    (p : CausalPath K a b.d1) :
    CausalPath.smul g (CausalPath.step b p) = CausalPath.step (g • b) (p.smul g) := rfl
theorem CausalPath.smul_cast (g : P) {a a' o o' : K} (ha : a = a') (ho : o = o')
    (p : CausalPath K a o) : (p.cast ha ho).smul g =
      (p.smul g).cast (congrArg (g • ·) ha) (congrArg (g • ·) ho) := by subst ha ho; rfl
theorem CausalPath.smul_comp (g : P) {a o o' : K} (q : CausalPath K o o')
    (p : CausalPath K a o) : (q.comp p).smul g = (q.smul g).comp (p.smul g) := by
  induction q with | single _ => rfl | step _ _ ih => rw [comp_step, smul_step, ih]; rfl
theorem CausalPath.smul_rev (g : P) {a o : K} (p : CausalPath K a o) :
    p.rev.smul g = (p.smul g).rev := by
  induction p with | single _ => rfl | step _ _ ih => rw [rev_step, smul_comp, ih, smul_single]; rfl
theorem CausalPath.smul_degen (g : P) (o : K) : (CausalPath.single (Simplex1.degen o)).smul g =
    CausalPath.single (Simplex1.degen (g • o)) := rfl
@[simp] theorem CausalPath.smul_length (g : P) {a o : K} (p : CausalPath K a o) :
    (p.smul g).length = p.length := by induction p with | single _ => rfl | step _ _ ih => simp [ih]
theorem CausalPath.smul_padLeft (g : P) (k : ℕ) {a o : K} (p : CausalPath K a o) :
    (CausalPath.padLeft k p).smul g = CausalPath.padLeft k (p.smul g) := by
  induction k with | zero => rfl | succ _ ih => rw [padLeft_succ, smul_comp, ih, smul_degen]; rfl
theorem CausalPath.smul_padRight (g : P) (k : ℕ) {a o : K} (p : CausalPath K a o) :
    (CausalPath.padRight k p).smul g = CausalPath.padRight k (p.smul g) := by
  induction k with | zero => rfl | succ _ ih => rw [padRight_succ, smul_step, ih]; rfl
theorem Simplex2.smul_pairPath (g : P) (c : Simplex2 K) :
    c.pairPath.smul g = (g • c).pairPath := by simp [pairPath, CausalPath.smul_cast]
theorem CausalPath.ElemDeform.smul (g : P) {a o : K} {p q : CausalPath K a o}
    (h : CausalPath.ElemDeform p q) : CausalPath.ElemDeform (p.smul g) (q.smul g) := by
  induction h with
  | single_expand c => simpa [Simplex2.smul_pairPath] using single_expand (g • c)
  | single_contract c => simpa [Simplex2.smul_pairPath] using single_contract (g • c)
  | step_expand c p =>
    rw [smul_step, smul_comp, Simplex2.smul_pairPath]; exact step_expand (g • c) (p.smul g)
  | step_contract c p =>
    rw [smul_step, smul_comp, Simplex2.smul_pairPath]; exact step_contract (g • c) (p.smul g)
  | step_tail b _ ih => rw [smul_step, smul_step]; exact step_tail (g • b) ih
theorem CausalPath.Homotopic.smul (g : P) {a o : K} {p q : CausalPath K a o}
    (h : CausalPath.Homotopic p q) : CausalPath.Homotopic (p.smul g) (q.smul g) :=
  eqvGen_map (CausalPath.smul g) (ElemDeform.smul g) h
theorem DisjointPaths.smul (g : P) {a₁ a₂ c₁ c₂ : K}
    {p : CausalPath K a₁ a₂} {q : CausalPath K c₁ c₂}
    (hpq : DisjointPaths CausalPoset.perp p q) :
    DisjointPaths CausalPoset.perp (p.smul g) (q.smul g) := by
  induction hpq with
  | single h => exact single (CausalSymmetry.smul_perp g h)
  | step h _ ih => exact step (CausalSymmetry.smul_perp g h) ih
end SymmetryActions

end Papers.arxiv_2306_08449
