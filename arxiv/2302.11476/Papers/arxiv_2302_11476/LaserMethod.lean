module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11476.ColoringAndHypergraph
public import Papers.arxiv_2302_11476.Communication
public import Papers.arxiv_2302_11476.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Laser Method Upper Bound for Asymptotic NOF Communication Complexity

This module formalizes Section 2.5 of `arXiv:2302.11476` (`math.tex:250-345`):

- `BlockColoredTensor`, `BlockColoredTensor.outerStructure` (`Out(T)`), and
  `BlockColoredTensor.innerBlock` (`Inn(T)`) (`math.tex:269-272`).
- `chromaticNum_le_outer_mul_sup_inner` (`lem:block-coloring`, `math.tex:274-285`):
  `χ(T) ≤ χ(Out(T)) · max_{T' ∈ Inn(T)} χ(T')`.
- `BlockColoredTensor.kronecker`, `outerStructure_kronecker`, and `innerBlock_kronecker`
  (`fct:block-product`, `math.tex:287-294`).
- `chromaticNum_kronecker_le` (`fct:chromatic-numbers-product`, `math.tex:296-302`):
  `χ(T₁ ⊗ T₂) ≤ χ(T₁) · χ(T₂)`.
- `nofBlockLeft`, `nofBlockMid`, `nofBlockRight` and their outer/inner structure theorems
  (`lem:block-perm`, `math.tex:304-332`): every NOF permutation problem admits block partitions
  with outer structure `⟨N, 1, 1⟩`, `⟨1, N, 1⟩`, or `⟨1, 1, N⟩` and inner blocks of chromatic
  number at most `1`.
- `laserMethod_triple_commComplexity_le`, `laserMethod_triple_asymptotic`, and
  `laserMethod_asympCommComplexity_le` (`thm:laser-method-ub`, `math.tex:252-265`): for any three
  NOF permutation problems `I, J, K` over `{0, 1}ⁿ`, `CC(I ⊗ J ⊗ K) ≤ (1 + o(1)) n`, and for any
  single NOF permutation problem `P` over `{0, 1}ⁿ`, `CC_(P) ≤ (1 + o(1)) n / 3`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Filter

/-! ### Block-Colored Tensors (`math.tex:269-302`) -/

/-- A *block-colored tensor* (`math.tex:269`): a colored tensor `problem` over `A × B × C`
equipped with partitions of `A`, `B`, `C` indexed by `P`, `Q`, `R`. -/
structure BlockColoredTensor (A B C P Q R : Type*) where
  /-- The underlying colored tensor `(I, P)`. -/
  problem : PromiseProblem A B C
  /-- Block assignment on the first coordinate `A`. -/
  partA : A → P
  /-- Block assignment on the second coordinate `B`. -/
  partB : B → Q
  /-- Block assignment on the third coordinate `C`. -/
  partC : C → R

namespace BlockColoredTensor

variable {A B C P Q R A₁ B₁ C₁ P₁ Q₁ R₁ A₂ B₂ C₂ P₂ Q₂ R₂ : Type*}

/-- The *outer structure* `Out(T)` of a block-colored tensor (`math.tex:271-272`): an ordinary
`{0, 1}`-valued tensor on `P × Q × R` whose support consists of the triples `(i, j, k)` for which
the block restriction `T|_{A_i, B_j, C_k}` is non-zero. -/
noncomputable def outerStructure (T : BlockColoredTensor A B C P Q R) : PromiseProblem P Q R := by
  classical
  exact PromiseProblem.ofPromise
    (T.problem.promise.image fun t => (T.partA t.1, T.partB t.2.1, T.partC t.2.2))

@[simp] theorem mem_outerStructure_promise (T : BlockColoredTensor A B C P Q R)
    {i : P} {j : Q} {k : R} :
    (i, j, k) ∈ T.outerStructure.promise ↔
      ∃ t ∈ T.problem.promise, T.partA t.1 = i ∧ T.partB t.2.1 = j ∧ T.partC t.2.2 = k := by
  classical
  simp only [outerStructure, PromiseProblem.ofPromise_promise, mem_image, Prod.mk.injEq]

@[simp] theorem mem_outerStructure_accept (T : BlockColoredTensor A B C P Q R)
    {i : P} {j : Q} {k : R} :
    (i, j, k) ∈ T.outerStructure.accept ↔
      ∃ t ∈ T.problem.promise, T.partA t.1 = i ∧ T.partB t.2.1 = j ∧ T.partC t.2.2 = k :=
  T.mem_outerStructure_promise

/-- The inner colored tensor `T|_{A_i, B_j, C_k} ∈ Inn(T)` at block `(i, j, k)`
(`math.tex:272`). -/
noncomputable def innerBlock (T : BlockColoredTensor A B C P Q R) (i : P) (j : Q) (k : R) :
    PromiseProblem A B C := by
  classical
  exact {
    accept := T.problem.accept.filter fun t =>
      T.partA t.1 = i ∧ T.partB t.2.1 = j ∧ T.partC t.2.2 = k
    promise := T.problem.promise.filter fun t =>
      T.partA t.1 = i ∧ T.partB t.2.1 = j ∧ T.partC t.2.2 = k
    accept_subset := fun t ht => by
      rw [mem_filter] at ht ⊢
      exact ⟨T.problem.accept_subset ht.1, ht.2⟩
  }

@[simp] theorem mem_innerBlock_accept (T : BlockColoredTensor A B C P Q R)
    (i : P) (j : Q) (k : R) {t : A × B × C} :
    t ∈ (T.innerBlock i j k).accept ↔
      t ∈ T.problem.accept ∧ T.partA t.1 = i ∧ T.partB t.2.1 = j ∧ T.partC t.2.2 = k := by
  classical
  simp [innerBlock]

@[simp] theorem mem_innerBlock_promise (T : BlockColoredTensor A B C P Q R)
    (i : P) (j : Q) (k : R) {t : A × B × C} :
    t ∈ (T.innerBlock i j k).promise ↔
      t ∈ T.problem.promise ∧ T.partA t.1 = i ∧ T.partB t.2.1 = j ∧ T.partC t.2.2 = k := by
  classical
  simp [innerBlock]

/-- **Lemma (`lem:block-coloring`, `math.tex:274-285`)**: If every non-empty inner block of `T` has
chromatic number at most `M`, then `χ(T) ≤ χ(Out(T)) · M`. -/
theorem chromaticNum_le_outer_mul_of_inner_le (T : BlockColoredTensor A B C P Q R) {M : ℕ}
    (hM : ∀ blk ∈ T.outerStructure.promise,
      chromaticNum (T.innerBlock blk.1 blk.2.1 blk.2.2) ≤ M) :
    chromaticNum T.problem ≤ chromaticNum T.outerStructure * M := by
  obtain ⟨τOut, hτOut⟩ := chromaticNum_spec T.outerStructure
  have hIn : ∀ blk : {b // b ∈ T.outerStructure.promise},
      ∃ τ : {t // t ∈ (T.innerBlock blk.1.1 blk.1.2.1 blk.1.2.2).accept} → Fin M,
        IsProperColoring (T.innerBlock blk.1.1 blk.1.2.1 blk.1.2.2) τ := fun blk =>
    chromaticNum_le_iff.mp (hM blk.1 blk.2)
  choose τIn hτIn using hIn
  let blkOf (t : A × B × C) : P × Q × R := (T.partA t.1, T.partB t.2.1, T.partC t.2.2)
  have hblk_mem : ∀ {t}, t ∈ T.problem.promise → blkOf t ∈ T.outerStructure.promise := fun {t} ht =>
    T.mem_outerStructure_promise.mpr ⟨t, ht, rfl, rfl, rfl⟩
  let col : {t // t ∈ T.problem.accept} → Fin (chromaticNum T.outerStructure * M) := fun x =>
    let b : {b // b ∈ T.outerStructure.promise} :=
      ⟨blkOf x.1, hblk_mem (T.problem.accept_subset x.2)⟩
    let xin : {t // t ∈ (T.innerBlock b.1.1 b.1.2.1 b.1.2.2).accept} :=
      ⟨x.1, (T.mem_innerBlock_accept _ _ _).mpr ⟨x.2, rfl, rfl, rfl⟩⟩
    finProdFinEquiv (τOut b, τIn b xin)
  have hτIn_eq : ∀ {b₁ b₂ : {b // b ∈ T.outerStructure.promise}} (_ : b₁ = b₂)
      {x : A × B × C} (hx₁ : x ∈ (T.innerBlock b₁.1.1 b₁.1.2.1 b₁.1.2.2).accept)
      (hx₂ : x ∈ (T.innerBlock b₂.1.1 b₂.1.2.1 b₂.1.2.2).accept),
      τIn b₁ ⟨x, hx₁⟩ = τIn b₂ ⟨x, hx₂⟩ := by
    rintro b _ rfl x hx₁ hx₂; rfl
  refine chromaticNum_le_of_isProperColoring (τ := col) fun c => ?_
  rcases hc_symm : finProdFinEquiv.symm c with ⟨c₁, c₂⟩
  have hc_eq : c = finProdFinEquiv (c₁, c₂) := by
    rw [← hc_symm, Equiv.apply_symm_apply]
  subst hc_eq
  have hcol_iff (x : {t // t ∈ T.problem.accept}) :
      col x = finProdFinEquiv (c₁, c₂) ↔
        τOut ⟨blkOf x.1, hblk_mem (T.problem.accept_subset x.2)⟩ = c₁ ∧
        τIn ⟨blkOf x.1, hblk_mem (T.problem.accept_subset x.2)⟩
          ⟨x.1, (T.mem_innerBlock_accept _ _ _).mpr ⟨x.2, rfl, rfl, rfl⟩⟩ = c₂ := by
    simp only [col, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rfl
  refine ⟨?_, ?_⟩
  · intro x y hx hy hcoord
    rw [hcol_iff] at hx hy
    have hblk_coord :
        (blkOf x.1).1 = (blkOf y.1).1 ∨ (blkOf x.1).2.1 = (blkOf y.1).2.1 ∨
          (blkOf x.1).2.2 = (blkOf y.1).2.2 := by
      rcases hcoord with h1 | h2 | h3
      · exact Or.inl (congrArg T.partA h1)
      · exact Or.inr (Or.inl (congrArg T.partB h2))
      · exact Or.inr (Or.inr (congrArg T.partC h3))
    have hblk_eq : (⟨blkOf x.1, hblk_mem (T.problem.accept_subset x.2)⟩ :
        {b // b ∈ T.outerStructure.promise}) =
        ⟨blkOf y.1, hblk_mem (T.problem.accept_subset y.2)⟩ :=
      (hτOut c₁).1 _ _ hx.1 hy.1 hblk_coord
    set bx : {b // b ∈ T.outerStructure.promise} :=
      ⟨blkOf x.1, hblk_mem (T.problem.accept_subset x.2)⟩
    have hy_in : y.1 ∈ (T.innerBlock bx.1.1 bx.1.2.1 bx.1.2.2).accept := by
      have hb : blkOf y.1 = bx.1 := (congrArg Subtype.val hblk_eq).symm
      rw [T.mem_innerBlock_accept]
      exact ⟨y.2, (Prod.mk.injEq .. ▸ hb).1, (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ hb).2).1,
        (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ hb).2).2⟩
    have hy_c₂ : τIn bx ⟨y.1, hy_in⟩ = c₂ :=
      (hτIn_eq hblk_eq hy_in _).trans hy.2
    have hsub := (hτIn bx c₂).1
      ⟨x.1, (T.mem_innerBlock_accept _ _ _).mpr ⟨x.2, rfl, rfl, rfl⟩⟩ ⟨y.1, hy_in⟩ hx.2 hy_c₂
      hcoord
    have hval : x.1 = y.1 := congrArg (fun s => s.1) hsub
    exact Subtype.ext hval
  · intro t htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
    rw [hcol_iff] at hu hv hw
    let bt : {b // b ∈ T.outerStructure.promise} := ⟨blkOf t, hblk_mem htP⟩
    have hbt_col : τOut bt = c₁ :=
      ((hτOut c₁).2 bt.1 bt.2
        ⟨⟨blkOf u.1, hblk_mem (T.problem.accept_subset u.2)⟩, hu.1, congrArg T.partA hu1⟩
        ⟨⟨blkOf v.1, hblk_mem (T.problem.accept_subset v.2)⟩, hv.1, congrArg T.partB hv2⟩
        ⟨⟨blkOf w.1, hblk_mem (T.problem.accept_subset w.2)⟩, hw.1, congrArg T.partC hw3⟩).2
    have hbu : (⟨blkOf u.1, hblk_mem (T.problem.accept_subset u.2)⟩ :
        {b // b ∈ T.outerStructure.promise}) = bt :=
      (hτOut c₁).1 _ bt hu.1 hbt_col (Or.inl (congrArg T.partA hu1))
    have hbv : (⟨blkOf v.1, hblk_mem (T.problem.accept_subset v.2)⟩ :
        {b // b ∈ T.outerStructure.promise}) = bt :=
      (hτOut c₁).1 _ bt hv.1 hbt_col (Or.inr (Or.inl (congrArg T.partB hv2)))
    have hbw : (⟨blkOf w.1, hblk_mem (T.problem.accept_subset w.2)⟩ :
        {b // b ∈ T.outerStructure.promise}) = bt :=
      (hτOut c₁).1 _ bt hw.1 hbt_col (Or.inr (Or.inr (congrArg T.partC hw3)))
    have hu_in : ∃ x : {s // s ∈ (T.innerBlock bt.1.1 bt.1.2.1 bt.1.2.2).accept},
        τIn bt x = c₂ ∧ x.1.1 = t.1 := by
      have hmem : u.1 ∈ (T.innerBlock bt.1.1 bt.1.2.1 bt.1.2.2).accept := by
        have hb : blkOf u.1 = bt.1 := congrArg Subtype.val hbu
        rw [T.mem_innerBlock_accept]
        exact ⟨u.2, (Prod.mk.injEq .. ▸ hb).1, (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ hb).2).1,
          (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ hb).2).2⟩
      exact ⟨⟨u.1, hmem⟩, (hτIn_eq hbu.symm hmem _).trans hu.2, hu1⟩
    have hv_in : ∃ x : {s // s ∈ (T.innerBlock bt.1.1 bt.1.2.1 bt.1.2.2).accept},
        τIn bt x = c₂ ∧ x.1.2.1 = t.2.1 := by
      have hmem : v.1 ∈ (T.innerBlock bt.1.1 bt.1.2.1 bt.1.2.2).accept := by
        have hb : blkOf v.1 = bt.1 := congrArg Subtype.val hbv
        rw [T.mem_innerBlock_accept]
        exact ⟨v.2, (Prod.mk.injEq .. ▸ hb).1, (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ hb).2).1,
          (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ hb).2).2⟩
      exact ⟨⟨v.1, hmem⟩, (hτIn_eq hbv.symm hmem _).trans hv.2, hv2⟩
    have hw_in : ∃ x : {s // s ∈ (T.innerBlock bt.1.1 bt.1.2.1 bt.1.2.2).accept},
        τIn bt x = c₂ ∧ x.1.2.2 = t.2.2 := by
      have hmem : w.1 ∈ (T.innerBlock bt.1.1 bt.1.2.1 bt.1.2.2).accept := by
        have hb : blkOf w.1 = bt.1 := congrArg Subtype.val hbw
        rw [T.mem_innerBlock_accept]
        exact ⟨w.2, (Prod.mk.injEq .. ▸ hb).1, (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ hb).2).1,
          (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ hb).2).2⟩
      exact ⟨⟨w.1, hmem⟩, (hτIn_eq hbw.symm hmem _).trans hw.2, hw3⟩
    have ht_inP : t ∈ (T.innerBlock bt.1.1 bt.1.2.1 bt.1.2.2).promise :=
      (T.mem_innerBlock_promise _ _ _).mpr ⟨htP, rfl, rfl, rfl⟩
    obtain ⟨ht_inA, ht_c₂⟩ := (hτIn bt c₂).2 t ht_inP hu_in hv_in hw_in
    have htA : t ∈ T.problem.accept := ((T.mem_innerBlock_accept _ _ _).mp ht_inA).1
    exact ⟨htA, (hcol_iff ⟨t, htA⟩).mpr ⟨hbt_col, ht_c₂⟩⟩

/-- **Lemma (`lem:block-coloring`, `sup` form, `math.tex:278`)**:
`χ(T) ≤ χ(Out(T)) · max_{T' ∈ Inn(T)} χ(T')`. -/
theorem chromaticNum_le_outer_mul_sup_inner (T : BlockColoredTensor A B C P Q R) :
    chromaticNum T.problem ≤
      chromaticNum T.outerStructure *
        T.outerStructure.promise.sup fun blk =>
          chromaticNum (T.innerBlock blk.1 blk.2.1 blk.2.2) :=
  T.chromaticNum_le_outer_mul_of_inner_le fun _ hblk =>
    Finset.le_sup (f := fun b : P × Q × R => chromaticNum (T.innerBlock b.1 b.2.1 b.2.2)) hblk

/-- The Kronecker product of two block-colored tensors (`fct:block-product`, `math.tex:287-294`). -/
def kronecker (T₁ : BlockColoredTensor A₁ B₁ C₁ P₁ Q₁ R₁)
    (T₂ : BlockColoredTensor A₂ B₂ C₂ P₂ Q₂ R₂) :
    BlockColoredTensor (A₁ × A₂) (B₁ × B₂) (C₁ × C₂) (P₁ × P₂) (Q₁ × Q₂) (R₁ × R₂) where
  problem := T₁.problem.kronecker T₂.problem
  partA a := (T₁.partA a.1, T₂.partA a.2)
  partB b := (T₁.partB b.1, T₂.partB b.2)
  partC c := (T₁.partC c.1, T₂.partC c.2)

/-- **Fact (`fct:block-product`, outer part, `math.tex:289`)**:
`Out(T₁ ⊗ T₂) = Out(T₁) ⊗ Out(T₂)`. -/
theorem outerStructure_kronecker (T₁ : BlockColoredTensor A₁ B₁ C₁ P₁ Q₁ R₁)
    (T₂ : BlockColoredTensor A₂ B₂ C₂ P₂ Q₂ R₂) :
    (T₁.kronecker T₂).outerStructure = T₁.outerStructure.kronecker T₂.outerStructure := by
  have hmem : ∀ (i : P₁ × P₂) (j : Q₁ × Q₂) (k : R₁ × R₂),
      (i, j, k) ∈ (T₁.kronecker T₂).outerStructure.promise ↔
        (i, j, k) ∈ (T₁.outerStructure.kronecker T₂.outerStructure).promise := by
    intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨k₁, k₂⟩
    rw [mem_outerStructure_promise, PromiseProblem.kronecker_promise,
      PromiseProblem.mem_kroneckerFinset, mem_outerStructure_promise, mem_outerStructure_promise]
    constructor
    · rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩, hP, h1, h2, h3⟩
      rw [kronecker, PromiseProblem.kronecker_promise, PromiseProblem.mem_kroneckerFinset] at hP
      simp only [kronecker, Prod.mk.injEq] at h1 h2 h3
      exact ⟨⟨(a₁, b₁, c₁), hP.1, h1.1, h2.1, h3.1⟩, ⟨(a₂, b₂, c₂), hP.2, h1.2, h2.2, h3.2⟩⟩
    · rintro ⟨⟨⟨a₁, b₁, c₁⟩, h₁, rfl, rfl, rfl⟩, ⟨⟨a₂, b₂, c₂⟩, h₂, rfl, rfl, rfl⟩⟩
      refine ⟨((a₁, a₂), (b₁, b₂), (c₁, c₂)), ?_, rfl, rfl, rfl⟩
      rw [kronecker, PromiseProblem.kronecker_promise, PromiseProblem.mem_kroneckerFinset]
      exact ⟨h₁, h₂⟩
  ext ⟨i, j, k⟩
  · rw [mem_outerStructure_accept, PromiseProblem.kronecker_accept,
      PromiseProblem.mem_kroneckerFinset, mem_outerStructure_accept, mem_outerStructure_accept]
    simpa only [mem_outerStructure_promise, PromiseProblem.kronecker_promise,
      PromiseProblem.mem_kroneckerFinset] using hmem i j k
  · exact hmem i j k

/-- **Fact (`fct:block-product`, inner part, `math.tex:289`)**:
Each inner block of `T₁ ⊗ T₂` is the Kronecker product of the corresponding inner blocks. -/
theorem innerBlock_kronecker (T₁ : BlockColoredTensor A₁ B₁ C₁ P₁ Q₁ R₁)
    (T₂ : BlockColoredTensor A₂ B₂ C₂ P₂ Q₂ R₂)
    (i : P₁ × P₂) (j : Q₁ × Q₂) (k : R₁ × R₂) :
    (T₁.kronecker T₂).innerBlock i j k =
      (T₁.innerBlock i.1 j.1 k.1).kronecker (T₂.innerBlock i.2 j.2 k.2) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩
  · simp only [mem_innerBlock_accept, kronecker, PromiseProblem.kronecker_accept,
      PromiseProblem.mem_kroneckerFinset, Prod.ext_iff]
    tauto
  · simp only [mem_innerBlock_promise, kronecker, PromiseProblem.kronecker_promise,
      PromiseProblem.mem_kroneckerFinset, Prod.ext_iff]
    tauto

end BlockColoredTensor

/-- **Fact (`fct:chromatic-numbers-product`, `math.tex:296-302`)**:
For any pair of colored tensors `T₁, T₂`, `χ(T₁ ⊗ T₂) ≤ χ(T₁) · χ(T₂)`. -/
theorem chromaticNum_kronecker_le {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    (T₁ : PromiseProblem A₁ B₁ C₁) (T₂ : PromiseProblem A₂ B₂ C₂) :
    chromaticNum (T₁.kronecker T₂) ≤ chromaticNum T₁ * chromaticNum T₂ := by
  obtain ⟨τ₁, hτ₁⟩ := chromaticNum_spec T₁
  obtain ⟨τ₂, hτ₂⟩ := chromaticNum_spec T₂
  obtain ⟨f₁, hind₁, hcov₁⟩ := (exists_isProperColoring_iff_cover T₁ _).mp ⟨τ₁, hτ₁⟩
  obtain ⟨f₂, hind₂, hcov₂⟩ := (exists_isProperColoring_iff_cover T₂ _).mp ⟨τ₂, hτ₂⟩
  refine chromaticNum_le_of_cover
    (fun c : Fin (chromaticNum T₁ * chromaticNum T₂) =>
      PromiseProblem.kroneckerFinset (f₁ (finProdFinEquiv.symm c).1)
        (f₂ (finProdFinEquiv.symm c).2)) (fun c => ?_) (fun t ht => ?_)
  · set c₁ := (finProdFinEquiv.symm c).1
    set c₂ := (finProdFinEquiv.symm c).2
    refine ⟨?_, (hind₁ c₁).2.1.kronecker (hind₂ c₂).2.1, ?_⟩
    · rintro ⟨a, b, d⟩ h
      rw [PromiseProblem.mem_kroneckerFinset] at h
      rw [PromiseProblem.kronecker_accept, PromiseProblem.mem_kroneckerFinset]
      exact ⟨(hind₁ c₁).1 h.1, (hind₂ c₂).1 h.2⟩
    · rintro ⟨a, b, d⟩ htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
      rw [PromiseProblem.kronecker_promise, PromiseProblem.mem_kroneckerFinset] at htP
      rw [PromiseProblem.mem_kroneckerFinset] at hu hv hw ⊢
      have hu1' : u.1 = a := hu1
      have hv2' : v.2.1 = b := hv2
      have hw3' : w.2.2 = d := hw3
      refine ⟨(hind₁ c₁).2.2 _ htP.1
          ⟨(u.1.1, u.2.1.1, u.2.2.1), hu.1, congrArg (fun p : A₁ × A₂ => p.1) hu1'⟩
          ⟨(v.1.1, v.2.1.1, v.2.2.1), hv.1, congrArg (fun p : B₁ × B₂ => p.1) hv2'⟩
          ⟨(w.1.1, w.2.1.1, w.2.2.1), hw.1, congrArg (fun p : C₁ × C₂ => p.1) hw3'⟩,
        (hind₂ c₂).2.2 _ htP.2
          ⟨(u.1.2, u.2.1.2, u.2.2.2), hu.2, congrArg (fun p : A₁ × A₂ => p.2) hu1'⟩
          ⟨(v.1.2, v.2.1.2, v.2.2.2), hv.2, congrArg (fun p : B₁ × B₂ => p.2) hv2'⟩
          ⟨(w.1.2, w.2.1.2, w.2.2.2), hw.2, congrArg (fun p : C₁ × C₂ => p.2) hw3'⟩⟩
  · rw [PromiseProblem.kronecker_accept, PromiseProblem.mem_kroneckerFinset] at ht
    obtain ⟨c₁, hc₁⟩ := hcov₁ _ ht.1
    obtain ⟨c₂, hc₂⟩ := hcov₂ _ ht.2
    refine ⟨finProdFinEquiv (c₁, c₂), ?_⟩
    rw [PromiseProblem.mem_kroneckerFinset]
    simpa using ⟨hc₁, hc₂⟩

/-! ### Block Partitions of NOF Permutation Problems (`lem:block-perm`, `math.tex:304-332`) -/

section BlockPerm

/-- First cyclic block-colored structure on `(Ĩ, P_NOF)` with outer structure `⟨N, 1, 1⟩`
(`lem:block-perm`). -/
def nofBlockN11 {N : ℕ} (I : Finset (Fin N × Fin N × Fin N)) :
    BlockColoredTensor (Fin N × Fin N) (Fin N × Fin N) (Fin N × Fin N)
      (Fin N × Fin 1) (Fin 1 × Fin 1) (Fin 1 × Fin N) where
  problem := nofLift I
  partA a := (a.1, 0)
  partB _ := (0, 0)
  partC c := (0, c.2)

/-- Second cyclic block-colored structure on `(Ĩ, P_NOF)` with outer structure `⟨1, N, 1⟩`
(`math.tex:313`). -/
def nofBlock1N1 {N : ℕ} (I : Finset (Fin N × Fin N × Fin N)) :
    BlockColoredTensor (Fin N × Fin N) (Fin N × Fin N) (Fin N × Fin N)
      (Fin 1 × Fin N) (Fin N × Fin 1) (Fin 1 × Fin 1) where
  problem := nofLift I
  partA a := (0, a.2)
  partB b := (b.1, 0)
  partC _ := (0, 0)

/-- Third cyclic block-colored structure on `(Ĩ, P_NOF)` with outer structure `⟨1, 1, N⟩`. -/
def nofBlock11N {N : ℕ} (I : Finset (Fin N × Fin N × Fin N)) :
    BlockColoredTensor (Fin N × Fin N) (Fin N × Fin N) (Fin N × Fin N)
      (Fin 1 × Fin 1) (Fin 1 × Fin N) (Fin N × Fin 1) where
  problem := nofLift I
  partA _ := (0, 0)
  partB b := (0, b.2)
  partC c := (c.1, 0)

/-- **Lemma (`lem:block-perm`, orientation `⟨N, 1, 1⟩`, `math.tex:304-332`)**:
For any `N ≥ 1` and NOF permutation problem `I` on `Fin N`, `Out(nofBlockN11 I) = ⟨N, 1, 1⟩` and
every inner block has chromatic number at most `1`. -/
theorem nofBlockN11_outer_and_inner {N : ℕ} (hN : 1 ≤ N) {I : Finset (Fin N × Fin N × Fin N)}
    (hI : IsNOFPermutationProblem I) :
    (nofBlockN11 I).outerStructure = PromiseProblem.ofPromise (mmSet N 1 1) ∧
      ∀ p q r, chromaticNum ((nofBlockN11 I).innerBlock p q r) ≤ 1 := by
  have hperm := (isNOFPermutationProblem_iff_isPermutationProblem_nofLift I).mp hI
  refine ⟨?_, fun p q r => chromaticNum_le_one_of_isIndependentSet ?_⟩
  · have hmem : ∀ a b c, (a, b, c) ∈ (nofBlockN11 I).outerStructure.promise ↔
        (a, b, c) ∈ mmSet N 1 1 := by
      rintro ⟨i, u⟩ ⟨v, w⟩ ⟨s, i'⟩
      rw [BlockColoredTensor.mem_outerStructure_promise, mem_mmSet]
      simp only [Fin.fin_one_eq_zero, true_and]
      constructor
      · rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩, hP, h1, -, h3⟩
        rw [nofBlockN11, nofLift_promise, mem_nofPromise] at hP
        simp only [nofBlockN11, Prod.mk.injEq, and_true, true_and] at h1 h3
        exact h3.symm.trans (hP.2.2.trans h1)
      · intro hi
        refine ⟨((i, ⟨0, hN⟩), (⟨0, hN⟩, ⟨0, hN⟩), (⟨0, hN⟩, i)), ?_, rfl, rfl, ?_⟩
        · rw [nofBlockN11, nofLift_promise, mem_nofPromise]; exact ⟨rfl, rfl, rfl⟩
        · simp [nofBlockN11, hi]
    ext ⟨a, b, c⟩
    · simpa [BlockColoredTensor.outerStructure, PromiseProblem.ofPromise_accept] using hmem a b c
    · simpa [PromiseProblem.ofPromise_promise] using hmem a b c
  · refine ⟨Subset.rfl,
      hperm.1.subset (fun t ht => ((nofBlockN11 I).mem_innerBlock_accept p q r).mp ht |>.1), ?_⟩
    rintro ⟨a, b, c⟩ htP - ⟨v, hv, hv2⟩ -
    rw [BlockColoredTensor.mem_innerBlock_promise] at htP
    rw [BlockColoredTensor.mem_innerBlock_accept] at hv ⊢
    rcases htP with ⟨htP, hpa, hpb, hpc⟩
    rcases hv with ⟨hvA, hva, hvb, hvc⟩
    have hvP := (nofLift I).accept_subset hvA
    rw [nofBlockN11, nofLift_promise, mem_nofPromise] at htP
    rw [nofLift_promise, mem_nofPromise] at hvP
    have hv2' : v.2.1 = b := hv2
    have ha1 : a.1 = v.1.1 := by
      have h := hpa.trans hva.symm
      dsimp only [nofBlockN11] at h
      exact (Prod.mk.injEq .. ▸ h).1
    have hc2 : c.2 = v.2.2.2 := by
      have h := hpc.trans hvc.symm
      dsimp only [nofBlockN11] at h
      exact (Prod.mk.injEq .. ▸ h).2
    have ha : a = v.1 := Prod.ext ha1 (by rw [htP.1, ← hv2', hvP.1])
    have hc : c = v.2.2 := Prod.ext (by rw [← htP.2.1, ← hv2', hvP.2.1]) hc2
    have htv : (a, b, c) = v := Prod.ext ha (Prod.ext hv2'.symm hc)
    exact ⟨htv ▸ hvA, hpa, hpb, hpc⟩

/-- **Lemma (`lem:block-perm`, orientation `⟨1, N, 1⟩`, `math.tex:304-332`)**:
`Out(nofBlock1N1 I) = ⟨1, N, 1⟩` and every inner block has chromatic number at most `1`. -/
theorem nofBlock1N1_outer_and_inner {N : ℕ} (hN : 1 ≤ N) {I : Finset (Fin N × Fin N × Fin N)}
    (hI : IsNOFPermutationProblem I) :
    (nofBlock1N1 I).outerStructure = PromiseProblem.ofPromise (mmSet 1 N 1) ∧
      ∀ p q r, chromaticNum ((nofBlock1N1 I).innerBlock p q r) ≤ 1 := by
  have hperm := (isNOFPermutationProblem_iff_isPermutationProblem_nofLift I).mp hI
  refine ⟨?_, fun p q r => chromaticNum_le_one_of_isIndependentSet ?_⟩
  · have hmem : ∀ a b c, (a, b, c) ∈ (nofBlock1N1 I).outerStructure.promise ↔
        (a, b, c) ∈ mmSet 1 N 1 := by
      rintro ⟨u, j⟩ ⟨j', v⟩ ⟨w, s⟩
      rw [BlockColoredTensor.mem_outerStructure_promise, mem_mmSet]
      simp only [Fin.fin_one_eq_zero, and_true]
      constructor
      · rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩, hP, h1, h2, -⟩
        rw [nofBlock1N1, nofLift_promise, mem_nofPromise] at hP
        simp only [nofBlock1N1, Prod.mk.injEq, and_true, true_and] at h1 h2
        exact h1.symm.trans (hP.1.trans h2)
      · intro hj
        refine ⟨((⟨0, hN⟩, j), (j, ⟨0, hN⟩), (⟨0, hN⟩, ⟨0, hN⟩)), ?_, rfl, ?_, rfl⟩
        · rw [nofBlock1N1, nofLift_promise, mem_nofPromise]; exact ⟨rfl, rfl, rfl⟩
        · simp [nofBlock1N1, hj]
    ext ⟨a, b, c⟩
    · simpa [BlockColoredTensor.outerStructure, PromiseProblem.ofPromise_accept] using hmem a b c
    · simpa [PromiseProblem.ofPromise_promise] using hmem a b c
  · refine ⟨Subset.rfl,
      hperm.1.subset (fun t ht => ((nofBlock1N1 I).mem_innerBlock_accept p q r).mp ht |>.1), ?_⟩
    rintro ⟨a, b, c⟩ htP - - ⟨w, hw, hw3⟩
    rw [BlockColoredTensor.mem_innerBlock_promise] at htP
    rw [BlockColoredTensor.mem_innerBlock_accept] at hw ⊢
    rcases htP with ⟨htP, hpa, hpb, hpc⟩
    rcases hw with ⟨hwA, hwa, hwb, hwc⟩
    have hwP := (nofLift I).accept_subset hwA
    rw [nofBlock1N1, nofLift_promise, mem_nofPromise] at htP
    rw [nofLift_promise, mem_nofPromise] at hwP
    have hw3' : w.2.2 = c := hw3
    have ha2 : a.2 = w.1.2 := by
      have h := hpa.trans hwa.symm
      dsimp only [nofBlock1N1] at h
      exact (Prod.mk.injEq .. ▸ h).2
    have hb1 : b.1 = w.2.1.1 := by
      have h := hpb.trans hwb.symm
      dsimp only [nofBlock1N1] at h
      exact (Prod.mk.injEq .. ▸ h).1
    have ha : a = w.1 := Prod.ext (by rw [← htP.2.2, ← hw3', hwP.2.2]) ha2
    have hb : b = w.2.1 := Prod.ext hb1 (by rw [htP.2.1, ← hw3', hwP.2.1])
    have htw : (a, b, c) = w := Prod.ext ha (Prod.ext hb hw3'.symm)
    exact ⟨htw ▸ hwA, hpa, hpb, hpc⟩

/-- **Lemma (`lem:block-perm`, orientation `⟨1, 1, N⟩`, `math.tex:304-332`)**:
`Out(nofBlock11N I) = ⟨1, 1, N⟩` and every inner block has chromatic number at most `1`. -/
theorem nofBlock11N_outer_and_inner {N : ℕ} (hN : 1 ≤ N) {I : Finset (Fin N × Fin N × Fin N)}
    (hI : IsNOFPermutationProblem I) :
    (nofBlock11N I).outerStructure = PromiseProblem.ofPromise (mmSet 1 1 N) ∧
      ∀ p q r, chromaticNum ((nofBlock11N I).innerBlock p q r) ≤ 1 := by
  have hperm := (isNOFPermutationProblem_iff_isPermutationProblem_nofLift I).mp hI
  refine ⟨?_, fun p q r => chromaticNum_le_one_of_isIndependentSet ?_⟩
  · have hmem : ∀ a b c, (a, b, c) ∈ (nofBlock11N I).outerStructure.promise ↔
        (a, b, c) ∈ mmSet 1 1 N := by
      rintro ⟨u, v⟩ ⟨w, k⟩ ⟨k', s⟩
      rw [BlockColoredTensor.mem_outerStructure_promise, mem_mmSet]
      simp only [Fin.fin_one_eq_zero, and_true, true_and]
      constructor
      · rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩, hP, -, h2, h3⟩
        rw [nofBlock11N, nofLift_promise, mem_nofPromise] at hP
        simp only [nofBlock11N, Prod.mk.injEq, and_true, true_and] at h2 h3
        exact h2.symm.trans (hP.2.1.trans h3)
      · intro hk
        refine ⟨((⟨0, hN⟩, ⟨0, hN⟩), (⟨0, hN⟩, k), (k, ⟨0, hN⟩)), ?_, rfl, rfl, ?_⟩
        · rw [nofBlock11N, nofLift_promise, mem_nofPromise]; exact ⟨rfl, rfl, rfl⟩
        · simp [nofBlock11N, hk]
    ext ⟨a, b, c⟩
    · simpa [BlockColoredTensor.outerStructure, PromiseProblem.ofPromise_accept] using hmem a b c
    · simpa [PromiseProblem.ofPromise_promise] using hmem a b c
  · refine ⟨Subset.rfl,
      hperm.1.subset (fun t ht => ((nofBlock11N I).mem_innerBlock_accept p q r).mp ht |>.1), ?_⟩
    rintro ⟨a, b, c⟩ htP ⟨u, hu, hu1⟩ - -
    rw [BlockColoredTensor.mem_innerBlock_promise] at htP
    rw [BlockColoredTensor.mem_innerBlock_accept] at hu ⊢
    rcases htP with ⟨htP, hpa, hpb, hpc⟩
    rcases hu with ⟨huA, hua, hub, huc⟩
    have huP := (nofLift I).accept_subset huA
    rw [nofBlock11N, nofLift_promise, mem_nofPromise] at htP
    rw [nofLift_promise, mem_nofPromise] at huP
    have hu1' : u.1 = a := hu1
    have hb2 : b.2 = u.2.1.2 := by
      have h := hpb.trans hub.symm
      dsimp only [nofBlock11N] at h
      exact (Prod.mk.injEq .. ▸ h).2
    have hc1 : c.1 = u.2.2.1 := by
      have h := hpc.trans huc.symm
      dsimp only [nofBlock11N] at h
      exact (Prod.mk.injEq .. ▸ h).1
    have hb : b = u.2.1 := Prod.ext (by rw [← htP.1, ← hu1', huP.1]) hb2
    have hc : c = u.2.2 := Prod.ext hc1 (by rw [htP.2.2, ← hu1', huP.2.2])
    have htu : (a, b, c) = u := Prod.ext hu1'.symm (Prod.ext hb hc)
    exact ⟨htu ▸ huA, hpa, hpb, hpc⟩

end BlockPerm

/-! ### Main Laser Method Theorem (`thm:laser-method-ub`, `math.tex:252-265`) -/

section LaserMethodMain

/-- Exact chromatic-number reduction for any triple of NOF permutation problems `I, J, K` over
`Fin N`: `χ(I ⊗ J ⊗ K) ≤ χ(⟨N, N, N⟩)`. -/
theorem chromaticNum_triple_nofLift_le_mm {N : ℕ} (hN : 1 ≤ N)
    {I J K : Finset (Fin N × Fin N × Fin N)}
    (hI : IsNOFPermutationProblem I) (hJ : IsNOFPermutationProblem J)
    (hK : IsNOFPermutationProblem K) :
    chromaticNum ((nofLift I).kronecker ((nofLift J).kronecker (nofLift K))) ≤
      chromaticNum (PromiseProblem.ofPromise (mmPromise N)) := by
  let B := (nofBlockN11 I).kronecker ((nofBlock1N1 J).kronecker (nofBlock11N K))
  have hI' := nofBlockN11_outer_and_inner hN hI
  have hJ' := nofBlock1N1_outer_and_inner hN hJ
  have hK' := nofBlock11N_outer_and_inner hN hK
  have hinner : ∀ blk ∈ B.outerStructure.promise,
      chromaticNum (B.innerBlock blk.1 blk.2.1 blk.2.2) ≤ 1 := by
    rintro ⟨⟨p₁, p₂, p₃⟩, ⟨q₁, q₂, q₃⟩, ⟨r₁, r₂, r₃⟩⟩ _
    rw [BlockColoredTensor.innerBlock_kronecker, BlockColoredTensor.innerBlock_kronecker]
    calc chromaticNum (((nofBlockN11 I).innerBlock p₁ q₁ r₁).kronecker
            (((nofBlock1N1 J).innerBlock p₂ q₂ r₂).kronecker
              ((nofBlock11N K).innerBlock p₃ q₃ r₃)))
        ≤ chromaticNum ((nofBlockN11 I).innerBlock p₁ q₁ r₁) *
            chromaticNum (((nofBlock1N1 J).innerBlock p₂ q₂ r₂).kronecker
              ((nofBlock11N K).innerBlock p₃ q₃ r₃)) := chromaticNum_kronecker_le _ _
      _ ≤ 1 * (chromaticNum ((nofBlock1N1 J).innerBlock p₂ q₂ r₂) *
            chromaticNum ((nofBlock11N K).innerBlock p₃ q₃ r₃)) :=
          Nat.mul_le_mul (hI'.2 p₁ q₁ r₁) (chromaticNum_kronecker_le _ _)
      _ ≤ 1 * (1 * 1) := Nat.mul_le_mul le_rfl (Nat.mul_le_mul (hJ'.2 p₂ q₂ r₂) (hK'.2 p₃ q₃ r₃))
      _ = 1 := by norm_num
  have hblk := B.chromaticNum_le_outer_mul_of_inner_le hinner
  rw [mul_one] at hblk
  have hOutEq : chromaticNum B.outerStructure =
      chromaticNum (PromiseProblem.ofPromise (mmPromise N)) := by
    rw [BlockColoredTensor.outerStructure_kronecker, BlockColoredTensor.outerStructure_kronecker,
      hI'.1, hJ'.1, hK'.1]
    -- Reindex `⟨1, N, 1⟩ ⊗ ⟨1, 1, N⟩` to `⟨1, N, N⟩`, then `⟨N, 1, 1⟩ ⊗ ⟨1, N, N⟩` to `⟨N, N, N⟩`.
    let eJK_A := mmProdEquiv 1 N 1 1
    let eJK_B := mmProdEquiv N 1 1 N
    let eJK_C := mmProdEquiv 1 1 N 1
    have hJK : ((PromiseProblem.ofPromise (mmSet 1 N 1)).kronecker
        (PromiseProblem.ofPromise (mmSet 1 1 N))).reindex eJK_A eJK_B eJK_C =
        PromiseProblem.ofPromise (mmSet (1 * 1) (N * 1) (1 * N)) :=
      kronecker_mmSet_reindex 1 N 1 1 1 N
    let eA := (Equiv.prodCongr (Equiv.refl _) eJK_A).trans (mmProdEquiv N 1 (1 * 1) (N * 1))
    let eB := (Equiv.prodCongr (Equiv.refl _) eJK_B).trans (mmProdEquiv 1 1 (N * 1) (1 * N))
    let eC := (Equiv.prodCongr (Equiv.refl _) eJK_C).trans (mmProdEquiv 1 N (1 * N) (1 * 1))
    have hstep : (((PromiseProblem.ofPromise (mmSet N 1 1)).kronecker
        ((PromiseProblem.ofPromise (mmSet 1 N 1)).kronecker
          (PromiseProblem.ofPromise (mmSet 1 1 N)))).reindex eA eB eC) =
        PromiseProblem.ofPromise (mmSet (N * (1 * 1)) (1 * (N * 1)) (1 * (1 * N))) := by
      have hmid : (((PromiseProblem.ofPromise (mmSet N 1 1)).kronecker
          ((PromiseProblem.ofPromise (mmSet 1 N 1)).kronecker
            (PromiseProblem.ofPromise (mmSet 1 1 N)))).reindex
            (Equiv.prodCongr (Equiv.refl _) eJK_A)
            (Equiv.prodCongr (Equiv.refl _) eJK_B)
            (Equiv.prodCongr (Equiv.refl _) eJK_C)) =
          (PromiseProblem.ofPromise (mmSet N 1 1)).kronecker
            (PromiseProblem.ofPromise (mmSet (1 * 1) (N * 1) (1 * N))) := by
        rw [← hJK]
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ <;>
          simp [PromiseProblem.mem_reindex_accept, PromiseProblem.mem_reindex_promise,
            PromiseProblem.mem_kroneckerFinset]
      have hcomp : ∀ (T : PromiseProblem _ _ _),
          T.reindex eA eB eC =
            (T.reindex (Equiv.prodCongr (Equiv.refl _) eJK_A)
              (Equiv.prodCongr (Equiv.refl _) eJK_B)
              (Equiv.prodCongr (Equiv.refl _) eJK_C)).reindex
              (mmProdEquiv N 1 (1 * 1) (N * 1)) (mmProdEquiv 1 1 (N * 1) (1 * N))
              (mmProdEquiv 1 N (1 * N) (1 * 1)) := fun T => by
        ext ⟨a, b, c⟩ <;>
          simp [eA, eB, eC, PromiseProblem.mem_reindex_accept, PromiseProblem.mem_reindex_promise]
      rw [hcomp, hmid, kronecker_mmSet_reindex]
    rw [← chromaticNum_reindex eA eB eC, hstep]
    let f1 : Fin (N * (1 * 1)) ≃ Fin N := finCongr (by ring)
    let f2 : Fin (1 * (N * 1)) ≃ Fin N := finCongr (by ring)
    let f3 : Fin (1 * (1 * N)) ≃ Fin N := finCongr (by ring)
    rw [← chromaticNum_reindex (Equiv.prodCongr f1 f2) (Equiv.prodCongr f2 f3)
      (Equiv.prodCongr f3 f1)]
    congr 1
    ext ⟨a, b, c⟩ <;>
      simp [PromiseProblem.mem_reindex_accept, PromiseProblem.mem_reindex_promise,
        mem_mmPromise, f1, f2, f3, Fin.ext_iff]
  exact hblk.trans_eq hOutEq

/-- Exact communication complexity bound for `I ⊗ J ⊗ K` over `Fin N`:
`CC(I ⊗ J ⊗ K) ≤ ⌈log₂ χ(⟨N, N, N⟩)⌉`. -/
theorem laserMethod_triple_commComplexity_le {N : ℕ} (hN : 1 ≤ N)
    {I J K : Finset (Fin N × Fin N × Fin N)}
    (hI : IsNOFPermutationProblem I) (hJ : IsNOFPermutationProblem J)
    (hK : IsNOFPermutationProblem K) :
    commComplexity (nofLift (PromiseProblem.kroneckerFinset I
      (PromiseProblem.kroneckerFinset J K))) ≤
      Nat.clog 2 (chromaticNum (PromiseProblem.ofPromise (mmPromise N))) := by
  have hperm :=
    (isNOFPermutationProblem_iff_isPermutationProblem_nofLift _).mp (hI.kronecker (hJ.kronecker hK))
  rw [commComplexity_eq_clog_chromaticNum hperm.1]
  apply Nat.clog_mono_right 2
  rw [nofLift_kronecker, chromaticNum_reindex]
  have hJK : ((nofLift I).kronecker (nofLift (PromiseProblem.kroneckerFinset J K))) =
      ((nofLift I).kronecker ((nofLift J).kronecker (nofLift K))).reindex
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _))
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _))
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _)) := by
    rw [nofLift_kronecker]
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ <;>
      simp [PromiseProblem.mem_reindex_accept, PromiseProblem.mem_reindex_promise,
        PromiseProblem.mem_kroneckerFinset]
  rw [hJK, chromaticNum_reindex]
  exact chromaticNum_triple_nofLift_le_mm hN hI hJ hK

private def finThreeArrowEquiv (X : Type*) : (Fin 3 → X) ≃ X × X × X where
  toFun f := (f 0, f 1, f 2)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

/-- Equivalence `T.kroneckerPow 3 ≃ T ⊗ (T ⊗ T)` preserving communication complexity. -/
private theorem commComplexity_kroneckerPow_three {A B C : Type*} [Fintype A] [Fintype B]
    [Fintype C] (T : PromiseProblem A B C) :
    commComplexity (T.kroneckerPow 3) =
      commComplexity (T.kronecker (T.kronecker T)) := by
  have hforall3 (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  have hEq : (T.kroneckerPow 3).reindex (finThreeArrowEquiv A) (finThreeArrowEquiv B)
      (finThreeArrowEquiv C) = T.kronecker (T.kronecker T) := by
    ext ⟨⟨a₀, a₁, a₂⟩, ⟨b₀, b₁, b₂⟩, ⟨c₀, c₁, c₂⟩⟩
    · simp only [PromiseProblem.mem_reindex_accept, PromiseProblem.kroneckerPow_accept,
        PromiseProblem.mem_kroneckerPowFinset, PromiseProblem.kronecker_accept,
        PromiseProblem.mem_kroneckerFinset, hforall3, finThreeArrowEquiv,
        Equiv.coe_fn_symm_mk]
    · simp only [PromiseProblem.mem_reindex_promise, PromiseProblem.kroneckerPow_promise,
        PromiseProblem.mem_kroneckerPowFinset, PromiseProblem.kronecker_promise,
        PromiseProblem.mem_kroneckerFinset, hforall3, finThreeArrowEquiv,
        Equiv.coe_fn_symm_mk]
  rw [← commComplexity_reindex (finThreeArrowEquiv A) (finThreeArrowEquiv B)
    (finThreeArrowEquiv C), hEq]

/-- **Theorem (`thm:laser-method-ub`, `math.tex:252-265`)**:
For every `ε > 0`, for all sufficiently large `n` and ALL triples of NOF permutation problems
`I, J, K` over `{0, 1}ⁿ` (equivalently `Fin (2^n)`):
1. `CC(I ⊗ J ⊗ K) ≤ (1 + ε) · n`, and
2. `CC_(I) ≤ (1 + ε) · (n / 3)`. -/
theorem laserMethod_ub_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (I J K : Finset ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))),
        IsNOFPermutationProblem I → IsNOFPermutationProblem J → IsNOFPermutationProblem K →
        (commComplexity (nofLift (PromiseProblem.kroneckerFinset I
          (PromiseProblem.kroneckerFinset J K))) : ℝ) ≤ (1 + ε) * n ∧
        asympCommComplexity (nofLift I) ≤ (1 + ε) * (n / 3 : ℝ) := by
  have hpow_atTop : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => hn.trans Nat.lt_two_pow_self.le⟩
  have hchi := hpow_atTop.eventually (matMul_chromaticNum_asymptotic (ε := ε / 2) (by linarith))
  have hn_large : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (ε / 2) * n := by
    have hlim : Tendsto (fun n : ℕ => (ε / 2) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    exact hlim.eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hchi, hn_large, eventually_ge_atTop 1] with n hchi_n hn_le hn1
  have hclog_le : (Nat.clog 2 (chromaticNum (PromiseProblem.ofPromise (mmPromise (2 ^ n)))) : ℝ) ≤
      (1 + ε) * n := by
    set m := chromaticNum (PromiseProblem.ofPromise (mmPromise (2 ^ n)))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbound : (m : ℝ) ≤ (2 : ℝ) ^ ((1 + ε / 2) * n) := by
      calc (m : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ (1 + ε / 2) := hchi_n
        _ = ((2 : ℝ) ^ (n : ℝ)) ^ (1 + ε / 2) := by rw [Nat.cast_pow, Real.rpow_natCast]; norm_num
        _ = (2 : ℝ) ^ ((1 + ε / 2) * n) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have hceil : Nat.clog 2 m ≤ Nat.ceil ((1 + ε / 2) * n) := by
      rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
      have h1 : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil ((1 + ε / 2) * n) : ℕ) :=
        hbound.trans (by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
      exact_mod_cast h1
    have hceil_lt : (Nat.ceil ((1 + ε / 2) * n) : ℝ) < (1 + ε / 2) * n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    calc (Nat.clog 2 m : ℝ) ≤ (Nat.ceil ((1 + ε / 2) * n) : ℝ) := by exact_mod_cast hceil
      _ ≤ (1 + ε / 2) * n + 1 := hceil_lt.le
      _ ≤ (1 + ε) * n := by linarith
  intro I J K hI hJ hK
  -- Transport along `e : (Fin n → Bool) ≃ Fin (2^n)`.
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq (by simp)
  let mapSet (S : Finset ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))) :
      Finset (Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n)) :=
    S.map (Equiv.prodCongr e (Equiv.prodCongr e e)).toEmbedding
  have hmapPerm (S : Finset ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)))
      (hS : IsNOFPermutationProblem S) : IsNOFPermutationProblem (mapSet S) := by
    refine ⟨fun x y => ?_, fun y z => ?_, fun z x => ?_⟩
    · obtain ⟨z, hz, hu⟩ := hS.1 (e.symm x) (e.symm y)
      refine ⟨e z, Finset.mem_map.mpr ⟨_, hz, by simp⟩, fun z' hz' => ?_⟩
      dsimp only [mapSet] at hz'
      rw [Finset.mem_map] at hz'
      obtain ⟨⟨a, b, c⟩, habc, hEq⟩ := hz'
      simp only [Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq] at hEq
      have ha : a = e.symm x := e.injective (by simpa using hEq.1)
      have hb : b = e.symm y := e.injective (by simpa using hEq.2.1)
      subst ha; subst hb
      rw [← hEq.2.2, hu c habc]
    · obtain ⟨x, hx, hu⟩ := hS.2.1 (e.symm y) (e.symm z)
      refine ⟨e x, Finset.mem_map.mpr ⟨_, hx, by simp⟩, fun x' hx' => ?_⟩
      dsimp only [mapSet] at hx'
      rw [Finset.mem_map] at hx'
      obtain ⟨⟨a, b, c⟩, habc, hEq⟩ := hx'
      simp only [Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq] at hEq
      have hb : b = e.symm y := e.injective (by simpa using hEq.2.1)
      have hc : c = e.symm z := e.injective (by simpa using hEq.2.2)
      subst hb; subst hc
      rw [← hEq.1, hu a habc]
    · obtain ⟨y, hy, hu⟩ := hS.2.2 (e.symm z) (e.symm x)
      refine ⟨e y, Finset.mem_map.mpr ⟨_, hy, by simp⟩, fun y' hy' => ?_⟩
      dsimp only [mapSet] at hy'
      rw [Finset.mem_map] at hy'
      obtain ⟨⟨a, b, c⟩, habc, hEq⟩ := hy'
      simp only [Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq] at hEq
      have ha : a = e.symm x := e.injective (by simpa using hEq.1)
      have hc : c = e.symm z := e.injective (by simpa using hEq.2.2)
      subst ha; subst hc
      rw [← hEq.2.1, hu b habc]
  have hlift_re (S : Finset ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))) :
      (nofLift S).reindex (Equiv.prodCongr e e) (Equiv.prodCongr e e) (Equiv.prodCongr e e) =
        nofLift (mapSet S) := by
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩
    · simp only [PromiseProblem.mem_reindex_accept, mem_nofLift_accept, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Prod.map_apply, EmbeddingLike.apply_eq_iff_eq, mapSet,
        Finset.mem_map, Equiv.coe_toEmbedding, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, hS⟩
        exact ⟨h1, h2, h3, e.symm a₁, e.symm a₂, e.symm b₂, hS, by simp⟩
      · rintro ⟨h1, h2, h3, x, y, z, hS, rfl, rfl, rfl⟩
        simpa using ⟨h1, h2, h3, hS⟩
    · simp only [PromiseProblem.mem_reindex_promise, nofLift_promise, mem_nofPromise,
        Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, EmbeddingLike.apply_eq_iff_eq]
  have htriple (A B C : Finset ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)))
      (hA : IsNOFPermutationProblem A) (hB : IsNOFPermutationProblem B)
      (hC : IsNOFPermutationProblem C) :
      commComplexity ((nofLift A).kronecker ((nofLift B).kronecker (nofLift C))) ≤
        Nat.clog 2 (chromaticNum (PromiseProblem.ofPromise (mmPromise (2 ^ n)))) := by
    let f := Equiv.prodCongr e e
    have hre : ((nofLift A).kronecker ((nofLift B).kronecker (nofLift C))).reindex
        (Equiv.prodCongr f (Equiv.prodCongr f f)) (Equiv.prodCongr f (Equiv.prodCongr f f))
        (Equiv.prodCongr f (Equiv.prodCongr f f)) =
        (nofLift (mapSet A)).kronecker ((nofLift (mapSet B)).kronecker (nofLift (mapSet C))) := by
      rw [← hlift_re A, ← hlift_re B, ← hlift_re C]
      ext ⟨⟨a₁, a₂, a₃⟩, ⟨b₁, b₂, b₃⟩, ⟨c₁, c₂, c₃⟩⟩ <;>
        simp [PromiseProblem.mem_reindex_accept, PromiseProblem.mem_reindex_promise,
          PromiseProblem.mem_kroneckerFinset, f]
    rw [← commComplexity_reindex (Equiv.prodCongr f (Equiv.prodCongr f f))
      (Equiv.prodCongr f (Equiv.prodCongr f f)) (Equiv.prodCongr f (Equiv.prodCongr f f)), hre]
    have hperm_eq :
        commComplexity ((nofLift (mapSet A)).kronecker
          ((nofLift (mapSet B)).kronecker (nofLift (mapSet C)))) =
        commComplexity (nofLift (PromiseProblem.kroneckerFinset (mapSet A)
          (PromiseProblem.kroneckerFinset (mapSet B) (mapSet C)))) := by
      rw [nofLift_kronecker, commComplexity_reindex]
      have hBC : (nofLift (mapSet A)).kronecker
          (nofLift (PromiseProblem.kroneckerFinset (mapSet B) (mapSet C))) =
          ((nofLift (mapSet A)).kronecker
            ((nofLift (mapSet B)).kronecker (nofLift (mapSet C)))).reindex
            (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _))
            (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _))
            (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _)) := by
        rw [nofLift_kronecker]
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ <;>
          simp [PromiseProblem.mem_reindex_accept, PromiseProblem.mem_reindex_promise,
            PromiseProblem.mem_kroneckerFinset]
      rw [hBC, commComplexity_reindex]
    rw [hperm_eq]
    exact laserMethod_triple_commComplexity_le (Nat.one_le_pow n 2 Nat.two_pos)
      (hmapPerm A hA) (hmapPerm B hB) (hmapPerm C hC)
  constructor
  · have hcc_eq : commComplexity (nofLift (PromiseProblem.kroneckerFinset I
        (PromiseProblem.kroneckerFinset J K))) =
        commComplexity ((nofLift I).kronecker ((nofLift J).kronecker (nofLift K))) := by
      rw [nofLift_kronecker, commComplexity_reindex]
      have hJK : (nofLift I).kronecker (nofLift (PromiseProblem.kroneckerFinset J K)) =
          ((nofLift I).kronecker ((nofLift J).kronecker (nofLift K))).reindex
            (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _))
            (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _))
            (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _)) := by
        rw [nofLift_kronecker]
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ <;>
          simp [PromiseProblem.mem_reindex_accept, PromiseProblem.mem_reindex_promise,
            PromiseProblem.mem_kroneckerFinset]
      rw [hJK, commComplexity_reindex]
    rw [hcc_eq]
    exact (Nat.cast_le.mpr (htriple I J K hI hJ hK)).trans hclog_le
  · calc asympCommComplexity (nofLift I)
        ≤ (commComplexity ((nofLift I).kroneckerPow 3) : ℝ) / 3 :=
          asympCommComplexity_le_div (nofLift I) (by decide)
      _ = (commComplexity ((nofLift I).kronecker ((nofLift I).kronecker (nofLift I))) : ℝ) / 3 := by
          rw [commComplexity_kroneckerPow_three]
      _ ≤ ((Nat.clog 2 (chromaticNum (PromiseProblem.ofPromise (mmPromise (2 ^ n)))) : ℝ)) / 3 :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (htriple I I I hI hI hI)) (by norm_num)
      _ ≤ ((1 + ε) * n) / 3 := div_le_div_of_nonneg_right hclog_le (by norm_num)
      _ = (1 + ε) * (n / 3 : ℝ) := by ring

end LaserMethodMain

end Papers.arxiv_2302_11476
