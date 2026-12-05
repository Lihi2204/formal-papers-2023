module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meirav Amram, Michael Dettweiler, Stefan
   Reiter, "Monodromy of the Radon transform", arXiv:2308.02379,
   https://arxiv.org/abs/2308.02379. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02379.BraidCocycleMonodromy
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Elliptic Fibration Four-Line Arrangement and Iterated Radon Splitting

This module formalizes Section 5, Example 1 (Proposition 5.1, and Remark 5.2, lines 1542--1655) of
Meirav Amram, Michael Dettweiler, and Stefan Reiter, *Monodromy of the Radon transform*
(`arXiv:2308.02379v1`), over any field $k$ of characteristic $\neq 2$
(`[Field k] [NeZero (2 : k)]`):

1. **Seed rank-one local system and 2-dimensional Radon stalk**: defines the constant $4$-tuple
   `ellipticSeedTuple k : Fin 4 → (k ≃ₗ[k] k)ᵐᵒᵖ` sending every puncture loop to right
   multiplication by $-1 \in k^\times$, proves `monodromyProd (ellipticSeedTuple k) = 1`,
   `IsSimpleTuple (ellipticSeedTuple k)`, `fixedSubmodule (ellipticSeedTuple k i) = ⊥`, and
   `Module.finrank k (ParabolicQuotient (ellipticSeedTuple k)) = 2`, and constructs the explicit
   cocycle basis `ellipticQuotientBasis k` induced by $e'_0 = (0, 1, 1, 0)$ and
   $e'_1 = (-1, -1, 0, 0)$ in $H_{\mathbf{g}} / E_{\mathbf{g}}$.
2. **Braid monodromy of the 4-line arrangement**: defines the six Artin braid words
   `ellipticBraidWords` ($\omega_1, \ldots, \omega_6$ in $\mathfrak{B}_4$), evaluates
   `ellipticBraids`, verifies `monodromyProd ellipticBraids = 1` and Hurwitz invariance on
   `ellipticSeedTuple k`, and constructs `ellipticRadonTuple k`.
3. **Proposition 5.1 — Exact matrices, irreducibility, and printed-tuple
   erratum**: proves that in `ellipticQuotientBasis k`, `ellipticRadonTuple k` is represented by
   the unimodular $6$-tuple `ellipticRadonMat k` with ordered product `1`, establishes
   `IsSimpleTuple (ellipticRadonTuple k)`, and exhibits the erratum counterexample lemmas
   `ellipticPrintedMat_prod_ne_one` and `ellipticPrintedMat_not_braid_rel3` for the printed
   $6$-tuple of Proposition 5.1.
4. **Remark 5.2 — Dual braid relations and iterated Radon splitting**:
   defines the three dual braid relations `dualBraidRel1`, `dualBraidRel2`, `dualBraidRel3` of
   Eq. (12) in $\mathfrak{B}_6$, proves Hurwitz invariance of
   `ellipticRadonTuple k` under all three relations, computes the $2$-dimensional iterated Radon
   stalk `ParabolicQuotient (ellipticRadonGLTuple k)`, and proves that the iterated Radon
   monodromy tuple `iteratedEllipticRadonTuple k` is not simple (`¬ IsSimpleTuple`), splitting
   as a $1 \oplus 1$ direct sum into a $1$-dimensional trivial invariant subspace and a
   $1$-dimensional invariant subspace with quadratic monodromy $(-1, -1, -1, -1, 1, 1)$.

## Main declarations

* `Papers.arxiv_2308_02379.ellipticSeedTuple`,
  `Papers.arxiv_2308_02379.monodromyProd_ellipticSeedTuple`,
  `Papers.arxiv_2308_02379.isSimpleTuple_ellipticSeedTuple`,
  `Papers.arxiv_2308_02379.fixedSubmodule_ellipticSeedTuple_eq_bot`,
  `Papers.arxiv_2308_02379.finrank_parabolicQuotient_ellipticSeedTuple`,
  `Papers.arxiv_2308_02379.ellipticQuotientBasis`:
  rank-one local system and explicit $2$-dimensional Radon stalk basis.
* `Papers.arxiv_2308_02379.ellipticBraidWords`,
  `Papers.arxiv_2308_02379.ellipticBraids`,
  `Papers.arxiv_2308_02379.monodromyProd_ellipticBraids`,
  `Papers.arxiv_2308_02379.hurwitzRightAction_ellipticSeedTuple_braids`,
  `Papers.arxiv_2308_02379.ellipticRadonTuple`:
  braid monodromy of the four-line arrangement and induced Radon monodromy tuple.
* `Papers.arxiv_2308_02379.ellipticRadonMat`,
  `Papers.arxiv_2308_02379.ellipticRadonMat_prod_eq_one`,
  `Papers.arxiv_2308_02379.ellipticRadonTuple_matrix`,
  `Papers.arxiv_2308_02379.ellipticRadonTuple_toMatrix`,
  `Papers.arxiv_2308_02379.isSimpleTuple_ellipticRadonTuple`,
  `Papers.arxiv_2308_02379.ellipticPrintedMat`,
  `Papers.arxiv_2308_02379.ellipticPrintedMat_prod_ne_one`,
  `Papers.arxiv_2308_02379.ellipticPrintedMat_not_braid_rel3`:
  Proposition 5.1 matrix representation, irreducibility, and printed-tuple
  erratum disproofs.
* `Papers.arxiv_2308_02379.dualBraidRel1`,
  `Papers.arxiv_2308_02379.dualBraidRel2`,
  `Papers.arxiv_2308_02379.dualBraidRel3`,
  `Papers.arxiv_2308_02379.ellipticRadonGLTuple`,
  `Papers.arxiv_2308_02379.ellipticRadonTuple_hurwitz_dualRels`,
  `Papers.arxiv_2308_02379.finrank_parabolicQuotient_ellipticRadonGLTuple`,
  `Papers.arxiv_2308_02379.iteratedEllipticRadonTuple`,
  `Papers.arxiv_2308_02379.not_isSimpleTuple_iteratedEllipticRadon`:
  Remark 5.2 dual braid relations and iterated Radon $1 \oplus 1$
  splitting.

## Source correspondence

- `main.tex` (`arXiv:2308.02379v1`):
  - Section 5, lines 1543--1560: `ellipticSeedTuple`, `ellipticQuotientBasis`.
  - Section 5, Proposition 5.1 (`\label{prop4}`, lines 1562--1636): `ellipticBraidWords`,
    `ellipticBraids`, `ellipticRadonTuple`, `ellipticRadonMat`, `ellipticRadonTuple_matrix`,
    `isSimpleTuple_ellipticRadonTuple`, `ellipticPrintedMat`, `ellipticPrintedMat_prod_ne_one`.
  - Section 5, Remark 5.2 (`\label{remstableP}`, Eq. (12) `\label{eqbraidmon5}`, lines
    1640--1655): `dualBraidRel1`, `dualBraidRel2`, `dualBraidRel3`,
    `ellipticPrintedMat_not_braid_rel3`, `ellipticRadonTuple_hurwitz_dualRels`,
    `ellipticRadonGLTuple`, `finrank_parabolicQuotient_ellipticRadonGLTuple`,
    `iteratedEllipticRadonTuple`, `not_isSimpleTuple_iteratedEllipticRadon`.

## Formalization Notes

- In Proposition 5.1 (`\label{prop4}`, `arXiv:2308.02379v1`, lines 1565--1589), the printed
  $6$-tuple of $2 \times 2$ matrices has ordered product
  `[[9, 16], [-4, -7]] ≠ I` (proved in `ellipticPrintedMat_prod_ne_one`) and fails invariance
  under the third dual braid relation `\beta_3^{-1}(\beta_1\beta_2\beta_1)^2\beta_3` of Eq. (12)
  (proved in `ellipticPrintedMat_not_braid_rel3`). Evaluating the paper's braid words
  `ellipticBraidWords` on `ellipticQuotientBasis k` yields the repaired unimodular $6$-tuple
  `ellipticRadonMat k` with product `I` and full invariance under Eq. (12).
-/

@[expose] public section

namespace Papers.arxiv_2308_02379

open PaperLib.GroupTheory.Braid.HurwitzAction
open TauCeti (BraidGroup)
open TauCeti.BraidGroup

/-! ### 1. Seed Rank-One Local System and 2-Dimensional Radon Stalk -/

section SeedTupleAndBasis

/-- Constant $4$-tuple `(-1, -1, -1, -1)` in `(k ≃ₗ[k] k)ᵐᵒᵖ` for the rank-one local system on
$\mathbb{P}^2 \setminus C$ having local monodromy $-1 \in k^\times$ along each of the four lines
(`arXiv:2308.02379v1`, Section 5, lines 1543--1550). -/
def ellipticSeedTuple (k : Type*) [Field k] : Fin 4 → (k ≃ₗ[k] k)ᵐᵒᵖ := fun _ ↦
  MulOpposite.op
    { toFun := fun x ↦ x * (-1)
      map_add' := fun x y ↦ add_mul x y (-1)
      map_smul' := fun c x ↦ by simp [smul_eq_mul]
      invFun := fun x ↦ x * (-1)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }

/-- Definitional formula for `ellipticSeedTuple`. -/
theorem ellipticSeedTuple_def (k : Type*) [Field k] (i : Fin 4) :
    ellipticSeedTuple k i =
      MulOpposite.op
        { toFun := fun x ↦ x * (-1)
          map_add' := fun x y ↦ add_mul x y (-1)
          map_smul' := fun c x ↦ by simp [smul_eq_mul]
          invFun := fun x ↦ x * (-1)
          left_inv := fun x ↦ by simp
          right_inv := fun x ↦ by simp } := rfl

@[simp]
theorem rightAct_ellipticSeedTuple (k : Type*) [Field k] (i : Fin 4) (x : k) :
    rightAct (ellipticSeedTuple k i) x = -x := by
  change x * (-1) = -x
  ring

@[simp]
theorem rightAct_ellipticSeedTuple_inv (k : Type*) [Field k] (i : Fin 4) (x : k) :
    rightAct (ellipticSeedTuple k i)⁻¹ x = -x := by
  change x * (-1) = -x
  ring

/-- The ordered monodromy product of `ellipticSeedTuple k` is `1` since `(-1)^4 = 1`. -/
theorem monodromyProd_ellipticSeedTuple (k : Type*) [Field k] :
    monodromyProd (ellipticSeedTuple k) = 1 := by
  apply MulOpposite.unop_injective
  refine LinearEquiv.ext fun x ↦ ?_
  simp only [monodromyProd_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, MulOpposite.unop_mul, MulOpposite.unop_one,
    LinearEquiv.mul_eq_trans, LinearEquiv.trans_apply]
  change x * (-1) * (-1) * (-1) * (-1) = x
  ring

/-- Over a field `k`, `ellipticSeedTuple k` is an irreducible (`IsSimpleTuple`) rank-one tuple. -/
theorem isSimpleTuple_ellipticSeedTuple (k : Type*) [Field k] :
    IsSimpleTuple (ellipticSeedTuple k) := by
  refine ⟨inferInstance, fun W _ ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hbot
    intro x
    have hx : (x * w⁻¹) • w ∈ W := W.smul_mem (x * w⁻¹) hwW
    rwa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one] at hx

/-- When `NeZero (2 : k)`, each entry of `ellipticSeedTuple k` has trivial fixed subspace `⊥`. -/
theorem fixedSubmodule_ellipticSeedTuple_eq_bot (k : Type*) [Field k] [NeZero (2 : k)]
    (i : Fin 4) :
    fixedSubmodule (ellipticSeedTuple k i) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [mem_fixedSubmodule, rightAct_ellipticSeedTuple] at hx
  have h2x : (2 : k) * x = 0 := by linear_combination -hx
  exact (mul_eq_zero.mp h2x).resolve_left (NeZero.ne (2 : k))

private lemma ellipticSeedTuple_zero_ne_one (k : Type*) [Field k] [NeZero (2 : k)] :
    ellipticSeedTuple k 0 ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : (k ≃ₗ[k] k)ᵐᵒᵖ ↦ rightAct g 1) h
  simp only [rightAct_ellipticSeedTuple, rightAct_one] at h1
  have h2 : (2 : k) = 0 := by linear_combination -h1
  exact NeZero.ne (2 : k) h2

/-- When `NeZero (2 : k)`, the Radon transform stalk `ParabolicQuotient (ellipticSeedTuple k)` has
`k`-dimension `2`. -/
theorem finrank_parabolicQuotient_ellipticSeedTuple (k : Type*) [Field k] [NeZero (2 : k)] :
    Module.finrank k (ParabolicQuotient (ellipticSeedTuple k)) = 2 := by
  have hstalk := finrank_radonStalk_of_isSimpleTuple
    (isSimpleTuple_ellipticSeedTuple k) (monodromyProd_ellipticSeedTuple k)
    ⟨0, ellipticSeedTuple_zero_ne_one k⟩
  have hsum : ∑ i : Fin 4, Module.finrank k (fixedSubmodule (ellipticSeedTuple k i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [fixedSubmodule_ellipticSeedTuple_eq_bot k i, finrank_bot]
  rw [hsum, Module.finrank_self] at hstalk
  simpa using hstalk

/-- Explicit ambient cocycle basis vectors `e'_0 = (0, 1, 1, 0)` and `e'_1 = (-1, -1, 0, 0)` in
`Fin 4 → k`. -/
def ellipticCocycleVec (k : Type*) [Ring k] : Fin 2 → (Fin 4 → k)
  | 0 => ![0, 1, 1, 0]
  | 1 => ![-1, -1, 0, 0]

/-- Each vector `ellipticCocycleVec k r` lies in `parabolicHSubmodule (ellipticSeedTuple k)`. -/
theorem ellipticCocycleVec_mem_H (k : Type*) [Field k] [NeZero (2 : k)] (r : Fin 2) :
    ellipticCocycleVec k r ∈ parabolicHSubmodule (ellipticSeedTuple k) := by
  rw [mem_parabolicHSubmodule]
  refine ⟨?_, ?_⟩
  · rw [mem_parabolicImageSubmodule]
    intro q
    refine ⟨-(2 : k)⁻¹ * ellipticCocycleVec k r q, ?_⟩
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    change -(2 : k)⁻¹ * ellipticCocycleVec k r q * (-1) - (-(2 : k)⁻¹ * ellipticCocycleVec k r q) =
      ellipticCocycleVec k r q
    have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
    calc
      -(2 : k)⁻¹ * ellipticCocycleVec k r q * (-1) - (-(2 : k)⁻¹ * ellipticCocycleVec k r q) =
          (2 * (2 : k)⁻¹) * ellipticCocycleVec k r q := by ring
      _ = ellipticCocycleVec k r q := by rw [mul_inv_cancel₀ h2, one_mul]
  · fin_cases r <;>
      simp [ellipticCocycleVec, cocycleSum_def, suffixProd_def, Fin.sum_univ_four,
        List.ofFn_succ]

/-- Bundled cocycle vectors in `parabolicHSubmodule (ellipticSeedTuple k)`. -/
def ellipticCocycleSubmoduleVec (k : Type*) [Field k] [NeZero (2 : k)] (r : Fin 2) :
    parabolicHSubmodule (ellipticSeedTuple k) :=
  ⟨ellipticCocycleVec k r, ellipticCocycleVec_mem_H k r⟩

/-- The quotient classes of `ellipticCocycleSubmoduleVec k` are `k`-linearly independent in
`ParabolicQuotient (ellipticSeedTuple k)`. -/
theorem ellipticCocycle_quotient_linearIndependent (k : Type*) [Field k] [NeZero (2 : k)] :
    LinearIndependent k
      (fun r : Fin 2 ↦
        (Submodule.Quotient.mk (ellipticCocycleSubmoduleVec k r) :
          ParabolicQuotient (ellipticSeedTuple k))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum :
      Submodule.Quotient.mk (∑ i : Fin 2, c i • ellipticCocycleSubmoduleVec k i) =
        (0 : ParabolicQuotient (ellipticSeedTuple k)) := by
    rw [Fin.sum_univ_two, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul]
    simpa [Fin.sum_univ_two] using hc
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    mem_parabolicESubmodule] at hsum
  rcases hsum with ⟨w, hw⟩
  have h3 : -w - w = 0 := by
    have h := hw 3
    simp only [rightAct_ellipticSeedTuple, Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ellipticCocycleSubmoduleVec] at h
    simpa [ellipticCocycleVec] using h
  have hw0 : w = 0 := by
    have h2w : (2 : k) * w = 0 := by linear_combination -h3
    exact (mul_eq_zero.mp h2w).resolve_left (NeZero.ne (2 : k))
  have hq : ∀ q : Fin 4, (∑ r : Fin 2, c r • ellipticCocycleVec k r) q = 0 := fun q ↦ by
    have h := hw q
    rw [hw0, rightAct_zero, sub_self] at h
    simpa [Fin.sum_univ_two, ellipticCocycleSubmoduleVec] using h.symm
  have h0 : -c 1 = 0 := by
    have h := hq 0
    simpa [Fin.sum_univ_two, ellipticCocycleVec] using h
  have h2 : c 0 = 0 := by
    have h := hq 2
    simpa [Fin.sum_univ_two, ellipticCocycleVec] using h
  have hc1 : c 1 = 0 := neg_eq_zero.mp h0
  intro r
  fin_cases r <;> assumption

/-- Explicit $2$-element $k$-basis of `ParabolicQuotient (ellipticSeedTuple k)` induced by
$e'_0 = (0, 1, 1, 0)$ and $e'_1 = (-1, -1, 0, 0)$ modulo $E_{\mathbf{g}}$. -/
noncomputable def ellipticQuotientBasis (k : Type*) [Field k] [NeZero (2 : k)] :
    Module.Basis (Fin 2) k (ParabolicQuotient (ellipticSeedTuple k)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (ellipticCocycle_quotient_linearIndependent k)
    (by rw [Fintype.card_fin, finrank_parabolicQuotient_ellipticSeedTuple k])

@[simp]
theorem ellipticQuotientBasis_apply (k : Type*) [Field k] [NeZero (2 : k)] (r : Fin 2) :
    ellipticQuotientBasis k r = Submodule.Quotient.mk (ellipticCocycleSubmoduleVec k r) := by
  rw [ellipticQuotientBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Explicit coordinate formula for `ellipticQuotientBasis k` on any cocycle vector `v`. -/
theorem ellipticQuotientBasis_repr_mk (k : Type*) [Field k] [NeZero (2 : k)]
    (v : parabolicHSubmodule (ellipticSeedTuple k)) :
    (ellipticQuotientBasis k).repr (Submodule.Quotient.mk v) =
      ![v.1 1 - v.1 0, v.1 3 - v.1 0] := by
  have hrepr :
      (ellipticQuotientBasis k).repr (Submodule.Quotient.mk v) =
        Finsupp.equivFunOnFinite.symm ![v.1 1 - v.1 0, v.1 3 - v.1 0] := by
    apply (ellipticQuotientBasis k).repr.symm.injective
    rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ (fun i a ↦ a • ellipticQuotientBasis k i) (fun _ ↦ zero_smul _ _)]
    simp only [ellipticQuotientBasis_apply, Fin.sum_univ_two, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_add, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.coe_sub, mem_parabolicESubmodule]
    refine ⟨-(2 : k)⁻¹ * v.1 3, fun q ↦ ?_⟩
    have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
    have hcoc : cocycleSum (ellipticSeedTuple k) v.1 = 0 := (mem_parabolicHSubmodule.mp v.2).2
    simp only [cocycleSum_def, suffixProd_def, Fin.sum_univ_four, List.ofFn_succ, List.ofFn_zero,
      List.drop, List.prod_cons, List.prod_nil, mul_one, rightAct_mul, rightAct_one,
      rightAct_ellipticSeedTuple] at hcoc
    have hcob : (2 : k)⁻¹ * v.1 3 + (2 : k)⁻¹ * v.1 3 = v.1 3 := by
      rw [← two_mul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    fin_cases q
    · simpa [ellipticCocycleSubmoduleVec, ellipticCocycleVec, rightAct_ellipticSeedTuple] using
        hcob
    · simpa [ellipticCocycleSubmoduleVec, ellipticCocycleVec, rightAct_ellipticSeedTuple] using
        hcob
    · have h2' :
          (2 : k)⁻¹ * v.1 3 + (2 : k)⁻¹ * v.1 3 =
            v.1 2 - ((v.1 1 - v.1 0) * 1 + (v.1 3 - v.1 0) * 0) := by
        rw [hcob]
        linear_combination hcoc
      simpa [ellipticCocycleSubmoduleVec, ellipticCocycleVec, rightAct_ellipticSeedTuple] using
        h2'
    · simpa [ellipticCocycleSubmoduleVec, ellipticCocycleVec, rightAct_ellipticSeedTuple] using
        hcob
  ext c
  rw [hrepr]
  rfl

end SeedTupleAndBasis

/-! ### 2. Braid Monodromy of the Four-Line Arrangement -/

section BraidMonodromy

/-- Formal inverse of a `BraidLetter r`. -/
def invBraidLetter {r : ℕ} : BraidLetter r → BraidLetter r
  | .pos i => .neg i
  | .neg i => .pos i

/-- Formal inverse of a braid word `w : List (BraidLetter r)`. -/
def invBraidWord {r : ℕ} (w : List (BraidLetter r)) : List (BraidLetter r) :=
  w.reverse.map invBraidLetter

/-- Formal conjugation `y⁻¹ ++ x ++ y` of braid words in `List (BraidLetter r)`. -/
def conjBraidWord {r : ℕ} (x y : List (BraidLetter r)) : List (BraidLetter r) :=
  invBraidWord y ++ x ++ y

/-- Evaluating `invBraidWord w` yields `(evalBraidWord w)⁻¹`. -/
theorem evalBraidWord_invBraidWord {r : ℕ} (w : List (BraidLetter r)) :
    evalBraidWord (invBraidWord w) = (evalBraidWord w)⁻¹ := by
  induction w with
  | nil => simp [invBraidWord]
  | cons l ls ih =>
    simp only [invBraidWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      evalBraidWord_append, evalBraidWord_cons, evalBraidWord_nil, mul_one, mul_inv_rev]
    have hl : evalBraidLetter (invBraidLetter l) = (evalBraidLetter l)⁻¹ := by
      cases l <;> simp [invBraidLetter]
    rw [← invBraidWord, ih, hl]

/-- The six Artin braid monodromy words $\omega_1, \ldots, \omega_6$ in $\mathfrak{B}_4$ for the
generic four-line arrangement (`arXiv:2308.02379v1`, Section 5, line 1601). -/
def ellipticBraidWords : Fin 6 → List (BraidLetter 4)
  | 0 => [.pos 0, .pos 0]
  | 1 => conjBraidWord [.pos 1, .pos 1] [.pos 0]
  | 2 => conjBraidWord [.pos 0, .pos 0] [.pos 1, .pos 0]
  | 3 => conjBraidWord [.pos 2, .pos 2] [.pos 0, .pos 1, .pos 0]
  | 4 => conjBraidWord [.pos 1, .pos 1] [.pos 2, .pos 0, .pos 1, .pos 0]
  | 5 =>
    invBraidWord
      (ellipticBraidWords 0 ++ ellipticBraidWords 1 ++ ellipticBraidWords 2 ++
        ellipticBraidWords 3 ++ ellipticBraidWords 4)

/-- Definitional characterization of `ellipticBraidWords`. -/
theorem ellipticBraidWords_def (j : Fin 6) :
    ellipticBraidWords j =
      match j with
      | 0 => [.pos 0, .pos 0]
      | 1 => conjBraidWord [.pos 1, .pos 1] [.pos 0]
      | 2 => conjBraidWord [.pos 0, .pos 0] [.pos 1, .pos 0]
      | 3 => conjBraidWord [.pos 2, .pos 2] [.pos 0, .pos 1, .pos 0]
      | 4 => conjBraidWord [.pos 1, .pos 1] [.pos 2, .pos 0, .pos 1, .pos 0]
      | 5 =>
        invBraidWord
          (ellipticBraidWords 0 ++ ellipticBraidWords 1 ++ ellipticBraidWords 2 ++
            ellipticBraidWords 3 ++ ellipticBraidWords 4) := by
  fin_cases j <;> simp [ellipticBraidWords]

/-- Evaluated braid monodromy $6$-tuple `ellipticBraids : Fin 6 → TauCeti.BraidGroup 4`. -/
def ellipticBraids : Fin 6 → BraidGroup 4 := fun j ↦
  evalBraidWord (ellipticBraidWords j)

/-- Definitional formula for `ellipticBraids`. -/
theorem ellipticBraids_def (j : Fin 6) :
    ellipticBraids j = evalBraidWord (ellipticBraidWords j) := rfl

/-- The ordered product of the six braids in `ellipticBraids` equals `1`. -/
theorem monodromyProd_ellipticBraids : monodromyProd ellipticBraids = 1 := by
  simp only [monodromyProd_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, ellipticBraids_def]
  change
    evalBraidWord (ellipticBraidWords 0) *
        (evalBraidWord (ellipticBraidWords 1) *
          (evalBraidWord (ellipticBraidWords 2) *
            (evalBraidWord (ellipticBraidWords 3) *
              (evalBraidWord (ellipticBraidWords 4) *
                evalBraidWord (ellipticBraidWords 5))))) = 1
  have hw5 :
      evalBraidWord (ellipticBraidWords 5) =
        (evalBraidWord (ellipticBraidWords 0) * evalBraidWord (ellipticBraidWords 1) *
          evalBraidWord (ellipticBraidWords 2) * evalBraidWord (ellipticBraidWords 3) *
          evalBraidWord (ellipticBraidWords 4))⁻¹ := by
    rw [ellipticBraidWords_def 5, evalBraidWord_invBraidWord]
    simp only [evalBraidWord_append]
  rw [hw5, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel]

private lemma hurwitzRightAction_const_word {r : ℕ} {G : Type*} [Group G] (a : G) :
    ∀ w : List (BraidLetter r), hurwitzRightAction (fun _ : Fin r ↦ a) (evalBraidWord w) =
      fun _ ↦ a
  | [] => by simp
  | l :: ls => by
    rw [evalBraidWord_cons, ← hurwitzRightAction_mul]
    have hl : hurwitzRightAction (fun _ : Fin r ↦ a) (evalBraidLetter l) = fun _ ↦ a := by
      cases l with
      | pos i =>
        ext q
        by_cases h1 : q = strand i
        · subst h1; simp
        · by_cases h2 : q = strandSucc i
          · subst h2; simp
          · simp [hurwitzRightAction_sigma_of_ne i _ h1 h2]
      | neg i =>
        ext q
        by_cases h1 : q = strand i
        · subst h1; simp
        · by_cases h2 : q = strandSucc i
          · subst h2; simp
          · rw [evalBraidLetter_neg, hurwitzRightAction_sigma_inv,
              hurwitzGenFun_of_ne i _ h1 h2]
    rw [hl, hurwitzRightAction_const_word a ls]

/-- Every braid in `ellipticBraids` fixes `ellipticSeedTuple k` under `hurwitzRightAction`. -/
theorem hurwitzRightAction_ellipticSeedTuple_braids (k : Type*) [Field k] (j : Fin 6) :
    hurwitzRightAction (ellipticSeedTuple k) (ellipticBraids j) = ellipticSeedTuple k :=
  hurwitzRightAction_const_word _ _

/-- Radon transform monodromy $6$-tuple `ellipticRadonTuple k` on
`ParabolicQuotient (ellipticSeedTuple k)`. -/
def ellipticRadonTuple (k : Type*) [Field k] :
    Fin 6 →
      (ParabolicQuotient (ellipticSeedTuple k) ≃ₗ[k]
        ParabolicQuotient (ellipticSeedTuple k))ᵐᵒᵖ :=
  radonMonodromyTuple (ellipticSeedTuple k) ellipticBraids
    (hurwitzRightAction_ellipticSeedTuple_braids k)

/-- Definitional formula for `ellipticRadonTuple`. -/
theorem ellipticRadonTuple_def (k : Type*) [Field k] :
    ellipticRadonTuple k =
      radonMonodromyTuple (ellipticSeedTuple k) ellipticBraids
        (hurwitzRightAction_ellipticSeedTuple_braids k) := rfl

/-- The ordered monodromy product of `ellipticRadonTuple k` equals `1`. -/
theorem monodromyProd_ellipticRadonTuple (k : Type*) [Field k] :
    monodromyProd (ellipticRadonTuple k) = 1 :=
  monodromyProd_radonMonodromyTuple (ellipticSeedTuple k) ellipticBraids
    (hurwitzRightAction_ellipticSeedTuple_braids k) monodromyProd_ellipticBraids

end BraidMonodromy

/-! ### 3. Proposition 5.1: Matrices, Irreducibility, and Printed Tuple -/

section Proposition51

/-- Exact unimodular $2 \times 2$ matrices representing `ellipticRadonTuple k j` in
`ellipticQuotientBasis k` via row-vector multiplication. -/
def ellipticRadonMat (k : Type*) [Field k] : Fin 6 → Matrix (Fin 2) (Fin 2) k
  | 0 => Matrix.of ![![1, -2], ![0, 1]]
  | 1 => Matrix.of ![![3, -2], ![2, -1]]
  | 2 => Matrix.of ![![1, 0], ![2, 1]]
  | 3 => Matrix.of ![![1, 0], ![2, 1]]
  | 4 => Matrix.of ![![-1, -2], ![2, 3]]
  | 5 => Matrix.of ![![1, -2], ![0, 1]]

/-- Definitional formula for `ellipticRadonMat`. -/
theorem ellipticRadonMat_def (k : Type*) [Field k] (j : Fin 6) :
    ellipticRadonMat k j =
      match j with
      | 0 => Matrix.of ![![1, -2], ![0, 1]]
      | 1 => Matrix.of ![![3, -2], ![2, -1]]
      | 2 => Matrix.of ![![1, 0], ![2, 1]]
      | 3 => Matrix.of ![![1, 0], ![2, 1]]
      | 4 => Matrix.of ![![-1, -2], ![2, 3]]
      | 5 => Matrix.of ![![1, -2], ![0, 1]] := by
  fin_cases j <;> simp [ellipticRadonMat]

/-- Entrywise evaluation of `ellipticRadonMat`. -/
@[simp]
theorem ellipticRadonMat_apply (k : Type*) [Field k] (j : Fin 6) :
    ellipticRadonMat k j =
      match j with
      | 0 => Matrix.of ![![1, -2], ![0, 1]]
      | 1 => Matrix.of ![![3, -2], ![2, -1]]
      | 2 => Matrix.of ![![1, 0], ![2, 1]]
      | 3 => Matrix.of ![![1, 0], ![2, 1]]
      | 4 => Matrix.of ![![-1, -2], ![2, 3]]
      | 5 => Matrix.of ![![1, -2], ![0, 1]] :=
  ellipticRadonMat_def k j

/-- Integer matrix representatives for the repaired Radon monodromy tuple of Proposition 5.1. -/
def ellipticIntMat : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of ![![1, -2], ![0, 1]]
  | 1 => Matrix.of ![![3, -2], ![2, -1]]
  | 2 => Matrix.of ![![1, 0], ![2, 1]]
  | 3 => Matrix.of ![![1, 0], ![2, 1]]
  | 4 => Matrix.of ![![-1, -2], ![2, 3]]
  | 5 => Matrix.of ![![1, -2], ![0, 1]]

/-- Entrywise integer-cast representation of `ellipticRadonMat`. -/
theorem ellipticRadonMat_eq_cast (k : Type*) [Field k] (j : Fin 6) (r c : Fin 2) :
    ellipticRadonMat k j r c = ((ellipticIntMat j r c : ℤ) : k) := by
  fin_cases j <;> fin_cases r <;> fin_cases c <;> simp [ellipticRadonMat, ellipticIntMat]

private lemma ellipticIntMat_prod_eq_one : (List.ofFn ellipticIntMat).prod = 1 := by
  decide

/-- The ordered product of the six matrices in `ellipticRadonMat k` equals `1`. -/
theorem ellipticRadonMat_prod_eq_one (k : Type*) [Field k] :
    (List.ofFn (ellipticRadonMat k)).prod = 1 := by
  have hcast :
      (List.ofFn (ellipticRadonMat k)).prod =
        RingHom.mapMatrix (Int.castRingHom k) (List.ofFn ellipticIntMat).prod := by
    have hfn :
        ellipticRadonMat k = RingHom.mapMatrix (Int.castRingHom k) ∘ ellipticIntMat := by
      ext j r c
      exact ellipticRadonMat_eq_cast k j r c
    rw [hfn, ← List.map_ofFn, ← map_list_prod]
  rw [hcast, ellipticIntMat_prod_eq_one, map_one]

private def ellipticIntCocycleVec : Fin 2 → Fin 4 → ℤ
  | 0 => ![0, 1, 1, 0]
  | 1 => ![-1, -1, 0, 0]

private lemma ellipticCocycleVec_eq_cast (k : Type*) [Field k] (r : Fin 2) (q : Fin 4) :
    ellipticCocycleVec k r q = ((ellipticIntCocycleVec r q : ℤ) : k) := by
  fin_cases r <;> fin_cases q <;> simp [ellipticCocycleVec, ellipticIntCocycleVec]

private def intSignLetterMap : BraidLetter 4 → (Fin 4 → ℤ) → (Fin 4 → ℤ)
  | .pos i, v, q =>
    if q = strand i then v (strandSucc i)
    else if q = strandSucc i then -v (strand i) + 2 * v (strandSucc i)
    else v q
  | .neg i, v, q =>
    if q = strand i then 2 * v (strand i) - v (strandSucc i)
    else if q = strandSucc i then v (strand i)
    else v q

private def intSignWordMap : List (BraidLetter 4) → (Fin 4 → ℤ) → (Fin 4 → ℤ)
  | [], v => v
  | l :: ls, v => intSignWordMap ls (intSignLetterMap l v)

private lemma ambientBraidWordMap_elliptic_comm (k : Type*) [Field k] :
    ∀ (w : List (BraidLetter 4)) (v : Fin 4 → ℤ) (q : Fin 4),
      ambientBraidWordMap (ellipticSeedTuple k) w (fun p ↦ ((v p : ℤ) : k)) q =
        ((intSignWordMap w v q : ℤ) : k)
  | [], _, _ => rfl
  | l :: ls, v, q => by
    simp only [ambientBraidWordMap_cons, LinearMap.comp_apply, intSignWordMap]
    have hconst :
        hurwitzRightAction (ellipticSeedTuple k) (evalBraidLetter l) = ellipticSeedTuple k := by
      have h := hurwitzRightAction_const_word (ellipticSeedTuple k 0) [l]
      rw [evalBraidWord_cons, evalBraidWord_nil, mul_one] at h
      exact h
    have hstep :
        ambientBraidLetterMap (ellipticSeedTuple k) l (fun p ↦ ((v p : ℤ) : k)) =
          fun p ↦ ((intSignLetterMap l v p : ℤ) : k) := by
      ext p
      cases l with
      | pos i =>
        by_cases h1 : p = strand i
        · subst h1
          simp [intSignLetterMap]
        · by_cases h2 : p = strandSucc i
          · subst h2
            simp only [ambientBraidLetterMap_pos, ambientBraidGenMap_strandSucc,
              rightAct_mul, rightAct_ellipticSeedTuple, rightAct_ellipticSeedTuple_inv,
              intSignLetterMap, h1, ↓reduceIte]
            push_cast
            ring
          · simp [ambientBraidGenMap_of_ne _ _ _ h1 h2, intSignLetterMap, h1, h2]
      | neg i =>
        by_cases h1 : p = strand i
        · subst h1
          simp only [ambientBraidLetterMap_neg, ambientBraidGenInvMap_strand,
            rightAct_ellipticSeedTuple, rightAct_ellipticSeedTuple_inv,
            intSignLetterMap, ↓reduceIte]
          push_cast
          ring
        · by_cases h2 : p = strandSucc i
          · subst h2
            simp [intSignLetterMap, h1]
          · simp [ambientBraidGenInvMap_of_ne _ _ _ h1 h2, intSignLetterMap, h1, h2]
    rw [hconst, hstep, ambientBraidWordMap_elliptic_comm k ls _ q]

private lemma ellipticRadonMat_int_spec (j : Fin 6) (r c : Fin 2) :
    let v' := intSignWordMap (ellipticBraidWords j) (ellipticIntCocycleVec r)
    (![v' 1 - v' 0, v' 3 - v' 0] : Fin 2 → ℤ) c = ellipticIntMat j r c := by
  have hstrand : ∀ i : Fin 3, strand (n := 4) i = ⟨i.1, by omega⟩ := fun i ↦ by
    ext; exact val_strand (n := 4) i
  have hstrandSucc : ∀ i : Fin 3, strandSucc (n := 4) i = ⟨i.1 + 1, by omega⟩ := fun i ↦ by
    ext; exact val_strandSucc (n := 4) i
  fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [intSignWordMap, intSignLetterMap, ellipticBraidWords, conjBraidWord,
      invBraidWord, invBraidLetter, ellipticIntCocycleVec, ellipticIntMat,
      hstrand, hstrandSucc]

/-- **Proposition 5.1 (`\label{prop4}`, row-vector matrix form)**: in `ellipticQuotientBasis k`,
the right monodromy action of `ellipticRadonTuple k j` is given by row-vector multiplication by
`ellipticRadonMat k j`. -/
theorem ellipticRadonTuple_matrix (k : Type*) [Field k] [NeZero (2 : k)]
    (j : Fin 6) (x : ParabolicQuotient (ellipticSeedTuple k)) :
    (ellipticQuotientBasis k).repr (rightAct (ellipticRadonTuple k j) x) =
      Matrix.vecMul ((ellipticQuotientBasis k).repr x) (ellipticRadonMat k j) := by
  let b := ellipticQuotientBasis k
  have hx : x = ∑ r : Fin 2, b.repr x r • b r := (b.sum_repr x).symm
  conv_lhs =>
    rw [hx, ← rightActLinear_apply, map_sum, map_sum]
    simp only [map_smul, rightActLinear_apply]
  ext c
  change
    (Finsupp.applyAddHom c)
        (∑ r : Fin 2,
          b.repr x r • (ellipticQuotientBasis k).repr (rightAct (ellipticRadonTuple k j) (b r))) =
      Matrix.vecMul ((ellipticQuotientBasis k).repr x) (ellipticRadonMat k j) c
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [ellipticQuotientBasis_apply, ellipticRadonTuple,
    radonMonodromyTuple_apply_mk_of_word _ _ _ j (ellipticBraidWords j) (ellipticBraids_def j),
    ellipticQuotientBasis_repr_mk]
  have hvec :
      ambientBraidWordMap (ellipticSeedTuple k) (ellipticBraidWords j)
          (ellipticCocycleSubmoduleVec k r).1 =
        fun q ↦
          ((intSignWordMap (ellipticBraidWords j) (ellipticIntCocycleVec r) q : ℤ) : k) := by
    ext q
    have h0 : (ellipticCocycleSubmoduleVec k r).1 =
        fun p ↦ ((ellipticIntCocycleVec r p : ℤ) : k) := by
      ext p
      exact ellipticCocycleVec_eq_cast k r p
    rw [h0, ambientBraidWordMap_elliptic_comm]
  rw [ellipticRadonMat_eq_cast k j r c]
  have hspec := congrArg (Int.cast (R := k)) (ellipticRadonMat_int_spec j r c)
  rw [← hspec]
  fin_cases c <;> simp [hvec]

/-- **Proposition 5.1 (`\label{prop4}`, `LinearMap.toMatrix` form)**: in `ellipticQuotientBasis k`,
the linear endomorphism `(ellipticRadonTuple k j).unop.toLinearMap` has matrix
`Matrix.transpose (ellipticRadonMat k j)`. -/
theorem ellipticRadonTuple_toMatrix (k : Type*) [Field k] [NeZero (2 : k)] (j : Fin 6) :
    LinearMap.toMatrix (ellipticQuotientBasis k) (ellipticQuotientBasis k)
        (ellipticRadonTuple k j).unop.toLinearMap =
      Matrix.transpose (ellipticRadonMat k j) := by
  ext r c
  rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, ← rightAct_def,
    ellipticRadonTuple_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Module.Basis.repr_self]
  fin_cases c <;> fin_cases r <;> simp [Matrix.transpose_apply]

/-- **Proposition 5.1 (`\label{prop4}`, irreducibility)**: when `NeZero (2 : k)`, the Radon
monodromy $6$-tuple `ellipticRadonTuple k` acts irreducibly (`IsSimpleTuple`) on the
$2$-dimensional stalk `ParabolicQuotient (ellipticSeedTuple k)`. -/
theorem isSimpleTuple_ellipticRadonTuple (k : Type*) [Field k] [NeZero (2 : k)] :
    IsSimpleTuple (ellipticRadonTuple k) := by
  let b := ellipticQuotientBasis k
  have hdim : Module.finrank k (ParabolicQuotient (ellipticSeedTuple k)) = 2 :=
    finrank_parabolicQuotient_ellipticSeedTuple k
  have hnt : Nontrivial (ParabolicQuotient (ellipticSeedTuple k)) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank k _)
  refine ⟨hnt, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hbot
    have step0 : ∀ v : ParabolicQuotient (ellipticSeedTuple k), v ∈ W →
        (-2 * b.repr v 0) • b 1 ∈ W := by
      intro v hv
      have hdiff : rightAct (ellipticRadonTuple k 0) v - v ∈ W := W.sub_mem (hW 0 v hv) hv
      have heq : rightAct (ellipticRadonTuple k 0) v - v = (-2 * b.repr v 0) • b 1 := by
        apply b.repr.injective
        ext d
        simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
          Pi.smul_apply, Module.Basis.repr_self]
        dsimp only [b]
        rw [ellipticRadonTuple_matrix]
        fin_cases d <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat]
        ring
      rwa [heq] at hdiff
    have step2 : ∀ v : ParabolicQuotient (ellipticSeedTuple k), v ∈ W →
        (2 * b.repr v 1) • b 0 ∈ W := by
      intro v hv
      have hdiff : rightAct (ellipticRadonTuple k 2) v - v ∈ W := W.sub_mem (hW 2 v hv) hv
      have heq : rightAct (ellipticRadonTuple k 2) v - v = (2 * b.repr v 1) • b 0 := by
        apply b.repr.injective
        ext d
        simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
          Pi.smul_apply, Module.Basis.repr_self]
        dsimp only [b]
        rw [ellipticRadonTuple_matrix]
        fin_cases d <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat]
        ring
      rwa [heq] at hdiff
    have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
    have hb01 : b 0 ∈ W ∧ b 1 ∈ W := by
      by_cases ha0 : b.repr w 0 ≠ 0
      · have hc0 : -2 * b.repr w 0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) ha0
        have hb1 : b 1 ∈ W := by
          have h := W.smul_mem (-2 * b.repr w 0)⁻¹ (step0 w hwW)
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h
        have hb0 : b 0 ∈ W := by
          have hs := step2 (b 1) hb1
          simp only [Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at hs
          have h := W.smul_mem (2 : k)⁻¹ hs
          rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h
        exact ⟨hb0, hb1⟩
      · push Not at ha0
        have ha1 : b.repr w 1 ≠ 0 := by
          intro h1
          apply hw0
          apply b.repr.injective
          ext d
          fin_cases d <;> simp [ha0, h1]
        have hc1 : 2 * b.repr w 1 ≠ 0 := mul_ne_zero h2 ha1
        have hb0 : b 0 ∈ W := by
          have h := W.smul_mem (2 * b.repr w 1)⁻¹ (step2 w hwW)
          rwa [smul_smul, inv_mul_cancel₀ hc1, one_smul] at h
        have hb1 : b 1 ∈ W := by
          have hs := step0 (b 0) hb0
          simp only [Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at hs
          have h := W.smul_mem (-2 : k)⁻¹ hs
          rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr h2), one_smul] at h
        exact ⟨hb0, hb1⟩
    intro x
    rw [← b.sum_repr x, Fin.sum_univ_two]
    exact W.add_mem (W.smul_mem _ hb01.1) (W.smul_mem _ hb01.2)

/-- The $6$-tuple of $2 \times 2$ matrices printed in Proposition 5.1 (`\label{prop4}`,
`arXiv:2308.02379v1`, lines 1565--1589). -/
def ellipticPrintedMat (k : Type*) [Field k] : Fin 6 → Matrix (Fin 2) (Fin 2) k
  | 0 => Matrix.of ![![1, -2], ![0, 1]]
  | 1 => Matrix.of ![![1, 0], ![-2, 1]]
  | 2 => Matrix.of ![![-1, -2], ![2, 3]]
  | 3 => Matrix.of ![![-1, -2], ![2, 3]]
  | 4 => Matrix.of ![![-3, -8], ![2, 5]]
  | 5 => Matrix.of ![![1, -2], ![0, 1]]

/-- Definitional formula for `ellipticPrintedMat`. -/
theorem ellipticPrintedMat_def (k : Type*) [Field k] (j : Fin 6) :
    ellipticPrintedMat k j =
      match j with
      | 0 => Matrix.of ![![1, -2], ![0, 1]]
      | 1 => Matrix.of ![![1, 0], ![-2, 1]]
      | 2 => Matrix.of ![![-1, -2], ![2, 3]]
      | 3 => Matrix.of ![![-1, -2], ![2, 3]]
      | 4 => Matrix.of ![![-3, -8], ![2, 5]]
      | 5 => Matrix.of ![![1, -2], ![0, 1]] := by
  fin_cases j <;> simp [ellipticPrintedMat]

/-- Entrywise evaluation of `ellipticPrintedMat`. -/
@[simp]
theorem ellipticPrintedMat_apply (k : Type*) [Field k] (j : Fin 6) :
    ellipticPrintedMat k j =
      match j with
      | 0 => Matrix.of ![![1, -2], ![0, 1]]
      | 1 => Matrix.of ![![1, 0], ![-2, 1]]
      | 2 => Matrix.of ![![-1, -2], ![2, 3]]
      | 3 => Matrix.of ![![-1, -2], ![2, 3]]
      | 4 => Matrix.of ![![-3, -8], ![2, 5]]
      | 5 => Matrix.of ![![1, -2], ![0, 1]] :=
  ellipticPrintedMat_def k j

/-- Integer matrix representatives for the printed $6$-tuple of Proposition 5.1. -/
def ellipticPrintedIntMat : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of ![![1, -2], ![0, 1]]
  | 1 => Matrix.of ![![1, 0], ![-2, 1]]
  | 2 => Matrix.of ![![-1, -2], ![2, 3]]
  | 3 => Matrix.of ![![-1, -2], ![2, 3]]
  | 4 => Matrix.of ![![-3, -8], ![2, 5]]
  | 5 => Matrix.of ![![1, -2], ![0, 1]]

/-- Entrywise integer-cast representation of `ellipticPrintedMat`. -/
theorem ellipticPrintedMat_eq_cast (k : Type*) [Field k] (j : Fin 6) (r c : Fin 2) :
    ellipticPrintedMat k j r c = ((ellipticPrintedIntMat j r c : ℤ) : k) := by
  fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [ellipticPrintedMat, ellipticPrintedIntMat]

private lemma ellipticPrintedIntMat_prod_eq :
    (List.ofFn ellipticPrintedIntMat).prod = Matrix.of ![![9, 16], ![-4, -7]] := by
  decide

/-- The ordered product of the six matrices in `ellipticPrintedMat k` equals
`Matrix.of ![![9, 16], ![-4, -7]]`. -/
theorem ellipticPrintedMat_prod_eq (k : Type*) [Field k] :
    (List.ofFn (ellipticPrintedMat k)).prod = Matrix.of ![![(9 : k), 16], ![-4, -7]] := by
  have hcast :
      (List.ofFn (ellipticPrintedMat k)).prod =
        RingHom.mapMatrix (Int.castRingHom k) (List.ofFn ellipticPrintedIntMat).prod := by
    have hfn :
        ellipticPrintedMat k =
          RingHom.mapMatrix (Int.castRingHom k) ∘ ellipticPrintedIntMat := by
      ext j r c
      exact ellipticPrintedMat_eq_cast k j r c
    rw [hfn, ← List.map_ofFn, ← map_list_prod]
  rw [hcast, ellipticPrintedIntMat_prod_eq]
  ext r c
  fin_cases r <;> fin_cases c <;> simp

/-- **Erratum counterexample (monodromy product)**: when `NeZero (2 : k)`, the printed $6$-tuple
`ellipticPrintedMat k` of Proposition 5.1 does not satisfy
`(List.ofFn (ellipticPrintedMat k)).prod = 1`, since its `(1, 0)` entry is `-4 ≠ 0`. -/
theorem ellipticPrintedMat_prod_ne_one (k : Type*) [Field k] [NeZero (2 : k)] :
    (List.ofFn (ellipticPrintedMat k)).prod ≠ 1 := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 0) h
  rw [ellipticPrintedMat_prod_eq] at h10
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.one_apply_ne
    (show (1 : Fin 2) ≠ 0 by decide)] at h10
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have h4 : (-4 : k) ≠ 0 := by
    rw [show (-4 : k) = -(2 * 2) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h2 h2)
  exact h4 h10

end Proposition51


end Papers.arxiv_2308_02379

end
