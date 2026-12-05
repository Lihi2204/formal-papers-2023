module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Poisson-like cohomologies associated with some Lie superalgebras",
   arXiv:2306.17409 (v1), https://arxiv.org/abs/2306.17409v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.ChevalleyEilenbergAlgebra
public import PaperLib.Algebra.LieSuperalgebra.ExteriorPairing
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2306_17409.CoboundaryCohomology
public import Papers.arxiv_2306_17409.DifferentialFormCohomology
public import Papers.arxiv_2306_17409.DualLieFormExamples
public import Papers.arxiv_2306_17409.TypeOneCohomology
public import Papers.arxiv_2306_17409.TypeOneLieAlgebra

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Dual Poisson-Like Coboundary Operator and Type [1] Dual Cohomology

This module formalizes the general dual Poisson-like coboundary operator `δ_π` on exterior forms
and Example 4.1 in Section 4 of Kentaro Mikami, Tadayoshi Mizutani, and
Hajime Sato, *Poisson-like cohomologies associated with some Lie superalgebras*
(`arXiv:2306.17409v1`), under standard Lean axioms:

1. **General dual coboundary operator `dualCoboundaryOp`**: for any Lie `R`-algebra `𝔪` with
   finite ordered basis `b` and multivector `π : ExteriorAlgebra R 𝔪`, defines
   `dualCoboundaryOp b π` as
   `ExteriorAlgebra.dualOp b (coboundaryOp (ExteriorAlgebra.schoutenBracket R 𝔪) π)`, proves
   the defining pairing relation `⟨δ_π Ω, U⟩ = ⟨Ω, d_π U⟩` (`\eqref{eqn:Couple}`), basis expansion,
   basis invariance, vanishing on `1` and on `⋀^0 𝔪* ⊔ ⋀^1 𝔪*`, degree `-1` shift
   `⋀^(p + 1) 𝔪* → ⋀^p 𝔪*`, and `δ_π ∘ₗ δ_π = 0` (`IsCoboundaryOp` of degree `-1`).
2. **4-dimensional ordered exterior basis & pairing infrastructure**: provides reusable
   `mkDualIntGradingBasis`, ordered `Fin 4` embeddings `fin4Emb0`..`4`, and 4-dimensional
   contraction/expansion formulas for `dualCoboundaryOp` on `2`-, `3`-, and `4`-forms.
3. **Example 4.1 (Type [1] dual complex, repaired `δ(z_{12})`, Betti table, and double complex)**:
   computes `d` and `δ_π` on all exterior degrees `0..4` of `TypeOneLieAlgebra*`, proves the
   repaired identity `δ_π(z_{12}) = -c_3 z_3 + c_2 z_4` together with a concrete counterexample
   refuting the printed `+ c_4 z_4` misprint, establishes the dimension/image-rank/Betti table
   `(1, 4, 6, 4, 1)`, `(0, 0, r, r, 0)`, `(1, 4 - r, 2(3 - r), 4 - r, 1)`, and proves the
   double-complex commutation identities `δ_π ∘ₗ d = 0` and `d ∘ₗ δ_π = 0`.

## Main declarations

- `Papers.arxiv_2306_17409.dualCoboundaryOp`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_pairing`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_apply_basis`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_one`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_eq_zero_of_degree_le_one`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_mem_exteriorPower`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_comp_self`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_isCoboundaryOp`.
- `Papers.arxiv_2306_17409.typeOneZ`, `Papers.arxiv_2306_17409.typeOneDualExtBasis0`..`4`,
  `Papers.arxiv_2306_17409.diff_typeOneZ`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_typeOnePoisson_on_basis1`..`3`,
  `Papers.arxiv_2306_17409.typeOne_dual_z12_erratum_counterexample`,
  `Papers.arxiv_2306_17409.typeOne_dual_table`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_comp_diff_typeOnePoisson`,
  `Papers.arxiv_2306_17409.diff_comp_dualCoboundaryOp_typeOnePoisson`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  - Section 4,  (`lines 1510–1518, 1553–1555, 1747–1753`):
    `dualCoboundaryOp`, `dualCoboundaryOp_pairing`, `dualCoboundaryOp_apply_basis`,
    `dualCoboundaryOp_one`, `dualCoboundaryOp_eq_zero_of_degree_le_one`,
    `dualCoboundaryOp_mem_exteriorPower`, `dualCoboundaryOp_comp_self`,
    `dualCoboundaryOp_isCoboundaryOp`.
  - Section 4, Example 4.1 (`lines 1497–1609`): `typeOneZ`, `typeOneDualExtBasis0`..`4`,
    `diff_typeOneZ`, `dualCoboundaryOp_typeOnePoisson_on_basis1`..`3`,
    `typeOne_dual_z12_erratum_counterexample`, `typeOne_dual_table`,
    `dualCoboundaryOp_comp_diff_typeOnePoisson`, `diff_comp_dualCoboundaryOp_typeOnePoisson`.

## Formalization Notes

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`, Section 4,
  Example 4.1, line 1562): the paper prints `\delta(z_1 \wedge z_2) = -c_3 z_3 + c_4 z_4`, whereas
  `d_\pi(y_4) = c_4 y_1 \wedge y_3 + c_2 y_1 \wedge y_2` implies
  `\delta(z_1 \wedge z_2) = -c_3 z_3 + c_2 z_4` (required also for
  `rank(\delta|_{\Lambda^2}) = r` with `r = rank [[c_2, c_3], [c_4, 0]]` on line 1581). Refuted
  at `(c_1, c_2, c_3, c_4) = (0, 1, 0, 0)` in `typeOne_dual_z12_erratum_counterexample` and
  proved in repaired form in `dualCoboundaryOp_typeOnePoisson_on_basis2`.
-/

public section

open scoped DirectSum ExteriorAlgebra Matrix

namespace Papers.arxiv_2306_17409

/-! ### 1. General dual Poisson-like coboundary operator `dualCoboundaryOp` -/

section GeneralDualCoboundary

variable {R 𝔪 ι : Type*} [CommRing R] [LieRing 𝔪] [LieAlgebra R 𝔪]

/-- The dual Poisson-like coboundary operator `δ_π : ⋀• 𝔪* →ₗ[R] ⋀• 𝔪*` associated to a
multivector `π : ExteriorAlgebra R 𝔪` over a finite ordered basis `b`, defined by adjunction
`⟨δ_π Ω, U⟩ = ⟨Ω, d_π U⟩` (`\eqref{eqn:Couple}`). -/
noncomputable def dualCoboundaryOp [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (π : ExteriorAlgebra R 𝔪) :
    ExteriorAlgebra R (Module.Dual R 𝔪) →ₗ[R] ExteriorAlgebra R (Module.Dual R 𝔪) :=
  ExteriorAlgebra.dualOp b (coboundaryOp (ExteriorAlgebra.schoutenBracket R 𝔪) π)

theorem dualCoboundaryOp_def [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (π : ExteriorAlgebra R 𝔪) :
    dualCoboundaryOp b π =
      ExteriorAlgebra.dualOp b (coboundaryOp (ExteriorAlgebra.schoutenBracket R 𝔪) π) := by
  rfl

/-- Defining pairing identity `⟨δ_π Ω, U⟩ = ⟨Ω, d_π U⟩` (`\eqref{eqn:Couple}`). -/
@[simp, grind =]
theorem dualCoboundaryOp_pairing [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (π : ExteriorAlgebra R 𝔪) (Ω : ExteriorAlgebra R (Module.Dual R 𝔪))
    (U : ExteriorAlgebra R 𝔪) :
    ExteriorAlgebra.exteriorPairing R 𝔪 (dualCoboundaryOp b π Ω) U =
      ExteriorAlgebra.exteriorPairing R 𝔪 Ω
        (coboundaryOp (ExteriorAlgebra.schoutenBracket R 𝔪) π U) :=
  ExteriorAlgebra.dualOp_pairing b _ Ω U

/-- Explicit basis expansion `δ_π Ω = ∑ s, ⟨Ω, d_π (b.ExteriorAlgebra s)⟩ • Dual s`. -/
theorem dualCoboundaryOp_apply_basis [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (π : ExteriorAlgebra R 𝔪) (Ω : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    dualCoboundaryOp b π Ω = ∑ s : Finset ι,
      ExteriorAlgebra.exteriorPairing R 𝔪 Ω
          (coboundaryOp (ExteriorAlgebra.schoutenBracket R 𝔪) π (b.ExteriorAlgebra s)) •
        b.dualBasis.ExteriorAlgebra s :=
  ExteriorAlgebra.dualOp_apply b _ Ω

/-- Basis invariance of `dualCoboundaryOp`: any two finite totally ordered bases of `𝔪` induce
the same dual coboundary operator. -/
theorem dualCoboundaryOp_eq {ι₂ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype ι₂] [LinearOrder ι₂] (b₁ : Module.Basis ι R 𝔪) (b₂ : Module.Basis ι₂ R 𝔪)
    (π : ExteriorAlgebra R 𝔪) :
    dualCoboundaryOp b₁ π = dualCoboundaryOp b₂ π :=
  (ExteriorAlgebra.dualOp_unique b₁ _ (dualCoboundaryOp b₂ π) fun Ω U ↦
    dualCoboundaryOp_pairing b₂ π Ω U).symm

private lemma list_prod_map_ι_mem {W : Type*} [AddCommGroup W] [Module R W] :
    ∀ (l : List W), (l.map (ExteriorAlgebra.ι R)).prod ∈ ⋀[R]^l.length W
  | [] => by simp
  | w :: ws => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower w (list_prod_map_ι_mem ws)

private lemma basis_exteriorAlgebra_mem [LinearOrder ι] (b : Module.Basis ι R 𝔪) (s : Finset ι) :
    b.ExteriorAlgebra s ∈ ⋀[R]^s.card 𝔪 := by
  rw [b.exteriorAlgebra_eq_prod_map_sort]
  have hmem := list_prod_map_ι_mem (R := R) ((s.sort (· ≤ ·)).map b)
  rwa [List.length_map, s.length_sort (· ≤ ·)] at hmem

private lemma schoutenBracket_one_ιMulti :
    ∀ (k : ℕ) (v : Fin k → 𝔪),
      ExteriorAlgebra.schoutenBracket R 𝔪 (1 : ExteriorAlgebra R 𝔪)
        (ExteriorAlgebra.ιMulti R k v) = 0
  | 0, v => by
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    exact ExteriorAlgebra.schoutenBracket_algebraMap_algebraMap R 𝔪 1 1
  | k + 1, v => by
    have hG := ExteriorAlgebra.isGerstenhaberAlgebra_schoutenBracket R 𝔪
    have h1 : (1 : ExteriorAlgebra R 𝔪) ∈ TauCeti.ExteriorAlgebra.integerGrading R 𝔪 0 :=
      SetLike.one_mem_graded _
    have hv0 : ExteriorAlgebra.ι R (v 0) ∈ TauCeti.ExteriorAlgebra.integerGrading R 𝔪 1 :=
      TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (v 0)
    have h10 : ExteriorAlgebra.schoutenBracket R 𝔪 (1 : ExteriorAlgebra R 𝔪)
        (ExteriorAlgebra.ι R (v 0)) = 0 := by
      rw [← map_one (algebraMap R (ExteriorAlgebra R 𝔪))]
      exact ExteriorAlgebra.schoutenBracket_algebraMap_ι R 𝔪 1 (v 0)
    rw [ExteriorAlgebra.ιMulti_succ_apply,
      hG.leibniz_right (ExteriorAlgebra.ιMulti R k (Matrix.vecTail v)) h1 hv0,
      h10, zero_mul, zero_add, schoutenBracket_one_ιMulti k (Matrix.vecTail v), mul_zero, smul_zero]

private lemma schoutenBracket_one_of_mem_exteriorPower (k : ℕ) {x : ExteriorAlgebra R 𝔪}
    (hx : x ∈ ⋀[R]^k 𝔪) :
    ExteriorAlgebra.schoutenBracket R 𝔪 (1 : ExteriorAlgebra R 𝔪) x = 0 := by
  rw [← _root_.exteriorPower.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨v, rfl⟩ := hy; exact schoutenBracket_one_ιMulti k v
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul r y _ hy => rw [map_smul, hy, smul_zero]

private lemma schoutenBracket_one_left (U : ExteriorAlgebra R 𝔪) :
    ExteriorAlgebra.schoutenBracket R 𝔪 (1 : ExteriorAlgebra R 𝔪) U = 0 := by
  induction U using DirectSum.Decomposition.inductionOn
    (TauCeti.ExteriorAlgebra.integerGrading R 𝔪) with
  | zero => simp
  | @homogeneous p u =>
    let x : ExteriorAlgebra R 𝔪 := u
    have hx : x ∈ TauCeti.ExteriorAlgebra.integerGrading R 𝔪 p := u.2
    rcases lt_or_ge p 0 with hp | hp
    · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hp, Submodule.mem_bot] at hx
      change ExteriorAlgebra.schoutenBracket R 𝔪 1 x = 0
      rw [hx, map_zero]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hp
      rw [hk, TauCeti.ExteriorAlgebra.integerGrading_natCast] at hx
      exact schoutenBracket_one_of_mem_exteriorPower k hx
  | add u₁ u₂ hu₁ hu₂ =>
    rw [map_add, hu₁, hu₂, add_zero]

private lemma schoutenBracket_right_one (π : ExteriorAlgebra R 𝔪) :
    ExteriorAlgebra.schoutenBracket R 𝔪 π (1 : ExteriorAlgebra R 𝔪) = 0 := by
  have hG := ExteriorAlgebra.isGerstenhaberAlgebra_schoutenBracket R 𝔪
  have h1 : (1 : ExteriorAlgebra R 𝔪) ∈ TauCeti.ExteriorAlgebra.integerGrading R 𝔪 0 :=
    SetLike.one_mem_graded _
  induction π using DirectSum.Decomposition.inductionOn
    (TauCeti.ExteriorAlgebra.integerGrading R 𝔪) with
  | zero => simp
  | @homogeneous p u =>
    have hs := hG.skew h1 u.2
    rw [hs, schoutenBracket_one_left, smul_zero, neg_zero]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply, hu₁, hu₂, add_zero]

private lemma schoutenBracket_zero_mem_left {x : ExteriorAlgebra R 𝔪} (hx : x ∈ ⋀[R]^0 𝔪)
    (U : ExteriorAlgebra R 𝔪) :
    ExteriorAlgebra.schoutenBracket R 𝔪 x U = 0 := by
  rw [← _root_.exteriorPower.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    exact schoutenBracket_one_left U
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy]

private lemma exteriorPairing_zeroForm_coboundaryOp_basis [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) {Ω : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hΩ : Ω ∈ ⋀[R]^0 (Module.Dual R 𝔪)) (π : ExteriorAlgebra R 𝔪) (s : Finset ι) :
    ExteriorAlgebra.exteriorPairing R 𝔪 Ω
      (coboundaryOp (ExteriorAlgebra.schoutenBracket R 𝔪) π (b.ExteriorAlgebra s)) = 0 := by
  induction π using DirectSum.Decomposition.inductionOn
    (TauCeti.ExteriorAlgebra.integerGrading R 𝔪) with
  | zero => simp
  | @homogeneous p u =>
    let x : ExteriorAlgebra R 𝔪 := u
    have hx : x ∈ TauCeti.ExteriorAlgebra.integerGrading R 𝔪 p := u.2
    rcases lt_or_ge p 0 with hp | hp
    · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hp, Submodule.mem_bot] at hx
      change ExteriorAlgebra.exteriorPairing R 𝔪 Ω
        (coboundaryOp (ExteriorAlgebra.schoutenBracket R 𝔪) x (b.ExteriorAlgebra s)) = 0
      rw [hx, coboundaryOp_apply, map_zero, LinearMap.zero_apply, map_zero]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hp
      cases k with
      | zero =>
        rw [hk, TauCeti.ExteriorAlgebra.integerGrading_natCast] at hx
        change ExteriorAlgebra.exteriorPairing R 𝔪 Ω
          (coboundaryOp (ExteriorAlgebra.schoutenBracket R 𝔪) x (b.ExteriorAlgebra s)) = 0
        rw [coboundaryOp_apply, schoutenBracket_zero_mem_left hx, map_zero]
      | succ m =>
        rw [hk, TauCeti.ExteriorAlgebra.integerGrading_natCast] at hx
        by_cases hs : s = ∅
        · subst hs
          have hb0 : b.ExteriorAlgebra ∅ = (1 : ExteriorAlgebra R 𝔪) := by
            rw [b.exteriorAlgebra_eq_prod_map_sort]; simp
          rw [coboundaryOp_apply, hb0, schoutenBracket_right_one, map_zero]
        · have hscard : 1 ≤ s.card :=
            Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
          have hd := multivector_coboundaryOp_mem (by omega : 0 < m + 1) hx
            (basis_exteriorAlgebra_mem b s)
          exact ExteriorAlgebra.exteriorPairing_eq_zero_of_mem_exteriorPower_ne
            (by omega : 0 ≠ s.card + (m + 1) - 1) hΩ hd
  | add u₁ u₂ hu₁ hu₂ =>
    rw [coboundaryOp_apply, map_add, LinearMap.add_apply, map_add,
      ← coboundaryOp_apply, ← coboundaryOp_apply, hu₁, hu₂, add_zero]

/-- `δ_π 1 = 0` for every multivector `π : ExteriorAlgebra R 𝔪`. -/
@[simp, grind =]
theorem dualCoboundaryOp_one [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (π : ExteriorAlgebra R 𝔪) :
    dualCoboundaryOp b π (1 : ExteriorAlgebra R (Module.Dual R 𝔪)) = 0 := by
  rw [dualCoboundaryOp_apply_basis]
  exact Finset.sum_eq_zero fun s _ ↦ by
    rw [exteriorPairing_zeroForm_coboundaryOp_basis b (SetLike.one_mem_graded _) π s, zero_smul]

/-- For a bivector `π ∈ ⋀[R]^2 𝔪`, `δ_π` maps `⋀[R]^(p + 1) 𝔪*` into `⋀[R]^p 𝔪*`. -/
theorem dualCoboundaryOp_mem_exteriorPower [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    {p : ℕ} {π : ExteriorAlgebra R 𝔪} (hπ : π ∈ ⋀[R]^2 𝔪)
    {Ω : ExteriorAlgebra R (Module.Dual R 𝔪)} (hΩ : Ω ∈ ⋀[R]^(p + 1) (Module.Dual R 𝔪)) :
    dualCoboundaryOp b π Ω ∈ ⋀[R]^p (Module.Dual R 𝔪) :=
  ExteriorAlgebra.dualOp_mem_exteriorPower_add b (m := p) (d := 1)
    (fun _ {_} hU ↦ multivector_coboundaryOp_mem (by decide : 0 < 2) hπ hU) hΩ

/-- For any `π : ExteriorAlgebra R 𝔪`, `δ_π` vanishes on every `0`-form `Ω ∈ ⋀[R]^0 𝔪*`. -/
theorem dualCoboundaryOp_eq_zero_of_mem_exteriorPower_zero [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) (π : ExteriorAlgebra R 𝔪)
    {Ω : ExteriorAlgebra R (Module.Dual R 𝔪)} (hΩ : Ω ∈ ⋀[R]^0 (Module.Dual R 𝔪)) :
    dualCoboundaryOp b π Ω = 0 := by
  rw [dualCoboundaryOp_apply_basis]
  exact Finset.sum_eq_zero fun s _ ↦ by
    rw [exteriorPairing_zeroForm_coboundaryOp_basis b hΩ π s, zero_smul]

/-- For a bivector `π ∈ ⋀[R]^2 𝔪`, `δ_π` vanishes on every `1`-form `Ω ∈ ⋀[R]^1 𝔪*`. -/
theorem dualCoboundaryOp_eq_zero_of_mem_exteriorPower_one [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) {π : ExteriorAlgebra R 𝔪} (hπ : π ∈ ⋀[R]^2 𝔪)
    {Ω : ExteriorAlgebra R (Module.Dual R 𝔪)} (hΩ : Ω ∈ ⋀[R]^1 (Module.Dual R 𝔪)) :
    dualCoboundaryOp b π Ω = 0 := by
  rw [dualCoboundaryOp_apply_basis]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hs : s = ∅
  · subst hs
    have hb0 : b.ExteriorAlgebra ∅ = (1 : ExteriorAlgebra R 𝔪) := by
      rw [b.exteriorAlgebra_eq_prod_map_sort]; simp
    simp [coboundaryOp_apply, hb0, schoutenBracket_right_one]
  · have hscard : 1 ≤ s.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    have hd := multivector_coboundaryOp_mem (by decide : 0 < 2) hπ (basis_exteriorAlgebra_mem b s)
    rw [ExteriorAlgebra.exteriorPairing_eq_zero_of_mem_exteriorPower_ne
      (by omega : 1 ≠ s.card + 2 - 1) hΩ hd, zero_smul]

/-- For a bivector `π ∈ ⋀[R]^2 𝔪`, `δ_π` vanishes on `⋀[R]^0 𝔪* ⊔ ⋀[R]^1 𝔪*` since `d_π 1 = 0`. -/
theorem dualCoboundaryOp_eq_zero_of_degree_le_one [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) {π : ExteriorAlgebra R 𝔪} (hπ : π ∈ ⋀[R]^2 𝔪)
    {Ω : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hΩ : Ω ∈ ⋀[R]^0 (Module.Dual R 𝔪) ⊔ ⋀[R]^1 (Module.Dual R 𝔪)) :
    dualCoboundaryOp b π Ω = 0 := by
  rcases Submodule.mem_sup.mp hΩ with ⟨Ω₀, hΩ₀, Ω₁, hΩ₁, rfl⟩
  rw [map_add, dualCoboundaryOp_eq_zero_of_mem_exteriorPower_zero b π hΩ₀,
    dualCoboundaryOp_eq_zero_of_mem_exteriorPower_one b hπ hΩ₁, add_zero]

/-- For a bivector `π ∈ ⋀[R]^2 𝔪`, `δ_π` shifts `TauCeti.ExteriorAlgebra.integerGrading` by `-1`. -/
theorem dualCoboundaryOp_mem_integerGrading [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    {π : ExteriorAlgebra R 𝔪} (hπ : π ∈ ⋀[R]^2 𝔪)
    {j : ℤ} {Ω : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hΩ : Ω ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) j) :
    dualCoboundaryOp b π Ω ∈
      TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (j + (-1)) := by
  rw [← sub_eq_add_neg]
  refine ExteriorAlgebra.dualOp_mem_integerGrading b (p := 1) (fun i {U} hU ↦ ?_) hΩ
  rcases lt_or_ge i 0 with hi | hi
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hi, Submodule.mem_bot] at hU
    subst hU; simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [TauCeti.ExteriorAlgebra.integerGrading_natCast] at hU
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      TauCeti.ExteriorAlgebra.integerGrading_natCast]
    exact multivector_coboundaryOp_mem (by decide : 0 < 2) hπ hU

/-- Square-zero property `δ_π ∘ₗ δ_π = 0` for any Poisson bivector `π ∈ ⋀[R]^2 𝔪` with
`[π, π]_S = 0`. -/
theorem dualCoboundaryOp_comp_self [Fintype ι] [LinearOrder ι]
    [IsAddTorsionFree (ExteriorAlgebra R 𝔪)] (b : Module.Basis ι R 𝔪)
    {π : ExteriorAlgebra R 𝔪} (hπ : π ∈ ⋀[R]^2 𝔪)
    (hππ : ExteriorAlgebra.schoutenBracket R 𝔪 π π = 0) :
    dualCoboundaryOp b π ∘ₗ dualCoboundaryOp b π = 0 :=
  ExteriorAlgebra.dualOp_comp_self_eq_zero b _
    (multivector_coboundaryOp_comp_self (by decide : Even 2) hπ hππ)

/-- Pointwise square-zero property `δ_π (δ_π Ω) = 0` for any Poisson bivector `π`. -/
theorem dualCoboundaryOp_sq_eq_zero [Fintype ι] [LinearOrder ι]
    [IsAddTorsionFree (ExteriorAlgebra R 𝔪)] (b : Module.Basis ι R 𝔪)
    {π : ExteriorAlgebra R 𝔪} (hπ : π ∈ ⋀[R]^2 𝔪)
    (hππ : ExteriorAlgebra.schoutenBracket R 𝔪 π π = 0)
    (Ω : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    dualCoboundaryOp b π (dualCoboundaryOp b π Ω) = 0 := by
  simpa using LinearMap.congr_fun (dualCoboundaryOp_comp_self b hπ hππ) Ω

/-- Every Poisson bivector `π ∈ ⋀[R]^2 𝔪` with `[π, π]_S = 0` defines a degree-`(-1)` generalized
coboundary operator `dualCoboundaryOp b π` on
`TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪)`. -/
theorem dualCoboundaryOp_isCoboundaryOp [Fintype ι] [LinearOrder ι]
    [IsAddTorsionFree (ExteriorAlgebra R 𝔪)] (b : Module.Basis ι R 𝔪)
    {π : ExteriorAlgebra R 𝔪} (hπ : π ∈ ⋀[R]^2 𝔪)
    (hππ : ExteriorAlgebra.schoutenBracket R 𝔪 π π = 0) :
    IsCoboundaryOp (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪)) (-1)
      (dualCoboundaryOp b π) where
  map_mem {_ _} hΩ := dualCoboundaryOp_mem_integerGrading b hπ hΩ
  comp_self := dualCoboundaryOp_comp_self b hπ hππ

end GeneralDualCoboundary

/-! ### 2. Reusable 4-dimensional ordered exterior bases and dual expansion formulas -/

section Fin4DualHelpers

/-- Ordered basis of `TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ 𝔪) k` from an
enumeration of order embeddings `Fin k ↪o Fin d`. -/
noncomputable def mkDualIntGradingBasis {d k m : ℕ} {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin d) ℝ 𝔪) (f : Fin m → (Fin k ↪o Fin d))
    (hinj : Function.Injective f) (hcard : m = d.choose k) :
    Module.Basis (Fin m) ℝ (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ 𝔪) k) :=
  (mkDualPosGradingBasis b f hinj hcard).map
    (LinearEquiv.ofEq _ _ (by rw [dualLiePosGrading_apply, add_sub_cancel_right]))

theorem coe_mkDualIntGradingBasis {d k m : ℕ} {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin d) ℝ 𝔪) (f : Fin m → (Fin k ↪o Fin d))
    (hinj : Function.Injective f) (hcard : m = d.choose k) (j : Fin m) :
    (mkDualIntGradingBasis b f hinj hcard j : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) =
      ExteriorAlgebra.ιMulti ℝ k (b.dualBasis ∘ f j) := by
  rw [mkDualIntGradingBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    coe_mkDualPosGradingBasis]

/-- Lexicographic enumeration of `Fin 0 ↪o Fin 4`. -/
def fin4Emb0 : Fin 1 → (Fin 0 ↪o Fin 4) := fun _ ↦
  OrderEmbedding.ofStrictMono ![] (fun i _ _ ↦ Fin.elim0 i)

/-- Lexicographic enumeration of `Fin 1 ↪o Fin 4`. -/
def fin4Emb1 : Fin 4 → (Fin 1 ↪o Fin 4) := mkFinOrderEmb1

/-- Lexicographic enumeration of `Fin 2 ↪o Fin 4`. -/
def fin4Emb2 : Fin 6 → (Fin 2 ↪o Fin 4)
  | 0 => mkFinOrderEmb2 0 1 (by decide) | 1 => mkFinOrderEmb2 0 2 (by decide)
  | 2 => mkFinOrderEmb2 0 3 (by decide) | 3 => mkFinOrderEmb2 1 2 (by decide)
  | 4 => mkFinOrderEmb2 1 3 (by decide) | 5 => mkFinOrderEmb2 2 3 (by decide)

/-- Lexicographic enumeration of `Fin 3 ↪o Fin 4`. -/
def fin4Emb3 : Fin 4 → (Fin 3 ↪o Fin 4)
  | 0 => mkFinOrderEmb3 0 1 2 (by decide) (by decide)
  | 1 => mkFinOrderEmb3 0 1 3 (by decide) (by decide)
  | 2 => mkFinOrderEmb3 0 2 3 (by decide) (by decide)
  | 3 => mkFinOrderEmb3 1 2 3 (by decide) (by decide)

/-- Lexicographic enumeration of `Fin 4 ↪o Fin 4`. -/
def fin4Emb4 : Fin 1 → (Fin 4 ↪o Fin 4) := fun _ ↦
  mkFinOrderEmb4 0 1 2 3 (by decide) (by decide) (by decide)

theorem fin4Emb0_inj : Function.Injective fin4Emb0 := fun _ _ _ ↦ Subsingleton.elim _ _

theorem fin4Emb1_inj : Function.Injective fin4Emb1 := fun i j h ↦ by
  simpa [fin4Emb1] using congrArg (fun g : Fin 1 ↪o Fin 4 ↦ g 0) h

theorem fin4Emb2_inj : Function.Injective fin4Emb2 := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd (congrArg (fun g : Fin 2 ↪o Fin 4 ↦ (g 0, g 1)) h) (by simp [fin4Emb2])

theorem fin4Emb3_inj : Function.Injective fin4Emb3 := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd (congrArg (fun g : Fin 3 ↪o Fin 4 ↦ (g 0, g 1, g 2)) h) (by simp [fin4Emb3])

theorem fin4Emb4_inj : Function.Injective fin4Emb4 := fun _ _ _ ↦ Subsingleton.elim _ _

private lemma fin4_ιMulti_zero {M : Type*} [AddCommGroup M] [Module ℝ M] (v : Fin 0 → M) :
    ExteriorAlgebra.ιMulti ℝ 0 v = 1 := by simp [ExteriorAlgebra.ιMulti_zero_apply]

private lemma fin4_ιMulti_one {M : Type*} [AddCommGroup M] [Module ℝ M] (v : Fin 1 → M) :
    ExteriorAlgebra.ιMulti ℝ 1 v = ExteriorAlgebra.ι ℝ (v 0) := by
  simp [ExteriorAlgebra.ιMulti_succ_apply]

private lemma fin4_ιMulti_two {M : Type*} [AddCommGroup M] [Module ℝ M] (v : Fin 2 → M) :
    ExteriorAlgebra.ιMulti ℝ 2 v = ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, fin4_ιMulti_one]; rfl

private lemma fin4_ιMulti_three {M : Type*} [AddCommGroup M] [Module ℝ M] (v : Fin 3 → M) :
    ExteriorAlgebra.ιMulti ℝ 3 v =
      ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) * ExteriorAlgebra.ι ℝ (v 2) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, fin4_ιMulti_two, mul_assoc]; rfl

private lemma fin4_ιMulti_four {M : Type*} [AddCommGroup M] [Module ℝ M] (v : Fin 4 → M) :
    ExteriorAlgebra.ιMulti ℝ 4 v =
      ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) *
        ExteriorAlgebra.ι ℝ (v 2) * ExteriorAlgebra.ι ℝ (v 3) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, fin4_ιMulti_three]
  simp only [Matrix.vecTail, mul_assoc]; rfl

/-- Ordered basis of `integerGrading ℝ (Module.Dual ℝ 𝔪) 0` (`[1]`) from a `Fin 4` basis `b`. -/
noncomputable def mkFin4DualBasis0 {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) :
    Module.Basis (Fin 1) ℝ (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ 𝔪) 0) :=
  mkDualIntGradingBasis (k := 0) b fin4Emb0 fin4Emb0_inj (by decide)

/-- Ordered basis of `integerGrading ℝ (Module.Dual ℝ 𝔪) 1` (`z_1..z_4`) from `b`. -/
noncomputable def mkFin4DualBasis1 {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) :
    Module.Basis (Fin 4) ℝ (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ 𝔪) 1) :=
  mkDualIntGradingBasis (k := 1) b fin4Emb1 fin4Emb1_inj (by decide)

/-- Ordered basis of `integerGrading ℝ (Module.Dual ℝ 𝔪) 2` (`z_{12}..z_{34}`) from `b`. -/
noncomputable def mkFin4DualBasis2 {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) :
    Module.Basis (Fin 6) ℝ (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ 𝔪) 2) :=
  mkDualIntGradingBasis (k := 2) b fin4Emb2 fin4Emb2_inj (by decide)

/-- Ordered basis of `integerGrading ℝ (Module.Dual ℝ 𝔪) 3` (`z_{123}..z_{234}`) from `b`. -/
noncomputable def mkFin4DualBasis3 {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) :
    Module.Basis (Fin 4) ℝ (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ 𝔪) 3) :=
  mkDualIntGradingBasis (k := 3) b fin4Emb3 fin4Emb3_inj (by decide)

/-- Ordered basis of `integerGrading ℝ (Module.Dual ℝ 𝔪) 4` (`[z_{1234}]`) from `b`. -/
noncomputable def mkFin4DualBasis4 {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) :
    Module.Basis (Fin 1) ℝ (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ 𝔪) 4) :=
  mkDualIntGradingBasis (k := 4) b fin4Emb4 fin4Emb4_inj (by decide)

@[simp, grind =]
theorem coe_mkFin4DualBasis0 {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) (i : Fin 1) :
    (mkFin4DualBasis0 b i : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) = 1 :=
  (coe_mkDualIntGradingBasis (k := 0) b fin4Emb0 fin4Emb0_inj (by decide) i).trans
    (fin4_ιMulti_zero _)

@[simp, grind =]
theorem coe_mkFin4DualBasis1 {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) (i : Fin 4) :
    (mkFin4DualBasis1 b i : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) =
      ExteriorAlgebra.ι ℝ (b.dualBasis i) := by
  refine (coe_mkDualIntGradingBasis (k := 1) b fin4Emb1 fin4Emb1_inj (by decide) i).trans ?_
  rw [fin4_ιMulti_one]; simp [fin4Emb1]

theorem coe_mkFin4DualBasis2 {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) :
    let z : Fin 4 → ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪) :=
      fun i ↦ ExteriorAlgebra.ι ℝ (b.dualBasis i)
    (fun m : Fin 6 ↦ (mkFin4DualBasis2 b m : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪))) =
      ![z 0 * z 1, z 0 * z 2, z 0 * z 3, z 1 * z 2, z 1 * z 3, z 2 * z 3] := by
  ext m
  refine (coe_mkDualIntGradingBasis (k := 2) b fin4Emb2 fin4Emb2_inj (by decide) m).trans ?_
  rw [fin4_ιMulti_two]; fin_cases m <;> simp [fin4Emb2]

theorem coe_mkFin4DualBasis3 {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) :
    let z : Fin 4 → ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪) :=
      fun i ↦ ExteriorAlgebra.ι ℝ (b.dualBasis i)
    (fun m : Fin 4 ↦ (mkFin4DualBasis3 b m : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪))) =
      ![z 0 * z 1 * z 2, z 0 * z 1 * z 3, z 0 * z 2 * z 3, z 1 * z 2 * z 3] := by
  ext m
  refine (coe_mkDualIntGradingBasis (k := 3) b fin4Emb3 fin4Emb3_inj (by decide) m).trans ?_
  rw [fin4_ιMulti_three]; fin_cases m <;> simp [fin4Emb3]

@[simp, grind =]
theorem coe_mkFin4DualBasis4 {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) (i : Fin 1) :
    (mkFin4DualBasis4 b i : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) =
      ExteriorAlgebra.ι ℝ (b.dualBasis 0) * ExteriorAlgebra.ι ℝ (b.dualBasis 1) *
        ExteriorAlgebra.ι ℝ (b.dualBasis 2) * ExteriorAlgebra.ι ℝ (b.dualBasis 3) := by
  refine (coe_mkDualIntGradingBasis (k := 4) b fin4Emb4 fin4Emb4_inj (by decide) i).trans ?_
  rw [fin4_ιMulti_four]; simp [fin4Emb4]

private lemma basis_fin4_singleton {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin 4) ℝ W) (i : Fin 4) :
    b.ExteriorAlgebra {i} = ExteriorAlgebra.ι ℝ (b i) := by
  rw [b.exteriorAlgebra_eq_prod_map_sort, Finset.sort_singleton]; simp

private lemma sort_pair_fin4 {a b : Fin 4} (hab : a < b) :
    ({a, b} : Finset (Fin 4)).sort (· ≤ ·) = [a, b] := by
  have h1 : ∀ x ∈ ({b} : Finset (Fin 4)), a ≤ x := fun x hx ↦ by
    rw [Finset.mem_singleton] at hx; subst hx; exact le_of_lt hab
  rw [Finset.sort_insert _ h1 (by simp [ne_of_lt hab]), Finset.sort_singleton]

private lemma basis_fin4_triple {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin 4) ℝ W) {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    b.ExteriorAlgebra {i, j, k} =
      ExteriorAlgebra.ι ℝ (b i) * ExteriorAlgebra.ι ℝ (b j) * ExteriorAlgebra.ι ℝ (b k) := by
  have h1 : ∀ x ∈ ({j, k} : Finset (Fin 4)), i ≤ x := fun x hx ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega
  rw [b.exteriorAlgebra_eq_prod_map_sort, Finset.sort_insert _ h1 (by simp; omega),
    sort_pair_fin4 hjk]
  simp [mul_assoc]

private lemma basis_fin4_univ {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin 4) ℝ W) :
    b.ExteriorAlgebra Finset.univ =
      ExteriorAlgebra.ι ℝ (b 0) * ExteriorAlgebra.ι ℝ (b 1) *
        ExteriorAlgebra.ι ℝ (b 2) * ExteriorAlgebra.ι ℝ (b 3) := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have h0 : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), (0 : Fin 4) ≤ x := fun _ _ ↦ Fin.zero_le _
  have h1 : ∀ x ∈ ({2, 3} : Finset (Fin 4)), (1 : Fin 4) ≤ x := fun x hx ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> decide
  rw [b.exteriorAlgebra_eq_prod_map_sort, hu, Finset.sort_insert _ h0 (by decide),
    Finset.sort_insert _ h1 (by decide), sort_pair_fin4 (by decide : (2 : Fin 4) < 3)]
  simp [mul_assoc]

/-- Biorthogonality of `1`-forms `z_i` and `1`-vectors `y_j` for a `Fin 4` basis `b`. -/
theorem exteriorPairing_fin4_one {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) (i j : Fin 4) :
    ExteriorAlgebra.exteriorPairing ℝ 𝔪
        (ExteriorAlgebra.ι ℝ (b.dualBasis i)) (ExteriorAlgebra.ι ℝ (b j)) =
      if i = j then 1 else 0 := by
  rw [← basis_fin4_singleton b.dualBasis i, ← basis_fin4_singleton b j,
    ExteriorAlgebra.exteriorPairing_basis]
  simp

/-- Biorthogonality of ordered `2`-forms and `2`-vectors for a `Fin 4` basis `b`. -/
theorem exteriorPairing_fin4_two {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    ExteriorAlgebra.exteriorPairing ℝ 𝔪
        (ExteriorAlgebra.ι ℝ (b.dualBasis i₁) * ExteriorAlgebra.ι ℝ (b.dualBasis i₂))
        (ExteriorAlgebra.ι ℝ (b j₁) * ExteriorAlgebra.ι ℝ (b j₂)) =
      if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0 := by
  rw [← TauCeti.ExteriorAlgebra.basis_pair b.dualBasis hi,
    ← TauCeti.ExteriorAlgebra.basis_pair b hj, ExteriorAlgebra.exteriorPairing_basis]
  have hiff : ({i₁, i₂} : Finset (Fin 4)) = {j₁, j₂} ↔ i₁ = j₁ ∧ i₂ = j₂ := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    have hm1 : i₁ ∈ ({j₁, j₂} : Finset (Fin 4)) := h ▸ by simp
    have hm2 : i₂ ∈ ({j₁, j₂} : Finset (Fin 4)) := h ▸ by simp
    have hn1 : j₁ ∈ ({i₁, i₂} : Finset (Fin 4)) := h.symm ▸ by simp
    have hn2 : j₂ ∈ ({i₁, i₂} : Finset (Fin 4)) := h.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hn1 hn2
    exact ⟨by omega, by omega⟩
  split_ifs <;> simp_all

/-- Biorthogonality of ordered `3`-forms and `3`-vectors for a `Fin 4` basis `b`. -/
theorem exteriorPairing_fin4_three {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 4}
    (hi₁ : i₁ < i₂) (hi₂ : i₂ < i₃) (hj₁ : j₁ < j₂) (hj₂ : j₂ < j₃) :
    ExteriorAlgebra.exteriorPairing ℝ 𝔪
        (ExteriorAlgebra.ι ℝ (b.dualBasis i₁) * ExteriorAlgebra.ι ℝ (b.dualBasis i₂) *
          ExteriorAlgebra.ι ℝ (b.dualBasis i₃))
        (ExteriorAlgebra.ι ℝ (b j₁) * ExteriorAlgebra.ι ℝ (b j₂) *
          ExteriorAlgebra.ι ℝ (b j₃)) =
      if i₁ = j₁ ∧ i₂ = j₂ ∧ i₃ = j₃ then 1 else 0 := by
  rw [← basis_fin4_triple b.dualBasis hi₁ hi₂, ← basis_fin4_triple b hj₁ hj₂,
    ExteriorAlgebra.exteriorPairing_basis]
  have hiff : ({i₁, i₂, i₃} : Finset (Fin 4)) = {j₁, j₂, j₃} ↔
      i₁ = j₁ ∧ i₂ = j₂ ∧ i₃ = j₃ := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3]⟩
    have hm1 : i₁ ∈ ({j₁, j₂, j₃} : Finset (Fin 4)) := h ▸ by simp
    have hm2 : i₂ ∈ ({j₁, j₂, j₃} : Finset (Fin 4)) := h ▸ by simp
    have hm3 : i₃ ∈ ({j₁, j₂, j₃} : Finset (Fin 4)) := h ▸ by simp
    have hn1 : j₁ ∈ ({i₁, i₂, i₃} : Finset (Fin 4)) := h.symm ▸ by simp
    have hn3 : j₃ ∈ ({i₁, i₂, i₃} : Finset (Fin 4)) := h.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hn1 hn3
    exact ⟨by omega, by omega, by omega⟩
  split_ifs <;> simp_all

/-- Unit pairing of top `4`-form `z_{1234}` and `4`-vector `y_{1234}` for a `Fin 4` basis `b`. -/
theorem exteriorPairing_fin4_four {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) :
    ExteriorAlgebra.exteriorPairing ℝ 𝔪
        (ExteriorAlgebra.ι ℝ (b.dualBasis 0) * ExteriorAlgebra.ι ℝ (b.dualBasis 1) *
          ExteriorAlgebra.ι ℝ (b.dualBasis 2) * ExteriorAlgebra.ι ℝ (b.dualBasis 3))
        (ExteriorAlgebra.ι ℝ (b 0) * ExteriorAlgebra.ι ℝ (b 1) *
          ExteriorAlgebra.ι ℝ (b 2) * ExteriorAlgebra.ι ℝ (b 3)) = 1 := by
  rw [← basis_fin4_univ b.dualBasis, ← basis_fin4_univ b, ExteriorAlgebra.exteriorPairing_basis]
  simp

private lemma sum_finset_fin4_eq_filter {M : Type*} [AddCommMonoid M]
    (k : ℕ) (S : Finset (Finset (Fin 4)))
    (hS : Finset.univ.filter (fun s : Finset (Fin 4) ↦ s.card = k) = S)
    (f : Finset (Fin 4) → M) (hf : ∀ s : Finset (Fin 4), s.card ≠ k → f s = 0) :
    ∑ s : Finset (Fin 4), f s = ∑ s ∈ S, f s := by
  rw [← hS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with hk
  · rfl
  · exact hf s hk

private lemma sum_finset_four {M : Type*} [AddCommMonoid M] {a b c d : Finset (Fin 4)}
    (h1 : a ∉ ({b, c, d} : Finset (Finset (Fin 4))))
    (h2 : b ∉ ({c, d} : Finset (Finset (Fin 4))))
    (h3 : c ≠ d) (f : Finset (Fin 4) → M) :
    ∑ s ∈ ({a, b, c, d} : Finset (Finset (Fin 4))), f s = f a + f b + f c + f d := by
  simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]; abel

private lemma sum_finset_six {M : Type*} [AddCommMonoid M] {a b c d e g : Finset (Fin 4)}
    (h1 : a ∉ ({b, c, d, e, g} : Finset _)) (h2 : b ∉ ({c, d, e, g} : Finset _))
    (h3 : c ∉ ({d, e, g} : Finset _)) (h4 : d ∉ ({e, g} : Finset _))
    (h5 : e ≠ g) (f : Finset (Fin 4) → M) :
    ∑ s ∈ ({a, b, c, d, e, g} : Finset _), f s = f a + f b + f c + f d + f e + f g := by
  simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_pair h5]; abel

private lemma finset_fin4_card_three_cases {s : Finset (Fin 4)} (hc : s.card = 3) :
    s = {0, 1, 2} ∨ s = {0, 1, 3} ∨ s = {0, 2, 3} ∨ s = {1, 2, 3} := by
  have hm : s ∈ ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3} } : Finset (Finset (Fin 4))) := by
    rw [← (by decide : Finset.univ.filter (fun t : Finset (Fin 4) ↦ t.card = 3) =
      { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3} })]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hc⟩
  simpa using hm

/-- Explicit 4-term expansion of `dualCoboundaryOp b π Ω` on `2`-forms `Ω ∈ ⋀[ℝ]^2 𝔪*` for a
`4`-dimensional Lie algebra `𝔪` and bivector `π ∈ ⋀[ℝ]^2 𝔪`. -/
theorem dualCoboundaryOp_fin4_of_mem_two {𝔪 : Type*} [LieRing 𝔪] [LieAlgebra ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) {π : ExteriorAlgebra ℝ 𝔪} (hπ : π ∈ ⋀[ℝ]^2 𝔪)
    {Ω : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)} (hΩ : Ω ∈ ⋀[ℝ]^2 (Module.Dual ℝ 𝔪)) :
    dualCoboundaryOp b π Ω =
      ∑ i : Fin 4,
        ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω
            (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ 𝔪) π
              (ExteriorAlgebra.ι ℝ (b i))) •
          ExteriorAlgebra.ι ℝ (b.dualBasis i) := by
  rw [dualCoboundaryOp_apply_basis,
    sum_finset_fin4_eq_filter 1 { {0}, {1}, {2}, {3} } (by decide),
    sum_finset_four (by decide) (by decide) (by decide)]
  · simp only [Fin.sum_univ_four, basis_fin4_singleton]
  · intro s hs
    have hd := multivector_coboundaryOp_mem (by decide : 0 < 2) hπ (basis_exteriorAlgebra_mem b s)
    rw [ExteriorAlgebra.exteriorPairing_eq_zero_of_mem_exteriorPower_ne
      (by omega : 2 ≠ s.card + 2 - 1) hΩ hd, zero_smul]

/-- Explicit 6-term expansion of `dualCoboundaryOp b π Ω` on `3`-forms `Ω ∈ ⋀[ℝ]^3 𝔪*` for a
`4`-dimensional Lie algebra `𝔪` and bivector `π ∈ ⋀[ℝ]^2 𝔪`. -/
theorem dualCoboundaryOp_fin4_of_mem_three {𝔪 : Type*} [LieRing 𝔪] [LieAlgebra ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) {π : ExteriorAlgebra ℝ 𝔪} (hπ : π ∈ ⋀[ℝ]^2 𝔪)
    {Ω : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)} (hΩ : Ω ∈ ⋀[ℝ]^3 (Module.Dual ℝ 𝔪)) :
    let dπ := coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ 𝔪) π
    let y : Fin 4 → ExteriorAlgebra ℝ 𝔪 := fun i ↦ ExteriorAlgebra.ι ℝ (b i)
    let z : Fin 4 → ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪) :=
      fun i ↦ ExteriorAlgebra.ι ℝ (b.dualBasis i)
    dualCoboundaryOp b π Ω =
      ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω (dπ (y 0 * y 1)) • (z 0 * z 1) +
      ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω (dπ (y 0 * y 2)) • (z 0 * z 2) +
      ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω (dπ (y 0 * y 3)) • (z 0 * z 3) +
      ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω (dπ (y 1 * y 2)) • (z 1 * z 2) +
      ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω (dπ (y 1 * y 3)) • (z 1 * z 3) +
      ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω (dπ (y 2 * y 3)) • (z 2 * z 3) := by
  dsimp only
  rw [dualCoboundaryOp_apply_basis, sum_finset_fin4_eq_filter 2
    { {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3} } (by decide),
    sum_finset_six (by decide) (by decide) (by decide) (by decide) (by decide)]
  · simp only [TauCeti.ExteriorAlgebra.basis_pair b (by decide : (0 : Fin 4) < 1),
      TauCeti.ExteriorAlgebra.basis_pair b.dualBasis (by decide : (0 : Fin 4) < 1),
      TauCeti.ExteriorAlgebra.basis_pair b (by decide : (0 : Fin 4) < 2),
      TauCeti.ExteriorAlgebra.basis_pair b.dualBasis (by decide : (0 : Fin 4) < 2),
      TauCeti.ExteriorAlgebra.basis_pair b (by decide : (0 : Fin 4) < 3),
      TauCeti.ExteriorAlgebra.basis_pair b.dualBasis (by decide : (0 : Fin 4) < 3),
      TauCeti.ExteriorAlgebra.basis_pair b (by decide : (1 : Fin 4) < 2),
      TauCeti.ExteriorAlgebra.basis_pair b.dualBasis (by decide : (1 : Fin 4) < 2),
      TauCeti.ExteriorAlgebra.basis_pair b (by decide : (1 : Fin 4) < 3),
      TauCeti.ExteriorAlgebra.basis_pair b.dualBasis (by decide : (1 : Fin 4) < 3),
      TauCeti.ExteriorAlgebra.basis_pair b (by decide : (2 : Fin 4) < 3),
      TauCeti.ExteriorAlgebra.basis_pair b.dualBasis (by decide : (2 : Fin 4) < 3)]
  · intro s hs
    have hd := multivector_coboundaryOp_mem (by decide : 0 < 2) hπ (basis_exteriorAlgebra_mem b s)
    rw [ExteriorAlgebra.exteriorPairing_eq_zero_of_mem_exteriorPower_ne
      (by omega : 3 ≠ s.card + 2 - 1) hΩ hd, zero_smul]

/-- Explicit 4-term expansion of `dualCoboundaryOp b π Ω` on `4`-forms `Ω ∈ ⋀[ℝ]^4 𝔪*` for a
`4`-dimensional Lie algebra `𝔪` and bivector `π ∈ ⋀[ℝ]^2 𝔪`. -/
theorem dualCoboundaryOp_fin4_of_mem_four {𝔪 : Type*} [LieRing 𝔪] [LieAlgebra ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪) {π : ExteriorAlgebra ℝ 𝔪} (hπ : π ∈ ⋀[ℝ]^2 𝔪)
    {Ω : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)} (hΩ : Ω ∈ ⋀[ℝ]^4 (Module.Dual ℝ 𝔪)) :
    let dπ := coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ 𝔪) π
    let y : Fin 4 → ExteriorAlgebra ℝ 𝔪 := fun i ↦ ExteriorAlgebra.ι ℝ (b i)
    let z : Fin 4 → ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪) :=
      fun i ↦ ExteriorAlgebra.ι ℝ (b.dualBasis i)
    dualCoboundaryOp b π Ω =
      ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω (dπ (y 0 * y 1 * y 2)) • (z 0 * z 1 * z 2) +
      ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω (dπ (y 0 * y 1 * y 3)) • (z 0 * z 1 * z 3) +
      ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω (dπ (y 0 * y 2 * y 3)) • (z 0 * z 2 * z 3) +
      ExteriorAlgebra.exteriorPairing ℝ 𝔪 Ω (dπ (y 1 * y 2 * y 3)) • (z 1 * z 2 * z 3) := by
  dsimp only
  rw [dualCoboundaryOp_apply_basis,
    sum_finset_fin4_eq_filter 3 { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3} } (by decide),
    sum_finset_four (by decide) (by decide) (by decide)]
  · simp only [basis_fin4_triple b (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2),
      basis_fin4_triple b.dualBasis (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2),
      basis_fin4_triple b (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3),
      basis_fin4_triple b.dualBasis (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3),
      basis_fin4_triple b (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
      basis_fin4_triple b.dualBasis (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
      basis_fin4_triple b (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
      basis_fin4_triple b.dualBasis (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)]
  · intro s hs
    have hd := multivector_coboundaryOp_mem (by decide : 0 < 2) hπ (basis_exteriorAlgebra_mem b s)
    rw [ExteriorAlgebra.exteriorPairing_eq_zero_of_mem_exteriorPower_ne
      (by omega : 4 ≠ s.card + 2 - 1) hΩ hd, zero_smul]

/-- Any `ℝ`-linear endomorphism of `ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)` (for `dim 𝔪 = 4`) that
vanishes on the ordered basis monomials of degrees `0, 1, 2, 3, 4` is identically zero. -/
theorem fin4_dual_linearMap_eq_zero {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin 4) ℝ 𝔪)
    (T : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪) →ₗ[ℝ] ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪))
    (h0 : T 1 = 0)
    (h1 : ∀ i : Fin 4, T (ExteriorAlgebra.ι ℝ (b.dualBasis i)) = 0)
    (h2 : ∀ {i j : Fin 4}, i < j →
      T (ExteriorAlgebra.ι ℝ (b.dualBasis i) * ExteriorAlgebra.ι ℝ (b.dualBasis j)) = 0)
    (h3 : ∀ {i j k : Fin 4}, i < j → j < k →
      T (ExteriorAlgebra.ι ℝ (b.dualBasis i) * ExteriorAlgebra.ι ℝ (b.dualBasis j) *
        ExteriorAlgebra.ι ℝ (b.dualBasis k)) = 0)
    (h4 : T (ExteriorAlgebra.ι ℝ (b.dualBasis 0) * ExteriorAlgebra.ι ℝ (b.dualBasis 1) *
      ExteriorAlgebra.ι ℝ (b.dualBasis 2) * ExteriorAlgebra.ι ℝ (b.dualBasis 3)) = 0) :
    T = 0 := by
  refine b.dualBasis.ExteriorAlgebra.ext fun s ↦ ?_
  rw [LinearMap.zero_apply]
  have hle : s.card ≤ 4 := by simpa using Finset.card_le_univ s
  rcases hcard : s.card with _ | _ | _ | _ | _ | n
  · obtain rfl := Finset.card_eq_zero.mp hcard
    have hb0 : b.dualBasis.ExteriorAlgebra ∅ = 1 := by
      rw [b.dualBasis.exteriorAlgebra_eq_prod_map_sort]; simp
    rwa [hb0]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [basis_fin4_singleton]; exact h1 i
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [TauCeti.ExteriorAlgebra.basis_pair b.dualBasis hlt]; exact h2 hlt
    · rw [Finset.pair_comm, TauCeti.ExteriorAlgebra.basis_pair b.dualBasis hgt]; exact h2 hgt
  · rcases finset_fin4_card_three_cases hcard with rfl | rfl | rfl | rfl
    · rw [basis_fin4_triple b.dualBasis (by decide) (by decide)]; exact h3 (by decide) (by decide)
    · rw [basis_fin4_triple b.dualBasis (by decide) (by decide)]; exact h3 (by decide) (by decide)
    · rw [basis_fin4_triple b.dualBasis (by decide) (by decide)]; exact h3 (by decide) (by decide)
    · rw [basis_fin4_triple b.dualBasis (by decide) (by decide)]; exact h3 (by decide) (by decide)
  · have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
    rw [huniv, basis_fin4_univ]; exact h4
  · omega

end Fin4DualHelpers

/-! ### 3. Example 4.1: Type [1] dual complex, Erratum #1, Betti table, and double complex -/

section TypeOneDualExample

/-- Dual degree-`1` generator `z_{i+1} = ι(typeOneBasis.dualBasis i)` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ (i : Fin 4) : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  ExteriorAlgebra.ι ℝ (typeOneBasis.dualBasis i)

theorem typeOneZ_def (i : Fin 4) :
    typeOneZ i = ExteriorAlgebra.ι ℝ (typeOneBasis.dualBasis i) := by rfl

/-- Ordered `2`-form basis element `z_1 ∧ z_2` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ12 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 0 * typeOneZ 1
/-- Ordered `2`-form basis element `z_1 ∧ z_3` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ13 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 0 * typeOneZ 2
/-- Ordered `2`-form basis element `z_1 ∧ z_4` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ14 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 0 * typeOneZ 3
/-- Ordered `2`-form basis element `z_2 ∧ z_3` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ23 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 1 * typeOneZ 2
/-- Ordered `2`-form basis element `z_2 ∧ z_4` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ24 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 1 * typeOneZ 3
/-- Ordered `2`-form basis element `z_3 ∧ z_4` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ34 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 2 * typeOneZ 3

theorem typeOneZ12_def : typeOneZ12 = typeOneZ 0 * typeOneZ 1 := by rfl
theorem typeOneZ13_def : typeOneZ13 = typeOneZ 0 * typeOneZ 2 := by rfl
theorem typeOneZ14_def : typeOneZ14 = typeOneZ 0 * typeOneZ 3 := by rfl
theorem typeOneZ23_def : typeOneZ23 = typeOneZ 1 * typeOneZ 2 := by rfl
theorem typeOneZ24_def : typeOneZ24 = typeOneZ 1 * typeOneZ 3 := by rfl
theorem typeOneZ34_def : typeOneZ34 = typeOneZ 2 * typeOneZ 3 := by rfl

/-- Ordered `3`-form basis element `z_1 ∧ z_2 ∧ z_3` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ123 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 0 * typeOneZ 1 * typeOneZ 2
/-- Ordered `3`-form basis element `z_1 ∧ z_2 ∧ z_4` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ124 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 0 * typeOneZ 1 * typeOneZ 3
/-- Ordered `3`-form basis element `z_1 ∧ z_3 ∧ z_4` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ134 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 0 * typeOneZ 2 * typeOneZ 3
/-- Ordered `3`-form basis element `z_2 ∧ z_3 ∧ z_4` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ234 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 1 * typeOneZ 2 * typeOneZ 3
/-- Top `4`-form basis element `z_1 ∧ z_2 ∧ z_3 ∧ z_4` on `TypeOneLieAlgebra*`. -/
noncomputable def typeOneZ1234 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra) :=
  typeOneZ 0 * typeOneZ 1 * typeOneZ 2 * typeOneZ 3

theorem typeOneZ123_def : typeOneZ123 = typeOneZ 0 * typeOneZ 1 * typeOneZ 2 := by rfl
theorem typeOneZ124_def : typeOneZ124 = typeOneZ 0 * typeOneZ 1 * typeOneZ 3 := by rfl
theorem typeOneZ134_def : typeOneZ134 = typeOneZ 0 * typeOneZ 2 * typeOneZ 3 := by rfl
theorem typeOneZ234_def : typeOneZ234 = typeOneZ 1 * typeOneZ 2 * typeOneZ 3 := by rfl
theorem typeOneZ1234_def :
    typeOneZ1234 = typeOneZ 0 * typeOneZ 1 * typeOneZ 2 * typeOneZ 3 := by rfl

@[simp] private lemma t1z_self (i : Fin 4) : typeOneZ i * typeOneZ i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

@[simp] private lemma t1z_mul_self (i : Fin 4)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) :
    typeOneZ i * (typeOneZ i * x) = 0 := by
  rw [← mul_assoc, t1z_self, zero_mul]

@[simp] private lemma mul_t1z_self (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra))
    (i : Fin 4) : x * typeOneZ i * typeOneZ i = 0 := by
  rw [mul_assoc, t1z_self, mul_zero]

private lemma t1z_swap {i j : Fin 4} : typeOneZ i * typeOneZ j = -(typeOneZ j * typeOneZ i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

private lemma mul_t1z_swap (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) (i j : Fin 4) :
    x * typeOneZ i * typeOneZ j = -(x * typeOneZ j * typeOneZ i) := by
  rw [mul_assoc, t1z_swap, mul_neg, ← mul_assoc]

@[simp] private lemma t1sw10 : typeOneZ 1 * typeOneZ 0 = -(typeOneZ 0 * typeOneZ 1) := t1z_swap
@[simp] private lemma t1sw20 : typeOneZ 2 * typeOneZ 0 = -(typeOneZ 0 * typeOneZ 2) := t1z_swap
@[simp] private lemma t1sw21 : typeOneZ 2 * typeOneZ 1 = -(typeOneZ 1 * typeOneZ 2) := t1z_swap
@[simp] private lemma t1sw30 : typeOneZ 3 * typeOneZ 0 = -(typeOneZ 0 * typeOneZ 3) := t1z_swap
@[simp] private lemma t1sw31 : typeOneZ 3 * typeOneZ 1 = -(typeOneZ 1 * typeOneZ 3) := t1z_swap
@[simp] private lemma t1sw32 : typeOneZ 3 * typeOneZ 2 = -(typeOneZ 2 * typeOneZ 3) := t1z_swap

@[simp] private lemma t1msw10 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) :
    x * typeOneZ 1 * typeOneZ 0 = -(x * typeOneZ 0 * typeOneZ 1) := mul_t1z_swap x 1 0
@[simp] private lemma t1msw20 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) :
    x * typeOneZ 2 * typeOneZ 0 = -(x * typeOneZ 0 * typeOneZ 2) := mul_t1z_swap x 2 0
@[simp] private lemma t1msw21 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) :
    x * typeOneZ 2 * typeOneZ 1 = -(x * typeOneZ 1 * typeOneZ 2) := mul_t1z_swap x 2 1
@[simp] private lemma t1msw30 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) :
    x * typeOneZ 3 * typeOneZ 0 = -(x * typeOneZ 0 * typeOneZ 3) := mul_t1z_swap x 3 0
@[simp] private lemma t1msw31 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) :
    x * typeOneZ 3 * typeOneZ 1 = -(x * typeOneZ 1 * typeOneZ 3) := mul_t1z_swap x 3 1
@[simp] private lemma t1msw32 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) :
    x * typeOneZ 3 * typeOneZ 2 = -(x * typeOneZ 2 * typeOneZ 3) := mul_t1z_swap x 3 2

/-- Ordered basis of `integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 0` (`[1]`). -/
noncomputable def typeOneDualExtBasis0 :
    Module.Basis (Fin 1) ℝ
      (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 0) :=
  mkFin4DualBasis0 typeOneBasis

/-- Ordered basis of `integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 1` (`z_1..z_4`). -/
noncomputable def typeOneDualExtBasis1 :
    Module.Basis (Fin 4) ℝ
      (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 1) :=
  mkFin4DualBasis1 typeOneBasis

/-- Ordered basis of `integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 2` (`z_{12}..z_{34}`). -/
noncomputable def typeOneDualExtBasis2 :
    Module.Basis (Fin 6) ℝ
      (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 2) :=
  mkFin4DualBasis2 typeOneBasis

/-- Ordered basis of `integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 3` (`z_{123}..z_{234}`). -/
noncomputable def typeOneDualExtBasis3 :
    Module.Basis (Fin 4) ℝ
      (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 3) :=
  mkFin4DualBasis3 typeOneBasis

/-- Ordered basis of `integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 4` (`[z_{1234}]`). -/
noncomputable def typeOneDualExtBasis4 :
    Module.Basis (Fin 1) ℝ
      (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 4) :=
  mkFin4DualBasis4 typeOneBasis

@[simp, grind =]
theorem coe_typeOneDualExtBasis0 (i : Fin 1) :
    (typeOneDualExtBasis0 i : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) = 1 :=
  coe_mkFin4DualBasis0 typeOneBasis i

@[simp, grind =]
theorem coe_typeOneDualExtBasis1 (i : Fin 4) :
    (typeOneDualExtBasis1 i : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) = typeOneZ i :=
  coe_mkFin4DualBasis1 typeOneBasis i

theorem coe_typeOneDualExtBasis2 :
    (fun m : Fin 6 ↦
        (typeOneDualExtBasis2 m : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra))) =
      ![typeOneZ12, typeOneZ13, typeOneZ14, typeOneZ23, typeOneZ24, typeOneZ34] :=
  coe_mkFin4DualBasis2 typeOneBasis

theorem coe_typeOneDualExtBasis3 :
    (fun m : Fin 4 ↦
        (typeOneDualExtBasis3 m : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra))) =
      ![typeOneZ123, typeOneZ124, typeOneZ134, typeOneZ234] :=
  coe_mkFin4DualBasis3 typeOneBasis

@[simp, grind =]
theorem coe_typeOneDualExtBasis4 (i : Fin 1) :
    (typeOneDualExtBasis4 i : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) =
      typeOneZ1234 :=
  coe_mkFin4DualBasis4 typeOneBasis i

private lemma typeOneZ_mem_one (i : Fin 4) :
    typeOneZ i ∈ ⋀[ℝ]^1 (Module.Dual ℝ TypeOneLieAlgebra) :=
  TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _

private lemma typeOneZ_pair_mem_two (i j : Fin 4) :
    typeOneZ i * typeOneZ j ∈ ⋀[ℝ]^2 (Module.Dual ℝ TypeOneLieAlgebra) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl]
  exact SetLike.mul_mem_graded (typeOneZ_mem_one i) (typeOneZ_mem_one j)

private lemma typeOneZ_triple_mem_three (i j k : Fin 4) :
    typeOneZ i * typeOneZ j * typeOneZ k ∈ ⋀[ℝ]^3 (Module.Dual ℝ TypeOneLieAlgebra) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl]
  exact SetLike.mul_mem_graded (typeOneZ_pair_mem_two i j) (typeOneZ_mem_one k)

private lemma typeOneZ1234_mem_four :
    typeOneZ1234 ∈ ⋀[ℝ]^4 (Module.Dual ℝ TypeOneLieAlgebra) := by
  rw [typeOneZ1234_def]
  exact SetLike.mul_mem_graded (typeOneZ_triple_mem_three 0 1 2) (typeOneZ_mem_one 3)

private lemma diff_ι_typeOne (α : Module.Dual ℝ TypeOneLieAlgebra) :
    ChevalleyEilenberg.diff typeOneBasis (ExteriorAlgebra.ι ℝ α) =
      (-α ⁅typeOneBasis 0, typeOneBasis 1⁆) • typeOneZ12 +
      (-α ⁅typeOneBasis 0, typeOneBasis 2⁆) • typeOneZ13 +
      (-α ⁅typeOneBasis 0, typeOneBasis 3⁆) • typeOneZ14 +
      (-α ⁅typeOneBasis 1, typeOneBasis 2⁆) • typeOneZ23 +
      (-α ⁅typeOneBasis 1, typeOneBasis 3⁆) • typeOneZ24 +
      (-α ⁅typeOneBasis 2, typeOneBasis 3⁆) • typeOneZ34 := by
  have f0 : Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} := by decide
  have f1 : Finset.univ.filter ((1 : Fin 4) < ·) = {2, 3} := by decide
  have f2 : Finset.univ.filter ((2 : Fin 4) < ·) = {3} := by decide
  have f3 : Finset.univ.filter ((3 : Fin 4) < ·) = ∅ := by decide
  rw [ChevalleyEilenberg.diff_ι, ChevalleyEilenberg.oneDiff_def, Fin.sum_univ_four, f0, f1, f2, f3]
  simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_singleton, Finset.sum_empty,
    ← typeOneZ_def, ← typeOneZ12_def, ← typeOneZ13_def, ← typeOneZ14_def,
    ← typeOneZ23_def, ← typeOneZ24_def, ← typeOneZ34_def, add_zero]
  abel

/-- Chevalley–Eilenberg differential on `[z_1, z_2, z_3, z_4]` of `TypeOneLieAlgebra*`
(lines 1548–1551): `d z_1 = -z_{24}`, `d z_2 = -z_{34}`, `d z_3 = d z_4 = 0`. -/
theorem diff_typeOneZ :
    (fun i : Fin 4 ↦ ChevalleyEilenberg.diff typeOneBasis (typeOneZ i)) =
      ![-typeOneZ24, -typeOneZ34, 0, 0] := by
  ext i
  fin_cases i <;> · dsimp; rw [typeOneZ_def, diff_ι_typeOne]; simp

@[simp] private lemma diff_t1z0 :
    ChevalleyEilenberg.diff typeOneBasis (typeOneZ 0) = -typeOneZ24 := congrFun diff_typeOneZ 0
@[simp] private lemma diff_t1z1 :
    ChevalleyEilenberg.diff typeOneBasis (typeOneZ 1) = -typeOneZ34 := congrFun diff_typeOneZ 1
@[simp] private lemma diff_t1z2 :
    ChevalleyEilenberg.diff typeOneBasis (typeOneZ 2) = 0 := congrFun diff_typeOneZ 2
@[simp] private lemma diff_t1z3 :
    ChevalleyEilenberg.diff typeOneBasis (typeOneZ 3) = 0 := congrFun diff_typeOneZ 3

private lemma diff_t1z_mul (i : Fin 4)
    (ω : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) :
    ChevalleyEilenberg.diff typeOneBasis (typeOneZ i * ω) =
      ChevalleyEilenberg.diff typeOneBasis (typeOneZ i) * ω -
        typeOneZ i * ChevalleyEilenberg.diff typeOneBasis ω := by
  rw [typeOneZ_def, ChevalleyEilenberg.diff_mul_of_mem_exteriorPower typeOneBasis
    (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _) ω, pow_one, neg_one_smul, sub_eq_add_neg]

/-- Chevalley–Eilenberg differential on `[z_{12}, z_{13}, z_{14}, z_{23}, z_{24}, z_{34}]` of
`TypeOneLieAlgebra*`. -/
theorem diff_typeOne_basis2 :
    (fun m : Fin 6 ↦ ChevalleyEilenberg.diff typeOneBasis
        (![typeOneZ12, typeOneZ13, typeOneZ14, typeOneZ23, typeOneZ24, typeOneZ34] m)) =
      ![typeOneZ134, typeOneZ234, 0, 0, 0, 0] := by
  ext m
  fin_cases m <;>
  · dsimp
    simp only [typeOneZ12_def, typeOneZ13_def, typeOneZ14_def, typeOneZ23_def, typeOneZ24_def,
      typeOneZ34_def, diff_t1z_mul, diff_t1z0, diff_t1z1, diff_t1z2, diff_t1z3]
    simp [typeOneZ134_def, typeOneZ234_def, neg_mul, mul_neg, mul_assoc]

/-- Degree-`(-1)` coboundary witness for `δ_π = dualCoboundaryOp typeOneBasis π` on
`TypeOneLieAlgebra*`. -/
theorem typeOnePoissonDualIsCoboundaryOp (c₁ c₂ c₃ c₄ : ℝ) :
    IsCoboundaryOp
      (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra)) (-1)
      (dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄)) := by
  let _ := dualLie_isAddTorsionFree_real (ExteriorAlgebra ℝ TypeOneLieAlgebra)
  exact dualCoboundaryOp_isCoboundaryOp typeOneBasis (typeOnePoissonBivector_mem c₁ c₂ c₃ c₄)
    (schoutenBracket_typeOnePoissonBivector_self c₁ c₂ c₃ c₄)

/-- Action of `δ_π` on `1 ∈ ⋀^0 (TypeOneLieAlgebra*)`. -/
theorem dualCoboundaryOp_typeOnePoisson_one (c₁ c₂ c₃ c₄ : ℝ) :
    dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄) 1 = 0 :=
  dualCoboundaryOp_one typeOneBasis _

/-- Pointwise vanishing of `δ_π` on each `1`-form `z_i` of `TypeOneLieAlgebra*`. -/
@[simp]
theorem dualCoboundaryOp_typeOnePoisson_apply_z (c₁ c₂ c₃ c₄ : ℝ) (i : Fin 4) :
    dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄) (typeOneZ i) = 0 :=
  dualCoboundaryOp_eq_zero_of_mem_exteriorPower_one typeOneBasis
    (typeOnePoissonBivector_mem c₁ c₂ c₃ c₄) (typeOneZ_mem_one _)

/-- Action of `δ_π` on `[z_1, z_2, z_3, z_4]` of `TypeOneLieAlgebra*` (line 1560). -/
theorem dualCoboundaryOp_typeOnePoisson_on_basis1 (c₁ c₂ c₃ c₄ : ℝ) :
    (fun i : Fin 4 ↦ dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄)
        (typeOneZ i)) = ![0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp

private lemma t1_ep2 {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ = 0 ∧ i₂ = 1 ∨ i₁ = 0 ∧ i₂ = 2 ∨ i₁ = 0 ∧ i₂ = 3 ∨
          i₁ = 1 ∧ i₂ = 2 ∨ i₁ = 1 ∧ i₂ = 3 ∨ i₁ = 2 ∧ i₂ = 3)
    (hj : j₁ = 0 ∧ j₂ = 1 ∨ j₁ = 0 ∧ j₂ = 2) :
    ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra
      (typeOneZ i₁ * typeOneZ i₂)
      (ExteriorAlgebra.ι ℝ (typeOneBasis j₁) * ExteriorAlgebra.ι ℝ (typeOneBasis j₂)) =
    if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0 :=
  exteriorPairing_fin4_two typeOneBasis
    (by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> decide)
    (by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

private lemma t1_ep3 {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 4}
    (hi : i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 2 ∨ i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 3 ∨
          i₁ = 0 ∧ i₂ = 2 ∧ i₃ = 3 ∨ i₁ = 1 ∧ i₂ = 2 ∧ i₃ = 3)
    (hj : j₁ = 0 ∧ j₂ = 1 ∧ j₃ = 2 ∨ j₁ = 0 ∧ j₂ = 1 ∧ j₃ = 3) :
    ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra
      (typeOneZ i₁ * typeOneZ i₂ * typeOneZ i₃)
      (ExteriorAlgebra.ι ℝ (typeOneBasis j₁) * ExteriorAlgebra.ι ℝ (typeOneBasis j₂) *
        ExteriorAlgebra.ι ℝ (typeOneBasis j₃)) =
    if i₁ = j₁ ∧ i₂ = j₂ ∧ i₃ = j₃ then 1 else 0 :=
  exteriorPairing_fin4_three typeOneBasis
    (by rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      decide)
    (by rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      decide)
    (by rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (by rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)

/-- Repaired action of `δ_π` on `[z_{12}, z_{13}, z_{14}, z_{23}, z_{24}, z_{34}]` of
`TypeOneLieAlgebra*` (lines 1561–1562, repairing `+ c_4 z_4` to `+ c_2 z_4`). -/
theorem dualCoboundaryOp_typeOnePoisson_on_basis2 (c₁ c₂ c₃ c₄ : ℝ) :
    (fun m : Fin 6 ↦ dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄)
        (![typeOneZ12, typeOneZ13, typeOneZ14, typeOneZ23, typeOneZ24, typeOneZ34] m)) =
      ![-c₃ • typeOneZ 2 + c₂ • typeOneZ 3, c₄ • typeOneZ 3, 0, 0, 0, 0] := by
  let dπ := coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
    (typeOnePoissonBivector c₁ c₂ c₃ c₄)
  let y : Fin 4 → ExteriorAlgebra ℝ TypeOneLieAlgebra :=
    fun i ↦ ExteriorAlgebra.ι ℝ (typeOneBasis i)
  have hd := coboundaryOp_typeOnePoisson_on_basis0 c₁ c₂ c₃ c₄
  have hd0 : dπ (y 0) = 0 := by simpa [dπ, y, typeOneY_def] using congrFun hd 0
  have hd1 : dπ (y 1) = 0 := by simpa [dπ, y, typeOneY_def] using congrFun hd 1
  have hd2 : dπ (y 2) = -c₃ • (y 0 * y 1) := by
    simpa [dπ, y, typeOneY_def, typeOneY12_def] using congrFun hd 2
  have hd3 : dπ (y 3) = c₄ • (y 0 * y 2) + c₂ • (y 0 * y 1) := by
    simpa [dπ, y, typeOneY_def, typeOneY12_def, typeOneY13_def] using congrFun hd 3
  ext m
  fin_cases m <;>
  · dsimp
    simp only [typeOneZ12_def, typeOneZ13_def, typeOneZ14_def, typeOneZ23_def, typeOneZ24_def,
      typeOneZ34_def]
    rw [dualCoboundaryOp_fin4_of_mem_two typeOneBasis (typeOnePoissonBivector_mem c₁ c₂ c₃ c₄)
      (typeOneZ_pair_mem_two _ _), Fin.sum_univ_four]
    simp [-Module.Basis.coe_dualBasis, hd0, hd1, hd2, hd3, dπ, y, t1_ep2, ← typeOneZ_def]

/-- **Erratum #1 counterexample**: at `(c₁, c₂, c₃, c₄) = (0, 1, 0, 0)`, `π = y_{13}` is a
Poisson bivector satisfying `δ_π(z_{12}) = z_4 ≠ (-0) • z_3 + 0 • z_4`, refuting the literal
printed expression `-c_3 z_3 + c_4 z_4` on line 1562 of `Poisson-like-va.tex`. -/
theorem typeOne_dual_z12_erratum_counterexample :
    let π := typeOnePoissonBivector 0 1 0 0
    π = typeOneY13 ∧
    ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra π π = 0 ∧
    dualCoboundaryOp typeOneBasis π typeOneZ12 = typeOneZ 3 ∧
    dualCoboundaryOp typeOneBasis π typeOneZ12 ≠
      (-(0 : ℝ)) • typeOneZ 2 + (0 : ℝ) • typeOneZ 3 := by
  dsimp only
  have hπ : typeOnePoissonBivector 0 1 0 0 = typeOneY13 := by simp [typeOnePoissonBivector_def]
  have hval : dualCoboundaryOp typeOneBasis (typeOnePoissonBivector 0 1 0 0) typeOneZ12 =
      typeOneZ 3 := by
    simpa using congrFun (dualCoboundaryOp_typeOnePoisson_on_basis2 0 1 0 0) 0
  have hne : typeOneZ 3 ≠ 0 := by
    rw [← coe_typeOneDualExtBasis1 3]
    exact fun h ↦ typeOneDualExtBasis1.ne_zero 3 (Subtype.ext h)
  refine ⟨hπ, schoutenBracket_typeOnePoissonBivector_self 0 1 0 0, hval, ?_⟩
  rw [hval]; simpa using hne

/-- Action of `δ_π` on `[z_{123}, z_{124}, z_{134}, z_{234}]` of `TypeOneLieAlgebra*`
(lines 1563–1565). -/
theorem dualCoboundaryOp_typeOnePoisson_on_basis3 (c₁ c₂ c₃ c₄ : ℝ) :
    (fun m : Fin 4 ↦ dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄)
        (![typeOneZ123, typeOneZ124, typeOneZ134, typeOneZ234] m)) =
      ![c₄ • typeOneZ24 - c₂ • typeOneZ34, -c₃ • typeOneZ34, 0, 0] := by
  let dπ := coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
    (typeOnePoissonBivector c₁ c₂ c₃ c₄)
  let y : Fin 4 → ExteriorAlgebra ℝ TypeOneLieAlgebra :=
    fun i ↦ ExteriorAlgebra.ι ℝ (typeOneBasis i)
  have hd := coboundaryOp_typeOnePoisson_on_basis1 c₁ c₂ c₃ c₄
  have hd0 : dπ (y 0 * y 1) = 0 := by
    simpa [dπ, y, typeOneY_def, typeOneY12_def] using congrFun hd 0
  have hd1 : dπ (y 0 * y 2) = 0 := by
    simpa [dπ, y, typeOneY_def, typeOneY13_def] using congrFun hd 1
  have hd2 : dπ (y 0 * y 3) = 0 := by
    simpa [dπ, y, typeOneY_def, typeOneY14_def] using congrFun hd 2
  have hd3 : dπ (y 1 * y 2) = 0 := by
    simpa [dπ, y, typeOneY_def, typeOneY23_def] using congrFun hd 3
  have hd4 : dπ (y 1 * y 3) = c₄ • (y 0 * y 1 * y 2) := by
    simpa [dπ, y, typeOneY_def, typeOneY24_def, typeOneY123_def] using congrFun hd 4
  have hd5 : dπ (y 2 * y 3) = -c₂ • (y 0 * y 1 * y 2) - c₃ • (y 0 * y 1 * y 3) := by
    simpa [dπ, y, typeOneY_def, typeOneY34_def, typeOneY123_def, typeOneY124_def]
      using congrFun hd 5
  ext m
  fin_cases m <;>
  · dsimp
    simp only [typeOneZ123_def, typeOneZ124_def, typeOneZ134_def, typeOneZ234_def]
    rw [dualCoboundaryOp_fin4_of_mem_three typeOneBasis (typeOnePoissonBivector_mem c₁ c₂ c₃ c₄)
      (typeOneZ_triple_mem_three _ _ _)]
    change ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra _ (dπ (y 0 * y 1)) • _ +
      ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra _ (dπ (y 0 * y 2)) • _ +
      ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra _ (dπ (y 0 * y 3)) • _ +
      ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra _ (dπ (y 1 * y 2)) • _ +
      ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra _ (dπ (y 1 * y 3)) • _ +
      ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra _ (dπ (y 2 * y 3)) • _ = _
    rw [hd0, hd1, hd2, hd3, hd4, hd5]
    simp [-Module.Basis.coe_dualBasis, y, t1_ep3, ← typeOneZ24_def, ← typeOneZ34_def,
      ← typeOneZ_def, sub_eq_add_neg]

/-- Action of `δ_π` on `z_{1234} ∈ ⋀^4 (TypeOneLieAlgebra*)` (line 1566). -/
theorem dualCoboundaryOp_typeOnePoisson_z1234 (c₁ c₂ c₃ c₄ : ℝ) :
    dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄) typeOneZ1234 = 0 := by
  let dπ := coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
    (typeOnePoissonBivector c₁ c₂ c₃ c₄)
  let y : Fin 4 → ExteriorAlgebra ℝ TypeOneLieAlgebra :=
    fun i ↦ ExteriorAlgebra.ι ℝ (typeOneBasis i)
  have hd := coboundaryOp_typeOnePoisson_on_basis2 c₁ c₂ c₃ c₄
  have hd0 : dπ (y 0 * y 1 * y 2) = 0 := by
    simpa [dπ, y, typeOneY_def, typeOneY123_def] using congrFun hd 0
  have hd1 : dπ (y 0 * y 1 * y 3) = 0 := by
    simpa [dπ, y, typeOneY_def, typeOneY124_def] using congrFun hd 1
  have hd2 : dπ (y 0 * y 2 * y 3) = 0 := by
    simpa [dπ, y, typeOneY_def, typeOneY134_def] using congrFun hd 2
  have hd3 : dπ (y 1 * y 2 * y 3) = 0 := by
    simpa [dπ, y, typeOneY_def, typeOneY234_def] using congrFun hd 3
  rw [dualCoboundaryOp_fin4_of_mem_four typeOneBasis (typeOnePoissonBivector_mem c₁ c₂ c₃ c₄)
    typeOneZ1234_mem_four]
  change ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra _ (dπ (y 0 * y 1 * y 2)) • _ +
    ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra _ (dπ (y 0 * y 1 * y 3)) • _ +
    ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra _ (dπ (y 0 * y 2 * y 3)) • _ +
    ExteriorAlgebra.exteriorPairing ℝ TypeOneLieAlgebra _ (dπ (y 1 * y 2 * y 3)) • _ = 0
  rw [hd0, hd1, hd2, hd3]
  simp

private lemma toMatrix_transpose_typeOneDualPiece2 (c₁ c₂ c₃ c₄ : ℝ) :
    (LinearMap.toMatrix typeOneDualExtBasis2 typeOneDualExtBasis1
      (gradedPieceHom
        (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra)) (-1)
        (dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄))
        (typeOnePoissonDualIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 2))ᵀ =
      (typeOneMat12 c₂ c₃ c₄)ᵀ := by
  let f := gradedPieceHom
    (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra)) (-1)
    (dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄))
    (typeOnePoissonDualIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 2
  have hb := dualCoboundaryOp_typeOnePoisson_on_basis2 c₁ c₂ c₃ c₄
  have hc2 := coe_typeOneDualExtBasis1 2
  have hc3 := coe_typeOneDualExtBasis1 3
  have hf : ∀ m : Fin 6,
      (f (typeOneDualExtBasis2 m) : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) =
        ![-c₃ • typeOneZ 2 + c₂ • typeOneZ 3, c₄ • typeOneZ 3, 0, 0, 0, 0] m := fun m ↦ by
    simpa [f, congrFun coe_typeOneDualExtBasis2 m] using congrFun hb m
  have hf0 : f (typeOneDualExtBasis2 0) =
      -c₃ • typeOneDualExtBasis1 2 + c₂ • typeOneDualExtBasis1 3 :=
    Subtype.ext (by simpa [hc2, hc3] using hf 0)
  have hf1 : f (typeOneDualExtBasis2 1) = c₄ • typeOneDualExtBasis1 3 :=
    Subtype.ext (by simpa [hc3] using hf 1)
  have hf2 : f (typeOneDualExtBasis2 2) = 0 := Subtype.ext (hf 2)
  have hf3 : f (typeOneDualExtBasis2 3) = 0 := Subtype.ext (hf 3)
  have hf4 : f (typeOneDualExtBasis2 4) = 0 := Subtype.ext (hf 4)
  have hf5 : f (typeOneDualExtBasis2 5) = 0 := Subtype.ext (hf 5)
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, Matrix.transpose_apply]
  change (typeOneDualExtBasis1.repr (f (typeOneDualExtBasis2 i))) j = typeOneMat12 c₂ c₃ c₄ j i
  fin_cases i <;> fin_cases j <;> simp [hf0, hf1, hf2, hf3, hf4, hf5, typeOneMat12_def]

private lemma toMatrix_transpose_typeOneDualPiece3 (c₁ c₂ c₃ c₄ : ℝ) :
    (LinearMap.toMatrix typeOneDualExtBasis3 typeOneDualExtBasis2
      (gradedPieceHom
        (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra)) (-1)
        (dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄))
        (typeOnePoissonDualIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 3))ᵀ =
      (typeOneMat23 c₂ c₃ c₄)ᵀ := by
  let f := gradedPieceHom
    (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra)) (-1)
    (dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄))
    (typeOnePoissonDualIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 3
  have hb := dualCoboundaryOp_typeOnePoisson_on_basis3 c₁ c₂ c₃ c₄
  have hc4 := congrFun coe_typeOneDualExtBasis2 4
  have hc5 := congrFun coe_typeOneDualExtBasis2 5
  have hf : ∀ m : Fin 4,
      (f (typeOneDualExtBasis3 m) : ExteriorAlgebra ℝ (Module.Dual ℝ TypeOneLieAlgebra)) =
        ![c₄ • typeOneZ24 - c₂ • typeOneZ34, -c₃ • typeOneZ34, 0, 0] m := fun m ↦ by
    simpa [f, congrFun coe_typeOneDualExtBasis3 m] using congrFun hb m
  have hf0 : f (typeOneDualExtBasis3 0) =
      c₄ • typeOneDualExtBasis2 4 - c₂ • typeOneDualExtBasis2 5 :=
    Subtype.ext (by simpa [hc4, hc5] using hf 0)
  have hf1 : f (typeOneDualExtBasis3 1) = -c₃ • typeOneDualExtBasis2 5 :=
    Subtype.ext (by simpa [hc5] using hf 1)
  have hf2 : f (typeOneDualExtBasis3 2) = 0 := Subtype.ext (hf 2)
  have hf3 : f (typeOneDualExtBasis3 3) = 0 := Subtype.ext (hf 3)
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, Matrix.transpose_apply]
  change (typeOneDualExtBasis2.repr (f (typeOneDualExtBasis3 i))) j = typeOneMat23 c₂ c₃ c₄ j i
  fin_cases i <;> fin_cases j <;> simp [hf0, hf1, hf2, hf3, typeOneMat23_def]

private lemma finrank_range_typeOneDualPiece2 (c₁ c₂ c₃ c₄ : ℝ) :
    Module.finrank ℝ (LinearMap.range (gradedPieceHom
      (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra)) (-1)
      (dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄))
      (typeOnePoissonDualIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 2)) =
      (typeOneSubmat c₂ c₃ c₄).rank :=
  (dualLie_finrank_range_eq_rank_toMatrix_transpose typeOneDualExtBasis2 typeOneDualExtBasis1
    (gradedPieceHom _ (-1) _ (typeOnePoissonDualIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 2)).trans
    (by rw [toMatrix_transpose_typeOneDualPiece2, Matrix.rank_transpose, rank_typeOneMat12])

private lemma finrank_range_typeOneDualPiece3 (c₁ c₂ c₃ c₄ : ℝ) :
    Module.finrank ℝ (LinearMap.range (gradedPieceHom
      (TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra)) (-1)
      (dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄))
      (typeOnePoissonDualIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 3)) =
      (typeOneSubmat c₂ c₃ c₄).rank :=
  (dualLie_finrank_range_eq_rank_toMatrix_transpose typeOneDualExtBasis3 typeOneDualExtBasis2
    (gradedPieceHom _ (-1) _ (typeOnePoissonDualIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 3)).trans
    (by rw [toMatrix_transpose_typeOneDualPiece3, Matrix.rank_transpose, rank_typeOneMat23])

/-- Complete dimension, image-dimension, and Betti-number table of Example 4.1
(`lines 1570–1582`): for `r := (typeOneSubmat c₂ c₃ c₄).rank`, the homogeneous dimensions are
`(1, 4, 6, 4, 1)`, the image dimensions of `δ_π` are `(0, 0, r, r, 0)`, and the generalized
Poisson Betti numbers are `(1, 4 - r, 2 * (3 - r), 4 - r, 1)` at `j = 0, 1, 2, 3, 4`. -/
theorem typeOne_dual_table (c₁ c₂ c₃ c₄ : ℝ) :
    let ℒ := TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra)
    let δ := dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄)
    let hδ := typeOnePoissonDualIsCoboundaryOp c₁ c₂ c₃ c₄
    let r := (typeOneSubmat c₂ c₃ c₄).rank
    (Module.finrank ℝ (ℒ 0) = 1 ∧ Module.finrank ℝ (ℒ 1) = 4 ∧
     Module.finrank ℝ (ℒ 2) = 6 ∧ Module.finrank ℝ (ℒ 3) = 4 ∧
     Module.finrank ℝ (ℒ 4) = 1) ∧
    (Module.finrank ℝ (LinearMap.range (gradedPieceHom ℒ (-1) δ hδ.map_mem 0)) = 0 ∧
     Module.finrank ℝ (LinearMap.range (gradedPieceHom ℒ (-1) δ hδ.map_mem 1)) = 0 ∧
     Module.finrank ℝ (LinearMap.range (gradedPieceHom ℒ (-1) δ hδ.map_mem 2)) = r ∧
     Module.finrank ℝ (LinearMap.range (gradedPieceHom ℒ (-1) δ hδ.map_mem 3)) = r ∧
     Module.finrank ℝ (LinearMap.range (gradedPieceHom ℒ (-1) δ hδ.map_mem 4)) = 0) ∧
    (Module.finrank ℝ (GeneralizedPoissonCohomology ℒ (-1) δ hδ 0) = 1 ∧
     Module.finrank ℝ (GeneralizedPoissonCohomology ℒ (-1) δ hδ 1) = 4 - r ∧
     Module.finrank ℝ (GeneralizedPoissonCohomology ℒ (-1) δ hδ 2) = 2 * (3 - r) ∧
     Module.finrank ℝ (GeneralizedPoissonCohomology ℒ (-1) δ hδ 3) = 4 - r ∧
     Module.finrank ℝ (GeneralizedPoissonCohomology ℒ (-1) δ hδ 4) = 1) := by
  intro ℒ δ hδ r
  dsimp only [ℒ, δ, r]
  let 𝒢 := TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra)
  have hd0 : Module.finrank ℝ (𝒢 0) = 1 := by
    rw [Module.finrank_eq_card_basis typeOneDualExtBasis0]; rfl
  have hd1 : Module.finrank ℝ (𝒢 1) = 4 := by
    rw [Module.finrank_eq_card_basis typeOneDualExtBasis1]; rfl
  have hd2 : Module.finrank ℝ (𝒢 2) = 6 := by
    rw [Module.finrank_eq_card_basis typeOneDualExtBasis2]; rfl
  have hd3 : Module.finrank ℝ (𝒢 3) = 4 := by
    rw [Module.finrank_eq_card_basis typeOneDualExtBasis3]; rfl
  have hd4 : Module.finrank ℝ (𝒢 4) = 1 := by
    rw [Module.finrank_eq_card_basis typeOneDualExtBasis4]; rfl
  have _ : Module.Finite ℝ (𝒢 0) := Module.Finite.of_basis typeOneDualExtBasis0
  have _ : Module.Finite ℝ (𝒢 1) := Module.Finite.of_basis typeOneDualExtBasis1
  have _ : Module.Finite ℝ (𝒢 2) := Module.Finite.of_basis typeOneDualExtBasis2
  have _ : Module.Finite ℝ (𝒢 3) := Module.Finite.of_basis typeOneDualExtBasis3
  have _ : Module.Finite ℝ (𝒢 4) := Module.Finite.of_basis typeOneDualExtBasis4
  have him0 : Module.finrank ℝ (LinearMap.range (gradedPieceHom 𝒢 (-1) _ hδ.map_mem 0)) = 0 := by
    have hbot : 𝒢 (0 + (-1)) = ⊥ := TauCeti.ExteriorAlgebra.integerGrading_of_neg (by decide)
    have : Subsingleton (𝒢 (0 + (-1))) := hbot ▸ inferInstanceAs (Subsingleton (⊥ : Submodule ℝ _))
    have hle := Submodule.finrank_le (LinearMap.range (gradedPieceHom 𝒢 (-1) _ hδ.map_mem 0))
    rw [Module.finrank_zero_of_subsingleton (R := ℝ) (M := 𝒢 (0 + (-1)))] at hle; omega
  have him1 : Module.finrank ℝ (LinearMap.range (gradedPieceHom 𝒢 (-1) _ hδ.map_mem 1)) = 0 := by
    have hzero : gradedPieceHom 𝒢 (-1) _ hδ.map_mem 1 = 0 :=
      typeOneDualExtBasis1.ext fun i ↦ Subtype.ext (by simp [coe_typeOneDualExtBasis1])
    rw [hzero, LinearMap.range_zero, finrank_bot]
  have him2 := finrank_range_typeOneDualPiece2 c₁ c₂ c₃ c₄
  have him3 := finrank_range_typeOneDualPiece3 c₁ c₂ c₃ c₄
  have him4 : Module.finrank ℝ (LinearMap.range (gradedPieceHom 𝒢 (-1) _ hδ.map_mem 4)) = 0 := by
    have hzero : gradedPieceHom 𝒢 (-1) _ hδ.map_mem 4 = 0 :=
      typeOneDualExtBasis4.ext fun i ↦ Subtype.ext (by
        fin_cases i
        simpa [coe_typeOneDualExtBasis4] using dualCoboundaryOp_typeOnePoisson_z1234 c₁ c₂ c₃ c₄)
    rw [hzero, LinearMap.range_zero, finrank_bot]
  have him5 :
      Module.finrank ℝ (LinearMap.range (gradedPieceHom 𝒢 (-1) _ hδ.map_mem (4 - (-1)))) = 0 := by
    have hbot : 𝒢 (4 - (-1)) = ⊥ := by
      dsimp only [𝒢]
      rw [show (4 : ℤ) - (-1) = ((5 : ℕ) : ℤ) by rfl,
        TauCeti.ExteriorAlgebra.integerGrading_natCast]
      exact exteriorPower_dual_eq_bot_of_card_lt typeOneBasis (by simp)
    have : Subsingleton (𝒢 (4 - (-1))) := hbot ▸ inferInstanceAs (Subsingleton (⊥ : Submodule ℝ _))
    have hrn :=
      LinearMap.finrank_range_add_finrank_ker (gradedPieceHom 𝒢 (-1) _ hδ.map_mem (4 - (-1)))
    rw [Module.finrank_zero_of_subsingleton (R := ℝ) (M := 𝒢 (4 - (-1)))] at hrn; omega
  have hr_le : (typeOneSubmat c₂ c₃ c₄).rank ≤ 2 := Matrix.rank_le_height (typeOneSubmat c₂ c₃ c₄)
  have hb0 := finrank_generalizedPoissonCohomology_add_ranges hδ 0
  have hb1 := finrank_generalizedPoissonCohomology_add_ranges hδ 1
  have hb2 := finrank_generalizedPoissonCohomology_add_ranges hδ 2
  have hb3 := finrank_generalizedPoissonCohomology_add_ranges hδ 3
  have hb4 := finrank_generalizedPoissonCohomology_add_ranges hδ 4
  have h1m : (0 : ℤ) - (-1) = 1 := rfl
  have h2m : (1 : ℤ) - (-1) = 2 := rfl
  have h3m : (2 : ℤ) - (-1) = 3 := rfl
  have h4m : (3 : ℤ) - (-1) = 4 := rfl
  dsimp only [𝒢] at hd0 hd1 hd2 hd3 hd4 him0 him1 him4 him5
  rw [h1m] at hb0; rw [h2m] at hb1; rw [h3m] at hb2; rw [h4m] at hb3
  rw [him0, him1, hd0] at hb0; rw [him1, him2, hd1] at hb1; rw [him2, him3, hd2] at hb2
  rw [him3, him4, hd3] at hb3; rw [him4, him5, hd4] at hb4
  refine ⟨⟨hd0, hd1, hd2, hd3, hd4⟩, ⟨him0, him1, him2, him3, him4⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Double-complex commutation `δ_π ∘ₗ d = 0` at every stage of `TypeOneLieAlgebra*`
(line 1606). -/
theorem dualCoboundaryOp_comp_diff_typeOnePoisson (c₁ c₂ c₃ c₄ : ℝ) :
    dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄) ∘ₗ
      ChevalleyEilenberg.diff typeOneBasis = 0 := by
  let δ := dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄)
  let d := ChevalleyEilenberg.diff typeOneBasis
  have hd2 := diff_typeOne_basis2
  have hδ2 := dualCoboundaryOp_typeOnePoisson_on_basis2 c₁ c₂ c₃ c₄
  have hδ3 := dualCoboundaryOp_typeOnePoisson_on_basis3 c₁ c₂ c₃ c₄
  have hδ4 := dualCoboundaryOp_typeOnePoisson_z1234 c₁ c₂ c₃ c₄
  refine fin4_dual_linearMap_eq_zero typeOneBasis (δ ∘ₗ d) (by simp [d]) (fun i ↦ ?_)
    (fun {i j} hij ↦ ?_) (fun {i j k} hij hjk ↦ ?_) ?_
  · have hδz24 : δ typeOneZ24 = 0 := by simpa [δ] using congrFun hδ2 4
    have hδz34 : δ typeOneZ34 = 0 := by simpa [δ] using congrFun hδ2 5
    change δ (d (typeOneZ i)) = 0
    fin_cases i <;> simp [d, diff_t1z0, diff_t1z1, diff_t1z2, diff_t1z3, hδz24, hδz34]
  · have h12 : d (typeOneZ 0 * typeOneZ 1) = typeOneZ134 := by
      rw [← typeOneZ12_def]; simpa [d] using congrFun hd2 0
    have h13 : d (typeOneZ 0 * typeOneZ 2) = typeOneZ234 := by
      rw [← typeOneZ13_def]; simpa [d] using congrFun hd2 1
    have h14 : d (typeOneZ 0 * typeOneZ 3) = 0 := by
      rw [← typeOneZ14_def]; simpa [d] using congrFun hd2 2
    have h23 : d (typeOneZ 1 * typeOneZ 2) = 0 := by
      rw [← typeOneZ23_def]; simpa [d] using congrFun hd2 3
    have h24 : d (typeOneZ 1 * typeOneZ 3) = 0 := by
      rw [← typeOneZ24_def]; simpa [d] using congrFun hd2 4
    have h34 : d (typeOneZ 2 * typeOneZ 3) = 0 := by
      rw [← typeOneZ34_def]; simpa [d] using congrFun hd2 5
    have hδz134 : δ typeOneZ134 = 0 := by simpa [δ] using congrFun hδ3 2
    have hδz234 : δ typeOneZ234 = 0 := by simpa [δ] using congrFun hδ3 3
    change δ (d (typeOneZ i * typeOneZ j)) = 0
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [h12, h13, h14, h23, h24, h34, hδz134, hδz234]
  · change δ (d (typeOneZ i * typeOneZ j * typeOneZ k)) = 0
    have hm : d (typeOneZ i * typeOneZ j * typeOneZ k) ∈ ⋀[ℝ]^4 (Module.Dual ℝ TypeOneLieAlgebra) :=
      ChevalleyEilenberg.diff_mem_exteriorPower typeOneBasis (typeOneZ_triple_mem_three i j k)
    have hm' : d (typeOneZ i * typeOneZ j * typeOneZ k) ∈
        TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 4 := by
      rwa [show (4 : ℤ) = (4 : ℕ) by rfl, TauCeti.ExteriorAlgebra.integerGrading_natCast]
    let y : TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ TypeOneLieAlgebra) 4 :=
      ⟨d (typeOneZ i * typeOneZ j * typeOneZ k), hm'⟩
    have hy := congrArg Subtype.val (typeOneDualExtBasis4.sum_repr y).symm
    rw [Submodule.coe_sum, Fin.sum_univ_one] at hy
    simp only [Submodule.coe_smul, coe_typeOneDualExtBasis4] at hy
    change d (typeOneZ i * typeOneZ j * typeOneZ k) = _ at hy
    rw [hy, map_smul, hδ4, smul_zero]
  · change δ (d typeOneZ1234) = 0
    have hm : d typeOneZ1234 ∈ ⋀[ℝ]^5 (Module.Dual ℝ TypeOneLieAlgebra) :=
      ChevalleyEilenberg.diff_mem_exteriorPower typeOneBasis typeOneZ1234_mem_four
    rw [exteriorPower_dual_eq_bot_of_card_lt typeOneBasis (by simp), Submodule.mem_bot] at hm
    rw [hm, map_zero]

/-- Double-complex commutation `d ∘ₗ δ_π = 0` at every stage of `TypeOneLieAlgebra*`
(line 1606). -/
theorem diff_comp_dualCoboundaryOp_typeOnePoisson (c₁ c₂ c₃ c₄ : ℝ) :
    ChevalleyEilenberg.diff typeOneBasis ∘ₗ
      dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄) = 0 := by
  let δ := dualCoboundaryOp typeOneBasis (typeOnePoissonBivector c₁ c₂ c₃ c₄)
  let d := ChevalleyEilenberg.diff typeOneBasis
  have hd2 := diff_typeOne_basis2
  have hδ2 := dualCoboundaryOp_typeOnePoisson_on_basis2 c₁ c₂ c₃ c₄
  have hδ3 := dualCoboundaryOp_typeOnePoisson_on_basis3 c₁ c₂ c₃ c₄
  have hδ4 := dualCoboundaryOp_typeOnePoisson_z1234 c₁ c₂ c₃ c₄
  refine fin4_dual_linearMap_eq_zero typeOneBasis (d ∘ₗ δ) (by simp [δ]) (fun i ↦ ?_)
    (fun {i j} hij ↦ ?_) (fun {i j k} hij hjk ↦ ?_) ?_
  · change d (δ (ExteriorAlgebra.ι ℝ (typeOneBasis.dualBasis i))) = 0
    rw [← typeOneZ_def, dualCoboundaryOp_typeOnePoisson_apply_z, map_zero]
  · have hδ12 : δ (typeOneZ 0 * typeOneZ 1) = -c₃ • typeOneZ 2 + c₂ • typeOneZ 3 := by
      rw [← typeOneZ12_def]; simpa [δ] using congrFun hδ2 0
    have hδ13 : δ (typeOneZ 0 * typeOneZ 2) = c₄ • typeOneZ 3 := by
      rw [← typeOneZ13_def]; simpa [δ] using congrFun hδ2 1
    have hδ14 : δ (typeOneZ 0 * typeOneZ 3) = 0 := by
      rw [← typeOneZ14_def]; simpa [δ] using congrFun hδ2 2
    have hδ23 : δ (typeOneZ 1 * typeOneZ 2) = 0 := by
      rw [← typeOneZ23_def]; simpa [δ] using congrFun hδ2 3
    have hδ24 : δ (typeOneZ 1 * typeOneZ 3) = 0 := by
      rw [← typeOneZ24_def]; simpa [δ] using congrFun hδ2 4
    have hδ34 : δ (typeOneZ 2 * typeOneZ 3) = 0 := by
      rw [← typeOneZ34_def]; simpa [δ] using congrFun hδ2 5
    change d (δ (typeOneZ i * typeOneZ j)) = 0
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide)
            | simp [hδ12, hδ13, hδ14, hδ23, hδ24, hδ34, d, diff_t1z2, diff_t1z3]
  · have hδz123 : δ typeOneZ123 = c₄ • typeOneZ24 - c₂ • typeOneZ34 := by
      simpa [δ] using congrFun hδ3 0
    have hδz124 : δ typeOneZ124 = -c₃ • typeOneZ34 := by simpa [δ] using congrFun hδ3 1
    have hδz134 : δ typeOneZ134 = 0 := by simpa [δ] using congrFun hδ3 2
    have hδz234 : δ typeOneZ234 = 0 := by simpa [δ] using congrFun hδ3 3
    have hdz24 : d typeOneZ24 = 0 := by simpa [d] using congrFun hd2 4
    have hdz34 : d typeOneZ34 = 0 := by simpa [d] using congrFun hd2 5
    change d (δ (typeOneZ i * typeOneZ j * typeOneZ k)) = 0
    have hi : i = 0 ∨ i = 1 := by omega
    have hk : k = 2 ∨ k = 3 := by omega
    rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
    · have hj : j = 1 := by omega
      subst hj; rw [← typeOneZ123_def, hδz123]; simp [hdz24, hdz34]
    · have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · rw [← typeOneZ124_def, hδz124]; simp [hdz34]
      · rw [← typeOneZ134_def, hδz134, map_zero]
    · omega
    · have hj : j = 2 := by omega
      subst hj; rw [← typeOneZ234_def, hδz234, map_zero]
  · change d (δ typeOneZ1234) = 0
    rw [hδ4, map_zero]

end TypeOneDualExample

end Papers.arxiv_2306_17409
