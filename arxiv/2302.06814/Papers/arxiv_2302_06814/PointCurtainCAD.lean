/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Zak P. Tonks, Ali K.
   Uncu, "A Poly-algorithmic Approach to Quantifier Elimination", arXiv:2302.06814,
   https://arxiv.org/abs/2302.06814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06814.AnalyticResultantLifting
public import Papers.arxiv_2302_06814.TarskiCAD
public import TauCeti.Geometry.RealAlgebraic.CAD.Lazard.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Geometry.RealAlgebraic.LazardInvariant
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Analytic
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Semialgebraic
import TauCeti.Geometry.RealAlgebraic.Stack.Map

/-!
# Cylindrical Algebraic Decomposition, Equational Constraints, and Point-Curtain Lifting

This module formalizes Section 3 (`main.tex:244-360`) of Davenport–Tonks–Uncu
(`arXiv:2302.06814`), including:

* **Sign-invariant CAD quantifier elimination** (`main.tex:251-259`): sample-point truth
  determination for `Q = ∃` (`cad_exists_step`), `Q = ∀` (`cad_forall_step`), and general
  quantifier blocks (`cad_quantifier_step`), the Tarski-formula disjunction over true base cells
  `⋁_{i : Φ₀(Cᵢ) ≡ true} TF(Cᵢ)` (`cad_qe_tarski_formula_disjunction`,
  `cad_qe_tarski_formula_disjunction_tarski`), and full CAD quantifier elimination
  (`exists_isQESolution_cad`, and `exists_isQESolution_cad_tarski` preserving
  `RealFormula.IsTarski`).
* **Equational constraints, Gröbner bases, and Partial CAD** (`main.tex:274-292, 332-345`):
  truth-invariance on the EC variety (`truthInvariantOn_ec_of_signInvariant_on_zeroSet`), ideal
  variety invariance under Gröbner-basis replacement (`zeroSet_iInter_eq_of_ideal_span_eq`),
  McCallum resultant propagation (`resultant_eval_eq_zero_of_common_root`), and Partial CAD early
  truth propagation (`partial_cad_exists_early_true`, `partial_cad_forall_early_false`).
* **Theorem 1 (`thm:point-curtains`, `main.tex:353-354`)**: over a base analytic CAD on which the
  equational-constraint Lazard projection `P_L^{{f}}` has constant Lazard valuation, if `f` has
  only point-curtains then the base CAD lifts to a sign-invariant CAD for `f` everywhere and for
  every problem polynomial `g ∈ A` on the variety `V_f` (`point_curtain_ec_lazard_cad_lift`,
  `exists_signInvariant_cad_of_pointCurtains`,
  `exists_signInvariant_cad_of_pointCurtains_irreducible`,
  `exists_local_stack_at_isolated_pointCurtain`).
* **Remark 1 and sharpness counterexamples** (`main.tex:356-357`):
  - `remark1_signInvariant_not_lazardInvariant`: sign-invariance over a point-curtain fiber does
    not imply Lazard-valuation invariance (`f(x, y, z) = x z + y`, `g(x, y, z) = y (z - 1) + x`).
  - `nonPointCurtain_ec_lazardProjection_insufficient`: for a 1-dimensional curtain
    `f(w, x, y, z) = w z + x`, `P_L^{{f}}` has constant Lazard valuation on `{(0, 0, y)}` yet
    no continuous strictly ordered stack over `{(0, 0, y)}` makes `g(w, x, y, z) = z² - y`
    sign-invariant on `V_f`.
* **Non-vacuity witness** (`thm_point_curtains_nonvacuity_witness`): joint instantiation of
  Theorem 1 on the concrete irreducible point-curtain polynomial `f(x, y, z) = x z + y` and
  `g(x, y, z) = z² - x - 1`.

## Main results

* `Papers.arxiv_2302_06814.point_curtain_ec_lazard_cad_lift`
* `Papers.arxiv_2302_06814.exists_signInvariant_cad_of_pointCurtains`
* `Papers.arxiv_2302_06814.exists_signInvariant_cad_of_pointCurtains_irreducible`
* `Papers.arxiv_2302_06814.exists_local_stack_at_isolated_pointCurtain`
* `Papers.arxiv_2302_06814.remark1_signInvariant_not_lazardInvariant`
* `Papers.arxiv_2302_06814.nonPointCurtain_ec_lazardProjection_insufficient`
* `Papers.arxiv_2302_06814.cad_exists_step`
* `Papers.arxiv_2302_06814.cad_forall_step`
* `Papers.arxiv_2302_06814.cad_qe_tarski_formula_disjunction`
* `Papers.arxiv_2302_06814.cad_qe_tarski_formula_disjunction_tarski`
* `Papers.arxiv_2302_06814.exists_isQESolution_cad`
* `Papers.arxiv_2302_06814.exists_isQESolution_cad_tarski`
* `Papers.arxiv_2302_06814.thm_point_curtains_nonvacuity_witness`
-/

public section

namespace Papers.arxiv_2302_06814

open Function Set

/-! ### Helper lemmas on `Fin.revPerm`, semialgebraic singletons, and point-curtain stacks -/

private lemma fin_revPerm_symm_eq (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)).symm = Fin.revPerm := by
  ext i
  simp

private lemma isSemialgebraic_singleton_real {n : ℕ} (α : Fin n → ℝ) :
    TauCeti.IsSemialgebraic ({α} : Set (Fin n → ℝ)) := by
  have heq : ({α} : Set (Fin n → ℝ)) =
      ⋂ j : Fin n, {x : Fin n → ℝ |
        MvPolynomial.eval x (MvPolynomial.X j) = MvPolynomial.eval x (MvPolynomial.C (α j))} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      MvPolynomial.eval_X, MvPolynomial.eval_C, funext_iff]
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun j ↦
    TauCeti.isSemialgebraic_eval_eq (MvPolynomial.X j) (MvPolynomial.C (α j))

private lemma fin_revPerm_symm_eq_rev (n : ℕ) :
    (Fin.revPerm.symm : Fin n → Fin n) = Fin.rev := by
  ext i
  simp

private lemma eval_rename_revPerm_snoc {n : ℕ} (h : MvPolynomial (Fin (n + 1)) ℝ)
    (y : Fin (n + 1) → ℝ) :
    MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm h) =
      MvPolynomial.eval (Fin.snoc (Fin.tail y ∘ Fin.revPerm.symm) (y 0)) h := by
  rw [MvPolynomial.eval_rename, fin_revPerm_symm_eq_rev, fin_revPerm_symm_eq_rev,
    Fin.snoc_tail_comp_rev]

private lemma fin_revPerm_succ_eq_castSucc_revPerm {n : ℕ} (j : Fin n) :
    Fin.revPerm j.succ = (Fin.revPerm j).castSucc := by
  ext
  simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
  omega

/-- Over a singleton base `{α} ⊆ ℝⁿ`, the finitely many distinct real roots of all
non-identically-zero univariate specializations `(lastVarEquiv n g).map (eval α)` (`g ∈ A`)
define a `TauCeti.IsSemialgebraicStack {α} θ` whose ambient stack cells make every `g ∈ A`
(evaluated at `Fin.snoc α t`) sign-invariant. -/
theorem exists_semialgebraicStack_signInvariant_singleton {n : ℕ}
    (α : Fin n → ℝ) (A : Finset (MvPolynomial (Fin (n + 1)) ℝ)) :
    ∃ (k : ℕ) (θ : Fin k → ({α} : Set (Fin n → ℝ)) → ℝ),
      TauCeti.IsSemialgebraicStack ({α} : Set (Fin n → ℝ)) θ ∧
      ∀ g ∈ A, ∀ V ∈ TauCeti.stackCells ({α} : Set (Fin n → ℝ)) θ,
        TauCeti.SignInvariant
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval (Fin.snoc (Fin.tail y) (y 0)) g) V := by
  classical
  let roots : Finset ℝ :=
    A.biUnion fun g ↦ ((lastVarEquiv n g).map (MvPolynomial.eval α)).roots.toFinset
  let k : ℕ := roots.card
  let r : Fin k ↪o ℝ := roots.orderEmbOfFin rfl
  let θ : Fin k → ({α} : Set (Fin n → ℝ)) → ℝ := fun i _ ↦ r i
  have hstack : TauCeti.IsSemialgebraicStack ({α} : Set (Fin n → ℝ)) θ := by
    have h := TauCeti.isSemialgebraicStack_eval (isSemialgebraic_singleton_real α)
      (fun i : Fin k ↦ MvPolynomial.C (r i)) (fun _ _ ↦ by
        intro a b hab
        simpa only [MvPolynomial.eval_C] using r.strictMono hab)
    simpa only [MvPolynomial.eval_C] using h
  refine ⟨k, θ, hstack, fun g hg V hV ↦ ?_⟩
  let pg : Polynomial ℝ := (lastVarEquiv n g).map (MvPolynomial.eval α)
  have heval_V : ∀ y ∈ V,
      MvPolynomial.eval (Fin.snoc (Fin.tail y) (y 0)) g = pg.eval (y 0) := by
    intro y hy
    have htail : Fin.tail y = α := by
      have himg : Fin.tail '' V = {α} :=
        TauCeti.image_tail_of_mem_stackCells hstack.strictMono hV
      have hmem : Fin.tail y ∈ ({α} : Set (Fin n → ℝ)) := himg ▸ Set.mem_image_of_mem _ hy
      exact Set.mem_singleton_iff.mp hmem
    rw [htail, eval_map_lastVarEquiv]
  by_cases hpg : pg = 0
  · have hzero : Set.EqOn
        (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval (Fin.snoc (Fin.tail y) (y 0)) g)
        (fun _ ↦ (0 : ℝ)) V := by
      intro y hy
      dsimp only
      rw [heval_V y hy, hpg, Polynomial.eval_zero]
    exact (TauCeti.signInvariant_const 0).congr hzero.symm
  · rcases TauCeti.mem_stackCells.mp hV with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · -- Section over `{α}` is a singleton `{Fin.cons (r i) α}`, hence trivially sign-invariant.
      rw [TauCeti.signInvariant_def]
      intro y₁ hy₁ y₂ hy₂
      rcases hy₁ with ⟨⟨⟨x₁, hx₁⟩, t₁⟩, ht₁, rfl⟩
      rcases hy₂ with ⟨⟨⟨x₂, hx₂⟩, t₂⟩, ht₂, rfl⟩
      rw [TauCeti.mem_sectionSet] at ht₁ ht₂
      have hx₁' : x₁ = α := Set.mem_singleton_iff.mp hx₁
      have hx₂' : x₂ = α := Set.mem_singleton_iff.mp hx₂
      subst hx₁'; subst hx₂'
      have ht : t₁ = t₂ := ht₁.symm.trans ht₂
      subst ht
      rfl
    · -- Sector over `{α}` is connected and misses all roots of `pg`.
      have hconnV : IsPreconnected (TauCeti.cylinder ({α} : Set (Fin n → ℝ)) ''
          TauCeti.sectorSet θ j) :=
        (TauCeti.isConnected_of_mem_stackCells isConnected_singleton hstack.continuous
          hstack.strictMono (TauCeti.mem_stackCells.mpr (Or.inr ⟨j, rfl⟩))).isPreconnected
      have hcont : ContinuousOn
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval (Fin.snoc (Fin.tail y) (y 0)) g)
          (TauCeti.cylinder ({α} : Set (Fin n → ℝ)) '' TauCeti.sectorSet θ j) := by
        have hsnoc : Continuous
            (fun y : Fin (n + 1) → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) (Fin.tail y) (y 0)) := by
          rw [continuous_pi_iff]
          intro m
          refine Fin.lastCases ?_ (fun l ↦ ?_) m
          · simpa only [Fin.snoc_last] using continuous_apply (0 : Fin (n + 1))
          · simpa only [Fin.snoc_castSucc, Fin.tail_def] using continuous_apply l.succ
        exact ((MvPolynomial.continuous_eval g).comp hsnoc).continuousOn
      refine hconnV.signInvariant_of_eq_zero_iff hcont fun y₁ hy₁ y₂ hy₂ ↦ ?_
      have hne : ∀ y ∈ TauCeti.cylinder ({α} : Set (Fin n → ℝ)) '' TauCeti.sectorSet θ j,
          MvPolynomial.eval (Fin.snoc (Fin.tail y) (y 0)) g ≠ 0 := by
        intro y hy h0
        rw [heval_V y hy] at h0
        have hmem_roots : y 0 ∈ roots := by
          refine Finset.mem_biUnion.mpr ⟨g, hg, Multiset.mem_toFinset.mpr ?_⟩
          exact (Polynomial.mem_roots hpg).mpr h0
        have hrange : y 0 ∈ Set.range r := by
          rw [Finset.range_orderEmbOfFin]
          exact hmem_roots
        obtain ⟨i, hi⟩ := hrange
        rcases hy with ⟨⟨x, t⟩, hsec, rfl⟩
        rw [TauCeti.cylinder_def, Fin.cons_zero] at hi
        rw [TauCeti.mem_sectorSet] at hsec
        rcases lt_or_ge i.castSucc j with hlt | hge
        · exact (hsec.1 i hlt).ne hi
        · exact (hsec.2 i hge).ne' hi
      exact iff_of_false (hne y₁ hy₁) (hne y₂ hy₂)

/-! ### Theorem 1 (`thm:point-curtains`, `main.tex:353-354`) -/

/-- **Equational-constraint Lazard CAD lifting under point-curtains (Theorem 1,
`thm:point-curtains`, `main.tex:353-354`)**:
Given an analytic CAD `𝒟` of `ℝⁿ` on which every polynomial in
`P_L^{{f}} = ecLazardProjection (lastVarEquiv n f) E (A.image (lastVarEquiv n))` (reindexed to
match `TauCeti.IsCAD`'s reversed coordinate convention `Fin.revPerm`) has constant Lazard
valuation, if every curtain of `f` is a point-curtain (`OnlyPointCurtains f`), then `𝒟` lifts
to a cylindrical algebraic decomposition `𝒞` of `ℝⁿ⁺¹` with `Fin.tail '' 𝒞 = 𝒟` such that:
1. `f` (in reversed CAD coordinates) is `SignInvariant` on every cell `U ∈ 𝒞`;
2. every `g ∈ A` (in reversed CAD coordinates) is `SignInvariant` on every cell `U ∈ 𝒞`
   contained in the variety `zeroSet (rename Fin.revPerm.symm f)`. -/
theorem point_curtain_ec_lazard_cad_lift {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) (A : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    {E : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    (hE : ({lastVarEquiv n f} : Finset _).IsIrreducibleBasis E)
    {𝒟 : Set (Set (Fin n → ℝ))} (h𝒟 : TauCeti.IsCAD n 𝒟)
    (h𝒟_an : ∀ C ∈ 𝒟, ∃ d, TauCeti.IsAnalyticSubmanifold d C)
    (hproj : ∀ q ∈ ecLazardProjection (lastVarEquiv n f) E (A.image (lastVarEquiv n)),
      ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C,
        (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm x =
          (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm y)
    (hpt : OnlyPointCurtains f) :
    ∃ 𝒞 : Set (Set (Fin (n + 1) → ℝ)),
      TauCeti.IsCAD (n + 1) 𝒞 ∧
      Set.image Fin.tail '' 𝒞 = 𝒟 ∧
      (∀ U ∈ 𝒞,
        TauCeti.SignInvariant
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm f))
          U) ∧
      (∀ g ∈ A, ∀ U ∈ 𝒞,
        U ⊆ zeroSet (MvPolynomial.rename Fin.revPerm.symm f) →
        TauCeti.SignInvariant
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm g))
          U) := by
  classical
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := mvPolyNormalizedGCDMonoid n
  let P : Set (Fin (n + 1) → ℝ) → Prop := fun U ↦
    TauCeti.SignInvariant
      (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm f)) U ∧
    ∀ g ∈ A, U ⊆ zeroSet (MvPolynomial.rename Fin.revPerm.symm f) →
      TauCeti.SignInvariant
        (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm g)) U
  suffices h : ∃ 𝒞, TauCeti.IsCAD (n + 1) 𝒞 ∧ Set.image Fin.tail '' 𝒞 = 𝒟 ∧ ∀ U ∈ 𝒞, P U by
    obtain ⟨𝒞, h𝒞, htail, hP⟩ := h
    exact ⟨𝒞, h𝒞, htail, fun U hU ↦ (hP U hU).1, fun g hg U hU hsub ↦ (hP U hU).2 g hg hsub⟩
  refine h𝒟.exists_succ_of_forall_exists_stack P fun C hC ↦ ?_
  let S : Set (Fin n → ℝ) := (fun x : Fin n → ℝ ↦ x ∘ Fin.revPerm.symm) ⁻¹' C
  obtain ⟨d, hdC⟩ := h𝒟_an C hC
  have hS_an : TauCeti.IsAnalyticSubmanifold d S := hdC.preimage_comp_equiv Fin.revPerm.symm
  have hS_conn : IsPreconnected S :=
    (Homeomorph.piCongrLeft (Y := fun _ : Fin n ↦ ℝ) Fin.revPerm).symm.isPreconnected_preimage.mpr
      (h𝒟.isConnected hC).isPreconnected
  have hS_semi : TauCeti.IsSemialgebraic S :=
    (h𝒟.isSemialgebraic hC).preimage_comp Fin.revPerm.symm
  have hrev_inv : ∀ x : Fin n → ℝ, (x ∘ Fin.revPerm.symm) ∘ Fin.revPerm.symm = x := by
    intro x; ext i; simp [Function.comp_def]
  have hrev_inv' : ∀ x : Fin n → ℝ, (x ∘ Fin.revPerm) ∘ Fin.revPerm = x := by
    intro x; ext i; simp [Function.comp_def]
  have hCS : C = (fun x : Fin n → ℝ ↦ x ∘ Fin.revPerm.symm) ⁻¹' S := by
    ext x
    simp [S, hrev_inv']
  have hproj_S : ∀ q ∈ ecLazardProjection (lastVarEquiv n f) E (A.image (lastVarEquiv n)),
      ∀ x ∈ S, ∀ y ∈ S, q.lazardValuation x = q.lazardValuation y := by
    intro q hq x hx y hy
    have h := hproj q hq C hC (x ∘ Fin.revPerm.symm) hx (y ∘ Fin.revPerm.symm) hy
    rw [MvPolynomial.lazardValuationReindex_rename_symm,
      MvPolynomial.lazardValuationReindex_rename_symm, hrev_inv, hrev_inv] at h
    exact h
  -- By Lazard lifting for `{f}`, `f` either never nullifies on `S` or nullifies everywhere on `S`.
  have hPL_S : ∀ q ∈ ({lastVarEquiv n f} : Finset _).lazardProjection E,
      ∀ x ∈ S, ∀ y ∈ S, q.lazardValuation x = q.lazardValuation y := fun q hq ↦
    hproj_S q (lazardProjection_subset_ecLazardProjection _ E _ (mem_lazardProjectionMv.mpr hq))
  obtain ⟨D_f⟩ := TauCeti.nonempty_lazardDelineation_of_lazardProjection hE hS_an hS_conn hPL_S
  let D_f_unit : TauCeti.LazardDelineation (fun _ : Unit ↦ f) S :=
    { nonempty := D_f.nonempty
      count := D_f.count
      root := D_f.root
      continuous_root := D_f.continuous_root
      strictMono_root := D_f.strictMono_root
      exponent := fun _ ↦ D_f.exponent ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩
      lazardExponent_eq := fun _ x ↦ by
        simpa [← lastVarEquiv_symm_eq] using
          D_f.lazardExponent_eq ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ x
      multiplicity := fun _ i ↦ D_f.multiplicity ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ i
      rootMultiplicity_root := fun _ i x ↦ by
        simpa [← lastVarEquiv_symm_eq] using
          D_f.rootMultiplicity_root ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ i x
      exists_root_eq := fun _ x hf0 z hz ↦
        D_f.exists_root_eq ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ x
          (by simpa [← lastVarEquiv_symm_eq] using hf0) z
          (by simpa [← lastVarEquiv_symm_eq] using hz)
      exists_multiplicity_pos := fun i ↦ by
        obtain ⟨⟨p, hp⟩, hpos⟩ := D_f.exists_multiplicity_pos i
        have hp' : p = lastVarEquiv n f := Finset.mem_singleton.mp hp
        subst hp'
        exact ⟨(), hpos⟩ }
  rcases subsingleton_of_onlyPointCurtains_of_lazardDelineation ⟨hS_an.nonempty, hS_conn⟩ hpt
      D_f_unit with hdisj | ⟨α, hSeq, -⟩
  swap
  · -- Case 1: `f` has a curtain on `S`. By `OnlyPointCurtains f`, `S` is a singleton `{α}`!
    have hCα : C = (fun x : Fin n → ℝ ↦ x ∘ Fin.revPerm.symm) ⁻¹' {α} := by
      rw [hCS, hSeq]
    obtain ⟨k, θ_S, hθ_S, hsi_S⟩ :=
      exists_semialgebraicStack_signInvariant_singleton α (insert f A)
    have hcomp := hθ_S.comp (fun i : Fin n ↦ MvPolynomial.X (Fin.revPerm.symm i))
    have hpre_eq : (fun x : Fin n → ℝ ↦ fun i : Fin n ↦
        MvPolynomial.eval x (MvPolynomial.X (Fin.revPerm.symm i))) =
        (fun x : Fin n → ℝ ↦ x ∘ Fin.revPerm.symm) := by
      ext x i
      simp
    have hθ_C : TauCeti.IsSemialgebraicStack ((fun x : Fin n → ℝ ↦ x ∘ Fin.revPerm.symm) ⁻¹' {α})
        (fun i x ↦ θ_S i ⟨x.1 ∘ Fin.revPerm.symm, x.2⟩) :=
      (congrArg (fun g : (Fin n → ℝ) → Fin n → ℝ ↦
        TauCeti.IsSemialgebraicStack (g ⁻¹' {α})
          (fun i (x : g ⁻¹' {α}) ↦ θ_S i ⟨g x.1, x.2⟩)) hpre_eq).mp hcomp
    rw [hCα]
    refine ⟨k, fun i x ↦ θ_S i ⟨x.1 ∘ Fin.revPerm.symm, x.2⟩, hθ_C, fun U hU ↦ ?_⟩
    rw [TauCeti.stackCells_comp] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    have hsi_any : ∀ g ∈ insert f A,
        TauCeti.SignInvariant
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm g))
          ((fun y : Fin (n + 1) → ℝ ↦ Fin.cons (y 0) (Fin.tail y ∘ Fin.revPerm.symm)) ⁻¹' V) := by
      intro g hg
      have hcomp_si := (hsi_S g hg V hV).comp
        (u := fun y : Fin (n + 1) → ℝ ↦ Fin.cons (y 0) (Fin.tail y ∘ Fin.revPerm.symm))
        (Set.mapsTo_preimage _ V)
      refine hcomp_si.congr fun y _ ↦ ?_
      simp only [Function.comp_apply, Fin.tail_cons, Fin.cons_zero]
      exact (eval_rename_revPerm_snoc g y).symm
    exact ⟨hsi_any f (Finset.mem_insert_self f A),
      fun g hg _ ↦ hsi_any g (Finset.mem_insert_of_mem hg)⟩
  · -- Case 2: `f` does not nullify at any point of `S`.
    have hnonnull : ∀ x ∈ S, (lastVarEquiv n f).map (MvPolynomial.eval x) ≠ 0 := by
      intro x hx h0
      have hx_null : x ∈ nullificationLocus f := (mem_nullificationLocus_iff_map_eq_zero f x).mpr h0
      exact Set.disjoint_left.mp hdisj hx hx_null
    obtain ⟨D, hf_sec, hf_sect, hg_sec⟩ :=
      exists_lazardDelineation_ec_signInvariant hS_an hS_conn f A hE hproj_S hnonnull
    have hθ_S : TauCeti.IsSemialgebraicStack S D.root := D.isSemialgebraicStack hS_semi
    have hcomp := hθ_S.comp (fun i : Fin n ↦ MvPolynomial.X (Fin.revPerm.symm i))
    have hpre_eq : (fun x : Fin n → ℝ ↦ fun i : Fin n ↦
        MvPolynomial.eval x (MvPolynomial.X (Fin.revPerm.symm i))) =
        (fun x : Fin n → ℝ ↦ x ∘ Fin.revPerm.symm) := by
      ext x i
      simp
    have hθ_C : TauCeti.IsSemialgebraicStack ((fun x : Fin n → ℝ ↦ x ∘ Fin.revPerm.symm) ⁻¹' S)
        (fun i x ↦ D.root i ⟨x.1 ∘ Fin.revPerm.symm, x.2⟩) :=
      (congrArg (fun g : (Fin n → ℝ) → Fin n → ℝ ↦
        TauCeti.IsSemialgebraicStack (g ⁻¹' S)
          (fun i (x : g ⁻¹' S) ↦ D.root i ⟨g x.1, x.2⟩)) hpre_eq).mp hcomp
    rw [hCS]
    refine ⟨D.count, fun i x ↦ D.root i ⟨x.1 ∘ Fin.revPerm.symm, x.2⟩, hθ_C, fun U hU ↦ ?_⟩
    rw [TauCeti.stackCells_comp] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    let π : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
      fun y ↦ Fin.cons (y 0) (Fin.tail y ∘ Fin.revPerm.symm)
    rcases TauCeti.mem_stackCells.mp hV with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · -- Section cell: `f = 0` identically, and every `g ∈ A` is sign-invariant by `hg_sec`.
      have hf_zero : Set.EqOn
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm f))
          (fun _ ↦ (0 : ℝ)) (π ⁻¹' (TauCeti.cylinder S '' TauCeti.sectionSet D.root i)) := by
        intro y hy
        rcases hy with ⟨⟨x, t⟩, hsec, heq⟩
        have ht : t = y 0 := by
          have h0 := congr_fun heq 0
          simpa only [TauCeti.cylinder_def, Fin.cons_zero, π] using h0
        have hx : x.1 = Fin.tail y ∘ Fin.revPerm.symm := by
          have htail := congr_arg Fin.tail heq
          simpa only [TauCeti.cylinder_def, Fin.tail_cons, π] using htail
        dsimp only
        rw [eval_rename_revPerm_snoc, ← hx, ← ht]
        exact hf_sec i (x, t) hsec
      refine ⟨(TauCeti.signInvariant_const 0).congr hf_zero.symm, fun g hg _ ↦ ?_⟩
      -- Pull back `hg_sec g hg i` along `y ↦ (⟨Fin.tail y ∘ Fin.revPerm.symm, _⟩, y 0)`.
      rw [TauCeti.signInvariant_def]
      intro y₁ hy₁ y₂ hy₂
      rcases hy₁ with ⟨⟨x₁, t₁⟩, hsec₁, heq₁⟩
      rcases hy₂ with ⟨⟨x₂, t₂⟩, hsec₂, heq₂⟩
      have ht₁ : t₁ = y₁ 0 := by
        simpa only [TauCeti.cylinder_def, Fin.cons_zero, π] using congr_fun heq₁ 0
      have hx₁ : x₁.1 = Fin.tail y₁ ∘ Fin.revPerm.symm := by
        simpa only [TauCeti.cylinder_def, Fin.tail_cons, π] using congr_arg Fin.tail heq₁
      have ht₂ : t₂ = y₂ 0 := by
        simpa only [TauCeti.cylinder_def, Fin.cons_zero, π] using congr_fun heq₂ 0
      have hx₂ : x₂.1 = Fin.tail y₂ ∘ Fin.revPerm.symm := by
        simpa only [TauCeti.cylinder_def, Fin.tail_cons, π] using congr_arg Fin.tail heq₂
      rw [eval_rename_revPerm_snoc, eval_rename_revPerm_snoc, ← hx₁, ← ht₁, ← hx₂, ← ht₂]
      exact (TauCeti.signInvariant_def.mp (hg_sec g hg i)) (x₁, t₁) hsec₁ (x₂, t₂) hsec₂
    · -- Sector cell: `f ≠ 0` everywhere, so `f` is sign-invariant and `U ⊆ zeroSet f'` is vacuous.
      have hU_nonempty : (π ⁻¹' (TauCeti.cylinder S '' TauCeti.sectorSet D.root j)).Nonempty := by
        have hsect_ne : (TauCeti.sectorSet D.root j).Nonempty := by
          have : Nonempty S := hS_an.nonempty.to_subtype
          exact TauCeti.sectorSet_nonempty D.strictMono_root j
        obtain ⟨⟨x, t⟩, hsec⟩ := hsect_ne
        refine ⟨Fin.cons t (x.1 ∘ Fin.revPerm), ?_⟩
        refine ⟨(x, t), hsec, ?_⟩
        simp only [TauCeti.cylinder_def, π, Fin.cons_zero, Fin.tail_cons, Function.comp_assoc,
          Equiv.self_comp_symm, Function.comp_id]
      have hf_ne : ∀ y ∈ π ⁻¹' (TauCeti.cylinder S '' TauCeti.sectorSet D.root j),
          MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm f) ≠ 0 := by
        intro y hy
        rcases hy with ⟨⟨x, t⟩, hsec, heq⟩
        have ht : t = y 0 := by
          simpa only [TauCeti.cylinder_def, Fin.cons_zero, π] using congr_fun heq 0
        have hx : x.1 = Fin.tail y ∘ Fin.revPerm.symm := by
          simpa only [TauCeti.cylinder_def, Fin.tail_cons, π] using congr_arg Fin.tail heq
        rw [eval_rename_revPerm_snoc, ← hx, ← ht]
        exact hf_sect j (x, t) hsec
      have hU_conn : IsPreconnected
          (π ⁻¹' (TauCeti.cylinder S '' TauCeti.sectorSet D.root j)) := by
        have hV_conn : IsConnected (TauCeti.cylinder S '' TauCeti.sectorSet D.root j) :=
          TauCeti.isConnected_of_mem_stackCells ⟨hS_an.nonempty, hS_conn⟩ hθ_S.continuous
            hθ_S.strictMono (TauCeti.mem_stackCells.mpr (Or.inr ⟨j, rfl⟩))
        let eπ : (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ) :=
          { toFun := π
            invFun := fun y ↦ Fin.cons (y 0) (Fin.tail y ∘ Fin.revPerm)
            left_inv := fun y ↦ by
              ext m
              refine Fin.cases ?_ (fun l ↦ ?_) m
              · simp [π]
              · simp [π, Fin.tail_def, Function.comp_def]
            right_inv := fun y ↦ by
              ext m
              refine Fin.cases ?_ (fun l ↦ ?_) m
              · simp [π]
              · simp [π, Fin.tail_def, Function.comp_def]
            continuous_toFun := by
              rw [continuous_pi_iff]
              intro m
              refine Fin.cases ?_ (fun l ↦ ?_) m
              · simpa only [π, Fin.cons_zero] using continuous_apply (0 : Fin (n + 1))
              · simpa only [π, Fin.cons_succ, Function.comp_apply, Fin.tail_def] using
                  continuous_apply (Fin.revPerm.symm l).succ
            continuous_invFun := by
              rw [continuous_pi_iff]
              intro m
              refine Fin.cases ?_ (fun l ↦ ?_) m
              · simpa only [Fin.cons_zero] using continuous_apply (0 : Fin (n + 1))
              · simpa only [Fin.cons_succ, Function.comp_apply, Fin.tail_def] using
                  continuous_apply (Fin.revPerm l).succ }
        exact eπ.isPreconnected_preimage.mpr hV_conn.isPreconnected
      refine ⟨hU_conn.signInvariant_of_eq_zero_iff (MvPolynomial.continuous_eval _).continuousOn
        (fun y₁ hy₁ y₂ hy₂ ↦ iff_of_false (hf_ne y₁ hy₁) (hf_ne y₂ hy₂)), ?_⟩
      intro g _ hsub
      exfalso
      obtain ⟨y₀, hy₀⟩ := hU_nonempty
      exact hf_ne y₀ hy₀ ((mem_zeroSet _ y₀).mp (hsub hy₀))

/-- **Existence of an EC-sign-invariant CAD via `P_L^{{f}}` under point-curtains (Theorem 1,
`thm:point-curtains`, `main.tex:353-354`)**:
For any equational constraint `f : MvPolynomial (Fin (n + 1)) ℝ` having only point-curtains, any
irreducible basis `E` of `{lastVarEquiv n f}`, and any finite problem family `A`, applying Lazard
CAD existence to the equational-constraint projection `P_L^{{f}}` yields a base analytic CAD `𝒟`
on which `P_L^{{f}}` is Lazard-valuation-invariant and a lifted CAD `𝒞` of `ℝⁿ⁺¹` (`Fin.tail '' 𝒞
= 𝒟`) such that `f` is sign-invariant on every cell and every `g ∈ A` is sign-invariant on every
cell in the variety `V_f`. -/
theorem exists_signInvariant_cad_of_pointCurtains {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) (A : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    {E : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    (hE : ({lastVarEquiv n f} : Finset _).IsIrreducibleBasis E)
    (hpt : OnlyPointCurtains f) :
    ∃ (𝒟 : Set (Set (Fin n → ℝ))) (𝒞 : Set (Set (Fin (n + 1) → ℝ))),
      TauCeti.IsCAD n 𝒟 ∧
      TauCeti.IsCAD (n + 1) 𝒞 ∧
      Set.image Fin.tail '' 𝒞 = 𝒟 ∧
      (∀ q ∈ ecLazardProjection (lastVarEquiv n f) E (A.image (lastVarEquiv n)),
        ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C,
          (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm x =
            (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm y) ∧
      (∀ U ∈ 𝒞,
        TauCeti.SignInvariant
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm f))
          U) ∧
      (∀ g ∈ A, ∀ U ∈ 𝒞,
        U ⊆ zeroSet (MvPolynomial.rename Fin.revPerm.symm f) →
        TauCeti.SignInvariant
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm g))
          U) := by
  classical
  let projImg : Finset (MvPolynomial (Fin n) ℝ) :=
    (ecLazardProjection (lastVarEquiv n f) E (A.image (lastVarEquiv n))).image
      (MvPolynomial.rename Fin.revPerm.symm)
  obtain ⟨𝒟, h𝒟, h𝒟_an, h𝒟_val, -⟩ := TauCeti.exists_isCAD_lazardValuationReindex_eq projImg
  have hproj : ∀ q ∈ ecLazardProjection (lastVarEquiv n f) E (A.image (lastVarEquiv n)),
      ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C,
        (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm x =
          (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm y :=
    fun q hq ↦ h𝒟_val _ (Finset.mem_image_of_mem _ hq)
  obtain ⟨𝒞, h𝒞, htail, hf_si, hg_si⟩ :=
    point_curtain_ec_lazard_cad_lift f A hE h𝒟 h𝒟_an hproj hpt
  exact ⟨𝒟, 𝒞, h𝒟, h𝒞, htail, hproj, hf_si, hg_si⟩

/-- **Irreducible-EC specialization of Theorem 1 (`thm:point-curtains`, `main.tex:353-354`)**:
When `lastVarEquiv n f` is irreducible of positive degree and primitive, its irreducible basis is
the singleton `{lastVarEquiv n f}`, so `P_L^{{f}}` is literally the union of `P_L({f})` and
`{res_{x_n}(f, g) | g ∈ A}`. -/
theorem exists_signInvariant_cad_of_pointCurtains_irreducible {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) (A : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    (hirr : Irreducible (lastVarEquiv n f))
    (hdeg : 0 < (lastVarEquiv n f).natDegree)
    (hpt : OnlyPointCurtains f) :
    ∃ (𝒟 : Set (Set (Fin n → ℝ))) (𝒞 : Set (Set (Fin (n + 1) → ℝ))),
      TauCeti.IsCAD n 𝒟 ∧
      TauCeti.IsCAD (n + 1) 𝒞 ∧
      Set.image Fin.tail '' 𝒞 = 𝒟 ∧
      (∀ q ∈ ecLazardProjection (lastVarEquiv n f) {lastVarEquiv n f} (A.image (lastVarEquiv n)),
        ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C,
          (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm x =
            (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm y) ∧
      (∀ U ∈ 𝒞,
        TauCeti.SignInvariant
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm f))
          U) ∧
      (∀ g ∈ A, ∀ U ∈ 𝒞,
        U ⊆ zeroSet (MvPolynomial.rename Fin.revPerm.symm f) →
        TauCeti.SignInvariant
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm g))
          U) := by
  have hE : ({lastVarEquiv n f} : Finset _).IsIrreducibleBasis {lastVarEquiv n f} := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact hirr
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact hdeg
    · intro p hp q hq _
      rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq]
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      refine ⟨1, fun _ ↦ 1, ?_⟩
      simp
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact ⟨lastVarEquiv n f, Finset.mem_singleton_self _, hirr.ne_zero, dvd_rfl⟩
  exact exists_signInvariant_cad_of_pointCurtains f A hE hpt

/-- **Local isolated point-curtain lifting corollary (`thm:point-curtains`, `main.tex:353-354`)**:
If `f` has an isolated point-curtain at `α ∈ ℝⁿ` and `S` is a connected analytic base cell
containing `α` on which `P_L({f})` has constant Lazard valuation, then `S = {α}` and lifts to a
semialgebraic stack on whose cells `f` and every `g ∈ A` are sign-invariant. -/
theorem exists_local_stack_at_isolated_pointCurtain {n d : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) (A : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    {E : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    (hE : ({lastVarEquiv n f} : Finset _).IsIrreducibleBasis E)
    {S : Set (Fin n → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    {α : Fin n → ℝ} (hαS : α ∈ S) (hiso : HasIsolatedPointCurtainAt f α)
    (hproj : ∀ q ∈ ecLazardProjection (lastVarEquiv n f) E (A.image (lastVarEquiv n)),
      ∀ x ∈ S, ∀ y ∈ S, q.lazardValuation x = q.lazardValuation y) :
    S = {α} ∧
    ∃ (k : ℕ) (θ : Fin k → S → ℝ),
      TauCeti.IsSemialgebraicStack S θ ∧
      ∀ g ∈ insert f A, ∀ V ∈ TauCeti.stackCells S θ,
        TauCeti.SignInvariant
          (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval (Fin.snoc (Fin.tail y) (y 0)) g) V := by
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := mvPolyNormalizedGCDMonoid n
  have hPL : ∀ q ∈ ({lastVarEquiv n f} : Finset _).lazardProjection E,
      ∀ x ∈ S, ∀ y ∈ S, q.lazardValuation x = q.lazardValuation y := fun q hq ↦
    hproj q (lazardProjection_subset_ecLazardProjection _ E _ (mem_lazardProjectionMv.mpr hq))
  obtain ⟨D_f⟩ := TauCeti.nonempty_lazardDelineation_of_lazardProjection hE hS hconn hPL
  let D_f_unit : TauCeti.LazardDelineation (fun _ : Unit ↦ f) S :=
    { nonempty := D_f.nonempty
      count := D_f.count
      root := D_f.root
      continuous_root := D_f.continuous_root
      strictMono_root := D_f.strictMono_root
      exponent := fun _ ↦ D_f.exponent ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩
      lazardExponent_eq := fun _ x ↦ by
        simpa [← lastVarEquiv_symm_eq] using
          D_f.lazardExponent_eq ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ x
      multiplicity := fun _ i ↦ D_f.multiplicity ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ i
      rootMultiplicity_root := fun _ i x ↦ by
        simpa [← lastVarEquiv_symm_eq] using
          D_f.rootMultiplicity_root ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ i x
      exists_root_eq := fun _ x hf0 z hz ↦
        D_f.exists_root_eq ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ x
          (by simpa [← lastVarEquiv_symm_eq] using hf0) z
          (by simpa [← lastVarEquiv_symm_eq] using hz)
      exists_multiplicity_pos := fun i ↦ by
        obtain ⟨⟨p, hp⟩, hpos⟩ := D_f.exists_multiplicity_pos i
        have hp' : p = lastVarEquiv n f := Finset.mem_singleton.mp hp
        subst hp'
        exact ⟨(), hpos⟩ }
  have hSeq : S = {α} :=
    eq_singleton_of_hasIsolatedPointCurtainAt ⟨hS.nonempty, hconn⟩ hαS hiso D_f_unit
  refine ⟨hSeq, ?_⟩
  subst hSeq
  exact exists_semialgebraicStack_signInvariant_singleton α (insert f A)

/-! ### Remark 1 and Sharpness Counterexamples (`main.tex:356-357`) -/

/-- **Remark 1 (`main.tex:356-357`)**: Sign-invariance over a point-curtain fiber does **not**
imply Lazard-valuation invariance.
For the equational constraint `f(x, y, z) = x · z + y` (point-curtain at `(0, 0)`) and the
companion polynomial `g(x, y, z) = y · (z - 1) + x`, both `f` and `g` vanish identically — hence
are `SignInvariant` — on the point-curtain fiber `{(0, 0)} × ℝ`, yet the Lazard valuation of `g`
strictly changes along the fiber: `(0, 1, 0)` at `(0, 0, 0)` versus `(0, 1, 1)` at `(0, 0, 1)`
(both in native variable order and in the reversed CAD order `lazardValuationReindex Fin.revPerm`).
-/
theorem remark1_signInvariant_not_lazardInvariant :
    let f : MvPolynomial (Fin 3) ℝ := pointCurtainPoly
    let g : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.X 1 * (MvPolynomial.X 2 - 1) + MvPolynomial.X 0
    let U : Set (Fin 3 → ℝ) := {p | p 0 = 0 ∧ p 1 = 0}
    OnlyPointCurtains f ∧
    TauCeti.SignInvariant (fun p ↦ MvPolynomial.eval p f) U ∧
    TauCeti.SignInvariant (fun p ↦ MvPolynomial.eval p g) U ∧
    g.lazardValuation (![0, 0, 0] : Fin 3 → ℝ) ≠ g.lazardValuation (![0, 0, 1] : Fin 3 → ℝ) ∧
    (MvPolynomial.rename Fin.revPerm.symm g).lazardValuationReindex Fin.revPerm
        (![0, 0, 0] : Fin 3 → ℝ) ≠
      (MvPolynomial.rename Fin.revPerm.symm g).lazardValuationReindex Fin.revPerm
        (![1, 0, 0] : Fin 3 → ℝ) := by
  intro f g U
  have hf_zero : Set.EqOn (fun p ↦ MvPolynomial.eval p f) (fun _ ↦ (0 : ℝ)) U := by
    intro p hp
    simp [f, hp.1, hp.2]
  have hg_zero : Set.EqOn (fun p ↦ MvPolynomial.eval p g) (fun _ ↦ (0 : ℝ)) U := by
    intro p hp
    simp [g, hp.1, hp.2]
  have hval_ne :
      g.lazardValuation (![0, 0, 0] : Fin 3 → ℝ) ≠ g.lazardValuation (![0, 0, 1] : Fin 3 → ℝ) := by
    let e010 : Fin 3 →₀ ℕ := Finsupp.single (1 : Fin 3) 1
    let e011 : Fin 3 →₀ ℕ := Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1
    have hv0_le : g.lazardValuation (![0, 0, 0] : Fin 3 → ℝ) ≤ ↑(toLex e010) := by
      refine MvPolynomial.lazardValuation_le_of_coeff_taylor_ne_zero ?_
      have hts : MvPolynomial.taylor (![0, 0, 0] : Fin 3 → ℝ) g =
          MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 1 + MvPolynomial.X 0 := by
        simp only [g, map_add, map_mul, map_sub, map_one, MvPolynomial.taylor_X]
        norm_num
        ring
      rw [hts]
      have hcadd : ∀ (p q : MvPolynomial (Fin 3) ℝ) (d : Fin 3 →₀ ℕ),
          (p + q).coeff d = p.coeff d + q.coeff d := fun p q d ↦ by
        rw [AddMonoidAlgebra.coeff_add]
        rfl
      rw [hcadd, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      have h1 : (MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) :
          MvPolynomial (Fin 3) ℝ).coeff e010 = 0 := by
        rw [show (MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) :
            MvPolynomial (Fin 3) ℝ) = MvPolynomial.monomial e011 1 by
          simp [e011, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]]
        rw [MvPolynomial.coeff_monomial]
        have hne : e011 ≠ e010 := by
          intro h
          have h2 := congr_arg (fun d : Fin 3 →₀ ℕ ↦ d 2) h
          simp [e010, e011] at h2
        simp [hne]
      have hne01 : Finsupp.single (0 : Fin 3) 1 ≠ e010 := by
        intro h
        have h0 := congr_arg (fun d : Fin 3 →₀ ℕ ↦ d 0) h
        simp [e010] at h0
      rw [h1]
      simp [e010, hne01]
    have hv1_ge : ↑(toLex e011) ≤ g.lazardValuation (![0, 0, 1] : Fin 3 → ℝ) := by
      have hts1 : MvPolynomial.taylor (![0, 0, 1] : Fin 3 → ℝ) g =
          MvPolynomial.monomial e011 (1 : ℝ) +
            MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1) (1 : ℝ) := by
        have h1 : MvPolynomial.taylor (![0, 0, 1] : Fin 3 → ℝ) g =
            MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0 := by
          simp only [g, map_add, map_mul, map_sub, map_one, MvPolynomial.taylor_X]
          norm_num
        rw [h1]
        simp [e011, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      refine MvPolynomial.le_lazardValuation_iff.mpr fun d hd ↦ ?_
      have hcadd : ∀ (p q : MvPolynomial (Fin 3) ℝ) (m : Fin 3 →₀ ℕ),
          (p + q).coeff m = p.coeff m + q.coeff m := fun p q m ↦ by
        rw [AddMonoidAlgebra.coeff_add]
        rfl
      rw [hts1, hcadd, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hne1 : e011 ≠ d := by
        intro h
        subst h
        exact (lt_irrefl _ hd).elim
      have hne2 : Finsupp.single (0 : Fin 3) 1 ≠ d := by
        intro h
        subst h
        have hlt : toLex (Finsupp.single (0 : Fin 3) 1) < toLex e011 :=
          WithTop.coe_lt_coe.mp hd
        have hgt : toLex e011 < toLex (Finsupp.single (0 : Fin 3) 1) := by
          refine ⟨(0 : Fin 3), fun j hj ↦ ?_, ?_⟩
          · exact (Fin.not_lt_zero j hj).elim
          · simp [e011]
        exact (lt_asymm hlt hgt).elim
      simp [hne1, hne2]
    have hlt : (↑(toLex e010) : WithTop (Lex (Fin 3 →₀ ℕ))) < ↑(toLex e011) := by
      rw [WithTop.coe_lt_coe]
      refine ⟨(2 : Fin 3), fun j hj ↦ ?_, ?_⟩
      · fin_cases j <;> simp_all [e010, e011]
      · simp [e010, e011]
    exact (lt_of_le_of_lt hv0_le (lt_of_lt_of_le hlt hv1_ge)).ne
  refine ⟨implicitPointCurtain_witness.2.2,
    (TauCeti.signInvariant_const 0).congr hf_zero.symm,
    (TauCeti.signInvariant_const 0).congr hg_zero.symm,
    hval_ne, ?_⟩
  simp only [MvPolynomial.lazardValuationReindex_rename_symm]
  have hcomp0 : (![0, 0, 0] : Fin 3 → ℝ) ∘ Fin.revPerm.symm = ![0, 0, 0] := by
    ext i; fin_cases i <;> rfl
  have hcomp1 : (![1, 0, 0] : Fin 3 → ℝ) ∘ Fin.revPerm.symm = ![0, 0, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp0, hcomp1]
  exact hval_ne

/-- **Sharpness of the point-curtain hypothesis in Theorem 1**:
Consider the 4-variable equational constraint `f(w, x, y, z) = w · z + x` (which has a
1-dimensional curtain `S = {(0, 0, y) | y ∈ ℝ}`, hence `¬ OnlyPointCurtains f`) together with
`g(w, x, y, z) = z² - y`. Every polynomial in `P_L^{{f}} = ecLazardProjection (lastVarEquiv 3 f)
{lastVarEquiv 3 f} {lastVarEquiv 3 f, lastVarEquiv 3 g}` has constant Lazard valuation on all of
`S`, yet **no** continuous strictly ordered stack `θ : Fin k → S → ℝ` over `S` makes `g`
sign-invariant on all stack cells lying in `V_f`. -/
theorem nonPointCurtain_ec_lazardProjection_insufficient :
    let f : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1
    let g : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3 ^ 2 - MvPolynomial.X 2
    let S : Set (Fin 3 → ℝ) := {α | α 0 = 0 ∧ α 1 = 0}
    HasCurtainAt f S ∧
    ¬ OnlyPointCurtains f ∧
    (∀ q ∈ ecLazardProjection (lastVarEquiv 3 f) {lastVarEquiv 3 f}
        (Finset.image (lastVarEquiv 3) ({f, g} : Finset (MvPolynomial (Fin 4) ℝ))),
      ∀ α ∈ S, ∀ β ∈ S, q.lazardValuation α = q.lazardValuation β) ∧
    ¬ ∃ (k : ℕ) (θ : Fin k → S → ℝ),
        (∀ i, Continuous (θ i)) ∧
        (∀ α : S, StrictMono fun i ↦ θ i α) ∧
        (∀ i : Fin k,
          TauCeti.SignInvariant (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) g)
            (TauCeti.sectionSet θ i)) ∧
        (∀ j : Fin (k + 1),
          TauCeti.SignInvariant (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) g)
            (TauCeti.sectorSet θ j)) := by
  intro f g S
  have hcurt : HasCurtainAt f S := by
    rw [hasCurtainAt_iff]
    intro α hα t
    have i0 : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
    have i1 : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
    dsimp only [f]
    rw [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X,
      i0, i1, Fin.snoc_castSucc, Fin.snoc_castSucc, hα.1, hα.2, zero_mul, add_zero]
  have hnotpt : ¬ OnlyPointCurtains f := by
    rw [onlyPointCurtains_iff]
    intro h
    have hS_eq : S = Set.range (fun y : ℝ ↦ (![0, 0, y] : Fin 3 → ℝ)) := by
      ext α
      simp only [S, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · intro ⟨h0, h1⟩
        refine ⟨α 2, ?_⟩
        ext i
        fin_cases i <;> simp [h0, h1]
      · rintro ⟨y, rfl⟩
        simp
    have hS_conn : IsConnected S := by
      rw [hS_eq, ← Set.image_univ]
      refine isConnected_univ.image _ ?_
      have hcont : Continuous (fun y : ℝ ↦ (![0, 0, y] : Fin 3 → ℝ)) := by
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_id
      exact hcont.continuousOn
    have hsub := h S hS_conn hcurt
    have heq := hsub (show (![0, 0, 0] : Fin 3 → ℝ) ∈ S by simp [S])
      (show (![0, 0, 1] : Fin 3 → ℝ) ∈ S by simp [S])
    have h2 := congr_fun heq 2
    norm_num at h2
  refine ⟨hcurt, ?_, ?_, ?_⟩
  · exact hnotpt
  · -- Compute `lastVarEquiv 3 f` and `lastVarEquiv 3 g`, then verify constant Lazard valuation
    -- on `S` for every element of `ecLazardProjection`.
    have hf_eq : lastVarEquiv 3 f =
        Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (MvPolynomial.X 1) := by
      have i0 : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
      have i1 : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
      have i3 : (3 : Fin 4) = Fin.last 3 := rfl
      dsimp only [f]
      rw [map_add, map_mul, i0, i1, i3, lastVarEquiv_X_castSucc, lastVarEquiv_X_castSucc,
        lastVarEquiv_X_last]
    have hg_eq : lastVarEquiv 3 g =
        Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 2) := by
      have i2 : (2 : Fin 4) = (2 : Fin 3).castSucc := rfl
      have i3 : (3 : Fin 4) = Fin.last 3 := rfl
      dsimp only [g]
      rw [map_sub, map_pow, i2, i3, lastVarEquiv_X_castSucc, lastVarEquiv_X_last]
    have hdeg_f : (lastVarEquiv 3 f).natDegree = 1 := by
      rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_C_mul (MvPolynomial.X_ne_zero (0 : Fin 3)), Polynomial.natDegree_X]
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (MvPolynomial.X_ne_zero (0 : Fin 3)),
          Polynomial.natDegree_X]
        norm_num
    have hlead_f : (lastVarEquiv 3 f).leadingCoeff = MvPolynomial.X 0 := by
      rw [Polynomial.leadingCoeff, hdeg_f, hf_eq]
      simp
    have htrail_f : (lastVarEquiv 3 f).trailingCoeff = MvPolynomial.X 1 := by
      rw [Polynomial.trailingCoeff_eq_coeff_zero]
      · simp [hf_eq]
      · simp [hf_eq, MvPolynomial.X_ne_zero]
    have hdiscr_f : (lastVarEquiv 3 f).discr = 1 := by
      have hf_ne : lastVarEquiv 3 f ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hdeg_f; omega
      have hdeg_pos : 0 < (lastVarEquiv 3 f).degree := by
        rw [Polynomial.degree_eq_natDegree hf_ne, hdeg_f]
        exact WithBot.coe_pos.mpr Nat.zero_lt_one
      have hder := Polynomial.resultant_deriv hdeg_pos
      have hderiv_eq : (lastVarEquiv 3 f).derivative = Polynomial.C (MvPolynomial.X 0) := by
        rw [hf_eq]
        simp
      have hres_der : (lastVarEquiv 3 f).resultant (lastVarEquiv 3 f).derivative 1 (1 - 1) =
          MvPolynomial.X 0 := by
        rw [hderiv_eq, Nat.sub_self, Polynomial.resultant_C_right, pow_zero, one_mul, pow_one]
      rw [hdeg_f, hlead_f, hres_der] at hder
      norm_num at hder
      exact hder
    have hres_fg : (lastVarEquiv 3 f).resultant (lastVarEquiv 3 g) =
        MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 := by
      have hdeg_g : (lastVarEquiv 3 g).natDegree = 2 := by
        rw [hg_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_X_pow]
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; norm_num
      change (lastVarEquiv 3 f).resultant (lastVarEquiv 3 g)
        (lastVarEquiv 3 f).natDegree (lastVarEquiv 3 g).natDegree = _
      rw [hdeg_f, hdeg_g, hf_eq, hg_eq, Polynomial.resultant, Matrix.det_fin_three]
      simp [Polynomial.sylvester, Fin.addCases, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_C]
      ring
    -- Every `q ∈ ecLazardProjection` has constant Lazard valuation on `S`.
    have hval_const : ∀ c : ℝ, ∀ α ∈ S, ∀ β ∈ S,
        (MvPolynomial.C c : MvPolynomial (Fin 3) ℝ).lazardValuation α =
          (MvPolynomial.C c : MvPolynomial (Fin 3) ℝ).lazardValuation β := by
      intro c α _ β _
      by_cases hc : c = 0
      · simp [hc]
      · simp [MvPolynomial.lazardValuation_eq_zero_iff.mpr (by simpa using hc :
          MvPolynomial.eval α (MvPolynomial.C c) ≠ 0),
          MvPolynomial.lazardValuation_eq_zero_iff.mpr (by simpa using hc :
          MvPolynomial.eval β (MvPolynomial.C c) ≠ 0)]
    have hval_X0 : ∀ α ∈ S, ∀ β ∈ S,
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ).lazardValuation α =
          (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ).lazardValuation β := by
      intro α hα β hβ
      have h1 : ∀ γ ∈ S,
          MvPolynomial.taylor γ (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.X 0 := by
        intro γ hγ
        simp [MvPolynomial.taylor_X, hγ.1]
      simp only [MvPolynomial.lazardValuation_def, h1 α hα, h1 β hβ]
    have hval_X1 : ∀ α ∈ S, ∀ β ∈ S,
        (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ).lazardValuation α =
          (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ).lazardValuation β := by
      intro α hα β hβ
      have h1 : ∀ γ ∈ S,
          MvPolynomial.taylor γ (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.X 1 := by
        intro γ hγ
        simp [MvPolynomial.taylor_X, hγ.2]
      simp only [MvPolynomial.lazardValuation_def, h1 α hα, h1 β hβ]
    have hval_res : ∀ α ∈ S, ∀ β ∈ S,
        (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 :
          MvPolynomial (Fin 3) ℝ).lazardValuation α =
        (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 :
          MvPolynomial (Fin 3) ℝ).lazardValuation β := by
      let e020 : Fin 3 →₀ ℕ := Finsupp.single (1 : Fin 3) 2
      have hval_eq : ∀ γ ∈ S,
          (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 :
            MvPolynomial (Fin 3) ℝ).lazardValuation γ = ↑(toLex e020) := by
        intro γ hγ
        have hts : MvPolynomial.taylor γ
            (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 :
              MvPolynomial (Fin 3) ℝ) =
            MvPolynomial.monomial e020 (1 : ℝ) -
              MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 2 + Finsupp.single (2 : Fin 3) 1)
                (1 : ℝ) -
              MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 2) (γ 2) := by
          have h1 : MvPolynomial.taylor γ
              (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 :
                MvPolynomial (Fin 3) ℝ) =
              MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 -
                MvPolynomial.C (γ 2) * MvPolynomial.X 0 ^ 2 := by
            simp only [map_sub, map_pow, map_mul, MvPolynomial.taylor_X, hγ.1, hγ.2,
              map_zero, add_zero]
            ring
          rw [h1]
          simp only [e020, MvPolynomial.X, MvPolynomial.monomial_pow,
            MvPolynomial.monomial_mul_monomial, one_pow, Finsupp.smul_single, smul_eq_mul,
            mul_one, MvPolynomial.C_mul_monomial]
        refine le_antisymm ?_ ?_
        · refine MvPolynomial.lazardValuation_le_of_coeff_taylor_ne_zero ?_
          rw [hts, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          have hne1 : Finsupp.single (0 : Fin 3) 2 + Finsupp.single (2 : Fin 3) 1 ≠ e020 := by
            intro h
            have h0 := congr_arg (fun d : Fin 3 →₀ ℕ ↦ d 0) h
            simp [e020] at h0
          have hne2 : Finsupp.single (0 : Fin 3) 2 ≠ e020 := by
            intro h
            have h0 := congr_arg (fun d : Fin 3 →₀ ℕ ↦ d 0) h
            simp [e020] at h0
          simp [hne1, hne2]
        · refine MvPolynomial.le_lazardValuation_iff.mpr fun d hd ↦ ?_
          rw [hts, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          have hne0 : e020 ≠ d := by
            intro h; subst h; exact (lt_irrefl _ hd).elim
          have hne1 : Finsupp.single (0 : Fin 3) 2 + Finsupp.single (2 : Fin 3) 1 ≠ d := by
            intro h; subst h
            have hgt : toLex e020 < toLex (Finsupp.single (0 : Fin 3) 2 +
                Finsupp.single (2 : Fin 3) 1) :=
              ⟨(0 : Fin 3), fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp [e020]⟩
            exact (lt_asymm (WithTop.coe_lt_coe.mp hd) hgt).elim
          have hne2 : Finsupp.single (0 : Fin 3) 2 ≠ d := by
            intro h; subst h
            have hgt : toLex e020 < toLex (Finsupp.single (0 : Fin 3) 2) :=
              ⟨(0 : Fin 3), fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp [e020]⟩
            exact (lt_asymm (WithTop.coe_lt_coe.mp hd) hgt).elim
          simp [hne0, hne1, hne2]
      intro α hα β hβ
      rw [hval_eq α hα, hval_eq β hβ]
    intro q hq α hα β hβ
    let _ : NormalizedGCDMonoid (MvPolynomial (Fin 3) ℝ) := mvPolyNormalizedGCDMonoid 3
    rw [mem_ecLazardProjection] at hq
    rcases hq with hPL | ⟨e, he, hA, hhA, rfl⟩
    · rw [mem_lazardProjectionMv, Finset.mem_lazardProjection] at hPL
      rcases hPL with ⟨p, hp, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ |
          ⟨e₁, he₁, e₂, he₂, hne, rfl⟩
      · rw [Finset.mem_singleton.mp hp]
        -- `content (lastVarEquiv 3 f)` is `1` since `lastVarEquiv 3 f` is primitive.
        have hprim : (lastVarEquiv 3 f).IsPrimitive := by
          rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
          intro r hr
          have hd0 : r ∣ MvPolynomial.X (0 : Fin 3) := by
            obtain ⟨q', hq'⟩ := hr
            refine ⟨q'.coeff 1, ?_⟩
            have hc := congr_arg (fun P : Polynomial (MvPolynomial (Fin 3) ℝ) ↦ P.coeff 1) hq'
            simpa [hf_eq] using hc
          have hd1 : r ∣ MvPolynomial.X (1 : Fin 3) := by
            obtain ⟨q', hq'⟩ := hr
            refine ⟨q'.coeff 0, ?_⟩
            have hc := congr_arg (fun P : Polynomial (MvPolynomial (Fin 3) ℝ) ↦ P.coeff 0) hq'
            simpa [hf_eq] using hc
          have hirr0 : Irreducible (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) := by
            have heq := MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℝ 2).toMulEquiv
              (x := MvPolynomial.X (0 : Fin 3))
            have hX : (MvPolynomial.finSuccEquiv ℝ 2) (MvPolynomial.X 0) = Polynomial.X :=
              MvPolynomial.finSuccEquiv_X_zero
            rw [← heq]
            change Irreducible ((MvPolynomial.finSuccEquiv ℝ 2) (MvPolynomial.X 0))
            rw [hX]
            exact Polynomial.irreducible_X
          rcases hirr0.dvd_iff.mp hd0 with hu | hassoc
          · exact hu
          · exfalso
            have hX0_dvd : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ∣ MvPolynomial.X 1 :=
              hassoc.dvd.trans hd1
            obtain ⟨w, hw⟩ := hX0_dvd
            have hev := congr_arg (MvPolynomial.eval ![0, (1 : ℝ), 0]) hw
            simp at hev
        rw [Polynomial.isPrimitive_iff_content_eq_one.mp hprim]
        simpa only [map_one] using hval_const 1 α hα β hβ
      · rw [Finset.mem_singleton.mp he, hlead_f]
        exact hval_X0 α hα β hβ
      · rw [Finset.mem_singleton.mp he, htrail_f]
        exact hval_X1 α hα β hβ
      · rw [Finset.mem_singleton.mp he, hdiscr_f]
        simpa only [map_one] using hval_const 1 α hα β hβ
      · rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne
        exact (hne rfl).elim
    · rw [Finset.mem_singleton.mp he]
      rw [Finset.mem_image] at hhA
      obtain ⟨h₀, hh₀, rfl⟩ := hhA
      rw [Finset.mem_insert, Finset.mem_singleton] at hh₀
      rcases hh₀ with rfl | rfl
      · have h0 : (lastVarEquiv 3 f).resultant (lastVarEquiv 3 f) = 0 :=
          Polynomial.resultant_self_eq_zero _ (by omega)
        rw [h0]
        simp
      · rw [hres_fg]
        exact hval_res α hα β hβ
  · -- No continuous strictly ordered stack over `S` makes `g` sign-invariant on all sections
    -- and sectors over `S`.
    rintro ⟨k, θ, -, hstrict, hsec_si, hsect_si⟩
    let αPos : S := ⟨![0, 0, 1], by simp [S]⟩
    let αNeg : S := ⟨![0, 0, -1], by simp [S]⟩
    have hcov := TauCeti.iUnion_sectionSet_union_iUnion_sectorSet
      (fun α : S ↦ (hstrict α).monotone)
    have hmem : (αPos, (0 : ℝ)) ∈ (⋃ i, TauCeti.sectionSet θ i) ∪ ⋃ j, TauCeti.sectorSet θ j := by
      rw [hcov]
      trivial
    have hg_pos : MvPolynomial.eval (Fin.snoc αPos.1 (0 : ℝ)) g < 0 := by
      simp [g, αPos]
    have hg_neg : ∀ t : ℝ, 0 < MvPolynomial.eval (Fin.snoc αNeg.1 t) g := by
      intro t
      have h1 : MvPolynomial.eval (Fin.snoc αNeg.1 t) g = t ^ 2 + 1 := by
        simp [g, αNeg]
      rw [h1]
      positivity
    rcases hmem with hsec | hsect
    · rw [Set.mem_iUnion] at hsec
      obtain ⟨i, hi⟩ := hsec
      have hmemNeg : (αNeg, θ i αNeg) ∈ TauCeti.sectionSet θ i := TauCeti.mem_sectionSet.mpr rfl
      have hsign := (TauCeti.signInvariant_def.mp (hsec_si i)) _ hi _ hmemNeg
      have hlt : MvPolynomial.eval (Fin.snoc αNeg.1 (θ i αNeg)) g < 0 :=
        (RelOp.holds_iff_of_sign_eq .lt hsign).mp hg_pos
      exact (lt_asymm hlt (hg_neg (θ i αNeg))).elim
    · rw [Set.mem_iUnion] at hsect
      obtain ⟨j, hj⟩ := hsect
      have hfst := TauCeti.fst_image_sectorSet hstrict j
      have hαNeg_mem : αNeg ∈ Prod.fst '' TauCeti.sectorSet θ j := by
        rw [hfst]; trivial
      obtain ⟨⟨α', t⟩, hmemNeg, hα'⟩ := hαNeg_mem
      dsimp only at hα'
      subst hα'
      have hsign := (TauCeti.signInvariant_def.mp (hsect_si j)) _ hj _ hmemNeg
      have hlt : MvPolynomial.eval (Fin.snoc αNeg.1 t) g < 0 :=
        (RelOp.holds_iff_of_sign_eq .lt hsign).mp hg_pos
      exact (lt_asymm hlt (hg_neg t)).elim

/-! ### Equational Constraints, Gröbner Bases, and Partial CAD (`main.tex:274-292, 332-345`) -/

/-- **Equational constraint truth-invariance (`main.tex:279`, Collins 1998)**:
If `f` is `SignInvariant` on a cell `U` and every polynomial appearing in `Φ` is `SignInvariant`
on `U` whenever `U ⊆ zeroSet f`, then the equational-constraint conjunction `(f = 0) ∧ Φ` is
`TruthInvariantOn` `U`. -/
theorem truthInvariantOn_ec_of_signInvariant_on_zeroSet {n : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (Φ : RealFormula n) {U : Set (Fin n → ℝ)}
    (hf : TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x f) U)
    (hΦ : U ⊆ zeroSet f →
      ∀ g ∈ Φ.polys, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x g) U) :
    TruthInvariantOn (RealFormula.and (RealFormula.atom f .eq) Φ).Holds U := by
  rw [truthInvariantOn_iff]
  by_cases hsub : U ⊆ zeroSet f
  · have hΦ_ti := truthInvariantOn_of_signInvariant_polys Φ (hΦ hsub)
    rw [truthInvariantOn_iff] at hΦ_ti
    intro x hx y hy
    simp only [RealFormula.holds_and, RealFormula.holds_atom, RelOp.holds_eq,
      (mem_zeroSet f x).mp (hsub hx), (mem_zeroSet f y).mp (hsub hy), true_and]
    exact hΦ_ti x hx y hy
  · intro x hx y hy
    have hnot : ∀ z ∈ U, MvPolynomial.eval z f ≠ 0 := by
      intro z hz h0
      apply hsub
      intro w hw
      rw [mem_zeroSet]
      have hsign := (TauCeti.signInvariant_def.mp hf) z hz w hw
      exact (RelOp.holds_iff_of_sign_eq .eq hsign).mp h0
    simp [RealFormula.holds_and, RealFormula.holds_atom, RelOp.holds_eq,
      hnot x hx, hnot y hy]

/-- **Gröbner basis variety invariance (`main.tex:282-291`)**:
Replacing a set of equational constraints `P` by any generating set `Q` of the same ideal (such
as a lexicographic Gröbner basis) preserves the common real zero variety identically. -/
theorem zeroSet_iInter_eq_of_ideal_span_eq {n : ℕ}
    (P Q : Set (MvPolynomial (Fin n) ℝ))
    (hspan : Ideal.span P = Ideal.span Q) :
    (⋂ p ∈ P, zeroSet p) = ⋂ q ∈ Q, zeroSet q := by
  ext x
  simp only [Set.mem_iInter, mem_zeroSet]
  have hker : ∀ S : Set (MvPolynomial (Fin n) ℝ),
      (∀ p ∈ S, MvPolynomial.eval x p = 0) ↔
        Ideal.span S ≤ RingHom.ker (MvPolynomial.eval x) := fun S ↦ by
    rw [Ideal.span_le]
    rfl
  rw [hker P, hker Q, hspan]

/-- **McCallum resultant propagation (`main.tex:287`, McCallum 2001)**:
If `f₁` and `f₂` vanish simultaneously at `(α, y) ∈ ℝⁿ⁺¹` and at least one has positive formal
degree in the last variable `x_{n+1}`, then their resultant with respect to `x_{n+1}` vanishes at
`α ∈ ℝⁿ` unconditionally (even when leading coefficients vanish at `α`). -/
theorem resultant_eval_eq_zero_of_common_root {n : ℕ}
    (f₁ f₂ : MvPolynomial (Fin (n + 1)) ℝ) (α : Fin n → ℝ) (y : ℝ)
    (hf₁ : MvPolynomial.eval (Fin.snoc α y) f₁ = 0)
    (hf₂ : MvPolynomial.eval (Fin.snoc α y) f₂ = 0)
    (hpos : 0 < (lastVarEquiv n f₁).natDegree ∨ 0 < (lastVarEquiv n f₂).natDegree) :
    MvPolynomial.eval α ((lastVarEquiv n f₁).resultant (lastVarEquiv n f₂)) = 0 := by
  let p₁ := (lastVarEquiv n f₁).map (MvPolynomial.eval α)
  let p₂ := (lastVarEquiv n f₂).map (MvPolynomial.eval α)
  change MvPolynomial.eval α ((lastVarEquiv n f₁).resultant (lastVarEquiv n f₂)
    (lastVarEquiv n f₁).natDegree (lastVarEquiv n f₂).natDegree) = 0
  rw [← Polynomial.resultant_map_map]
  obtain ⟨u, v, -, -, huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant p₁ p₂
    Polynomial.natDegree_map_le Polynomial.natDegree_map_le (by omega)
  have hev := congrArg (Polynomial.eval y) huv
  have hp₁ : p₁.eval y = 0 := (eval_map_lastVarEquiv f₁ α y).trans hf₁
  have hp₂ : p₂.eval y = 0 := (eval_map_lastVarEquiv f₂ α y).trans hf₂
  simpa [p₁, p₂, hp₁, hp₂] using hev.symm

/-! ### Sign-Invariant CAD Quantifier Elimination and Partial CAD (`main.tex:251-259, 332-345`) -/

/-- **CAD existential step (`main.tex:253`)**:
Let `𝒞` be a CAD of `ℝⁿ⁺¹`, `P : (Fin (n + 1) → ℝ) → Prop` be truth-invariant on every cell
`U ∈ 𝒞`, and `C ∈ Fin.tail '' 𝒞` be a base cell. Given any family of sample points
`s : (U : {U ∈ 𝒞 | Fin.tail '' U = C}) → U`, for every `α ∈ C`,
`(∃ t : ℝ, P (Fin.cons t α)) ↔ ∃ U, P (s U).1`.
In particular, the projected predicate `α ↦ ∃ t, P (Fin.cons t α)` is truth-invariant on `C`. -/
theorem cad_exists_step {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    (h𝒞 : TauCeti.IsCAD (n + 1) 𝒞) {P : (Fin (n + 1) → ℝ) → Prop}
    (hP : ∀ U ∈ 𝒞, ∀ x ∈ U, ∀ y ∈ U, P x ↔ P y)
    {C : Set (Fin n → ℝ)} (hC : C ∈ Set.image Fin.tail '' 𝒞)
    (s : (U : {U ∈ 𝒞 | Fin.tail '' U = C}) → U.1) :
    ∀ α ∈ C, (∃ t : ℝ, P (Fin.cons t α)) ↔ ∃ U : {U ∈ 𝒞 | Fin.tail '' U = C}, P (s U).1 := by
  intro α hα
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨U, hU, hyU⟩ := Set.mem_sUnion.mp (h𝒞.isPartition.sUnion_eq_univ ▸ Set.mem_univ
      (Fin.cons t α))
    have htail_eq : Fin.tail '' U = C := by
      obtain ⟨U₀, hU₀, hU₀C⟩ := hC
      rcases h𝒞.image_tail_eq_or_disjoint hU hU₀ with heq | hdisj
      · exact heq.trans hU₀C
      · exfalso
        have hmem1 : α ∈ Fin.tail '' U :=
          ⟨Fin.cons t α, hyU, Fin.tail_cons (α := fun _ ↦ ℝ) t α⟩
        have hmem2 : α ∈ Fin.tail '' U₀ := hU₀C.symm ▸ hα
        exact Set.disjoint_left.mp hdisj hmem1 hmem2
    let U' : {U ∈ 𝒞 | Fin.tail '' U = C} := ⟨U, hU, htail_eq⟩
    exact ⟨U', (hP U hU (Fin.cons t α) hyU (s U').1 (s U').2).mp ht⟩
  · rintro ⟨U, hPU⟩
    have hα_img : α ∈ Fin.tail '' U.1 := U.2.2.symm ▸ hα
    obtain ⟨y, hyU, hyα⟩ := hα_img
    refine ⟨y 0, ?_⟩
    have hy_eq : Fin.cons (y 0) α = y := by
      rw [← hyα, Fin.cons_self_tail]
    rw [hy_eq]
    exact (hP U.1 U.2.1 (s U).1 (s U).2 y hyU).mp hPU

/-- **CAD universal step (`main.tex:254`)**:
Under the same hypotheses as `cad_exists_step`, for every `α ∈ C`,
`(∀ t : ℝ, P (Fin.cons t α)) ↔ ∀ U, P (s U).1`.
In particular, `α ↦ ∀ t, P (Fin.cons t α)` is truth-invariant on `C`. -/
theorem cad_forall_step {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    (h𝒞 : TauCeti.IsCAD (n + 1) 𝒞) {P : (Fin (n + 1) → ℝ) → Prop}
    (hP : ∀ U ∈ 𝒞, ∀ x ∈ U, ∀ y ∈ U, P x ↔ P y)
    {C : Set (Fin n → ℝ)} (hC : C ∈ Set.image Fin.tail '' 𝒞)
    (s : (U : {U ∈ 𝒞 | Fin.tail '' U = C}) → U.1) :
    ∀ α ∈ C, (∀ t : ℝ, P (Fin.cons t α)) ↔ ∀ U : {U ∈ 𝒞 | Fin.tail '' U = C}, P (s U).1 := by
  intro α hα
  have hneg := cad_exists_step h𝒞 (P := fun y ↦ ¬ P y)
    (fun U hU x hx y hy ↦ not_congr (hP U hU x hx y hy)) hC s α hα
  have hnot := not_congr hneg
  simpa only [not_exists, not_not] using hnot

/-- Unified CAD quantifier step (`Q = ∃` or `Q = ∀`): if `P` is truth-invariant on every cell of
a CAD `𝒞` of `ℝⁿ⁺¹`, then `α ↦ Q.apply (fun t ↦ P (Fin.cons t α))` is truth-invariant on every
projected base cell `C ∈ Fin.tail '' 𝒞`. -/
theorem cad_quantifier_step {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    (h𝒞 : TauCeti.IsCAD (n + 1) 𝒞) (Q : Quantifier) {P : (Fin (n + 1) → ℝ) → Prop}
    (hP : ∀ U ∈ 𝒞, ∀ x ∈ U, ∀ y ∈ U, P x ↔ P y) :
    ∀ C ∈ Set.image Fin.tail '' 𝒞, ∀ α ∈ C, ∀ β ∈ C,
      Q.apply (fun t ↦ P (Fin.cons t α)) ↔ Q.apply (fun t ↦ P (Fin.cons t β)) := by
  classical
  intro C hC α hα β hβ
  have hex : ∀ U : {U ∈ 𝒞 | Fin.tail '' U = C}, U.1.Nonempty := fun U ↦
    (h𝒞.isConnected U.2.1).nonempty
  choose s hs using hex
  cases Q with
  | exists_ =>
    exact (cad_exists_step h𝒞 hP hC (fun U ↦ ⟨s U, hs U⟩) α hα).trans
      (cad_exists_step h𝒞 hP hC (fun U ↦ ⟨s U, hs U⟩) β hβ).symm
  | forall_ =>
    exact (cad_forall_step h𝒞 hP hC (fun U ↦ ⟨s U, hs U⟩) α hα).trans
      (cad_forall_step h𝒞 hP hC (fun U ↦ ⟨s U, hs U⟩) β hβ).symm

/-- **Partial CAD existential early termination (`main.tex:335-345`, Collins & Hong 1991)**:
If a single child cell `U₀ ∈ 𝒞` lying over base cell `C` contains a sample point `y₀ ∈ U₀`
satisfying `P`, then `∃ t, P (Fin.cons t α)` is true throughout `C` without evaluating any other
child cells. -/
theorem partial_cad_exists_early_true {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    {P : (Fin (n + 1) → ℝ) → Prop}
    (hP : ∀ U ∈ 𝒞, ∀ x ∈ U, ∀ y ∈ U, P x ↔ P y)
    {C : Set (Fin n → ℝ)} {U₀ : Set (Fin (n + 1) → ℝ)}
    (hU₀ : U₀ ∈ 𝒞) (hproj : Fin.tail '' U₀ = C)
    {y₀ : Fin (n + 1) → ℝ} (hy₀ : y₀ ∈ U₀) (hPy₀ : P y₀) :
    ∀ α ∈ C, ∃ t : ℝ, P (Fin.cons t α) := by
  intro α hα
  obtain ⟨y, hyU₀, hyα⟩ := hproj.symm ▸ hα
  refine ⟨y 0, ?_⟩
  rw [← hyα, Fin.cons_self_tail]
  exact (hP U₀ hU₀ y₀ hy₀ y hyU₀).mp hPy₀

/-- **Partial CAD universal early termination (`main.tex:335-345`, Collins & Hong 1991)**:
If a single child cell `U₀ ∈ 𝒞` lying over base cell `C` contains a sample point `y₀ ∈ U₀`
falsifying `P`, then `∀ t, P (Fin.cons t α)` is false throughout `C` without evaluating any other
child cells. -/
theorem partial_cad_forall_early_false {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    {P : (Fin (n + 1) → ℝ) → Prop}
    (hP : ∀ U ∈ 𝒞, ∀ x ∈ U, ∀ y ∈ U, P x ↔ P y)
    {C : Set (Fin n → ℝ)} {U₀ : Set (Fin (n + 1) → ℝ)}
    (hU₀ : U₀ ∈ 𝒞) (hproj : Fin.tail '' U₀ = C)
    {y₀ : Fin (n + 1) → ℝ} (hy₀ : y₀ ∈ U₀) (hPy₀ : ¬ P y₀) :
    ∀ α ∈ C, ¬ ∀ t : ℝ, P (Fin.cons t α) := by
  intro α hα hall
  obtain ⟨t, ht⟩ := partial_cad_exists_early_true (P := fun y ↦ ¬ P y)
    (fun U hU x hx y hy ↦ not_congr (hP U hU x hx y hy)) hU₀ hproj hy₀ hPy₀ α hα
  exact ht (hall t)

/-- Every semialgebraic subset of `ℝⁿ` is the exact solution set of a quantifier-free Tarski
formula `Ψ : RealFormula n`. -/
theorem exists_realFormula_of_isSemialgebraic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) :
    ∃ Ψ : RealFormula n, Ψ.solutionSet = S := by
  refine TauCeti.IsSemialgebraic.induction (motive := fun S ↦ ∃ Ψ : RealFormula n,
      Ψ.solutionSet = S) ?_ ?_ ?_ ?_ hS
  · intro p
    refine ⟨RealFormula.atom p .eq, ?_⟩
    ext x
    simp [RealFormula.mem_solutionSet, RealFormula.holds_atom, RelOp.holds_eq]
  · intro p
    refine ⟨RealFormula.atom p .gt, ?_⟩
    ext x
    simp [RealFormula.mem_solutionSet, RealFormula.holds_atom, RelOp.holds_gt]
  · intro s _ ih
    obtain ⟨Ψ, hΨ⟩ := ih
    refine ⟨RealFormula.not Ψ, ?_⟩
    ext x
    simp [RealFormula.mem_solutionSet, RealFormula.holds_not, ← hΨ]
  · intro s t _ _ ihs iht
    obtain ⟨Ψ₁, hΨ₁⟩ := ihs
    obtain ⟨Ψ₂, hΨ₂⟩ := iht
    refine ⟨RealFormula.or Ψ₁ Ψ₂, ?_⟩
    ext x
    simp [RealFormula.mem_solutionSet, RealFormula.holds_or, ← hΨ₁, ← hΨ₂]

/-- **CAD solution formula construction (`main.tex:256-259`)**:
Given a CAD `𝒟` of `ℝⁿ⁰` on which a predicate `P : (Fin n₀ → ℝ) → Prop` is truth-invariant, each
cell `C ∈ 𝒟` admits a defining formula `TF(C) : RealFormula n₀`, and the finite disjunction
`⋁_{C ∈ 𝒟, P(C) ≡ true} TF(C)` defines `{y | P y}` exactly. -/
theorem cad_qe_tarski_formula_disjunction {n₀ : ℕ} {𝒟 : Set (Set (Fin n₀ → ℝ))}
    (h𝒟 : TauCeti.IsCAD n₀ 𝒟) {P : (Fin n₀ → ℝ) → Prop}
    (hP : ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C, P x ↔ P y) :
    ∃ (L : List (Set (Fin n₀ → ℝ))) (TF : Set (Fin n₀ → ℝ) → RealFormula n₀),
      (∀ C ∈ L, C ∈ 𝒟 ∧ ∀ y ∈ C, P y) ∧
      (∀ C ∈ 𝒟, (∀ y ∈ C, P y) → C ∈ L) ∧
      (∀ C ∈ 𝒟, (TF C).solutionSet = C) ∧
      ∀ y : Fin n₀ → ℝ, (RealFormula.bigOr (L.map TF)).Holds y ↔ P y := by
  obtain ⟨L, TF, hL, hC, hTF, -, hiff⟩ := cad_qe_disjunction_aux h𝒟 hP
    (CellProp := fun _ ↦ True)
    (fun C hC' ↦ by
      obtain ⟨Ψ, hΨ⟩ := exists_realFormula_of_isSemialgebraic (h𝒟.isSemialgebraic hC')
      exact ⟨Ψ, trivial, hΨ⟩)
    trivial (fun _ _ ↦ trivial)
  exact ⟨L, TF, hL, hC, fun C hC' ↦ (hTF C hC').2, hiff⟩

/-- Inductive projection of truth-invariance through `m` CAD lifting levels (`main.tex:256`),
preserving `IsTarskiCAD` when supplied. -/
private theorem cad_evalQuantifiers_truthInvariant {n₀ : ℕ} :
    ∀ (m : ℕ) (Q : Fin m → Quantifier) (P : (Fin (n₀ + m) → ℝ) → Prop)
      (𝒞 : Set (Set (Fin (n₀ + m) → ℝ))),
      TauCeti.IsCAD (n₀ + m) 𝒞 →
      (∀ U ∈ 𝒞, ∀ x ∈ U, ∀ y ∈ U, P (x ∘ Fin.revPerm.symm) ↔ P (y ∘ Fin.revPerm.symm)) →
      ∃ 𝒟 : Set (Set (Fin n₀ → ℝ)),
        TauCeti.IsCAD n₀ 𝒟 ∧
        (IsTarskiCAD (n₀ + m) 𝒞 → IsTarskiCAD n₀ 𝒟) ∧
        ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C,
          evalQuantifiers Q P (x ∘ Fin.revPerm.symm) ↔
            evalQuantifiers Q P (y ∘ Fin.revPerm.symm)
  | 0, _, _, 𝒞, h𝒞, hP => ⟨𝒞, h𝒞, id, hP⟩
  | m + 1, Q, P, 𝒞, h𝒞, hP => by
    have hstep := cad_quantifier_step h𝒞 (Q (Fin.last m)) hP
    have hP' : ∀ C ∈ Set.image Fin.tail '' 𝒞, ∀ x ∈ C, ∀ y ∈ C,
        (Q (Fin.last m)).apply (fun t ↦ P (Fin.snoc (x ∘ Fin.revPerm.symm) t)) ↔
          (Q (Fin.last m)).apply (fun t ↦ P (Fin.snoc (y ∘ Fin.revPerm.symm) t)) := by
      intro C hC x hx y hy
      have hrew : ∀ (z : Fin (n₀ + m) → ℝ) (t : ℝ),
          Fin.cons t z ∘ Fin.revPerm.symm = Fin.snoc (z ∘ Fin.revPerm.symm) t := by
        intro z t
        rw [fin_revPerm_symm_eq_rev, fin_revPerm_symm_eq_rev]
        simpa only [Fin.tail_cons, Fin.cons_zero] using
          (Fin.snoc_tail_comp_rev (Fin.cons t z)).symm
      simpa only [hrew] using hstep C hC x hx y hy
    obtain ⟨𝒟, h𝒟, h𝒟t, h𝒟ti⟩ := cad_evalQuantifiers_truthInvariant m (Fin.init Q)
      (fun z ↦ (Q (Fin.last m)).apply (fun t ↦ P (Fin.snoc z t)))
      (Set.image Fin.tail '' 𝒞) h𝒞.image_tail hP'
    exact ⟨𝒟, h𝒟, fun h ↦ h𝒟t h.image_tail, h𝒟ti⟩

/-- **Complete Sign-Invariant Lazard CAD Quantifier Elimination (`main.tex:251-259`)**:
Every prenex real formula `Φ : PrenexFormula n₀ m` admits a quantifier-free `RealFormula n₀`
solving `Φ` (`IsQESolution Φ Ψ`), constructed via a Lazard-valuation-invariant CAD of `ℝ^{n₀ + m}`
projected down to `ℝ^{n₀}` and assembled as the disjunction of defining formulas of true base
cells. -/
theorem exists_isQESolution_cad {n₀ m : ℕ} (Φ : PrenexFormula n₀ m) :
    ∃ Ψ : RealFormula n₀, IsQESolution Φ Ψ := by
  classical
  let F : Finset (MvPolynomial (Fin (n₀ + m)) ℝ) :=
    Φ.matrix.polys.image (MvPolynomial.rename Fin.revPerm.symm)
  obtain ⟨𝒞, h𝒞, -, -, hsi⟩ := TauCeti.exists_isCAD_lazardValuationReindex_eq F
  have hP_ti : ∀ U ∈ 𝒞, ∀ x ∈ U, ∀ y ∈ U,
      Φ.matrix.Holds (x ∘ Fin.revPerm.symm) ↔ Φ.matrix.Holds (y ∘ Fin.revPerm.symm) := by
    intro U hU
    have hti := truthInvariantOn_of_signInvariant_polys
      (Φ.matrix.rename Fin.revPerm.symm) (E := U) (by
        intro g hg
        obtain ⟨p, hp, rfl⟩ := (RealFormula.mem_polys_rename _ _ _).mp hg
        exact hsi _ (Finset.mem_image_of_mem _ hp) U hU)
    rw [truthInvariantOn_iff] at hti
    intro x hx y hy
    simpa only [RealFormula.holds_rename] using hti x hx y hy
  obtain ⟨𝒟, h𝒟, -, h𝒟_ti⟩ := cad_evalQuantifiers_truthInvariant m Φ.quantifiers Φ.matrix.Holds 𝒞
    h𝒞 hP_ti
  obtain ⟨L, TF, -, -, -, hdisj⟩ := cad_qe_tarski_formula_disjunction h𝒟 h𝒟_ti
  refine ⟨(RealFormula.bigOr (L.map TF)).rename Fin.revPerm, ?_⟩
  rw [isQESolution_iff]
  intro y
  rw [RealFormula.holds_rename, hdisj (y ∘ Fin.revPerm), PrenexFormula.holds_iff]
  have hcomp : (y ∘ Fin.revPerm) ∘ Fin.revPerm.symm = y := by
    ext i; simp [Function.comp_def]
  rw [hcomp]

/-- **Tarski-preserving CAD Quantifier Elimination (`main.tex:189, 251-259`)**:
If `Φ : PrenexFormula n₀ m` has a Tarski matrix (`Φ.matrix.IsTarski`, i.e., integer polynomial
coefficients), then CAD quantifier elimination produces an equivalent quantifier-free **Tarski**
formula `Ψ : RealFormula n₀` (`Ψ.IsTarski ∧ IsQESolution Φ Ψ`). -/
theorem exists_isQESolution_cad_tarski {n₀ m : ℕ} (Φ : PrenexFormula n₀ m)
    (hΦ : Φ.matrix.IsTarski) :
    ∃ Ψ : RealFormula n₀, Ψ.IsTarski ∧ IsQESolution Φ Ψ := by
  classical
  have hZ : ∀ p : Φ.matrix.polys, ∃ q : MvPolynomial (Fin (n₀ + m)) ℤ,
      MvPolynomial.map (Int.castRingHom ℝ) q = p.1 := fun p ↦
    RealFormula.isTarski_iff.mp hΦ p.1 p.2
  choose q hq using hZ
  let P : Finset (MvPolynomial (Fin (n₀ + m)) ℤ) :=
    Finset.univ.image fun p : Φ.matrix.polys ↦ MvPolynomial.rename Fin.revPerm.symm (q p)
  obtain ⟨𝒞, h𝒞, h𝒞_tarski, hsi⟩ := exists_isCAD_signInvariant_tarski P
  have hP_ti : ∀ U ∈ 𝒞, ∀ x ∈ U, ∀ y ∈ U,
      Φ.matrix.Holds (x ∘ Fin.revPerm.symm) ↔ Φ.matrix.Holds (y ∘ Fin.revPerm.symm) := by
    intro U hU
    have hti := truthInvariantOn_of_signInvariant_polys
      (Φ.matrix.rename Fin.revPerm.symm) (E := U) (by
        intro g hg
        obtain ⟨p, hp, rfl⟩ := (RealFormula.mem_polys_rename _ _ _).mp hg
        have hsi' := hsi _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨p, hp⟩)) U hU
        convert hsi' using 2 with y
        have hp_eq : p = MvPolynomial.map (Int.castRingHom ℝ) (q ⟨p, hp⟩) :=
          (hq ⟨p, hp⟩).symm
        conv_lhs => rw [hp_eq, ← MvPolynomial.map_rename, MvPolynomial.eval_map])
    rw [truthInvariantOn_iff] at hti
    intro x hx y hy
    simpa only [RealFormula.holds_rename] using hti x hx y hy
  obtain ⟨𝒟, h𝒟, h𝒟_tarski, h𝒟_ti⟩ := cad_evalQuantifiers_truthInvariant m Φ.quantifiers
    Φ.matrix.Holds 𝒞 h𝒞 hP_ti
  obtain ⟨L, TF, -, -, -, hdisj_tarski, hdisj⟩ :=
    cad_qe_tarski_formula_disjunction_tarski h𝒟 (h𝒟_tarski h𝒞_tarski) h𝒟_ti
  refine ⟨(RealFormula.bigOr (L.map TF)).rename Fin.revPerm,
    RealFormula.isTarski_rename Fin.revPerm hdisj_tarski, ?_⟩
  rw [isQESolution_iff]
  intro y
  rw [RealFormula.holds_rename, hdisj (y ∘ Fin.revPerm), PrenexFormula.holds_iff]
  have hcomp : (y ∘ Fin.revPerm) ∘ Fin.revPerm.symm = y := by
    ext i; simp [Function.comp_def]
  rw [hcomp]

/-! ### Non-Vacuity Joint-Hypothesis Witness for Theorem 1 -/

/-- **Non-degenerate joint-hypothesis witness for Theorem 1 (`thm:point-curtains`)**:
The irreducible 3-variable polynomial `f(x, y, z) = x · z + y` (`pointCurtainPoly`) satisfies
all hypotheses of `exists_signInvariant_cad_of_pointCurtains_irreducible` together with
`g(x, y, z) = z² - x - 1` (positive degree, primitive, irreducible, and having an implicit
isolated point-curtain at `(0, 0)`), producing a sign-invariant CAD lift from `P_L^{{f}}`. -/
theorem thm_point_curtains_nonvacuity_witness :
    let f : MvPolynomial (Fin 3) ℝ := pointCurtainPoly
    let g : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 - 1
    Irreducible (lastVarEquiv 2 f) ∧
    0 < (lastVarEquiv 2 f).natDegree ∧
    (lastVarEquiv 2 f).IsPrimitive ∧
    OnlyPointCurtains f ∧
    ∃ (𝒟 : Set (Set (Fin 2 → ℝ))) (𝒞 : Set (Set (Fin 3 → ℝ))),
      TauCeti.IsCAD 2 𝒟 ∧
      TauCeti.IsCAD 3 𝒞 ∧
      Set.image Fin.tail '' 𝒞 = 𝒟 ∧
      (∀ U ∈ 𝒞,
        TauCeti.SignInvariant
          (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm f)) U) ∧
      (∀ h ∈ ({f, g} : Finset (MvPolynomial (Fin 3) ℝ)), ∀ U ∈ 𝒞,
        U ⊆ zeroSet (MvPolynomial.rename Fin.revPerm.symm f) →
        TauCeti.SignInvariant
          (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval y (MvPolynomial.rename Fin.revPerm.symm h))
          U) := by
  classical
  intro f g
  have hf_eq : lastVarEquiv 2 f =
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (MvPolynomial.X 1) :=
    lastVarEquiv_pointCurtainPoly
  have hdeg : (lastVarEquiv 2 f).natDegree = 1 := by
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul (MvPolynomial.X_ne_zero (0 : Fin 2)), Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (MvPolynomial.X_ne_zero (0 : Fin 2)),
        Polynomial.natDegree_X]
      norm_num
  have hdeg_pos : 0 < (lastVarEquiv 2 f).natDegree := by omega
  have hprim : (lastVarEquiv 2 f).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    obtain ⟨q', hq'⟩ := hr
    have hfac : f = liftBasePoly r * (lastVarEquiv 2).symm q' := by
      apply (lastVarEquiv 2).injective
      rw [map_mul, lastVarEquiv_liftBasePoly, AlgEquiv.apply_symm_apply]
      exact hq'
    exact pointCurtainPoly_no_nonunit_base_factor r ((lastVarEquiv 2).symm q') hfac
  have hirr : Irreducible (lastVarEquiv 2 f) := by
    refine ⟨?_, fun a b hab ↦ ?_⟩
    · intro hu
      have h0 : (lastVarEquiv 2 f).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have hne0 : lastVarEquiv 2 f ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
      have ha0 : a ≠ 0 := fun h ↦ hne0 (by simp [hab, h])
      have hb0 : b ≠ 0 := fun h ↦ hne0 (by simp [hab, h])
      have hsum : a.natDegree + b.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have hcase : a.natDegree = 0 ∨ b.natDegree = 0 := by omega
      rcases hcase with ha | hb
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha] at hab ⊢
        have hu : IsUnit (a.coeff 0) :=
          Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim (a.coeff 0) ⟨b, hab⟩
        exact hu.map Polynomial.C
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb] at hab ⊢
        have hu : IsUnit (b.coeff 0) :=
          Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim (b.coeff 0)
            ⟨a, by rw [hab, mul_comm]⟩
        exact hu.map Polynomial.C
  have hpt : OnlyPointCurtains f := implicitPointCurtain_witness.2.2
  obtain ⟨𝒟, 𝒞, h𝒟, h𝒞, htail, -, hf_si, hg_si⟩ :=
    exists_signInvariant_cad_of_pointCurtains_irreducible f {f, g} hirr hdeg_pos hpt
  exact ⟨hirr, hdeg_pos, hprim, hpt, 𝒟, 𝒞, h𝒟, h𝒞, htail, hf_si, hg_si⟩

end Papers.arxiv_2302_06814
