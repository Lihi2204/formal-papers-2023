module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevin George, "ALMA: Automata Learner using
   Modulo 2 Multiplicity Automata", arXiv:2301.04077, https://arxiv.org/abs/2301.04077. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_04077.Defs
public import Papers.arxiv_2301_04077.M2MA
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases

/-!
# M2MA Minimization, Observation-Table Equivalence, and Learning Bounds

This module formalizes the mathematical foundations of the minimization and exact-learning
algorithms in Sections 1, 3.2, 4.2, and 4.3 (`main.tex:42,48,124,221-231`) of Nevin George,
*ALMA: Automata Learner using Modulo 2 Multiplicity Automata* (`arXiv:2301.04077`):

* Fliess/Hankel rank lower bound on the dimension of any multiplicity automaton realizing a series;
* Sakarovitch minimization (`exists_minimal_multiplicityAutomaton`, `exists_minimal_m2ma`),
  producing a minimal equivalent automaton together with a full-rank observation table;
* Exact equivalence via a complete observation table and one-letter extensions
  (`equiv_of_observationTable`, `m2ma_equiv_of_observationTable`, Section 4.3 `main.tex:230`);
* Beimel et al. iteration bound (`learning_iterations_lt_minimal_dim`, Section 1 `main.tex:42`);
* Minimality of the 3-dimensional Figure 1 example `exampleM2MA` (`exampleM2MA_minimal`).

## Main definitions

* `hankelMatrix`, `hankelStepMatrix`: finite Hankel submatrices `(f(P_i ++ S_j))` and
  one-letter shift matrices `(f(P_i ++ a :: S_j))`.
* `reachMatrix`, `obsMatrix`: reachability and observability factor matrices of a
  multiplicity automaton.

## Main results

* `dim_ge_of_isUnit_hankelMatrix`: invertible `r × r` Hankel submatrix implies dimension `≥ r`.
* `equiv_of_observationTable`, `equiv_of_observationTable_of_nil_mem`,
  `m2ma_equiv_of_observationTable`: agreement on a complete observation table and all one-letter
  extensions implies full series/language equivalence.
* `exists_minimal_multiplicityAutomaton`, `exists_minimal_m2ma`: existence of a minimal
  equivalent automaton accompanied by a full-rank observation table.
* `learning_iterations_lt_minimal_dim`: strictly increasing invertible Hankel submatrix ranks
  starting at dimension `≥ 1` terminate within `d` equivalence queries.
* `exampleM2MA_minimal`: the Figure 1 M2MA `exampleM2MA` has minimal dimension `3`.
-/

public section

namespace Papers.arxiv_2301_04077

open Cslib Cslib.Automata Cslib.Automata.Weighted Matrix

/-! ### Hankel Submatrices and Dimension Lower Bound -/

section Hankel

variable {K Sym Q : Type*}

/-- The finite Hankel submatrix `(f(P_i ++ S_j))` for prefix family `P` and suffix family `S`. -/
def hankelMatrix (f : List Sym → K) {r : ℕ} (P S : Fin r → List Sym) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => f (P i ++ S j)

/-- Entrywise evaluation of `hankelMatrix`. -/
theorem hankelMatrix_apply (f : List Sym → K) {r : ℕ} (P S : Fin r → List Sym) (i j : Fin r) :
    hankelMatrix f P S i j = f (P i ++ S j) := by
  rfl

/-- The one-letter-shifted Hankel submatrix `(f(P_i ++ a :: S_j))` (`main.tex:230`). -/
def hankelStepMatrix (f : List Sym → K) {r : ℕ} (P S : Fin r → List Sym) (a : Sym) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => f (P i ++ a :: S j)

/-- Entrywise evaluation of `hankelStepMatrix`. -/
theorem hankelStepMatrix_apply (f : List Sym → K) {r : ℕ} (P S : Fin r → List Sym) (a : Sym)
    (i j : Fin r) :
    hankelStepMatrix f P S a i j = f (P i ++ a :: S j) := by
  rfl

/-- The reachability matrix whose `i`-th row is `stateVec A (P i)`. -/
def reachMatrix [Semiring K] [Fintype Q] [DecidableEq Q] (A : Rep K Sym Q) {r : ℕ}
    (P : Fin r → List Sym) : Matrix (Fin r) Q K :=
  Matrix.of fun i q => stateVec A (P i) q

/-- The observability matrix whose `j`-th column is `A.tail (S j)`. -/
def obsMatrix [CommRing K] [Fintype Q] (A : Rep K Sym Q) {r : ℕ}
    (S : Fin r → List Sym) : Matrix Q (Fin r) K :=
  Matrix.of fun q j => A.tail (S j) q

/-- The Hankel submatrix factors as `reachMatrix A P * obsMatrix A S`. -/
theorem hankelMatrix_eq_reachMatrix_mul_obsMatrix [CommRing K] [Fintype Q] [DecidableEq Q]
    (A : Rep K Sym Q) {r : ℕ} (P S : Fin r → List Sym) :
    hankelMatrix A.series P S = reachMatrix A P * obsMatrix A S := by
  ext i j
  simp only [hankelMatrix, reachMatrix, obsMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [series_append_eq_stateVec_dotProduct_tail, dotProduct]

/-- The one-letter-shifted Hankel submatrix factors as
`reachMatrix A P * A.mu a * obsMatrix A S`. -/
theorem hankelStepMatrix_eq_reachMatrix_mul_mu_mul_obsMatrix [CommRing K] [Fintype Q]
    [DecidableEq Q] (A : Rep K Sym Q) {r : ℕ} (P S : Fin r → List Sym) (a : Sym) :
    hankelStepMatrix A.series P S a = reachMatrix A P * A.mu a * obsMatrix A S := by
  ext i j
  simp only [hankelStepMatrix, Matrix.of_apply, series_append_cons]
  rw [Matrix.mul_assoc, Matrix.mul_apply, ← Matrix.dotProduct_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [reachMatrix, obsMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **Hankel rank lower bound**: if a series `A.series` admits an invertible `r × r` Hankel
submatrix, then `A` has at least `r` states (`main.tex:42`). -/
theorem dim_ge_of_isUnit_hankelMatrix [Field K] [Fintype Q] (A : Rep K Sym Q) {r : ℕ}
    (P S : Fin r → List Sym) (hH : IsUnit (hankelMatrix A.series P S)) :
    r ≤ Fintype.card Q := by
  classical
  obtain ⟨u, hu⟩ := hH
  have hfac : reachMatrix A P * obsMatrix A S = u.val := by
    rw [← hankelMatrix_eq_reachMatrix_mul_obsMatrix, hu]
  have hsurj : Function.Surjective (Matrix.mulVecLin (reachMatrix A P)) := by
    intro y
    refine ⟨obsMatrix A S *ᵥ (u.inv *ᵥ y), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hfac, Matrix.mulVec_mulVec, u.val_inv,
      Matrix.one_mulVec]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] using hle

end Hankel

/-! ### Observation-Table Equivalence Theorem (Section 4.3, `main.tex:230`) -/

section ObservationTableEquivalence

variable {K Sym : Type*} [Field K]

/-- **Observation-table equivalence theorem** (`main.tex:230`): if `A` has dimension `d` with
an invertible `d × d` Hankel table `(P, S)` and a hypothesis automaton `H` of dimension `dH ≤ d`
agrees with `A` on the table `P × S`, all one-letter extensions `P × Σ × S`, and the boundary
entries `P` and `S`, then `dH = d` and `H.series = A.series`. -/
theorem equiv_of_observationTable {d dH : ℕ} (A : MultiplicityAutomaton K Sym d)
    (H : MultiplicityAutomaton K Sym dH) (hd : dH ≤ d) (P S : Fin d → List Sym)
    (hH : IsUnit (hankelMatrix A.series P S))
    (hTable : ∀ i j, H.series (P i ++ S j) = A.series (P i ++ S j))
    (hExt : ∀ i a j, H.series (P i ++ a :: S j) = A.series (P i ++ a :: S j))
    (hInit : ∀ j, H.series (S j) = A.series (S j))
    (hFinal : ∀ i, H.series (P i) = A.series (P i)) :
    dH = d ∧ H.series = A.series := by
  have hHeq : hankelMatrix H.series P S = hankelMatrix A.series P S := by
    ext i j
    exact hTable i j
  have hHunit : IsUnit (hankelMatrix H.series P S) := hHeq ▸ hH
  have hge : d ≤ dH := by
    simpa using dim_ge_of_isUnit_hankelMatrix H P S hHunit
  have hdeq : dH = d := Nat.le_antisymm hd hge
  subst hdeq
  refine ⟨rfl, ?_⟩
  set RA := reachMatrix A P
  set CA := obsMatrix A S
  set RH := reachMatrix H P
  set CH := obsMatrix H S
  have hRACA : RA * CA = hankelMatrix A.series P S :=
    (hankelMatrix_eq_reachMatrix_mul_obsMatrix A P S).symm
  have hRHCH : RH * CH = RA * CA := by
    rw [hRACA, ← hHeq, hankelMatrix_eq_reachMatrix_mul_obsMatrix]
  have hdetA : IsUnit (RA * CA).det := (Matrix.isUnit_iff_isUnit_det _).mp (hRACA ▸ hH)
  rw [Matrix.det_mul] at hdetA
  have hRA : IsUnit RA := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdetA)
  have hCA : IsUnit CA := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdetA)
  have hdetH : IsUnit (RH * CH).det := (Matrix.isUnit_iff_isUnit_det _).mp (hRHCH ▸ hRACA ▸ hH)
  rw [Matrix.det_mul] at hdetH
  have hRH : IsUnit RH := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdetH)
  have hCH : IsUnit CH := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdetH)
  obtain ⟨uRA, huRA⟩ := hRA
  obtain ⟨uCA, huCA⟩ := hCA
  obtain ⟨uRH, huRH⟩ := hRH
  obtain ⟨uCH, huCH⟩ := hCH
  let T : (Matrix (Fin dH) (Fin dH) K)ˣ := uRH⁻¹ * uRA
  have hT_val : T.val = uRH.inv * uRA.val := rfl
  have hT_inv : T.inv = uRA.inv * uRH.val := rfl
  have hRH_T : RH * T.val = RA := by
    rw [← huRH, ← huRA, hT_val, ← Matrix.mul_assoc, uRH.val_inv, Matrix.one_mul]
  have hTinv_CH : T.inv * CH = CA := by
    have h1 : uRH.val * uCH.val = uRA.val * uCA.val := by
      simpa [huRH, huCH, huRA, huCA] using hRHCH
    rw [← huCH, ← huCA, hT_inv, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, uRA.inv_val,
      Matrix.one_mul]
  have hmu : ∀ a : Sym, H.mu a = T.val * A.mu a * T.inv := by
    intro a
    have hstep : RH * H.mu a * CH = RA * A.mu a * CA := by
      rw [← hankelStepMatrix_eq_reachMatrix_mul_mu_mul_obsMatrix,
        ← hankelStepMatrix_eq_reachMatrix_mul_mu_mul_obsMatrix]
      ext i j
      exact hExt i a j
    have hstep' : RH * H.mu a * CH = RH * (T.val * A.mu a * T.inv) * CH := by
      rw [hstep, ← hRH_T, ← hTinv_CH]
      simp only [Matrix.mul_assoc]
    have hleft := congrArg (fun M => uRH.inv * M * uCH.inv) hstep'
    have hcancel : ∀ X : Matrix (Fin dH) (Fin dH) K,
        uRH.inv * (RH * X * CH) * uCH.inv = X := by
      intro X
      rw [← huRH, ← huCH]
      calc
        uRH.inv * (uRH.val * X * uCH.val) * uCH.inv
          = (uRH.inv * uRH.val) * X * (uCH.val * uCH.inv) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [uRH.inv_val, uCH.val_inv, Matrix.one_mul, Matrix.mul_one]
    rwa [hcancel, hcancel] at hleft
  have hword : ∀ w : List Sym, wordMatrix H w = T.val * wordMatrix A w * T.inv := by
    intro w
    induction w with
    | nil =>
      rw [wordMatrix_nil, wordMatrix_nil, Matrix.mul_one]
      exact T.val_inv.symm
    | cons a w ih =>
      rw [wordMatrix_cons, wordMatrix_cons, hmu a, ih]
      calc
        T.val * A.mu a * T.inv * (T.val * wordMatrix A w * T.inv)
          = T.val * A.mu a * ((T.inv * T.val) * wordMatrix A w) * T.inv := by
              simp only [Matrix.mul_assoc]
        _ = T.val * (A.mu a * wordMatrix A w) * T.inv := by
              rw [T.inv_val, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
  have hlam : H.lam = A.lam ᵥ* T.inv := by
    have hlamC : H.lam ᵥ* CH = (A.lam ᵥ* T.inv) ᵥ* CH := by
      rw [Matrix.vecMul_vecMul, hTinv_CH]
      ext j
      change H.lam ⬝ᵥ H.tail (S j) = A.lam ⬝ᵥ A.tail (S j)
      exact hInit j
    have hmul := congrArg (fun v => v ᵥ* uCH.inv) hlamC
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← huCH, uCH.val_inv, Matrix.vecMul_one,
      Matrix.vecMul_one] at hmul
    exact hmul
  have hgam : H.gam = T.val *ᵥ A.gam := by
    have hRgam : RH *ᵥ H.gam = RH *ᵥ (T.val *ᵥ A.gam) := by
      rw [Matrix.mulVec_mulVec, hRH_T]
      ext i
      change stateVec H (P i) ⬝ᵥ H.gam = stateVec A (P i) ⬝ᵥ A.gam
      rw [← series_eq_stateVec_dotProduct, ← series_eq_stateVec_dotProduct]
      exact hFinal i
    have hmul := congrArg (fun v => uRH.inv *ᵥ v) hRgam
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← huRH, uRH.inv_val, Matrix.one_mulVec,
      Matrix.one_mulVec] at hmul
    exact hmul
  funext w
  rw [Rep.series, Rep.series, tail_eq_wordMatrix_mulVec, tail_eq_wordMatrix_mulVec,
    hlam, hword w, hgam, Matrix.mulVec_mulVec]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hcancel :
      T.inv * (T.val * wordMatrix A w * T.inv * T.val) = wordMatrix A w := by
    calc
      T.inv * (T.val * wordMatrix A w * T.inv * T.val)
        = (T.inv * T.val) * wordMatrix A w * (T.inv * T.val) := by simp only [Matrix.mul_assoc]
      _ = wordMatrix A w := by rw [T.inv_val, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel]

/-- When `[]` belongs to both `P` and `S`, agreement on the observation table `P × S` and
all one-letter extensions `P × Σ × S` suffices for full series equivalence (`main.tex:230`). -/
theorem equiv_of_observationTable_of_nil_mem {d dH : ℕ} (A : MultiplicityAutomaton K Sym d)
    (H : MultiplicityAutomaton K Sym dH) (hd : dH ≤ d) (P S : Fin d → List Sym)
    (hH : IsUnit (hankelMatrix A.series P S))
    (hP0 : [] ∈ Set.range P) (hS0 : [] ∈ Set.range S)
    (hTable : ∀ i j, H.series (P i ++ S j) = A.series (P i ++ S j))
    (hExt : ∀ i a j, H.series (P i ++ a :: S j) = A.series (P i ++ a :: S j)) :
    dH = d ∧ H.series = A.series := by
  obtain ⟨i₀, hi₀⟩ := hP0
  obtain ⟨j₀, hj₀⟩ := hS0
  refine equiv_of_observationTable A H hd P S hH hTable hExt ?_ ?_
  · intro j
    have h := hTable i₀ j
    simpa [hi₀] using h
  · intro i
    have h := hTable i j₀
    simpa [hj₀] using h

/-- M2MA specialization of the observation-table equivalence theorem (`main.tex:230`). -/
theorem m2ma_equiv_of_observationTable {d dH : ℕ} (A : M2MA Sym d) (H : M2MA Sym dH)
    (hd : dH ≤ d) (P S : Fin d → List Sym)
    (hH : IsUnit (hankelMatrix A.series P S))
    (hP0 : [] ∈ Set.range P) (hS0 : [] ∈ Set.range S)
    (hTable : ∀ i j, (P i ++ S j ∈ m2maLanguage H) ↔ (P i ++ S j ∈ m2maLanguage A))
    (hExt : ∀ i a j, (P i ++ a :: S j ∈ m2maLanguage H) ↔ (P i ++ a :: S j ∈ m2maLanguage A)) :
    dH = d ∧ m2maLanguage H = m2maLanguage A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have toSeries : ∀ w, (w ∈ m2maLanguage H ↔ w ∈ m2maLanguage A) → H.series w = A.series w := by
    intro w hw
    rw [mem_m2maLanguage_iff, mem_m2maLanguage_iff] at hw
    rcases zmod2_eq_zero_or_one (H.series w) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (A.series w) with h2 | h2 <;>
      simp_all
  obtain ⟨hdeq, hser⟩ := equiv_of_observationTable_of_nil_mem A H hd P S hH hP0 hS0
    (fun i j => toSeries _ (hTable i j)) (fun i a j => toSeries _ (hExt i a j))
  exact ⟨hdeq, (m2maLanguage_eq_iff_series_eq H A).mpr hser⟩

end ObservationTableEquivalence

/-! ### Sakarovitch Minimization Theorem (Sections 1, 3.2, 4.2, `main.tex:48,124,221`) -/

section Minimization

variable {K Sym Q : Type*} [Field K] [Fintype Q]

/-- Reachable state subspace spanned by `{stateVec A w | w ∈ Σ*}`. -/
private def reachSubmodule [DecidableEq Q] (A : Rep K Sym Q) : Submodule K (Q → K) :=
  Submodule.span K (Set.range (stateVec A))

/-- Unobservable subspace of `reachSubmodule A`: vectors orthogonal to every `A.tail w`. -/
private def unobsSubmodule [DecidableEq Q] (A : Rep K Sym Q) : Submodule K (reachSubmodule A) where
  carrier := { v | ∀ w : List Sym, (v : Q → K) ⬝ᵥ A.tail w = 0 }
  zero_mem' w := by simp
  add_mem' {u v} hu hv w := by
    change ((u : Q → K) + (v : Q → K)) ⬝ᵥ A.tail w = 0
    rw [add_dotProduct, hu w, hv w, add_zero]
  smul_mem' c {v} hv w := by
    change (c • (v : Q → K)) ⬝ᵥ A.tail w = 0
    rw [smul_dotProduct, hv w, smul_zero]

/-- Quotient minimal state space `R / N` of a multiplicity automaton. -/
private abbrev MinSpace [DecidableEq Q] (A : Rep K Sym Q) :=
  reachSubmodule A ⧸ unobsSubmodule A

/-- Map a word `w` to its class in `MinSpace A`. -/
private def qVec [DecidableEq Q] (A : Rep K Sym Q) (w : List Sym) : MinSpace A :=
  (unobsSubmodule A).mkQ ⟨stateVec A w, Submodule.subset_span ⟨w, rfl⟩⟩

/-- Induced right-action of a letter `a` on `reachSubmodule A`. -/
private def reachStep [DecidableEq Q] (A : Rep K Sym Q) (a : Sym) :
    reachSubmodule A →ₗ[K] reachSubmodule A where
  toFun v :=
    ⟨(v : Q → K) ᵥ* A.mu a, by
      refine Submodule.span_induction (p := fun x _ => x ᵥ* A.mu a ∈ reachSubmodule A)
        ?_ ?_ ?_ ?_ v.property
      · rintro _ ⟨w, rfl⟩
        rw [← stateVec_append_singleton]
        exact Submodule.subset_span ⟨w ++ [a], rfl⟩
      · simp
      · intro x y _ _ hx hy
        rw [Matrix.add_vecMul]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [Matrix.smul_vecMul]
        exact Submodule.smul_mem _ c hx⟩
  map_add' _ _ := Subtype.ext (Matrix.add_vecMul _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.smul_vecMul _ _ _)

/-- Induced transition endomorphism on the minimal quotient space `MinSpace A`. -/
private def minStep [DecidableEq Q] (A : Rep K Sym Q) (a : Sym) :
    MinSpace A →ₗ[K] MinSpace A :=
  Submodule.mapQ (unobsSubmodule A) (unobsSubmodule A) (reachStep A a) (by
    intro v hv w
    change ((v : Q → K) ᵥ* A.mu a) ⬝ᵥ A.tail w = 0
    rw [← Matrix.dotProduct_mulVec]
    exact hv (a :: w))

/-- Induced observation functional `x ↦ x · tail(w)` on `MinSpace A`. -/
private def minEval [DecidableEq Q] (A : Rep K Sym Q) (w : List Sym) :
    MinSpace A →ₗ[K] K :=
  Submodule.liftQ (unobsSubmodule A)
    { toFun := fun v => (v : Q → K) ⬝ᵥ A.tail w
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
    (fun _ hv => hv w)

private theorem minStep_qVec [DecidableEq Q] (A : Rep K Sym Q) (u : List Sym) (a : Sym) :
    minStep A a (qVec A u) = qVec A (u ++ [a]) := by
  change (unobsSubmodule A).mkQ (reachStep A a ⟨stateVec A u, _⟩) =
    (unobsSubmodule A).mkQ ⟨stateVec A (u ++ [a]), _⟩
  congr 1
  apply Subtype.ext
  exact (stateVec_append_singleton A u a).symm

private theorem minEval_qVec [DecidableEq Q] (A : Rep K Sym Q) (u w : List Sym) :
    minEval A w (qVec A u) = A.series (u ++ w) := by
  change stateVec A u ⬝ᵥ A.tail w = A.series (u ++ w)
  exact (series_append_eq_stateVec_dotProduct_tail A u w).symm

private theorem span_range_qVec [DecidableEq Q] (A : Rep K Sym Q) :
    Submodule.span K (Set.range (qVec A)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (unobsSubmodule A) x
  have hv : (v : Q → K) ∈ reachSubmodule A := v.property
  have hmem : v ∈ Submodule.span K
      (Set.range fun w : List Sym =>
        (⟨stateVec A w, Submodule.subset_span ⟨w, rfl⟩⟩ : reachSubmodule A)) := by
    have hmap := Submodule.map_span (reachSubmodule A).subtype
      (Set.range fun w : List Sym =>
        (⟨stateVec A w, Submodule.subset_span ⟨w, rfl⟩⟩ : reachSubmodule A))
    have hval : (v : Q → K) ∈ Submodule.map (reachSubmodule A).subtype
        (Submodule.span K (Set.range fun w : List Sym =>
          (⟨stateVec A w, Submodule.subset_span ⟨w, rfl⟩⟩ : reachSubmodule A))) := by
      rw [hmap]
      have himg : (reachSubmodule A).subtype ''
          (Set.range fun w : List Sym =>
            (⟨stateVec A w, Submodule.subset_span ⟨w, rfl⟩⟩ : reachSubmodule A)) =
          Set.range (stateVec A) := by
        ext y; simp
      rw [himg]
      exact hv
    obtain ⟨v', hv', heq⟩ := hval
    have : v' = v := Subtype.ext heq
    rwa [← this]
  have hq := Submodule.apply_mem_span_image_of_mem_span (unobsSubmodule A).mkQ hmem
  have himg : (unobsSubmodule A).mkQ ''
      (Set.range fun w : List Sym =>
        (⟨stateVec A w, Submodule.subset_span ⟨w, rfl⟩⟩ : reachSubmodule A)) =
      Set.range (qVec A) := by
    ext y; simp [qVec]
  rwa [himg] at hq

private theorem span_range_minEval [DecidableEq Q] (A : Rep K Sym Q) :
    Submodule.span K (Set.range (minEval A)) = ⊤ := by
  set D : Submodule K (Module.Dual K (MinSpace A)) := Submodule.span K (Set.range (minEval A))
  by_contra hne
  have hfinD : Module.finrank K D < Module.finrank K (Module.Dual K (MinSpace A)) :=
    Submodule.finrank_lt hne
  have hdual : Module.finrank K (Module.Dual K (MinSpace A)) = Module.finrank K (MinSpace A) :=
    Subspace.dual_finrank_eq
  rw [hdual] at hfinD
  let bD : Module.Basis (Fin (Module.finrank K D)) K D := Module.finBasis K D
  let ev : MinSpace A →ₗ[K] (Fin (Module.finrank K D) → K) :=
    { toFun := fun x j => (bD j : Module.Dual K (MinSpace A)) x
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
  have hnotinj : ¬ Function.Injective ev := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun] at hle
    omega
  have hker : LinearMap.ker ev ≠ ⊥ := by
    intro hbot
    exact hnotinj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hxD : ∀ φ ∈ D, φ x = 0 := by
    intro φ hφ
    have hcomb := bD.sum_repr ⟨φ, hφ⟩
    have hval : φ = ∑ j, bD.repr ⟨φ, hφ⟩ j • (bD j : Module.Dual K (MinSpace A)) := by
      have hsub := congrArg D.subtype hcomb.symm
      rw [map_sum] at hsub
      simpa [map_smul] using hsub
    rw [hval]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ev x j = 0 := congrFun (LinearMap.mem_ker.mp hxker) j
    simp [ev] at hj
    simp [hj]
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (unobsSubmodule A) x
  have hvmem : v ∈ unobsSubmodule A := by
    intro w
    have h0 := hxD (minEval A w) (Submodule.subset_span ⟨w, rfl⟩)
    exact h0
  exact hxne ((Submodule.Quotient.mk_eq_zero (unobsSubmodule A)).mpr hvmem)

/-- **Sakarovitch Minimization Theorem** (`main.tex:48,124,221`): every multiplicity automaton
`A` of finite state space `Q` over a field `K` admits an equivalent minimal multiplicity automaton
`M` of dimension `r ≤ |Q|`, accompanied by an invertible `r × r` Hankel observation table `(P, S)`
certifying that every equivalent representation has at least `r` states. -/
theorem exists_minimal_multiplicityAutomaton (A : Rep K Sym Q) :
    ∃ (r : ℕ) (M : MultiplicityAutomaton K Sym r) (P S : Fin r → List Sym),
      r ≤ Fintype.card Q ∧
      M.series = A.series ∧
      IsUnit (hankelMatrix M.series P S) ∧
      ∀ {Q' : Type*} [Fintype Q'] (B : Rep K Sym Q'),
        B.series = A.series → r ≤ Fintype.card Q' := by
  classical
  set r := Module.finrank K (MinSpace A)
  have hr_le : r ≤ Fintype.card Q := by
    have h1 : Module.finrank K (MinSpace A) ≤ Module.finrank K (reachSubmodule A) :=
      Submodule.finrank_quotient_le (unobsSubmodule A)
    have h2 : Module.finrank K (reachSubmodule A) ≤ Module.finrank K (Q → K) :=
      Submodule.finrank_le (reachSubmodule A)
    have h3 : Module.finrank K (Q → K) = Fintype.card Q := Module.finrank_fintype_fun_eq_card K
    omega
  -- Extract a basis of `MinSpace A` from `{qVec A w | w}`.
  obtain ⟨κP, aP, _, hspanP, hliP⟩ := exists_linearIndependent' K (qVec A)
  rw [span_range_qVec A] at hspanP
  let bP0 : Module.Basis κP K (MinSpace A) := Module.Basis.mk hliP (le_of_eq hspanP.symm)
  have hfinκP : Finite κP := Module.Finite.finite_basis bP0
  let : Fintype κP := Fintype.ofFinite κP
  have hcardP : Fintype.card κP = r := by
    simpa [r] using (Module.finrank_eq_card_basis bP0).symm
  let eP : Fin r ≃ κP := (Fintype.equivFinOfCardEq hcardP).symm
  let P : Fin r → List Sym := aP ∘ eP
  let b : Module.Basis (Fin r) K (MinSpace A) := bP0.reindex eP.symm
  have hb_apply : ∀ i : Fin r, b i = qVec A (P i) := by
    intro i
    simp [b, bP0, P]
  -- Extract a basis of `Dual K (MinSpace A)` from `{minEval A w | w}`.
  obtain ⟨κS, aS, _, hspanS, hliS⟩ := exists_linearIndependent' K (minEval A)
  rw [span_range_minEval A] at hspanS
  let bS0 : Module.Basis κS K (Module.Dual K (MinSpace A)) :=
    Module.Basis.mk hliS (le_of_eq hspanS.symm)
  have hfinκS : Finite κS := Module.Finite.finite_basis bS0
  let : Fintype κS := Fintype.ofFinite κS
  have hcardS : Fintype.card κS = r := by
    have hdual : Module.finrank K (Module.Dual K (MinSpace A)) = r := Subspace.dual_finrank_eq
    simpa [hdual] using (Module.finrank_eq_card_basis bS0).symm
  let eS : Fin r ≃ κS := (Fintype.equivFinOfCardEq hcardS).symm
  let S : Fin r → List Sym := aS ∘ eS
  let bS : Module.Basis (Fin r) K (Module.Dual K (MinSpace A)) := bS0.reindex eS.symm
  have hbS_apply : ∀ j : Fin r, bS j = minEval A (S j) := by
    intro j
    simp [bS, bS0, S]
  -- Build the minimal multiplicity automaton `M` in basis `b`.
  let M : MultiplicityAutomaton K Sym r :=
    { lam := fun i => b.repr (qVec A []) i
      mu := fun a => Matrix.of fun i j => b.repr (minStep A a (b i)) j
      gam := fun i => minEval A [] (b i) }
  have hstate : ∀ w : List Sym, stateVec M w = fun i => b.repr (qVec A w) i := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      rw [stateVec_nil]
    | append_singleton w a ih =>
      rw [stateVec_append_singleton, ih, ← minStep_qVec A w a]
      ext j
      have hrepr : qVec A w = ∑ i : Fin r, b.repr (qVec A w) i • b i :=
        (b.sum_repr (qVec A w)).symm
      conv_rhs => rw [hrepr]
      rw [map_sum, map_sum]
      change ((fun i => b.repr (qVec A w) i) ᵥ* M.mu a) j =
        (Finsupp.lapply j : (Fin r →₀ K) →ₗ[K] K)
          (∑ i : Fin r, b.repr (minStep A a (b.repr (qVec A w) i • b i)))
      rw [map_sum]
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul]
  have hseries : M.series = A.series := by
    funext w
    rw [series_eq_stateVec_dotProduct, hstate w]
    have hrepr : qVec A w = ∑ i : Fin r, b.repr (qVec A w) i • b i :=
      (b.sum_repr (qVec A w)).symm
    have heval : minEval A [] (qVec A w) = A.series w := by
      simpa using minEval_qVec A w []
    rw [← heval]
    conv_rhs => rw [hrepr]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, M]
  -- Prove `hankelMatrix M.series P S` is invertible directly via inverse matrix of `mulVecLin`.
  have hHunit : IsUnit (hankelMatrix M.series P S) := by
    rw [hseries]
    set HM := hankelMatrix A.series P S
    have hker : LinearMap.ker HM.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
      have hsum : ∑ j : Fin r, c j • bS j = 0 := by
        apply b.ext
        intro i
        have hi := congrFun hc i
        simp only [Matrix.mulVec, dotProduct, HM, hankelMatrix, Matrix.of_apply,
          Pi.zero_apply] at hi
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
        have hterm : ∀ j : Fin r, c j * (bS j) (b i) = A.series (P i ++ S j) * c j := by
          intro j
          rw [hbS_apply j, hb_apply i, minEval_qVec, mul_comm]
        simp_rw [hterm]
        exact hi
      have hli : LinearIndependent K bS := bS.linearIndependent
      ext j
      exact Fintype.linearIndependent_iff.mp hli c hsum j
    have hinj : Function.Injective HM.mulVecLin := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective HM.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
    let eLin : (Fin r → K) ≃ₗ[K] (Fin r → K) := LinearEquiv.ofBijective HM.mulVecLin ⟨hinj, hsurj⟩
    let HN : Matrix (Fin r) (Fin r) K := LinearMap.toMatrix' eLin.symm.toLinearMap
    have hMN : HM * HN = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      have hHN : HN *ᵥ v = eLin.symm v :=
        congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' eLin.symm.toLinearMap)) v
      rw [hHN]
      exact LinearEquiv.apply_symm_apply eLin v
    have hNM : HN * HM = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      have hHN : HN *ᵥ (HM *ᵥ v) = eLin.symm (eLin v) := by
        have h := congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' eLin.symm.toLinearMap))
          (eLin v)
        exact h
      rw [hHN]
      exact LinearEquiv.symm_apply_apply eLin v
    exact ⟨⟨HM, HN, hMN, hNM⟩, rfl⟩
  refine ⟨r, M, P, S, hr_le, hseries, hHunit, ?_⟩
  intro Q' _ B hB
  rw [← hB] at hseries
  rw [hseries] at hHunit
  exact dim_ge_of_isUnit_hankelMatrix B P S hHunit

/-- M2MA specialization of Sakarovitch's minimization theorem (`main.tex:48,124,221`). -/
theorem exists_minimal_m2ma (A : Rep (ZMod 2) Sym Q) :
    ∃ (r : ℕ) (M : M2MA Sym r) (P S : Fin r → List Sym),
      r ≤ Fintype.card Q ∧
      m2maLanguage M = m2maLanguage A ∧
      IsUnit (hankelMatrix M.series P S) ∧
      ∀ {Q' : Type*} [Fintype Q'] (B : Rep (ZMod 2) Sym Q'),
        m2maLanguage B = m2maLanguage A → r ≤ Fintype.card Q' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r, M, P, S, hr, hser, hunit, hmin⟩ := exists_minimal_multiplicityAutomaton A
  refine ⟨r, M, P, S, hr, (m2maLanguage_eq_iff_series_eq M A).mpr hser, hunit, ?_⟩
  intro Q' _ B hB
  exact hmin B ((m2maLanguage_eq_iff_series_eq B A).mp hB)

end Minimization

/-! ### Beimel et al. Learning Iteration Bound and Figure 1 Minimality -/

section LearningBoundAndWitness

variable {K Sym : Type*} [Field K]

/-- **Beimel et al. iteration bound** (`main.tex:42`): if a learning run on a target
multiplicity automaton `A` of dimension `d` maintains invertible Hankel submatrices of strictly
increasing dimensions `r 0 < r 1 < ... < r k` starting from `1 ≤ r 0`, then at most `d - 1`
counterexample refinements can occur (so termination takes at most `d` equivalence queries). -/
theorem learning_iterations_lt_minimal_dim {d k : ℕ} (A : MultiplicityAutomaton K Sym d)
    (r : Fin (k + 1) → ℕ)
    (hinit : 1 ≤ r 0)
    (hstrict : ∀ t : Fin k, r t.castSucc < r t.succ)
    (hhankel : ∀ t : Fin (k + 1),
      ∃ (P S : Fin (r t) → List Sym), IsUnit (hankelMatrix A.series P S)) :
    k < d := by
  have hgrow : ∀ t : Fin (k + 1), (t : ℕ) + 1 ≤ r t := by
    intro t
    induction t using Fin.induction with
    | zero => exact hinit
    | succ i ih =>
      have hlt := hstrict i
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      omega
  obtain ⟨P, S, hunit⟩ := hhankel (Fin.last k)
  have hle : r (Fin.last k) ≤ d := by
    simpa using dim_ge_of_isUnit_hankelMatrix A P S hunit
  have hlast := hgrow (Fin.last k)
  simp only [Fin.val_last] at hlast
  omega

/-- Concrete prefix basis `P = [[], [a], [b]]` for `exampleM2MA` (Figure 1). -/
def examplePrefixes : Fin 3 → List ExampleSym :=
  ![[], [.a], [.b]]

/-- Concrete suffix basis `S = [[], [a], [a, a]]` for `exampleM2MA` (Figure 1). -/
def exampleSuffixes : Fin 3 → List ExampleSym :=
  ![[], [.a], [.a, .a]]

/-- The `3 × 3` Hankel submatrix of `exampleM2MA` on `(examplePrefixes, exampleSuffixes)` has
determinant `1` in `GF(2)`, hence is invertible. -/
theorem exampleM2MA_hankel_isUnit :
    IsUnit (hankelMatrix exampleM2MA.series examplePrefixes exampleSuffixes) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := exampleM2MA_series_basis_words
  have hdet : (hankelMatrix exampleM2MA.series examplePrefixes exampleSuffixes).det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [hankelMatrix, examplePrefixes, exampleSuffixes, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, List.nil_append,
      List.cons_append, h0, h1, h2, h3, h4, h5, h6]
    decide
  rw [hdet]
  exact isUnit_one

/-- `exampleM2MA` (Figure 1) has minimal M2MA dimension `3`: no M2MA with fewer than `3` states
accepts the same language. -/
theorem exampleM2MA_minimal {Q : Type*} [Fintype Q] (B : Rep (ZMod 2) ExampleSym Q)
    (hB : m2maLanguage B = m2maLanguage exampleM2MA) : 3 ≤ Fintype.card Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hser : B.series = exampleM2MA.series :=
    (m2maLanguage_eq_iff_series_eq B exampleM2MA).mp hB
  have hunit : IsUnit (hankelMatrix B.series examplePrefixes exampleSuffixes) := by
    simpa [hser] using exampleM2MA_hankel_isUnit
  exact dim_ge_of_isUnit_hankelMatrix B examplePrefixes exampleSuffixes hunit

/-- Non-degenerate joint-hypothesis witness for `m2ma_equiv_of_observationTable`: `exampleM2MA`,
`examplePrefixes`, and `exampleSuffixes` simultaneously inhabit all hypotheses of the theorem. -/
theorem exampleM2MA_observationTable_witness :
    IsUnit (hankelMatrix exampleM2MA.series examplePrefixes exampleSuffixes) ∧
    [] ∈ Set.range examplePrefixes ∧
    [] ∈ Set.range exampleSuffixes :=
  ⟨exampleM2MA_hankel_isUnit, ⟨0, rfl⟩, ⟨0, rfl⟩⟩

end LearningBoundAndWitness

end Papers.arxiv_2301_04077
