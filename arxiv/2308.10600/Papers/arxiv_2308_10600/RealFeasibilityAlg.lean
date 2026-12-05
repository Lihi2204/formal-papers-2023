module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RatPoly
public import Papers.arxiv_2308_10600.RealFeasibilityBase

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Charpoly.TraceExponential
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Pure-Power Quotient Algorithm for Degree-≤ 4 Real Feasibility

Provides a computable, list-based algorithm `decideRealZero` deciding real feasibility
`∃ x : Fin n → ℝ, eval x (F.map (Int.castRingHom ℝ)) = 0` for any nonnegative degree-`≤ 4`
integer polynomial `F`.

## Main definitions

* `applyTerm`, `applySparse`, `dpStep`, `buildMulMats`: total-degree DP computing the
  `5 ^ n × 5 ^ n` multiplication matrices `M_{X_0}, ..., M_{X_{n-1}}`.
* `matPow6`, `evalTermMat`, `matListSum`, `buildDeformedMat`: evaluation of the deformed
  critical potential on `mats`.
* `intDivNat`, `traceList`, `newtonCharpolyRev`, `charpolyCoeffsRat`: exact integer power
  traces and Newton recurrence for the critical-value characteristic polynomial.
* `decideRealZero`: end-to-end Sturm real-feasibility decider.

## Main results

* `buildMulMats_spec`: exactness and uniform entry-magnitude bound for the total-degree DP.
* `charpolyCoeffsRat_spec`: `ofCoeffList (charpolyCoeffsRat (5 ^ n) M)` equals the rational
  image of `MvPolynomial.CriticalSystem.valuePolynomial`.
* `decideRealZero_eq_true_iff`: exact soundness and completeness of `decideRealZero`.
-/

public section

namespace Papers.arxiv_2308_10600

open MvPolynomial MvPolynomial.PurePower MvPolynomial.CriticalSystem
open scoped BigOperators

/-! ### 5. Total-Degree DP for Pure-Power Multiplication Matrices -/

/-- Applies a sparse term `(c, vs)` to a vector `v` using the current multiplication matrices. -/
@[expose] def applyTerm (D : ℕ) (mats : List IntMat) (t : SparseTerm) (v : List ℤ) : List ℤ :=
  vecScale t.1 (t.2.foldl (fun cur var => matApply D (mats.getD var []) cur) v)

/-- Applies a sparse polynomial `P` to a vector `v`. -/
@[expose] def applySparse (D : ℕ) (mats : List IntMat) (P : SparsePoly) (v : List ℤ) : List ℤ :=
  (List.range D).map fun i => (P.map fun t => (applyTerm D mats t v).getD i 0).sum

/-- One total-degree round of the pure-power DP, filling all columns `j` with `base5Deg n j = d`. -/
@[expose] def dpStep (n D : ℕ) (lowers : List SparsePoly) (mats : List IntMat) (d : ℕ) :
    List IntMat :=
  (List.range n).map fun k =>
    (List.range D).map fun j =>
      if base5Deg n j = d then
        if base5Digit j k < 4 then
          vecUnit D (j + 5 ^ k)
        else
          applySparse D mats (lowers.getD k []) (vecUnit D (j - 4 * 5 ^ k))
      else
        (mats.getD k []).getD j (vecZero D)

/-- Computes `[M_{X_0}, ..., M_{X_{n-1}}]` by total-degree DP over `d = 0, ..., 4 * n`. -/
@[expose] def buildMulMats (n : ℕ) (F : SparsePoly) (u : ℤ) : List IntMat :=
  let D := 5 ^ n
  let lowers := (List.range n).map fun k => sparseCriticalLower F u k
  let init := List.replicate n (matZero D)
  (List.range (4 * n + 1)).foldl (dpStep n D lowers) init

/-- Evaluation of `applyTerm` on a pair `(c, vs)`. -/
theorem applyTerm_mk (D : ℕ) (mats : List IntMat) (c : ℤ) (vs : List ℕ) (v : List ℤ) :
    applyTerm D mats (c, vs) v =
      vecScale c (vs.foldl (fun cur var => matApply D (mats.getD var []) cur) v) := by
  rfl

/-- Evaluation of `applySparse` as a mapped range over rows `0, ..., D - 1`. -/
theorem applySparse_eq_map_range (D : ℕ) (mats : List IntMat) (P : SparsePoly) (v : List ℤ) :
    applySparse D mats P v =
      (List.range D).map fun i => (P.map fun t => (applyTerm D mats t v).getD i 0).sum := by
  rfl

/-- Evaluation of `dpStep` as a mapped range over variables and columns. -/
theorem dpStep_eq_map_range (n D : ℕ) (lowers : List SparsePoly) (mats : List IntMat) (d : ℕ) :
    dpStep n D lowers mats d =
      (List.range n).map fun k =>
        (List.range D).map fun j =>
          if base5Deg n j = d then
            if base5Digit j k < 4 then
              vecUnit D (j + 5 ^ k)
            else
              applySparse D mats (lowers.getD k []) (vecUnit D (j - 4 * 5 ^ k))
          else
            (mats.getD k []).getD j (vecZero D) := by
  rfl

/-- Expansion of `buildMulMats` as a `foldl` of `dpStep`. -/
theorem buildMulMats_eq_foldl (n : ℕ) (F : SparsePoly) (u : ℤ) :
    buildMulMats n F u =
      (List.range (4 * n + 1)).foldl
        (dpStep n (5 ^ n) ((List.range n).map fun k => sparseCriticalLower F u k))
        (List.replicate n (matZero (5 ^ n))) := by
  rfl

/-- Local transparent alias for multiplication in the proved normal-monomial basis `normalBasis`. -/
noncomputable def ourMulMat {n : ℕ} (r : Fin n → MvPolynomial (Fin n) ℤ)
    (hr : ∀ i, (r i).totalDegree < 5) :
    MvPolynomial (Fin n) ℤ →ₐ[ℤ] Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ :=
  (Algebra.leftMulMatrix (normalBasis (by omega : 1 ≤ 5) r hr)).comp (projection 5 r)

/-- Power traces of `ourMulMat` equal those of `PurePower.multiplicationMatrix`. -/
theorem ourMulMat_trace_pow_eq {n : ℕ} (r : Fin n → MvPolynomial (Fin n) ℤ)
    (hr : ∀ i, (r i).totalDegree < 5) (v : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    ((ourMulMat r hr v) ^ k).trace =
      ((multiplicationMatrix (by omega : 1 ≤ 5) r hr v) ^ k).trace := by
  classical
  have hr4 : ∀ i, (r i).totalDegree ≤ 4 := fun i => Nat.lt_succ_iff.mp (hr i)
  let b := normalBasis (by omega : 1 ≤ 5) r hr
  let _ : Module.Free ℤ (QuotientAlgebra 5 r) := Module.Free.of_basis b
  let _ : Module.Finite ℤ (QuotientAlgebra 5 r) := Module.Finite.of_basis b
  have h1 : ((ourMulMat r hr v) ^ k).trace =
      Algebra.trace ℤ (QuotientAlgebra 5 r) (projection 5 r (v ^ k)) := by
    rw [← map_pow]
    exact (Algebra.trace_eq_matrix_trace b (projection 5 r (v ^ k))).symm
  rw [h1, trace_eq_residue 4 (by omega) r hr4 (v ^ k),
    multiplicationMatrix_trace_pow 4 (by omega) r hr4 v k]

/-- Partial correctness invariant after processing total degrees `< d`. -/
@[expose] def ColsCorrectUpTo (n : ℕ) (r : Fin n → MvPolynomial (Fin n) ℤ)
    (hr : ∀ i, (r i).totalDegree < 5) (d : ℕ) (mats : List IntMat) : Prop :=
  mats.length = n ∧
    (∀ A ∈ mats, A.length = 5 ^ n ∧ ∀ col ∈ A, col.length = 5 ^ n) ∧
    ∀ (k : Fin n) (α β : NormalIndex n 5),
      ((mats.getD k.val []).getD (natOfNormalIndex n β) []).getD (natOfNormalIndex n α) 0 =
        if ∑ i : Fin n, (β i).val < d then
          ourMulMat r hr (X k) α β
        else 0

/-- Exact action of `matApply` under `ColsCorrectUpTo d` on any vector supported on degree `< d`. -/
private theorem matApply_eq_of_colsCorrectUpTo {n d : ℕ}
    {r : Fin n → MvPolynomial (Fin n) ℤ} {hr : ∀ i, (r i).totalDegree < 5}
    {mats : List IntMat} (hinv : ColsCorrectUpTo n r hr d mats)
    (k : Fin n) {v : List ℤ} {f : NormalIndex n 5 → ℤ}
    (hv : vecRepresents n v f)
    (hsupp : ∀ β : NormalIndex n 5, d ≤ (∑ i : Fin n, (β i).val) → f β = 0) :
    vecRepresents n (matApply (5 ^ n) (mats.getD k.val []) v)
      ((ourMulMat r hr (X k)).mulVec f) := by
  refine ⟨matApply_length _ _ _, fun α => ?_⟩
  rw [matApply_getD _ _ _ _ (natOfNormalIndex_lt n α),
    sum_range_eq_sum_normalIndex n]
  change ∑ β : NormalIndex n 5,
      ((mats.getD k.val []).getD (natOfNormalIndex n β) []).getD (natOfNormalIndex n α) 0 *
        v.getD (natOfNormalIndex n β) 0 = _
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hinv.2.2 k α β, hv.2 β]
  split_ifs with hlt
  · rfl
  · rw [hsupp β (by omega), mul_zero, mul_zero]

/-- Column `β` of `ourMulMat r hr (X k)` when `(β k).val < 4`. -/
private theorem ourMulMat_X_lt_four {n : ℕ}
    {r : Fin n → MvPolynomial (Fin n) ℤ} {hr : ∀ i, (r i).totalDegree < 5}
    (k : Fin n) (α β : NormalIndex n 5) (hβk : (β k).val < 4) :
    ourMulMat r hr (X k) α β =
      if α = Function.update β k ⟨(β k).val + 1, by omega⟩ then 1 else 0 := by
  classical
  let β' : NormalIndex n 5 := Function.update β k ⟨(β k).val + 1, by omega⟩
  have hmul : projection 5 r (X k) * normalBasis (by omega : 1 ≤ 5) r hr β =
      normalBasis (by omega : 1 ≤ 5) r hr β' := by
    rw [normalBasis_apply, normalBasis_apply, normalClass, normalClass, ← map_mul,
      mul_comm (X k), X, MvPolynomial.monomial_mul_monomial, mul_one]
    congr 1
    apply congrArg (fun e => monomial e (1 : ℤ))
    ext i
    simp only [Finsupp.add_apply, boxExponent_apply, Finsupp.single_apply, β']
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  rw [ourMulMat, AlgHom.comp_apply, Algebra.leftMulMatrix_eq_repr_mul, hmul,
    (normalBasis (by omega : 1 ≤ 5) r hr).repr_self]
  simp only [Finsupp.single_apply, eq_comm, β']

/-- Column `β` of `ourMulMat r hr (X k)` when `(β k).val = 4` equals the `r k`-action
on the reduced basis element `β' = Function.update β k 0`. -/
private theorem ourMulMat_X_eq_four {n : ℕ}
    {r : Fin n → MvPolynomial (Fin n) ℤ} {hr : ∀ i, (r i).totalDegree < 5}
    (k : Fin n) (α β : NormalIndex n 5) (hβk : (β k).val = 4) :
    ourMulMat r hr (X k) α β =
      ourMulMat r hr (r k) α (Function.update β k ⟨0, by decide⟩) := by
  classical
  let β' : NormalIndex n 5 := Function.update β k ⟨0, by decide⟩
  have hbox : boxExponent β' + Finsupp.single k 4 = boxExponent β := by
    ext i
    simp only [Finsupp.add_apply, boxExponent_apply, Finsupp.single_apply, β']
    by_cases hik : i = k
    · subst hik; simp [hβk]
    · simp [hik, Ne.symm hik]
  have hmul : projection 5 r (X k) * normalBasis (by omega : 1 ≤ 5) r hr β =
      projection 5 r (r k) * normalBasis (by omega : 1 ≤ 5) r hr β' := by
    rw [normalBasis_apply, normalBasis_apply, normalClass, normalClass]
    have h1 : monomial (boxExponent β) (1 : ℤ) = monomial (boxExponent β') 1 * X k ^ 4 := by
      rw [← hbox, ← monomial_add_single]
    rw [h1, map_mul, ← mul_assoc, mul_comm (projection 5 r (X k)), mul_assoc,
      ← map_mul, show X k * (X k : MvPolynomial (Fin n) ℤ) ^ 4 = X k ^ 5 by ring,
      map_pow, projection_X_pow, mul_comm]
  rw [ourMulMat, AlgHom.comp_apply, AlgHom.comp_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, hmul]

/-- Preservation of `ColsCorrectUpTo` across one total-degree DP step `d ↦ d + 1`. -/
theorem dpStep_preserves {n d : ℕ} {F : SparsePoly} {u : ℤ}
    (hF_vars : ∀ t ∈ F, ∀ v ∈ t.2, v < n) (hF_deg : ∀ t ∈ F, t.2.length ≤ 4)
    {mats : List IntMat}
    (hinv : ColsCorrectUpTo n
      (criticalLower 5 (fun i : Fin n => (separatedCenters 5 i : ℤ)) u (sparseToMvPoly n F))
      (criticalLower_degree 5 (by omega) _ _ _
        ((totalDegree_sparseToMvPoly_le hF_deg).trans (by decide : 4 ≤ 5))) d mats) :
    let lowers := (List.range n).map fun k => sparseCriticalLower F u k
    ColsCorrectUpTo n
      (criticalLower 5 (fun i : Fin n => (separatedCenters 5 i : ℤ)) u (sparseToMvPoly n F))
      (criticalLower_degree 5 (by omega) _ _ _
        ((totalDegree_sparseToMvPoly_le hF_deg).trans (by decide : 4 ≤ 5))) (d + 1)
      (dpStep n (5 ^ n) lowers mats d) := by
  classical
  set a : Fin n → ℤ := fun i => (separatedCenters 5 i : ℤ)
  set r := criticalLower 5 a u (sparseToMvPoly n F)
  have hFdeg : (sparseToMvPoly n F).totalDegree ≤ 5 :=
    (totalDegree_sparseToMvPoly_le hF_deg).trans (by decide)
  have hr : ∀ i, (r i).totalDegree < 5 := criticalLower_degree 5 (by omega) a u _ hFdeg
  set lowers := (List.range n).map fun k => sparseCriticalLower F u k
  have hmats_len : mats.length = n := hinv.1
  -- Helper: `applyTerm` on a term `t` of length `≤ 3` applied to `vecUnit (5 ^ n) j'`
  -- (where `deg(β') ≤ d - 4`) computes the exact multiplication by `termToMvPoly n t`.
  have hterm_apply : ∀ (t : SparseTerm) (β' : NormalIndex n 5),
      (∀ v ∈ t.2, v < n) → t.2.length + (∑ i : Fin n, (β' i).val) ≤ d →
      vecRepresents n
        (applyTerm (5 ^ n) mats t (vecUnit (5 ^ n) (natOfNormalIndex n β')))
        (fun α => ourMulMat r hr (termToMvPoly n t) α β') := by
    intro t β' htv hlen
    rcases t with ⟨c, vs⟩
    -- Induction on `vs` tracking the exact polynomial product `p` and degree support.
    have hfold : ∀ (l : List ℕ), (∀ v ∈ l, v < n) → l.length + (∑ i : Fin n, (β' i).val) ≤ d →
        vecRepresents n
          (l.foldl (fun cur var => matApply (5 ^ n) (mats.getD var []) cur)
            (vecUnit (5 ^ n) (natOfNormalIndex n β')))
          (fun α => ourMulMat r hr
            ((l.map fun v => if h : v < n then X ⟨v, h⟩ else
              (0 : MvPolynomial (Fin n) ℤ)).prod) α β') := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro _ _
        simp only [List.foldl_nil, List.map_nil, List.prod_nil, map_one]
        simpa only [Matrix.one_apply] using vecUnit_represents n β'
      | append_singleton l v ih =>
        intro hlv hll
        have hv : v < n := hlv v (by simp)
        have hl : ∀ w ∈ l, w < n := fun w hw => hlv w (List.mem_append_left _ hw)
        have hlen_l : l.length + (∑ i : Fin n, (β' i).val) < d := by
          simp only [List.length_append, List.length_singleton] at hll; omega
        have hprev := ih hl hlen_l.le
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set p : MvPolynomial (Fin n) ℤ :=
          (l.map fun w => if h : w < n then X ⟨w, h⟩ else 0).prod
        have hp_deg : (p * monomial (boxExponent β') 1).totalDegree < d := by
          have hp1 : p.totalDegree ≤ l.length := by
            simpa only [termToMvPoly_mk, map_one, one_mul] using
              totalDegree_termToMvPoly_le n (1, l)
          have hβ1 : (monomial (boxExponent β') (1 : ℤ)).totalDegree ≤
              ∑ i : Fin n, (β' i).val := by
            refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            rfl
          have hmul := MvPolynomial.totalDegree_mul p (monomial (boxExponent β') 1)
          omega
        -- Support of column `β'` of `ourMulMat r hr p` is in total degree `< d`!
        let L := max 1 (∑ i : Fin n, (r i).coeffNorm1)
        have hsupp : ∀ γ : NormalIndex n 5, d ≤ (∑ i : Fin n, (γ i).val) →
            ourMulMat r hr p γ β' = 0 := by
          intro γ hγ
          rw [ourMulMat, AlgHom.comp_apply, Algebra.leftMulMatrix_eq_repr_mul]
          have hprod_eq : projection 5 r p * normalBasis (by omega : 1 ≤ 5) r hr β' =
              projection 5 r (p * monomial (boxExponent β') 1) := by
            rw [normalBasis_apply, normalClass, map_mul]
          rw [hprod_eq]
          exact (normalBasis_repr_degree_and_norm (L := L) (by omega : 1 ≤ 5) (le_max_left 1 _) r hr
            (fun i => (Finset.single_le_sum (f := fun j => (r j).coeffNorm1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (le_max_right _ _))
            (p * monomial (boxExponent β') 1)).1 γ (by omega)
        have hstep := matApply_eq_of_colsCorrectUpTo hinv ⟨v, hv⟩ hprev hsupp
        refine ⟨hstep.1, fun α => (hstep.2 α).trans ?_⟩
        simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          hv, ↓reduceDIte, map_mul]
        change ((ourMulMat r hr (X ⟨v, hv⟩)) * (ourMulMat r hr p)) α β' =
          ((ourMulMat r hr p) * (ourMulMat r hr (X ⟨v, hv⟩))) α β'
        rw [← map_mul, ← map_mul, mul_comm]
    have hf := hfold vs htv hlen
    have hflen := hf.1
    unfold applyTerm
    refine ⟨(vecScale_length _ _).trans hflen, fun α => ?_⟩
    have hα := natOfNormalIndex_lt n α
    rw [vecScale_getD _ _ _ (hflen.symm ▸ hα), hf.2 α, termToMvPoly_mk, map_mul]
    change c * _ = (ourMulMat r hr (C c) * ourMulMat r hr _) α β'
    have hC : ourMulMat r hr (C c) =
        c • (1 : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [hC, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  -- Now verify all three parts of `ColsCorrectUpTo ... (d + 1)`.
  refine ⟨by simp [dpStep], fun A hA => ?_, fun k α β => ?_⟩
  · simp only [dpStep, List.mem_map, List.mem_range] at hA
    obtain ⟨k, hk, rfl⟩ := hA
    refine ⟨by simp, fun col hcol => ?_⟩
    simp only [List.mem_map, List.mem_range] at hcol
    obtain ⟨j, hj, rfl⟩ := hcol
    split_ifs
    · exact vecUnit_length _ _
    · simp [applySparse]
    · have hk_lt : k < mats.length := by omega
      have hAk := hinv.2.1 _ (List.getElem_mem hk_lt)
      have hj_lt : j < mats[k].length := by omega
      have hcol_eq : (mats.getD k []).getD j (vecZero (5 ^ n)) = mats[k][j] := by
        rw [List.getD_eq_getElem mats [] hk_lt,
          List.getD_eq_getElem mats[k] (vecZero (5 ^ n)) hj_lt]
      rw [hcol_eq]
      exact hAk.2 _ (List.getElem_mem hj_lt)
  · have hk : k.val < n := k.isLt
    have hβ := natOfNormalIndex_lt n β
    have hα := natOfNormalIndex_lt n α
    rw [dpStep, getD_map_range _ _ _ _ hk, getD_map_range _ _ _ _ hβ]
    have hdeg_eq : base5Deg n (natOfNormalIndex n β) = ∑ i : Fin n, (β i).val := by
      rw [base5Deg_eq_sum, normalIndexOfNat_natOfNormalIndex]
    have hdig_eq : base5Digit (natOfNormalIndex n β) k.val = (β k).val := by
      have := congrArg (fun f : NormalIndex n 5 => (f k).val)
        (normalIndexOfNat_natOfNormalIndex n β)
      rwa [normalIndexOfNat_val] at this
    by_cases hdeq : base5Deg n (natOfNormalIndex n β) = d
    · have hlt_d1 : ∑ i : Fin n, (β i).val < d + 1 := by omega
      simp only [hdeq, ↓reduceIte, hlt_d1]
      by_cases hlt4 : base5Digit (natOfNormalIndex n β) k.val < 4
      · simp only [hlt4, ↓reduceIte]
        have hβk : (β k).val < 4 := by omega
        let β' : NormalIndex n 5 := Function.update β k ⟨(β k).val + 1, by omega⟩
        have hnat : natOfNormalIndex n β + 5 ^ k.val = natOfNormalIndex n β' :=
          (natOfNormalIndex_add_one β k hβk).symm
        rw [hnat, (vecUnit_represents n β').2 α, ourMulMat_X_lt_four k α β hβk]
      · simp only [hlt4, ↓reduceIte]
        have hβk : (β k).val = 4 := by have := (β k).isLt; omega
        let β' : NormalIndex n 5 := Function.update β k ⟨0, by decide⟩
        have hnat : natOfNormalIndex n β - 4 * 5 ^ k.val = natOfNormalIndex n β' := by
          have hsub : natOfNormalIndex n β' + 4 * 5 ^ k.val = natOfNormalIndex n β :=
            natOfNormalIndex_sub_four β k hβk
          omega
        have hβ'_deg : (∑ i : Fin n, (β' i).val) + 4 = d := by
          have hsum : ∀ i : Fin n,
              (β i).val = (β' i).val + if i = k then 4 else 0 := fun i => by
            by_cases hik : i = k
            · subst hik; simp [β', hβk]
            · simp [β', hik]
          have htot := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hsum i
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at htot
          simp only [Finset.mem_univ, ↓reduceIte] at htot
          omega
        rw [hnat, show lowers.getD k.val [] = sparseCriticalLower F u k.val from
          getD_map_range n k.val (sparseCriticalLower F u) [] hk,
          applySparse, getD_map_range _ _ _ _ hα,
          ourMulMat_X_eq_four k α β hβk]
        -- Check every term `t ∈ sparseCriticalLower F u k.val` has `vs ⊆ < n` and `length ≤ 3`.
        have hlow_ok : ∀ t ∈ sparseCriticalLower F u k.val,
            (∀ v ∈ t.2, v < n) ∧ t.2.length + (∑ i : Fin n, (β' i).val) ≤ d := by
          intro t ht
          rw [mem_sparseCriticalLower_iff] at ht
          rcases ht with rfl | ⟨t₀, ht₀, rfl⟩
          · exact ⟨fun _ h => by simp at h, by simp; omega⟩
          · rw [mem_sparsePDeriv_iff] at ht₀
            obtain ⟨t₁, ht₁, ht₀'⟩ := ht₀
            obtain ⟨_, hlen0, hsub0⟩ := sparsePDerivTerm_mem ht₀'
            have h1 := hF_deg t₁ ht₁
            refine ⟨fun v hv => hF_vars t₁ ht₁ v (hsub0 v hv), ?_⟩
            change t₀.2.length + (∑ i : Fin n, (β' i).val) ≤ d
            omega
        -- Sum over `sparseCriticalLower F u k.val` equals `ourMulMat r hr (r k) α β'`.
        have hsum_P : ∀ P : SparsePoly,
            (∀ t ∈ P, (∀ v ∈ t.2, v < n) ∧ t.2.length + (∑ i : Fin n, (β' i).val) ≤ d) →
            (P.map fun t =>
              (applyTerm (5 ^ n) mats t (vecUnit (5 ^ n) (natOfNormalIndex n β'))).getD
                (natOfNormalIndex n α) 0).sum =
              ourMulMat r hr (sparseToMvPoly n P) α β' := by
          intro P hP
          induction P with
          | nil => simp [sparseToMvPoly_nil]
          | cons t P ih =>
            simp only [List.map_cons, List.sum_cons, sparseToMvPoly_cons, map_add,
              Matrix.add_apply] at ih ⊢
            have ht := hP t List.mem_cons_self
            rw [(hterm_apply t β' ht.1 ht.2).2 α,
              ih fun t' ht' => hP t' (List.mem_cons_of_mem t ht')]
        rw [hsum_P _ hlow_ok, sparseToMvPoly_criticalLower hk F u]
    · simp only [hdeq, ↓reduceIte]
      have hne_d : ∑ i : Fin n, (β i).val ≠ d := by omega
      have hcol_eq : ((mats.getD k.val []).getD (natOfNormalIndex n β) (vecZero (5 ^ n))).getD
            (natOfNormalIndex n α) 0 =
          ((mats.getD k.val []).getD (natOfNormalIndex n β) []).getD
            (natOfNormalIndex n α) 0 := by
        have hlen_k : (mats.getD k.val []).length = 5 ^ n := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact (hinv.2.1 _ (List.getElem_mem _)).1
        have hlt_k : natOfNormalIndex n β < (mats.getD k.val []).length := by omega
        rw [List.getD_eq_getElem (mats.getD k.val []) (vecZero (5 ^ n)) hlt_k,
          List.getD_eq_getElem (mats.getD k.val []) [] hlt_k]
      rw [hcol_eq, hinv.2.2 k α β]
      have hiff : (∑ i : Fin n, (β i).val < d) ↔ (∑ i : Fin n, (β i).val < d + 1) := by omega
      simp only [hiff]

/-- Exact correctness and entry-magnitude bound for `buildMulMats`. -/
theorem buildMulMats_spec {n b s : ℕ} {F : SparsePoly}
    (hF_vars : ∀ t ∈ F, ∀ v ∈ t.2, v < n) (hF_deg : ∀ t ∈ F, t.2.length ≤ 4)
    (hb : (sparseToMvPoly n F).coeffNorm1 ≤ 2 ^ b) :
    let u : ℤ := (2 ^ s : ℕ)
    let mats := buildMulMats n F u
    let r := criticalLower 5 (fun i : Fin n => (separatedCenters 5 i : ℤ)) u (sparseToMvPoly n F)
    let hr := criticalLower_degree 5 (by omega) _ _ _
      ((totalDegree_sparseToMvPoly_le hF_deg).trans (by decide : 4 ≤ 5))
    mats.length = n ∧
      (∀ k : Fin n, matRepresents n (mats.getD k.val []) (ourMulMat r hr (X k))) ∧
      ∀ (d : ℕ), d ≤ 4 * n + 1 →
        let st := (List.range d).foldl
          (dpStep n (5 ^ n) ((List.range n).map fun k => sparseCriticalLower F u k))
          (List.replicate n (matZero (5 ^ n)))
        ColsCorrectUpTo n r hr d st ∧
        ∀ A ∈ st, ∀ col ∈ A, ∀ z ∈ col,
          z.natAbs ≤ (2 ^ (criticalSystemCoeffNormExponent n 5 b + s)) ^ (4 * n + 1) := by
  intro u mats r hr
  have hFdeg : (sparseToMvPoly n F).totalDegree ≤ 5 :=
    (totalDegree_sparseToMvPoly_le hF_deg).trans (by decide)
  have hL : ∀ i : Fin n, (r i).coeffNorm1 ≤ 2 ^ (criticalSystemCoeffNormExponent n 5 b + s) := by
    have hcs := (criticalSystem_coeffNorm1_at_pow_two_le (ell := 5) (by omega)
      (sparseToMvPoly n F) hFdeg hb s).1
    simpa only [r, u, Nat.cast_pow, Nat.cast_ofNat] using hcs
  have hdp : ∀ d : ℕ, d ≤ 4 * n + 1 →
      let st := (List.range d).foldl
        (dpStep n (5 ^ n) ((List.range n).map fun k => sparseCriticalLower F u k))
        (List.replicate n (matZero (5 ^ n)))
      ColsCorrectUpTo n r hr d st := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨by simp, fun A hA => ?_, fun k α β => ?_⟩
      · simp only [List.range_zero, List.foldl_nil, List.mem_replicate] at hA
        rw [hA.2]
        refine ⟨matZero_length _, fun col hcol => ?_⟩
        rw [mem_matZero_iff] at hcol
        rw [hcol.2]; exact vecZero_length _
      · simp only [Nat.not_lt_zero, ↓reduceIte, List.range_zero, List.foldl_nil]
        have hk : k.val < n := k.isLt
        have hβ := natOfNormalIndex_lt n β
        have h1 : (List.replicate n (matZero (5 ^ n))).getD k.val [] = matZero (5 ^ n) := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hk),
            List.getElem_replicate]
        rw [h1, matZero_getD _ _ hβ, vecZero_getD]
    | succ d ih =>
      intro hd
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact dpStep_preserves hF_vars hF_deg (ih (by omega))
  have hentry_bound : ∀ (d : ℕ) (hd : d ≤ 4 * n + 1),
      let st := (List.range d).foldl
        (dpStep n (5 ^ n) ((List.range n).map fun k => sparseCriticalLower F u k))
        (List.replicate n (matZero (5 ^ n)))
      ∀ A ∈ st, ∀ col ∈ A, ∀ z ∈ col,
        z.natAbs ≤ (2 ^ (criticalSystemCoeffNormExponent n 5 b + s)) ^ (4 * n + 1) := by
    intro d hd st A hA col hcol z hz
    have hinv := hdp d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hA
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcol
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hk' : k < n := hinv.1 ▸ hk
    have hj' : j < 5 ^ n := (hinv.2.1 _ (List.getElem_mem hk)).1 ▸ hj
    have hi' : i < 5 ^ n :=
      (hinv.2.1 _ (List.getElem_mem hk)).2 _ (List.getElem_mem hj) ▸ hi
    let α := normalIndexOfNat n i
    let β := normalIndexOfNat n j
    have heq := hinv.2.2 ⟨k, hk'⟩ α β
    rw [natOfNormalIndex_normalIndexOfNat n i hi',
      natOfNormalIndex_normalIndexOfNat n j hj',
      List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ hi] at heq
    rw [heq]
    split_ifs with hlt
    · have hnorm_le := (normalBasis_repr_degree_and_norm (by omega : 1 ≤ 5)
        (Nat.one_le_two_pow : 1 ≤ 2 ^ (criticalSystemCoeffNormExponent n 5 b + s)) r hr hL
        ((X ⟨k, hk'⟩ : MvPolynomial (Fin n) ℤ) * monomial (boxExponent β) 1)).2
      have hsingle : (ourMulMat r hr (X ⟨k, hk'⟩) α β).natAbs ≤
          ∑ γ : NormalIndex n 5,
            ((normalBasis (by omega : 1 ≤ 5) r hr).repr
              (projection 5 r ((X ⟨k, hk'⟩ : MvPolynomial (Fin n) ℤ) *
                monomial (boxExponent β) 1)) γ).natAbs := by
        rw [ourMulMat, AlgHom.comp_apply, Algebra.leftMulMatrix_eq_repr_mul]
        have hproj : projection 5 r ((X ⟨k, hk'⟩ : MvPolynomial (Fin n) ℤ) *
              monomial (boxExponent β) 1) =
            projection 5 r (X ⟨k, hk'⟩) * normalBasis (by omega : 1 ≤ 5) r hr β := by
          rw [normalBasis_apply, normalClass, map_mul]
        rw [hproj]
        exact Finset.single_le_sum
          (f := fun γ => ((normalBasis (by omega : 1 ≤ 5) r hr).repr
            (projection 5 r (X ⟨k, hk'⟩) * normalBasis (by omega : 1 ≤ 5) r hr β) γ).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
      have hcn : ((X ⟨k, hk'⟩ : MvPolynomial (Fin n) ℤ) * monomial (boxExponent β) 1).coeffNorm1 ≤
          1 := by
        refine (MvPolynomial.coeffNorm1_mul_le _ _).trans ?_
        simp [MvPolynomial.coeffNorm1_X, MvPolynomial.coeffNorm1_monomial]
      have hdeg_le :
          ((X ⟨k, hk'⟩ : MvPolynomial (Fin n) ℤ) * monomial (boxExponent β) 1).totalDegree ≤
            4 * n + 1 := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hx := MvPolynomial.totalDegree_X_le (R := ℤ) (⟨k, hk'⟩ : Fin n)
        have hβdeg : (monomial (boxExponent β) (1 : ℤ)).totalDegree ≤ 4 * n := by
          refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          calc ∑ t : Fin n, (β t).val ≤ ∑ _t : Fin n, 4 :=
                Finset.sum_le_sum fun t _ => by have := (β t).isLt; omega
            _ = 4 * n := by simp [mul_comm]
        omega
      calc (ourMulMat r hr (X ⟨k, hk'⟩) α β).natAbs
          ≤ ((X ⟨k, hk'⟩ : MvPolynomial (Fin n) ℤ) * monomial (boxExponent β) 1).coeffNorm1 *
              (2 ^ (criticalSystemCoeffNormExponent n 5 b + s)) ^
                ((X ⟨k, hk'⟩ : MvPolynomial (Fin n) ℤ) *
                  monomial (boxExponent β) 1).totalDegree :=
            hsingle.trans hnorm_le
        _ ≤ 1 * (2 ^ (criticalSystemCoeffNormExponent n 5 b + s)) ^ (4 * n + 1) :=
            Nat.mul_le_mul hcn (Nat.pow_le_pow_right Nat.one_le_two_pow hdeg_le)
        _ = _ := one_mul _
    · simp
  have hfinal := hdp (4 * n + 1) le_rfl
  have hmats_len : mats.length = n := hfinal.1
  refine ⟨hmats_len, fun k => ?_, fun d hd => ⟨hdp d hd, hentry_bound d hd⟩⟩
  have hk_lt : k.val < mats.length := by have := k.isLt; omega
  have hAk := hfinal.2.1 _ (List.getElem_mem hk_lt)
  refine ⟨by rw [List.getD_eq_getElem _ _ hk_lt]; exact hAk.1,
    fun col hcol => by
      rw [List.getD_eq_getElem _ _ hk_lt] at hcol
      exact hAk.2 col hcol,
    fun α β => ?_⟩
  have hlt : ∑ i : Fin n, (β i).val < 4 * n + 1 := by
    have hle : ∑ i : Fin n, (β i).val ≤ 4 * n := by
      calc ∑ i : Fin n, (β i).val ≤ ∑ _i : Fin n, 4 :=
            Finset.sum_le_sum fun i _ => by have := (β i).isLt; omega
        _ = 4 * n := by simp [mul_comm]
    omega
  simpa only [mats, buildMulMats, hlt, ↓reduceIte] using hfinal.2.2 k α β

/-! ### 6. Deformed Matrix Evaluation, Power Traces, and Exact Integer Newton Charpoly -/

/-- Computes `A ^ 6` for a `D × D` column-major matrix using 3 matrix multiplications. -/
@[expose] def matPow6 (D : ℕ) (A : IntMat) : IntMat :=
  let A2 := matMul D A A
  let A3 := matMul D A2 A
  matMul D A3 A3

/-- Evaluates a single `SparseTerm` on multiplication matrices `mats`. -/
@[expose] def evalTermMat (D : ℕ) (mats : List IntMat) (t : SparseTerm) : IntMat :=
  matScale t.1 (t.2.foldl (fun acc var => matMul D acc (mats.getD var [])) (matId D))

/-- Sums a list of `D × D` column-major matrices entrywise. -/
@[expose] def matListSum (D : ℕ) (ms : List IntMat) : IntMat :=
  (List.range D).map fun j =>
    (List.range D).map fun i => (ms.map fun A => (A.getD j []).getD i 0).sum

/-- Evaluates `deformedPolynomial 5 (fun i => separatedCenters 5 i) u F` on `mats`. -/
@[expose] def buildDeformedMat (n : ℕ) (F : SparsePoly) (u : ℤ) (mats : List IntMat) : IntMat :=
  let D := 5 ^ n
  let potTerms := (List.range n).map fun k =>
    let ak : ℤ := (20 : ℤ) ^ (k + 1)
    let Mk := mats.getD k []
    matAdd D (matAdd D (matPow6 D Mk) (matScale (-(6 * ak ^ 5)) Mk))
      (matScale (6 * ak ^ 6) (matId D))
  let fMat := matListSum D (F.map (evalTermMat D mats))
  matAdd D (matListSum D potTerms) (matScale (6 * u) fMat)

/-- Evaluation of `evalTermMat` on a pair `(c, vs)`. -/
theorem evalTermMat_mk (D : ℕ) (mats : List IntMat) (c : ℤ) (vs : List ℕ) :
    evalTermMat D mats (c, vs) =
      matScale c (vs.foldl (fun acc var => matMul D acc (mats.getD var [])) (matId D)) := by
  rfl

/-- Expansion of `buildDeformedMat` into potential terms plus scaled `F` evaluation. -/
theorem buildDeformedMat_eq_add (n : ℕ) (F : SparsePoly) (u : ℤ) (mats : List IntMat) :
    buildDeformedMat n F u mats =
      let D := 5 ^ n
      let potTerms := (List.range n).map fun k =>
        let ak : ℤ := (20 : ℤ) ^ (k + 1)
        let Mk := mats.getD k []
        matAdd D (matAdd D (matPow6 D Mk) (matScale (-(6 * ak ^ 5)) Mk))
          (matScale (6 * ak ^ 6) (matId D))
      matAdd D (matListSum D potTerms)
        (matScale (6 * u) (matListSum D (F.map (evalTermMat D mats)))) := by
  rfl

/-- `matListSum` represents the sum of represented matrices. -/
theorem matListSum_represents {n : ℕ} {α : Type*} (L : List α)
    (f : α → IntMat) (g : α → Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ)
    (h : ∀ x ∈ L, matRepresents n (f x) (g x)) :
    matRepresents n (matListSum (5 ^ n) (L.map f)) (L.map g).sum := by
  refine ⟨by simp [matListSum], fun col hcol => ?_, fun a b => ?_⟩
  · simp only [matListSum, List.mem_map, List.mem_range] at hcol
    obtain ⟨j, _, rfl⟩ := hcol; simp
  · rw [matListSum, getD_map_range _ _ _ _ (natOfNormalIndex_lt n b),
      getD_map_range _ _ _ _ (natOfNormalIndex_lt n a)]
    induction L with
    | nil => simp
    | cons x L ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.add_apply]
      rw [(h x List.mem_cons_self).2.2 a b, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- `buildDeformedMat` represents `ourMulMat r hr (deformedPolynomial 5 a u F)`. -/
theorem buildDeformedMat_represents {n : ℕ} {F : SparsePoly} {u : ℤ}
    (hF_vars : ∀ t ∈ F, ∀ v ∈ t.2, v < n)
    {r : Fin n → MvPolynomial (Fin n) ℤ} {hr : ∀ i, (r i).totalDegree < 5}
    {mats : List IntMat}
    (hmats : ∀ k : Fin n, matRepresents n (mats.getD k.val []) (ourMulMat r hr (X k))) :
    matRepresents n (buildDeformedMat n F u mats)
      (ourMulMat r hr
        (deformedPolynomial 5 (fun i : Fin n => (separatedCenters 5 i : ℤ)) u
          (sparseToMvPoly n F))) := by
  classical
  set a : Fin n → ℤ := fun i => (separatedCenters 5 i : ℤ)
  set φ := ourMulMat r hr
  have hpow6 : ∀ (A : IntMat) (M : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ),
      matRepresents n A M → matRepresents n (matPow6 (5 ^ n) A) (M ^ 6) := by
    intro A M hA
    have h2 := matMul_represents hA hA
    have h3 := matMul_represents h2 hA
    have h6 := matMul_represents h3 h3
    rwa [show M * M * M * (M * M * M) = M ^ 6 by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]] at h6
  have hterm : ∀ t ∈ F, matRepresents n (evalTermMat (5 ^ n) mats t) (φ (termToMvPoly n t)) := by
    intro t ht
    have hfold : ∀ (l : List ℕ), (∀ v ∈ l, v < n) →
        matRepresents n
          (l.foldl (fun acc var => matMul (5 ^ n) acc (mats.getD var [])) (matId (5 ^ n)))
          (φ ((l.map fun v => if h : v < n then X ⟨v, h⟩ else 0).prod)) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _; simp [matId_represents]
      | append_singleton l v ih =>
        intro hlv
        have hv : v < n := hlv v (by simp)
        have hprev := ih fun w hw => hlv w (List.mem_append_left _ hw)
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
        simp only [hv, ↓reduceDIte, map_mul]
        exact matMul_represents hprev (hmats ⟨v, hv⟩)
    unfold evalTermMat
    rw [termToMvPoly_mk, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact matScale_represents t.1 (hfold t.2 (hF_vars t ht))
  have hfMat : matRepresents n (matListSum (5 ^ n) (F.map (evalTermMat (5 ^ n) mats)))
      (φ (sparseToMvPoly n F)) := by
    have h := matListSum_represents F (evalTermMat (5 ^ n) mats) (fun t => φ (termToMvPoly n t))
      hterm
    have hsum : (F.map fun t => φ (termToMvPoly n t)).sum = φ (sparseToMvPoly n F) := by
      rw [sparseToMvPoly_eq_sum, map_list_sum, List.map_map]
      rfl
    rwa [hsum] at h
  have hpot : matRepresents n
      (matListSum (5 ^ n) ((List.range n).map fun k =>
        let ak : ℤ := (20 : ℤ) ^ (k + 1)
        let Mk := mats.getD k []
        matAdd (5 ^ n) (matAdd (5 ^ n) (matPow6 (5 ^ n) Mk) (matScale (-(6 * ak ^ 5)) Mk))
          (matScale (6 * ak ^ 6) (matId (5 ^ n)))))
      (φ (potentialPolynomial 5 a)) := by
    let termM : ℕ → Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ := fun k =>
      if hk : k < n then
        φ (X ⟨k, hk⟩ ^ 6 - C ((6 : ℕ) * a ⟨k, hk⟩ ^ 5) * X ⟨k, hk⟩ + C ((6 : ℕ) * a ⟨k, hk⟩ ^ 6))
      else 0
    have hpot_each : ∀ k ∈ List.range n,
        matRepresents n
          (let ak : ℤ := (20 : ℤ) ^ (k + 1)
           let Mk := mats.getD k []
           matAdd (5 ^ n) (matAdd (5 ^ n) (matPow6 (5 ^ n) Mk) (matScale (-(6 * ak ^ 5)) Mk))
             (matScale (6 * ak ^ 6) (matId (5 ^ n))))
          (termM k) := by
      intro k hk
      have hk' : k < n := List.mem_range.mp hk
      dsimp only [termM]
      simp only [hk', ↓reduceDIte]
      have hak : a ⟨k, hk'⟩ = (20 : ℤ) ^ (k + 1) := by
        simp [a, separatedCenters]
      have h1 := hpow6 _ _ (hmats ⟨k, hk'⟩)
      have h2 := matScale_represents (-(6 * ((20 : ℤ) ^ (k + 1)) ^ 5)) (hmats ⟨k, hk'⟩)
      have h3 := matScale_represents (6 * ((20 : ℤ) ^ (k + 1)) ^ 6) (matId_represents n)
      have h123 := matAdd_represents (matAdd_represents h1 h2) h3
      convert h123 using 1
      have hC : ∀ c : ℤ, φ (C c) = c • (1 : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ) := by
        intro c
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      rw [map_add, map_sub, map_pow, map_mul, hC, hC, hak]
      simp only [Nat.cast_ofNat, smul_mul_assoc, one_mul, sub_eq_add_neg, neg_smul]
    have hsum := matListSum_represents (List.range n) _ termM hpot_each
    have heq_sum : ((List.range n).map termM).sum = φ (potentialPolynomial 5 a) := by
      rw [potentialPolynomial, map_sum, list_sum_map_range, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [termM, k.isLt]
    rwa [heq_sum] at hsum
  unfold buildDeformedMat
  have hcomb := matAdd_represents hpot (matScale_represents (6 * u) hfMat)
  convert hcomb using 1
  rw [deformedPolynomial, map_add, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rfl

/-- Exact signed division of `z : ℤ` by `d : ℕ` using natural division on `z.natAbs`. -/
@[expose] def intDivNat (z : ℤ) (d : ℕ) : ℤ :=
  if z < 0 then -((z.natAbs / d : ℕ) : ℤ) else ((z.natAbs / d : ℕ) : ℤ)

/-- `intDivNat z d` when `z < 0`. -/
theorem intDivNat_of_neg {z : ℤ} {d : ℕ} (h : z < 0) :
    intDivNat z d = -((z.natAbs / d : ℕ) : ℤ) := by
  simp [intDivNat, h]

/-- `intDivNat z d` when `¬ z < 0`. -/
theorem intDivNat_of_nonneg {z : ℤ} {d : ℕ} (h : ¬ z < 0) :
    intDivNat z d = ((z.natAbs / d : ℕ) : ℤ) := by
  simp [intDivNat, h]

/-- When `(d : ℤ) * q = z` and `0 < d`, `intDivNat z d = q`. -/
theorem intDivNat_eq_of_mul_eq {z q : ℤ} {d : ℕ} (hd : 0 < d) (h : (d : ℤ) * q = z) :
    intDivNat z d = q := by
  have habs : z.natAbs = d * q.natAbs := by
    rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
  have hdiv : z.natAbs / d = q.natAbs := by
    rw [habs, Nat.mul_div_cancel_left _ hd]
  unfold intDivNat
  rw [hdiv]
  rcases lt_or_ge q 0 with hq | hq
  · have hz : z < 0 := by
      have : (d : ℤ) * q < 0 := mul_neg_of_pos_of_neg (by positivity) hq
      omega
    simp only [hz, ↓reduceIte]
    omega
  · have hz : ¬ z < 0 := by
      have : 0 ≤ (d : ℤ) * q := mul_nonneg (by positivity) hq
      omega
    simp only [hz, ↓reduceIte]
    omega

/-- Computes `[tr(M^1), tr(M^2), ..., tr(M^D)]` for a `D × D` column-major matrix `M`. -/
@[expose] def traceList (D : ℕ) (M : IntMat) : List ℤ :=
  ((List.range D).foldl
    (fun (st : IntMat × List ℤ) (_ : ℕ) =>
      let nxt := matMul D st.1 M
      (nxt, st.2 ++ [matTrace D nxt]))
    (matId D, [])).2

/-- Computes `[c_0, c_1, ..., c_D]` of `M.charpolyRev` via exact integer Newton recurrence. -/
@[expose] def newtonCharpolyRev (D : ℕ) (trs : List ℤ) : List ℤ :=
  (List.range D).foldl
    (fun (cs : List ℤ) (k : ℕ) =>
      let s := -((List.range (k + 1)).map fun j => cs.getD (k - j) 0 * trs.getD j 0).sum
      cs ++ [intDivNat s (k + 1)])
    [(1 : ℤ)]

/-- Rational coefficient list `[c_0, ..., c_D]` of `M.charpoly` (constant term first). -/
@[expose] def charpolyCoeffsRat (D : ℕ) (M : IntMat) : List ℚ :=
  (newtonCharpolyRev D (traceList D M)).reverse.map fun z : ℤ => (z : ℚ)

/-- Expansion of `traceList` as a `foldl`. -/
theorem traceList_eq_foldl (D : ℕ) (M : IntMat) :
    traceList D M =
      ((List.range D).foldl
        (fun (st : IntMat × List ℤ) (_ : ℕ) =>
          let nxt := matMul D st.1 M
          (nxt, st.2 ++ [matTrace D nxt]))
        (matId D, [])).2 := by
  rfl

/-- Expansion of `newtonCharpolyRev` as a `foldl`. -/
theorem newtonCharpolyRev_eq_foldl (D : ℕ) (trs : List ℤ) :
    newtonCharpolyRev D trs =
      (List.range D).foldl
        (fun (cs : List ℤ) (k : ℕ) =>
          let s := -((List.range (k + 1)).map fun j => cs.getD (k - j) 0 * trs.getD j 0).sum
          cs ++ [intDivNat s (k + 1)])
        [(1 : ℤ)] := by
  rfl

/-- Expansion of `charpolyCoeffsRat`. -/
theorem charpolyCoeffsRat_eq_map (D : ℕ) (M : IntMat) :
    charpolyCoeffsRat D M =
      (newtonCharpolyRev D (traceList D M)).reverse.map fun z : ℤ => (z : ℚ) := by
  rfl

/-- Prefix invariant for `traceList`: after `t` steps, state is `(M^t, [tr(M^1), ..., tr(M^t)])`. -/
theorem traceList_prefix_spec {n : ℕ} {A : IntMat}
    {M : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ} (hA : matRepresents n A M) (t : ℕ) :
    let st := (List.range t).foldl
      (fun (st : IntMat × List ℤ) (_ : ℕ) =>
        let nxt := matMul (5 ^ n) st.1 A
        (nxt, st.2 ++ [matTrace (5 ^ n) nxt]))
      (matId (5 ^ n), [])
    matRepresents n st.1 (M ^ t) ∧ st.2.length = t ∧
      ∀ j < t, st.2.getD j 0 = (M ^ (j + 1)).trace := by
  set step : IntMat × List ℤ → ℕ → IntMat × List ℤ := fun st _ =>
    let nxt := matMul (5 ^ n) st.1 A
    (nxt, st.2 ++ [matTrace (5 ^ n) nxt])
  change matRepresents n ((List.range t).foldl step (matId (5 ^ n), [])).1 (M ^ t) ∧
    ((List.range t).foldl step (matId (5 ^ n), [])).2.length = t ∧
    ∀ j < t, ((List.range t).foldl step (matId (5 ^ n), [])).2.getD j 0 = (M ^ (j + 1)).trace
  induction t with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, pow_zero]
    exact ⟨matId_represents n, rfl, fun j hj => by omega⟩
  | succ t ih =>
    rcases ih with ⟨hpow, hlen, htr⟩
    set prev := (List.range t).foldl step (matId (5 ^ n), [])
    have hfold : (List.range (t + 1)).foldl step (matId (5 ^ n), []) =
        (matMul (5 ^ n) prev.1 A, prev.2 ++ [matTrace (5 ^ n) (matMul (5 ^ n) prev.1 A)]) := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    have hnxt : matRepresents n (matMul (5 ^ n) prev.1 A) (M ^ (t + 1)) := by
      rw [pow_succ]; exact matMul_represents hpow hA
    refine ⟨hnxt, by simp [hlen], fun j hj => ?_⟩
    by_cases hjt : j < t
    · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
        List.getElem_append_left (by omega),
        ← List.getD_eq_getElem _ 0 (by omega)]
      exact htr j hjt
    · have hjeq : j = t := by omega
      subst hjeq
      rw [List.getD_eq_getElem _ _ (by simp [hlen]),
        List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_singleton]
      exact matTrace_eq hnxt

/-- Prefix invariant for `newtonCharpolyRev`: after `t` steps, list is `[c_0, ..., c_t]`. -/
theorem newtonCharpolyRev_prefix_spec {n : ℕ}
    (M : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ) {trs : List ℤ}
    (htrs : ∀ j < 5 ^ n, trs.getD j 0 = (M ^ (j + 1)).trace) (t : ℕ) (ht : t ≤ 5 ^ n) :
    let cs := (List.range t).foldl
      (fun (cs : List ℤ) (k : ℕ) =>
        let s := -((List.range (k + 1)).map fun j => cs.getD (k - j) 0 * trs.getD j 0).sum
        cs ++ [intDivNat s (k + 1)])
      [(1 : ℤ)]
    cs.length = t + 1 ∧ ∀ k ≤ t, cs.getD k 0 = M.charpolyRev.coeff k := by
  set step : List ℤ → ℕ → List ℤ := fun cs k =>
    let s := -((List.range (k + 1)).map fun j => cs.getD (k - j) 0 * trs.getD j 0).sum
    cs ++ [intDivNat s (k + 1)]
  change ((List.range t).foldl step [(1 : ℤ)]).length = t + 1 ∧
    ∀ k ≤ t, ((List.range t).foldl step [(1 : ℤ)]).getD k 0 = M.charpolyRev.coeff k
  induction t with
  | zero =>
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    have h0 : M.charpolyRev.coeff 0 = 1 := by
      have h := Matrix.coeff_charpolyRev_card_sub M (Fintype.card (NormalIndex n 5)) le_rfl
      rw [Nat.sub_self] at h
      rw [h, ← Matrix.charpoly_natDegree_eq_dim M]
      exact M.charpoly_monic.leadingCoeff
    simp [h0]
  | succ t ih =>
    obtain ⟨hlen, hcoef⟩ := ih (by omega)
    set prev := (List.range t).foldl step [(1 : ℤ)]
    have hfold : (List.range (t + 1)).foldl step [(1 : ℤ)] =
        prev ++ [intDivNat
          (-((List.range (t + 1)).map fun j => prev.getD (t - j) 0 * trs.getD j 0).sum)
          (t + 1)] := by
      conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    by_cases hkt : k ≤ t
    · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
        List.getElem_append_left (by omega),
        ← List.getD_eq_getElem _ 0 (by omega)]
      exact hcoef k hkt
    · have hkeq : k = t + 1 := by omega
      subst hkeq
      rw [List.getD_eq_getElem _ _ (by simp [hlen]),
        List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_singleton]
      apply intDivNat_eq_of_mul_eq (Nat.succ_pos t)
      have hnewt := Matrix.charpolyRev_newton M t
      rw [hnewt]
      congr 1
      rw [list_sum_map_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < t + 1 := Finset.mem_range.mp hj
      rw [hcoef (t - j) (by omega), htrs j (by omega)]

/-- `ofCoeffList (charpolyCoeffsRat (5 ^ n) A)` equals `M₂.charpoly.map (Int.castRingHom ℚ)`
whenever `A` represents `M₁` and `M₁`, `M₂` share all power traces. -/
theorem charpolyCoeffsRat_spec_of_trace_pow {n : ℕ} {A : IntMat}
    {M₁ M₂ : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ}
    (hA : matRepresents n A M₁)
    (htr_eq : ∀ k : ℕ, (M₁ ^ k).trace = (M₂ ^ k).trace) :
    Polynomial.ofCoeffList (charpolyCoeffsRat (5 ^ n) A) =
      M₂.charpoly.map (Int.castRingHom ℚ) := by
  have htr : ∀ j < 5 ^ n, (traceList (5 ^ n) A).getD j 0 = (M₂ ^ (j + 1)).trace := fun j hj =>
    ((traceList_prefix_spec hA (5 ^ n)).2.2 j hj).trans (htr_eq (j + 1))
  have hrev := newtonCharpolyRev_prefix_spec M₂ htr (5 ^ n) le_rfl
  have hcard : Fintype.card (NormalIndex n 5) = 5 ^ n := by simp [NormalIndex]
  ext k
  rw [Polynomial.coeff_ofCoeffList, Polynomial.coeff_map, charpolyCoeffsRat]
  set cs := newtonCharpolyRev (5 ^ n) (traceList (5 ^ n) A)
  have hcs_len : cs.length = 5 ^ n + 1 := hrev.1
  have hcs_get : ∀ m ≤ 5 ^ n, cs.getD m 0 = M₂.charpolyRev.coeff m := hrev.2
  by_cases hk : k ≤ 5 ^ n
  · rw [List.getD_eq_getElem _ _ (by simp [hcs_len]; omega),
      List.getElem_map, List.getElem_reverse]
    have hidx : cs.length - 1 - k = 5 ^ n - k := by omega
    rw [← List.getD_eq_getElem _ 0 (by omega), hidx, hcs_get (5 ^ n - k) (by omega),
      ← hcard, Matrix.coeff_charpolyRev_card_sub M₂ k (hcard.symm ▸ hk)]
    simp
  · rw [List.getD_eq_default _ _ (by simp [hcs_len]; omega)]
    have hdeg : M₂.charpoly.natDegree = 5 ^ n := by
      rw [Matrix.charpoly_natDegree_eq_dim, hcard]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- `ofCoeffList (charpolyCoeffsRat (5 ^ n) A)` equals `M.charpoly.map (Int.castRingHom ℚ)`. -/
theorem charpolyCoeffsRat_spec {n : ℕ} {A : IntMat}
    {M : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ} (hA : matRepresents n A M) :
    Polynomial.ofCoeffList (charpolyCoeffsRat (5 ^ n) A) =
      M.charpoly.map (Int.castRingHom ℚ) :=
  charpolyCoeffsRat_spec_of_trace_pow hA fun _ => rfl

/-! ### 7. End-to-End Computable Real-Feasibility Decider -/

/-- Exact computable real-feasibility decider for a nonnegative degree-`≤ 4` sparse integer
polynomial `F` in `n` variables with `coeffNorm1 ≤ 2 ^ b`. -/
@[expose] def decideRealZero (n b : ℕ) (F : SparsePoly) : Bool :=
  let H := parametricValueCoeffNormExponent n 5 b
  let s := criticalParameterExponent n 5 b
  let u : ℤ := ((2 ^ s : ℕ) : ℤ)
  let mats := buildMulMats n F u
  let M := buildDeformedMat n F u mats
  let cs := charpolyCoeffsRat (5 ^ n) M
  let seq := Cslib.RealRoot.sturmSeqList cs
  let lo : ℚ := -((Cslib.RealRoot.cauchyBoundNat cs : ℕ) : ℚ)
  let hi : ℚ := ((2 ^ (H + 1) : ℕ) : ℚ)
  decide (Cslib.RealRoot.sturmVariationsList seq hi < Cslib.RealRoot.sturmVariationsList seq lo)

/-- Expansion of `decideRealZero` in terms of `charpolyCoeffsRat` and Sturm variations. -/
theorem decideRealZero_eq_decide (n b : ℕ) (F : SparsePoly) :
    decideRealZero n b F =
      let H := parametricValueCoeffNormExponent n 5 b
      let s := criticalParameterExponent n 5 b
      let u : ℤ := ((2 ^ s : ℕ) : ℤ)
      let mats := buildMulMats n F u
      let M := buildDeformedMat n F u mats
      let cs := charpolyCoeffsRat (5 ^ n) M
      let seq := Cslib.RealRoot.sturmSeqList cs
      let lo : ℚ := -((Cslib.RealRoot.cauchyBoundNat cs : ℕ) : ℚ)
      let hi : ℚ := ((2 ^ (H + 1) : ℕ) : ℚ)
      decide (Cslib.RealRoot.sturmVariationsList seq hi <
        Cslib.RealRoot.sturmVariationsList seq lo) := by
  rfl

/-- Soundness and completeness of `decideRealZero` for every nonnegative degree-`≤ 4`
integer polynomial `F` with `coeffNorm1 ≤ 2 ^ b`. -/
theorem decideRealZero_eq_true_iff {n b : ℕ} {F : SparsePoly}
    (hF_vars : ∀ t ∈ F, ∀ v ∈ t.2, v < n)
    (hF_deg : ∀ t ∈ F, t.2.length ≤ 4)
    (hb : (sparseToMvPoly n F).coeffNorm1 ≤ 2 ^ b)
    (hnonneg : ∀ x : Fin n → ℝ,
      0 ≤ MvPolynomial.eval x ((sparseToMvPoly n F).map (Int.castRingHom ℝ))) :
    decideRealZero n b F = true ↔
      ∃ x : Fin n → ℝ,
        MvPolynomial.eval x ((sparseToMvPoly n F).map (Int.castRingHom ℝ)) = 0 := by
  have hF5 : (sparseToMvPoly n F).totalDegree ≤ 5 :=
    (totalDegree_sparseToMvPoly_le hF_deg).trans (by decide)
  set H := parametricValueCoeffNormExponent n 5 b
  set s := criticalParameterExponent n 5 b
  set u : ℤ := ((2 ^ s : ℕ) : ℤ)
  set mats := buildMulMats n F u
  set M_int := buildDeformedMat n F u mats
  set cs := charpolyCoeffsRat (5 ^ n) M_int
  set q : Polynomial ℤ := valuePolynomial (by omega : 1 ≤ 5)
    (fun i : Fin n => (separatedCenters 5 i : ℤ)) u (sparseToMvPoly n F) hF5
  have hbm := (buildMulMats_spec (s := s) hF_vars hF_deg hb).2.1
  have hMrep := buildDeformedMat_represents (u := u) hF_vars hbm
  have hcs_eq : Polynomial.ofCoeffList cs = q.map (Int.castRingHom ℚ) :=
    charpolyCoeffsRat_spec_of_trace_pow hMrep
      (ourMulMat_trace_pow_eq _ _ (deformedPolynomial 5 _ u (sparseToMvPoly n F)))
  have hqR_eq : (Polynomial.ofCoeffList cs).map (algebraMap ℚ ℝ) = q.map (Int.castRingHom ℝ) := by
    rw [hcs_eq, Polynomial.map_map]
    congr 1
  have hcrit := exists_zero_iff_exists_root_lt_at_integerParameterExclusion
    (ell := 5) (by decide) (by decide : Even (5 + 1)) (sparseToMvPoly n F) hF5 hb hnonneg
  have hexcl := valuePolynomial_at_integerParameterExclusion
    (ell := 5) (by decide) (sparseToMvPoly n F) hF5 hb
  have hu_eq : u = (2 : ℤ) ^ s := by simp [u]
  have hcrit' : (∃ x : Fin n → ℝ,
        MvPolynomial.eval x ((sparseToMvPoly n F).map (Int.castRingHom ℝ)) = 0) ↔
      ∃ η : ℝ, η < 2 ^ (H + 1) ∧ (q.map (Int.castRingHom ℝ)).IsRoot η := by
    simpa only [q, H, hu_eq] using hcrit
  have hsep : (q.map (Int.castRingHom ℝ)).Separable := by
    simpa only [q, hu_eq] using hexcl.1
  have hhi_ne : (q.map (Int.castRingHom ℝ)).eval ((2 ^ (H + 1) : ℕ) : ℝ) ≠ 0 := by
    simpa only [q, hu_eq, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat] using hexcl.2
  have hcs_ne : Polynomial.ofCoeffList cs ≠ 0 := by
    rw [hcs_eq]
    exact ((valuePolynomial_monic (by omega : 1 ≤ 5) _ _ _ _).map (Int.castRingHom ℚ)).ne_zero
  set lo : ℚ := -((Cslib.RealRoot.cauchyBoundNat cs : ℕ) : ℚ)
  set hi : ℚ := ((2 ^ (H + 1) : ℕ) : ℚ)
  have hlo_le_hi : (lo : ℝ) ≤ (hi : ℝ) := by
    have h1 : (0 : ℝ) ≤ (Cslib.RealRoot.cauchyBoundNat cs : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((2 ^ (H + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [lo, hi, Rat.cast_neg, Rat.cast_natCast]
    linarith
  have hvar_lo := Cslib.RealRoot.sturmVariationsList_eq_sturmVariations cs lo
  have hvar_hi := Cslib.RealRoot.sturmVariationsList_eq_sturmVariations cs hi
  rw [hqR_eq] at hvar_lo hvar_hi
  have hsub := Polynomial.sturmVariations_sub_eq_card_roots_Ioo hsep hlo_le_hi (by
    simpa only [hi, Rat.cast_natCast] using hhi_ne)
  unfold decideRealZero
  change decide (Cslib.RealRoot.sturmVariationsList (Cslib.RealRoot.sturmSeqList cs) hi <
      Cslib.RealRoot.sturmVariationsList (Cslib.RealRoot.sturmSeqList cs) lo) = true ↔ _
  rw [decide_eq_true_eq, hvar_lo, hvar_hi, hcrit']
  have hlt_iff : Polynomial.sturmVariations (q.map (Int.castRingHom ℝ)) (hi : ℝ) <
      Polynomial.sturmVariations (q.map (Int.castRingHom ℝ)) (lo : ℝ) ↔
      0 < (Polynomial.sturmVariations (q.map (Int.castRingHom ℝ)) (lo : ℝ) -
        Polynomial.sturmVariations (q.map (Int.castRingHom ℝ)) (hi : ℝ)) := by omega
  have hhi_eq : (hi : ℝ) = (2 : ℝ) ^ (H + 1) := by
    simp [hi]
  rw [hlt_iff, hsub, Finset.card_pos]
  constructor
  · rintro ⟨η, hη⟩
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hsep.ne_zero] at hη
    exact ⟨η, hhi_eq ▸ hη.2.2, hη.1⟩
  · rintro ⟨η, hη_lt, hη_root⟩
    have hcb : |η| < (Cslib.RealRoot.cauchyBoundNat cs : ℝ) :=
      Cslib.RealRoot.abs_lt_cauchyBoundNat_of_isRoot hcs_ne (hqR_eq.symm ▸ hη_root)
    refine ⟨η, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hsep.ne_zero).mpr hη_root), ?_, hhi_eq.symm ▸ hη_lt⟩⟩
    simp only [lo, Rat.cast_neg, Rat.cast_natCast]
    linarith [(abs_lt.mp hcb).1]

end Papers.arxiv_2308_10600
