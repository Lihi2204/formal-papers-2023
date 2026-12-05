module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.KovariSosTuran
public import Papers.arxiv_2311_00892.Supercore
public import Papers.arxiv_2311_00892.AdditivePTAS
public import Papers.arxiv_2311_00892.LayersAndBlocks
public import Papers.arxiv_2311_00892.PTASParams
public import Papers.arxiv_2311_00892.MultiplicativePTAS
public import Papers.arxiv_2311_00892.RealAlgebraicSolver
public import Papers.arxiv_2311_00892.Hardness
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Constructs unconditional, non-degenerate (`nR, nC ≥ 2`, `k ≥ 1`, positive rank and error,
non-rational algebraic roots) witnesses on standard Lean axioms verifying joint satisfiability of
every headline definition, promise problem, and theorem hypothesis in `Papers.arxiv_2311_00892`:

* `witness_l0Opt_identity_two_rank_one`: `l0Opt (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1` (non-zero
  error on a `2 × 2` matrix of rank `2 > 1`).
* `witness_supercore_nondegenerate`: concrete `2 × 2`, rank-`1` `Supercore` with nonempty rows,
  columns, edges, and independent sets, inhabited both in `ℝ` and by a `ThomEncodedFactorization`.
* `witness_layerDecomposition_nondegenerate`: concrete `LayerDecomposition` on two orthogonal unit
  vectors in `ℝ²` (`n = 2, k = 2, δ₀ = 1 / 4`).
* `witness_ptasParams_valid_and_voting`: `(mkPTASParams 2 (1 / 2)).Valid 2 (1 / 2)` together with
  joint inhabitation of `exists_multiplicative_l0_approx_voting` on `I₂`.
* `witness_exactGapSetCover_and_gapL0LRA`: concrete YES and NO instances of `ExactGapSetCover 2`
  mapped by `setCoverToL0LRA` to concrete YES and NO instances of `GapL0LRA 2`.
* `witness_thomReal_sqrt_two`: irrational algebraic `ThomReal` representing `√2` (`X² - 2 = 0`),
  certifying uniqueness via `ThomReal.unique_val`.

## Main results

* `witness_l0Opt_identity_two_rank_one`
* `witness_supercore_nondegenerate`
* `witness_layerDecomposition_nondegenerate`
* `witness_ptasParams_valid_and_voting`
* `witness_exactGapSetCover_and_gapL0LRA`
* `witness_thomReal_sqrt_two`
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix Cslib.Complexity
open scoped BigOperators

/-- Non-degenerate `l0Opt` witness: the `2 × 2` identity matrix has exact rank-`1` $\ell_0$-error
equal to `1`. -/
theorem witness_l0Opt_identity_two_rank_one :
    l0Opt (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  apply le_antisymm
  · let U : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
    let W : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
    have hle := l0Opt_le_l0Error A U W
    have herr : l0Error A U W = 1 := by
      rw [l0Error_eq_card_filter]
      have hfilt : (Finset.univ.filter fun p : Fin 2 × Fin 2 =>
          A p.1 p.2 ≠ dotProduct (U p.1) (W p.2)) = {(1, 1)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        fin_cases i <;> fin_cases j <;> simp [A, U, W, dotProduct]
      rw [hfilt, Finset.card_singleton]
    exact hle.trans_eq herr
  · change 1 ≤ l0Opt A 1
    by_contra hlt
    have h0 : l0Opt A 1 = 0 := by omega
    obtain ⟨U, W, hUW⟩ := exists_l0Error_eq_l0Opt A 1
    rw [h0, l0Error_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hUW
    have hmatch : ∀ i j : Fin 2, A i j = U i 0 * W j 0 := fun i j => by
      have h := not_not.1 (hUW (Finset.mem_univ (i, j)))
      simpa only [dotProduct, Fin.sum_univ_one] using h
    have h00 : (1 : ℝ) = U 0 0 * W 0 0 := by simpa [A] using hmatch 0 0
    have h01 : (0 : ℝ) = U 0 0 * W 1 0 := by simpa [A] using hmatch 0 1
    have h10 : (0 : ℝ) = U 1 0 * W 0 0 := by simpa [A] using hmatch 1 0
    have h11 : (1 : ℝ) = U 1 0 * W 1 0 := by simpa [A] using hmatch 1 1
    have hU0 : U 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at h00; norm_num at h00
    have hW1 : W 1 0 = 0 := (mul_eq_zero.1 h01.symm).resolve_left hU0
    rw [hW1, mul_zero] at h11
    norm_num at h11

/-- Non-degenerate `Supercore` witness: on `I₂` with `k = 1`, a nontrivial supercore with 2 rows,
2 columns, 3 agreement edges, and nontrivial independent sets is jointly satisfied both over `ℝ` and
by a `ThomEncodedFactorization`. -/
theorem witness_supercore_nondegenerate :
    let A : Matrix (Fin 2) (Fin 2) ℚ := 1
    let rpc : RationalProjectionConstraints 2 2 1 0 0 :=
      { rowProj := Matrix.of fun i _ => Fin.elim0 i
        colProj := Matrix.of fun j _ => Fin.elim0 j
        rowTarget := fun _ i => Fin.elim0 i
        colTarget := fun _ j => Fin.elim0 j }
    ∃ (sc : Supercore 2 2) (F : ThomEncodedFactorization 2 2 1),
      sc.rows.card = 2 ∧ sc.cols.card = 2 ∧ sc.edges.card = 3 ∧
      sc.IsSolution (A.map Rat.cast) rpc.toReal (fun i => F.matU i) (fun j => F.matW j) := by
  intro A rpc
  let sc : Supercore 2 2 :=
    { rows := Finset.univ
      cols := Finset.univ
      edges := {(0, 0), (0, 1), (1, 0)}
      indepR := {∅, {0}}
      indepC := {∅, {0}}
      edges_subset := fun _ _ => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      indepR_subset := fun _ _ _ _ => Finset.mem_univ _
      indepC_subset := fun _ _ _ _ => Finset.mem_univ _ }
  let uS : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0
  let wS : Fin 2 → Fin 1 → ℝ := fun j _ => if j = 0 then 1 else 0
  have hInd : ∀ I : Finset (Fin 2),
      IsIndepSubset uS I ↔ I ∈ ({∅, {0}} : Finset (Finset (Fin 2))) :=
    fun I => by
      rw [isIndepSubset_iff, Fintype.linearIndependent_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hli
        have h1Not : (1 : Fin 2) ∉ I := by
          intro h1
          let c : I → ℝ := fun x => if x.1 = 1 then 1 else 0
          have hsum : ∑ x : I, c x • uS x.1 = 0 := by
            ext t
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases hx : x.1 = 1
            · simp [c, uS, hx]
            · simp [c, hx]
          have hc1 := hli c hsum ⟨1, h1⟩
          simp [c] at hc1
        by_cases h0 : (0 : Fin 2) ∈ I
        · right; ext x; fin_cases x <;> simp [h0, h1Not]
        · left; ext x; fin_cases x <;> simp [h0, h1Not]
      · rintro (rfl | rfl) c hc x
        · exact absurd x.2 (Finset.notMem_empty _)
        · have hx0 : x = ⟨0, Finset.mem_singleton_self 0⟩ :=
            Subtype.ext (Finset.mem_singleton.1 x.2)
          have h0 := congrFun hc 0
          have hsing : (Finset.univ : Finset ({0} : Finset (Fin 2))) =
              {⟨0, Finset.mem_singleton_self 0⟩} := by
            ext y; simp [Subtype.ext_iff, Finset.mem_singleton.1 y.2]
          rw [hsing] at h0
          simp only [Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, uS, ↓reduceIte, mul_one,
            Pi.zero_apply] at h0
          rw [hx0]; exact h0
  have hSol : sc.IsSolution (A.map Rat.cast) rpc.toReal uS wS := by
    refine Supercore.isSolution_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [sc, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp [A, uS, wS, dotProduct]
    · intro I _; exact hInd I
    · intro J _; exact hInd J
    · intro _ _; rw [ProjectionConstraints.satisfiesRow_iff]; ext i; exact Fin.elim0 i
    · intro _ _; rw [ProjectionConstraints.satisfiesCol_iff]; ext j; exact Fin.elim0 j
  obtain ⟨F, hFSol⟩ := exists_thomEncoded_supercore_solution A rpc sc ⟨uS, wS, hSol⟩
  refine ⟨sc, F, by decide, by decide, by decide, hFSol⟩

/-- Non-degenerate `LayerDecomposition` witness on two linearly independent orthogonal unit vectors
in `ℝ²` (`n = 2, k = 2, δ₀ = 1 / 4`). -/
theorem witness_layerDecomposition_nondegenerate :
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i => WithLp.toLp 2 (if i = 0 then ![1, 0] else ![0, 1])
    ∃ (ℓ : ℕ) (_ : 0 < ℓ) (_ : ℓ ≤ 2) (_ : Nonempty (LayerDecomposition v (1 / 4) ℓ)),
      v 0 ≠ v 1 ∧ 0 < ℓ := by
  intro v
  have hne : ∀ i : Fin 2, v i ≠ 0 := by
    intro i h0
    fin_cases i
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 0) h0
      norm_num [v] at this
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 1) h0
      norm_num [v] at this
  obtain ⟨ℓ, hℓpos, hℓle, hL⟩ := exists_layer_decomposition_nonzero
    (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) v hne (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : 2 * (2 : ℝ) * (1 / 4) ≤ 1)
  refine ⟨ℓ, hℓpos, hℓle, hL, ?_, hℓpos⟩
  intro h01
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 0) h01
  norm_num [v] at this

/-- Non-degenerate joint witness for `PTASParams.Valid` and `exists_multiplicative_l0_approx_voting`
at `k = 2, ε = 1 / 2` on the `2 × 2` identity matrix. -/
theorem witness_ptasParams_valid_and_voting :
    (mkPTASParams 2 (1 / 2)).Valid 2 (1 / 2) ∧
    ∃ (F : ThomEncodedFactorization 2 2 1),
      (l0Error ((1 : Matrix (Fin 2) (Fin 2) ℚ).map Rat.cast) F.matU F.matW : ℝ) ≤
        (1 + (1 / 2 : ℝ)) * (l0Opt ((1 : Matrix (Fin 2) (Fin 2) ℚ).map Rat.cast) 1 : ℝ) := by
  refine ⟨mkPTASParams_valid (by omega) (by norm_num),
    exists_thomEncoded_multiplicative_l0_approx (by norm_num : (0 : ℝ) < 1 / 2)
      (1 : Matrix (Fin 2) (Fin 2) ℚ)⟩

/-- Non-degenerate joint witness for `ExactGapSetCover 2`, `setCoverToL0LRA`, and `GapL0LRA 2`:
exhibits explicit YES and NO instances of `ExactGapSetCover 2` mapped to explicit YES and NO
instances of `GapL0LRA 2`. -/
theorem witness_exactGapSetCover_and_gapL0LRA :
    ∃ (pYes pNo : SetSystem × ℕ),
      pYes ∈ (ExactGapSetCover 2).yes ∧
      setCoverToL0LRA pYes ∈ (GapL0LRA 2).yes ∧
      pNo ∈ (ExactGapSetCover 2).no ∧
      setCoverToL0LRA pNo ∈ (GapL0LRA 2).no := by
  let SYes : SetSystem := ⟨[0, 1, 2], [[0, 1], [2], [0, 2]]⟩
  let SNo : SetSystem := ⟨[0, 1, 2], [[0], [1], [2]]⟩
  have hYes : (SYes, 2) ∈ (ExactGapSetCover 2).yes := by
    rw [mem_yes_ExactGapSetCover]
    let C : Finset (Fin SYes.sets.length) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    refine ⟨C, ?_, by decide⟩
    rw [isExactSetCover_iff]
    intro u hu
    simp only [SYes, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · refine ⟨⟨0, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
      rintro i ⟨hiC, hiMem⟩
      fin_cases i
      · rfl
      · simp [SYes] at hiMem
      · simp [C] at hiC
    · refine ⟨⟨0, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
      rintro i ⟨hiC, hiMem⟩
      fin_cases i
      · rfl
      · simp [SYes] at hiMem
      · simp [C] at hiC
    · refine ⟨⟨1, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
      rintro i ⟨hiC, hiMem⟩
      fin_cases i
      · simp [SYes] at hiMem
      · rfl
      · simp [C] at hiC
  have hNo : (SNo, 1) ∈ (ExactGapSetCover 2).no := by
    rw [mem_no_ExactGapSetCover]
    have hcov : SNo.Coverable := ⟨Finset.univ, fun u hu => by
      simp only [SNo, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, Finset.mem_univ _, by decide⟩
      · exact ⟨⟨1, by decide⟩, Finset.mem_univ _, by decide⟩
      · exact ⟨⟨2, by decide⟩, Finset.mem_univ _, by decide⟩⟩
    have hopt3 : 3 ≤ SNo.optCoverSize := by
      rw [SetSystem.le_optCoverSize_iff hcov]
      intro C hC
      have hAll : Finset.univ ⊆ C := by
        intro i _
        fin_cases i
        · obtain ⟨j, hjC, hjMem⟩ := hC 0 (by simp [SNo])
          fin_cases j <;> simp [SNo] at hjMem; exact hjC
        · obtain ⟨j, hjC, hjMem⟩ := hC 1 (by simp [SNo])
          fin_cases j <;> simp [SNo] at hjMem; exact hjC
        · obtain ⟨j, hjC, hjMem⟩ := hC 2 (by simp [SNo])
          fin_cases j <;> simp [SNo] at hjMem; exact hjC
      exact (by decide : 3 ≤ (Finset.univ : Finset (Fin SNo.sets.length)).card).trans
        (Finset.card_le_card hAll)
    refine ⟨hcov, ?_, by norm_num⟩
    have h3R : (3 : ℝ) ≤ (SNo.optCoverSize : ℝ) := by exact_mod_cast hopt3
    push_cast
    linarith
  refine ⟨(SYes, 2), (SNo, 1), hYes, ?_, hNo, ?_⟩
  · obtain ⟨C, hC, hcard⟩ := mem_yes_ExactGapSetCoverFn.1 hYes
    have hPair : setCoverToL0LRA (SYes, 2) = ((setCoverToL0LRA (SYes, 2)).1, 2) :=
      Prod.ext rfl (setCoverToL0LRA_snd (SYes, 2))
    rw [hPair, mem_yes_GapL0LRA]
    exact ⟨setCoverToL0LRA_wellFormed (SYes, 2), setCoverToL0LRA_complete hC hcard⟩
  · obtain ⟨hcov, hopt, hlt⟩ := mem_no_ExactGapSetCoverFn.1 hNo
    have hsound : (SNo.optCoverSize : ℝ) ≤ ((setCoverToL0LRA (SNo, 1)).1.opt : ℝ) :=
      Nat.cast_le.2 (setCoverToL0LRA_sound hcov)
    have hPair : setCoverToL0LRA (SNo, 1) = ((setCoverToL0LRA (SNo, 1)).1, 1) :=
      Prod.ext rfl (setCoverToL0LRA_snd (SNo, 1))
    rw [hPair, mem_no_GapL0LRA]
    exact ⟨setCoverToL0LRA_wellFormed (SNo, 1), hopt.trans hsound, hlt⟩

/-- Non-degenerate irrational `ThomReal` witness: `√2` represented as the unique positive root of
`X^2 - 2 ∈ ℤ[X]` with its Thom derivative-sign encoding. -/
theorem witness_thomReal_sqrt_two :
    ∃ t : ThomReal,
      t.val = Real.sqrt 2 ∧ t.val ^ 2 = 2 ∧
      ∀ y : ℝ, (t.poly.map (Int.castRingHom ℝ)).IsRoot y →
        Polynomial.thomEncoding (t.poly.map (Int.castRingHom ℝ)) y = t.signs →
        y = Real.sqrt 2 := by
  let p : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C 2
  have hpNe : p ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial ℤ => q.coeff 0) h0
    simp [p] at hc
  have hroot : (p.map (Int.castRingHom ℝ)).IsRoot (Real.sqrt 2) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simp [p, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let t : ThomReal := ThomReal.mkOfRoot p hpNe (Real.sqrt 2) hroot
  refine ⟨t, ThomReal.mkOfRoot_val p hpNe (Real.sqrt 2) hroot, ?_, ?_⟩
  · rw [ThomReal.mkOfRoot_val]; exact Real.sq_sqrt (by norm_num)
  · intro y hyR hyS
    exact (t.unique_val hyR hyS).trans (ThomReal.mkOfRoot_val p hpNe (Real.sqrt 2) hroot)

end Papers.arxiv_2311_00892
