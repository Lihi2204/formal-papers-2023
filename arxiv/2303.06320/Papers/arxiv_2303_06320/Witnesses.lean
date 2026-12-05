module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.ExchangeToBSConvex

/-!
# Nontrivial Intended-Domain Witnesses and Source Line 719 Counterexamples

Concrete finite-dimensional witnesses exercising the main BS-convexity characterizations and
verifying the source discrepancy on line 719 of Yuni Iwamasa, *Characterizations of the set of
integer points in an integral bisubmodular polyhedron* (`arXiv:2303.06320v1`, Sections 2 and 3):

1. **Line 719 summation-index witnesses**: `line719_matrix_dim_witness_fin3x2` and
   `line719_printed_lp_counterexample_fin3x2` contrasting the printed `i < n` partial column sum
   against the full row sum `IsBidirectedMatrix`.
2. **Unit 2-simplex witness (`unitSimplexSetFin2`)**: concrete `Fin 2` BS-convex set exercising
   `IsBSConvexSet`, `HasDeltaExchange`, `HasBSExchange`, `IsJumpSystem`, and `IsHoleFree`.
3. **Half-integral `(BS-EXC)` sharpness witness (`oddCycleHalfWitnessFin3`)**: 5-point `{0, 1}`-set
   in `Fin 3 → ℤ` satisfying `(Δ-EXC)`, BS-convexity, and `(BS-EXC)`, where `0` and `(1, 1, 1)`
   strictly require `1/2` coefficients in `(BS-EXC)`.

## Main declarations

- `Papers.arxiv_2303_06320.line719_matrix_dim_witness_fin3x2`,
  `Papers.arxiv_2303_06320.line719_printed_lp_counterexample_fin3x2`.
- `Papers.arxiv_2303_06320.unitSimplexSetFin2`,
  `Papers.arxiv_2303_06320.unitSimplexSetFin2_def`,
  `Papers.arxiv_2303_06320.isBSConvexSet_and_exchanges_unitSimplexSetFin2`.
- `Papers.arxiv_2303_06320.oddCycleHalfWitnessFin3`,
  `Papers.arxiv_2303_06320.oddCycleHalfWitnessFin3_def`,
  `Papers.arxiv_2303_06320.oddCycleHalfWitnessFin3_bsExchange_needs_half`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 3.2 (line 719):
  `Papers.arxiv_2303_06320.line719_matrix_dim_witness_fin3x2`,
  `Papers.arxiv_2303_06320.line719_printed_lp_counterexample_fin3x2`.
- `arXiv:2303.06320v1`, Section 3:
  `Papers.arxiv_2303_06320.isBSConvexSet_and_exchanges_unitSimplexSetFin2`,
  `Papers.arxiv_2303_06320.oddCycleHalfWitnessFin3_bsExchange_needs_half`.

## Formalization notes

- In `arXiv:2303.06320v1`, Section 3.2 (`arxiv.tex:719`), the bidirected column bound for
  $A = (a_{ij}) \in \mathbf{Z}^{m \times n}$ is printed as $\sum_{i=1}^n |a_{ij}| \le 2$ with
  upper limit $n$ instead of $m$. `line719_matrix_dim_witness_fin3x2` records a `3 × 2` integer
  matrix whose partial sum over the first `n = 2` rows is at most `2` per column yet fails
  `IsBidirectedMatrix`, and `line719_printed_lp_counterexample_fin3x2` exhibits a `3 × 2`
  standard-form LP satisfying the `i < n` bound whose unique feasible and optimal solution
  `(1/3, 0)` is not half-integral.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open scoped Matrix
open Combinatorics

section Line719Witness

/-- Concrete `3 × 2` integer matrix witness `nonBidirectedFin3x2Matrix` whose partial columnwise
`ℓ¹` sums over the first `n = 2` rows are at most `2` for every column `j : Fin 2`, yet whose
full-row sums over all `m = 3` rows fail `IsBidirectedMatrix`. -/
theorem line719_matrix_dim_witness_fin3x2 :
    (∀ j : Fin 2, ∑ i : Fin 2, (nonBidirectedFin3x2Matrix ⟨i.1, by omega⟩ j).natAbs ≤ 2) ∧
      ¬ IsBidirectedMatrix nonBidirectedFin3x2Matrix :=
  ⟨fun j ↦ by fin_cases j <;> decide, not_isBidirectedMatrix_nonBidirectedFin3x2Matrix⟩

/-- Counterexample showing that replacing the full row sum `∑ i : Fin 3, |A i j| ≤ 2` by the
partial sum `∑ i : Fin 2, |A ⟨i, _⟩ j| ≤ 2` for `A : Matrix (Fin 3) (Fin 2) ℤ` breaks LP
half-integrality: with `A = [[0, 1], [0, 0], [3, 0]]`, `b = (0, 0, 1)`, and `c = (1, 1)`, every
column has partial sum at most `1`, `(1/3, 0)` is primal optimal, yet no optimal solution is
half-integral. -/
theorem line719_printed_lp_counterexample_fin3x2 :
    let A : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then 3 else 0
    let b : Fin 3 → ℤ := fun i ↦ if i = 2 then 1 else 0
    let c : Fin 2 → ℤ := fun _ ↦ 1
    let A_ℝ : Matrix (Fin 3) (Fin 2) ℝ := A.map (Int.cast : ℤ → ℝ)
    let b_ℝ : Fin 3 → ℝ := fun i ↦ (b i : ℝ)
    let c_ℝ : Fin 2 → ℝ := fun j ↦ (c j : ℝ)
    (∀ j : Fin 2, ∑ i : Fin 2, (A ⟨i.1, by omega⟩ j).natAbs ≤ 2) ∧
      (∃ x : Fin 2 → ℝ, LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c_ℝ x) ∧
      ¬ ∃ x : Fin 2 → ℝ, IsHalfIntegralVec x ∧
        LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c_ℝ x := by
  intro A b c A_ℝ b_ℝ c_ℝ
  have hpartial : ∀ j : Fin 2, ∑ i : Fin 2, (A ⟨i.1, by omega⟩ j).natAbs ≤ 2 := fun j ↦ by
    fin_cases j <;> decide
  let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 3 else 0
  have hfeas_uniq : ∀ x : Fin 2 → ℝ, LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ x → x = x₀ := by
    intro x hx
    have h0 := congrFun hx.mulVec_eq 0
    have h2 := congrFun hx.mulVec_eq 2
    simp only [A_ℝ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, b_ℝ, b] at h0 h2
    norm_num at h0 h2
    have hx0 : x 0 = 1 / 3 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext j
    fin_cases j
    · simpa [x₀] using hx0
    · simpa [x₀] using hx1
  have hx₀_feas : LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ x₀ := by
    refine ⟨?_, fun j ↦ by fin_cases j <;> norm_num [x₀]⟩
    ext i
    fin_cases i <;>
      simp only [A_ℝ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, b_ℝ, b, x₀] <;>
      norm_num
  have hx₀_opt : LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c_ℝ x₀ :=
    ⟨hx₀_feas, fun x hx ↦ by rw [hfeas_uniq x hx]⟩
  have hno_half : ¬ ∃ x : Fin 2 → ℝ,
      IsHalfIntegralVec x ∧ LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c_ℝ x := by
    rintro ⟨x, hx_half, hx_opt⟩
    have hxeq := hfeas_uniq x hx_opt.isPrimalFeasible
    obtain ⟨z, hz⟩ := hx_half 0
    have hx0 : x 0 = 1 / 3 := by simp [hxeq, x₀]
    have hz_real : (3 : ℝ) * (z : ℝ) = 2 := by linarith
    have hz_int : 3 * z = 2 := by exact_mod_cast hz_real
    omega
  exact ⟨hpartial, ⟨x₀, hx₀_opt⟩, hno_half⟩

end Line719Witness

/-! ### Nontrivial Intended-Domain Witnesses -/

section DomainWitnesses

/-- The integer-point set `P(unitSimplexBisubFun) ∩ ℤ^2 = {(0, 0), (1, 0), (0, 1)}` of the unit
2-simplex in `Fin 2 → ℤ`. -/
def unitSimplexSetFin2 : Set (Fin 2 → ℤ) :=
  {p | Pi.intCastAddMonoidHom (Fin 2) p ∈ intBisubmodularPolyhedron unitSimplexBisubFun}

/-- Definitional unfolding lemma for `unitSimplexSetFin2`. -/
theorem unitSimplexSetFin2_def : unitSimplexSetFin2 =
    {p | Pi.intCastAddMonoidHom (Fin 2) p ∈ intBisubmodularPolyhedron unitSimplexBisubFun} := rfl

/-- The 2-simplex integer-point set `unitSimplexSetFin2` is nonempty, nontrivial (`0`, `e₀`, `e₁`
all belong to it while `(1, 1)` does not), BS-convex, hole-free, a jump system, and satisfies both
`(Δ-EXC)` and `(BS-EXC)`. -/
theorem isBSConvexSet_and_exchanges_unitSimplexSetFin2 :
    (0 : Fin 2 → ℤ) ∈ unitSimplexSetFin2 ∧
      Pi.single (0 : Fin 2) (1 : ℤ) ∈ unitSimplexSetFin2 ∧
      Pi.single (1 : Fin 2) (1 : ℤ) ∈ unitSimplexSetFin2 ∧
      (fun _ : Fin 2 ↦ (1 : ℤ)) ∉ unitSimplexSetFin2 ∧
      IsBSConvexSet unitSimplexSetFin2 ∧
      HasDeltaExchange unitSimplexSetFin2 ∧
      HasBSExchange unitSimplexSetFin2 ∧
      IsJumpSystem unitSimplexSetFin2 ∧
      IsHoleFree unitSimplexSetFin2 := by
  have hmem0 : (0 : Fin 2 → ℤ) ∈ unitSimplexSetFin2 := by
    rw [unitSimplexSetFin2_def, Set.mem_ofPred_eq, mem_intBisubmodularPolyhedron_intCast_iff]
    intro x
    simp only [zero_dotProduct, unitSimplexBisubFun_apply]
    split_ifs <;> decide
  have hmem_e0 : Pi.single (0 : Fin 2) (1 : ℤ) ∈ unitSimplexSetFin2 := by
    rw [unitSimplexSetFin2_def, Set.mem_ofPred_eq, mem_intBisubmodularPolyhedron_intCast_iff]
    intro x
    have hdot : Pi.single (0 : Fin 2) (1 : ℤ) ⬝ᵥ signVecInt x = (x 0 : ℤ) := by
      simp [dotProduct, Fin.sum_univ_two, signVecInt_apply]
    rw [hdot, unitSimplexBisubFun_apply]
    cases x 0 <;> cases x 1 <;> decide
  have hmem_e1 : Pi.single (1 : Fin 2) (1 : ℤ) ∈ unitSimplexSetFin2 := by
    rw [unitSimplexSetFin2_def, Set.mem_ofPred_eq, mem_intBisubmodularPolyhedron_intCast_iff]
    intro x
    have hdot : Pi.single (1 : Fin 2) (1 : ℤ) ⬝ᵥ signVecInt x = (x 1 : ℤ) := by
      simp [dotProduct, Fin.sum_univ_two, signVecInt_apply]
    rw [hdot, unitSimplexBisubFun_apply]
    cases x 0 <;> cases x 1 <;> decide
  have hnot11 : (fun _ : Fin 2 ↦ (1 : ℤ)) ∉ unitSimplexSetFin2 := by
    rw [unitSimplexSetFin2_def, Set.mem_ofPred_eq, mem_intBisubmodularPolyhedron_intCast_iff]
    intro h
    have h1 := h (fun _ ↦ 1)
    have hdot : (fun _ : Fin 2 ↦ (1 : ℤ)) ⬝ᵥ signVecInt (fun _ ↦ 1) = 2 := by decide
    have hf : unitSimplexBisubFun (fun _ ↦ 1) = (1 : ℤ) := by simp
    rw [hdot, hf, WithTop.coe_le_coe] at h1
    omega
  have hne : unitSimplexSetFin2.Nonempty := ⟨0, hmem0⟩
  have hBS : IsBSConvexSet unitSimplexSetFin2 := by
    simpa [unitSimplexSetFin2_def] using
      isIntBisubmodular_unitSimplexBisubFun.isBSConvexSet_polyhedron
  have hDelta : HasDeltaExchange unitSimplexSetFin2 :=
    (isBSConvexSet_iff_hasDeltaExchange hne).mp hBS
  have hBSE : HasBSExchange unitSimplexSetFin2 := (isBSConvexSet_iff_hasBSExchange hne).mp hBS
  have hJH : IsJumpSystem unitSimplexSetFin2 ∧ IsHoleFree unitSimplexSetFin2 :=
    (isBSConvexSet_iff_isJumpSystem_and_isHoleFree hne).mp hBS
  exact ⟨hmem0, hmem_e0, hmem_e1, hnot11, hBS, hDelta, hBSE, hJH.1, hJH.2⟩

/-- The 5-point `{0, 1}`-set `{x ∈ {0, 1}^3 | ∑ x ≠ 1}` in `Fin 3 → ℤ`: a genuine BS-convex
delta-matroid whose `(BS-EXC)` relation between `0` and `(1, 1, 1)` strictly requires `1/2`
coefficients. -/
def oddCycleHalfWitnessFin3 : Set (Fin 3 → ℤ) :=
  {x | (∀ i : Fin 3, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin 3, x i ≠ 1}

/-- Definitional unfolding lemma for `oddCycleHalfWitnessFin3`. -/
theorem oddCycleHalfWitnessFin3_def : oddCycleHalfWitnessFin3 =
    {x | (∀ i : Fin 3, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin 3, x i ≠ 1} := rfl

private lemma fin3_zero_one_cases {x : Fin 3 → ℤ} (h01 : ∀ i : Fin 3, x i = 0 ∨ x i = 1)
    (hne : ∑ i : Fin 3, x i ≠ 1) :
    x = 0 ∨ x = (fun _ ↦ 1) ∨ ∃ k : Fin 3, x = fun i ↦ if i = k then 0 else 1 := by
  have hsum : ∑ i : Fin 3, x i = x 0 + x 1 + x 2 := Fin.sum_univ_three x
  rw [hsum] at hne
  rcases h01 0 with h0 | h0 <;> rcases h01 1 with h1 | h1 <;> rcases h01 2 with h2 | h2
  · left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · exfalso; omega
  · exfalso; omega
  · right; right; exact ⟨0, funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · exfalso; omega
  · right; right; exact ⟨1, funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · right; right; exact ⟨2, funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]

/-- `oddCycleHalfWitnessFin3` is nonempty, satisfies `(Δ-EXC)`, is therefore a BS-convex set
satisfying `(BS-EXC)`, and for `p = 0` and `q = (1, 1, 1)` admits no integral nonnegative
representation `p + ∑ αᵢ = q` with `αᵢ ∈ Φ_B(p, q)` (whereas `2 • p + ∑ αᵢ = 2 • q` holds with
`(1, 1, 0), (0, 1, 1), (1, 0, 1)`). -/
theorem oddCycleHalfWitnessFin3_bsExchange_needs_half :
    (0 : Fin 3 → ℤ) ∈ oddCycleHalfWitnessFin3 ∧
      (fun _ : Fin 3 ↦ (1 : ℤ)) ∈ oddCycleHalfWitnessFin3 ∧
      IsDeltaMatroid oddCycleHalfWitnessFin3 ∧
      IsBSConvexSet oddCycleHalfWitnessFin3 ∧
      HasDeltaExchange oddCycleHalfWitnessFin3 ∧
      HasBSExchange oddCycleHalfWitnessFin3 ∧
      ¬ ∃ (k : ℕ) (α : Fin k → (Fin 3 → ℤ)),
        (∀ i, α i ∈ feasibleDirStepSet oddCycleHalfWitnessFin3 0 (fun _ ↦ 1)) ∧
        (0 : Fin 3 → ℤ) + ∑ i : Fin k, α i = (fun _ ↦ 1) := by
  have hmem0 : (0 : Fin 3 → ℤ) ∈ oddCycleHalfWitnessFin3 :=
    ⟨fun _ ↦ Or.inl rfl, by decide⟩
  have hmem1 : (fun _ : Fin 3 ↦ (1 : ℤ)) ∈ oddCycleHalfWitnessFin3 :=
    ⟨fun _ ↦ Or.inr rfl, by decide⟩
  have hmem_compl : ∀ k : Fin 3,
      (fun i : Fin 3 ↦ if i = k then (0 : ℤ) else 1) ∈ oddCycleHalfWitnessFin3 := fun k ↦ by
    refine ⟨fun i ↦ by by_cases hik : i = k <;> simp [hik], ?_⟩
    fin_cases k <;> decide
  have hDelta : HasDeltaExchange oddCycleHalfWitnessFin3 := by
    intro p hp q hq u hu
    rw [oddCycleHalfWitnessFin3_def, Set.mem_ofPred_eq] at hp hq
    rw [Function.mem_support, Pi.sub_apply, sub_ne_zero] at hu
    rcases fin3_zero_one_cases hp.1 hp.2 with rfl | rfl | ⟨k, rfl⟩ <;>
      rcases fin3_zero_one_cases hq.1 hq.2 with rfl | rfl | ⟨m, rfl⟩
    · exact absurd rfl hu
    · let v : Fin 3 := if u = 0 then 1 else 0
      have huv : u ≠ v := by fin_cases u <;> decide
      let α : Fin 3 → ℤ := Pi.single u 1 + Pi.single v 1
      refine ⟨α, ⟨mem_dirStepSet_iff_forall_support.mpr
          ⟨single_add_single_mem_rootStepSet huv (by simp) (by simp), fun i hi ↦ ?_⟩, ?_⟩, ?_⟩
      · have hiv : i = u ∨ i = v := by
          by_contra hnone; push Not at hnone
          exact hi (by simp [α, Pi.single_eq_of_ne hnone.1, Pi.single_eq_of_ne hnone.2])
        rcases hiv with rfl | rfl <;>
          simp [α, Pi.single_eq_of_ne huv, Pi.single_eq_of_ne huv.symm]
      · rw [oddCycleHalfWitnessFin3_def, Set.mem_ofPred_eq]
        refine ⟨fun i ↦ ?_, ?_⟩
        · by_cases hiu : i = u
          · subst hiu; simp [α, Pi.single_eq_of_ne huv]
          · by_cases hiv : i = v
            · subst hiv; simp [α, Pi.single_eq_of_ne huv.symm]
            · simp [α, Pi.single_eq_of_ne hiu, Pi.single_eq_of_ne hiv]
        · simp [α, Finset.sum_add_distrib]
      · simp [α, Function.mem_support, Pi.single_eq_of_ne huv]
    · have hum : u ≠ m := by intro h; subst h; simp at hu
      let w : Fin 3 := if m = 0 then (if u = 1 then 2 else 1)
        else if m = 1 then (if u = 0 then 2 else 0)
        else (if u = 0 then 1 else 0)
      have huw : u ≠ w := by fin_cases m <;> fin_cases u <;> decide
      have hwm : w ≠ m := by fin_cases m <;> fin_cases u <;> decide
      let α : Fin 3 → ℤ := Pi.single u 1 + Pi.single w 1
      refine ⟨α, ⟨mem_dirStepSet_iff_forall_support.mpr
          ⟨single_add_single_mem_rootStepSet huw (by simp) (by simp), fun i hi ↦ ?_⟩, ?_⟩, ?_⟩
      · have hi_or : i = u ∨ i = w := by
          by_contra hnone; push Not at hnone
          exact hi (by simp [α, Pi.single_eq_of_ne hnone.1, Pi.single_eq_of_ne hnone.2])
        rcases hi_or with rfl | rfl
        · simp [α, Pi.single_eq_of_ne huw, hum]
        · simp [α, Pi.single_eq_of_ne huw.symm, hwm]
      · have hadd : (0 : Fin 3 → ℤ) + α = fun i ↦ if i = m then 0 else 1 := by
          ext i; fin_cases m <;> fin_cases u <;> (try exact absurd rfl hum) <;>
            fin_cases i <;> decide
        rw [hadd]
        exact hmem_compl m
      · simp [α, Function.mem_support, Pi.single_eq_of_ne huw]
    · let α : Fin 3 → ℤ := Pi.single u (-1)
      refine ⟨α, ⟨mem_dirStepSet_iff_forall_support.mpr
          ⟨single_mem_rootStepSet u (by simp), fun i hi ↦ ?_⟩, ?_⟩, ?_⟩
      · have hiu : i = u := by by_contra hne; exact hi (by simp [α, hne])
        subst hiu; simp [α]
      · have hadd : (fun _ : Fin 3 ↦ (1 : ℤ)) + α = fun i ↦ if i = u then 0 else 1 := by
          ext i; by_cases hiu : i = u <;> simp [α, hiu]
        rw [hadd]
        exact hmem_compl u
      · simp [α]
    · exact absurd rfl hu
    · have hum : u = m := by by_contra hne; exact hu (by simp [hne])
      subst hum
      let α : Fin 3 → ℤ := Pi.single u (-1)
      refine ⟨α, ⟨mem_dirStepSet_iff_forall_support.mpr
          ⟨single_mem_rootStepSet u (by simp), fun i hi ↦ ?_⟩, ?_⟩, ?_⟩
      · have hiu : i = u := by by_contra hne; exact hi (by simp [α, hne])
        subst hiu; simp [α]
      · have hadd : (fun _ : Fin 3 ↦ (1 : ℤ)) + α = fun i ↦ if i = u then 0 else 1 := by
          ext i; by_cases hiu : i = u <;> simp [α, hiu]
        rw [hadd]
        exact hmem_compl u
      · simp [α]
    · have huk : u ≠ k := by intro h; subst h; simp at hu
      let w : Fin 3 := if k = 0 then (if u = 1 then 2 else 1)
        else if k = 1 then (if u = 0 then 2 else 0)
        else (if u = 0 then 1 else 0)
      have huw : u ≠ w := by fin_cases k <;> fin_cases u <;> decide
      have hwk : w ≠ k := by fin_cases k <;> fin_cases u <;> decide
      let α : Fin 3 → ℤ := Pi.single u (-1) + Pi.single w (-1)
      refine ⟨α, ⟨mem_dirStepSet_iff_forall_support.mpr
          ⟨single_add_single_mem_rootStepSet huw (by simp) (by simp), fun i hi ↦ ?_⟩, ?_⟩, ?_⟩
      · have hi_or : i = u ∨ i = w := by
          by_contra hnone; push Not at hnone
          exact hi (by simp [α, Pi.single_eq_of_ne hnone.1, Pi.single_eq_of_ne hnone.2])
        rcases hi_or with rfl | rfl
        · simp [α, Pi.single_eq_of_ne huw, huk]
        · simp [α, Pi.single_eq_of_ne huw.symm, hwk]
      · have hzero : (fun i : Fin 3 ↦ if i = k then (0 : ℤ) else 1) + α = 0 := by
          ext i; fin_cases k <;> fin_cases u <;> (try exact absurd rfl huk) <;>
            fin_cases i <;> decide
        rw [hzero]
        exact hmem0
      · simp [α, Function.mem_support, Pi.single_eq_of_ne huw]
    · have huk : u = k := by by_contra hne; exact hu (by simp [hne])
      subst huk
      let α : Fin 3 → ℤ := Pi.single u 1
      refine ⟨α, ⟨mem_dirStepSet_iff_forall_support.mpr
          ⟨single_mem_rootStepSet u (by simp), fun i hi ↦ ?_⟩, ?_⟩, ?_⟩
      · have hiu : i = u := by by_contra hne; exact hi (by simp [α, hne])
        subst hiu; simp [α]
      · have hadd : (fun i : Fin 3 ↦ if i = u then (0 : ℤ) else 1) + α = fun _ ↦ 1 := by
          ext i; by_cases hiu : i = u <;> simp [α, hiu]
        rw [hadd]
        exact hmem1
      · simp [α]
    · have hmk : m ≠ k := by intro h; subst h; exact hu rfl
      let α : Fin 3 → ℤ := Pi.single k 1 + Pi.single m (-1)
      refine ⟨α, ⟨mem_dirStepSet_iff_forall_support.mpr
          ⟨single_add_single_mem_rootStepSet hmk.symm (by simp) (by simp), fun i hi ↦ ?_⟩, ?_⟩, ?_⟩
      · have hi_or : i = k ∨ i = m := by
          by_contra hnone; push Not at hnone
          exact hi (by simp [α, Pi.single_eq_of_ne hnone.1, Pi.single_eq_of_ne hnone.2])
        rcases hi_or with rfl | rfl
        · simp [α, hmk.symm]
        · simp [α, hmk]
      · have hadd : (fun i : Fin 3 ↦ if i = k then (0 : ℤ) else 1) + α =
            fun i ↦ if i = m then 0 else 1 := by
          ext i; fin_cases k <;> fin_cases m <;> fin_cases i <;> simp_all [α]
        rw [hadd]
        exact hmem_compl m
      · simp only [Function.mem_support]
        by_cases huk : u = k
        · subst huk; simp [α, Pi.single_eq_of_ne hmk.symm]
        · have hum : u = m := by by_contra hne; exact hu (by simp [huk, hne])
          subst hum
          simp [α, Pi.single_eq_of_ne hmk]
  have hne : oddCycleHalfWitnessFin3.Nonempty := ⟨0, hmem0⟩
  have hBS : IsBSConvexSet oddCycleHalfWitnessFin3 := hDelta.isBSConvexSet hne
  have hBSE : HasBSExchange oddCycleHalfWitnessFin3 := (isBSConvexSet_iff_hasBSExchange hne).mp hBS
  have hno_int : ¬ ∃ (k : ℕ) (α : Fin k → (Fin 3 → ℤ)),
      (∀ i, α i ∈ feasibleDirStepSet oddCycleHalfWitnessFin3 0 (fun _ ↦ 1)) ∧
      (0 : Fin 3 → ℤ) + ∑ i : Fin k, α i = (fun _ ↦ 1) := by
    rintro ⟨k, α, hα_dir, hsum⟩
    have heven : ∀ i : Fin k, ∑ u : Fin 3, α i u = 2 := fun i ↦ by
      have hmem := (hα_dir i).2
      rw [zero_add, oddCycleHalfWitnessFin3_def, Set.mem_ofPred_eq] at hmem
      have hroot := (mem_rootStepSet_iff.mp (hα_dir i).1.1).1
      have hpos := (mem_dirStepSet_iff_forall_support.mp (hα_dir i).1).2
      have hnonneg : ∀ u : Fin 3, 0 ≤ α i u := fun u ↦ by
        have hu := hroot u
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with h | h | h
        · have hlt := hpos u (by simp [h]); rw [h] at hlt; simp at hlt
        · simp [h]
        · simp [h]
      have hl1 : l1NormInt (α i) = 1 ∨ l1NormInt (α i) = 2 :=
        l1NormInt_eq_one_or_two_of_mem_rootStepSet (hα_dir i).1.1
      have hsum_eq_l1 : (∑ u : Fin 3, α i u) = (l1NormInt (α i) : ℤ) := by
        rw [l1NormInt_def, Nat.cast_sum]
        exact Finset.sum_congr rfl fun u _ ↦ (Int.natAbs_of_nonneg (hnonneg u)).symm
      rcases hl1 with hl1 | hl2
      · have : ∑ u : Fin 3, α i u = 1 := by omega
        exact absurd this hmem.2
      · omega
    have hsum_tot : (∑ u : Fin 3, ((0 : Fin 3 → ℤ) + ∑ i : Fin k, α i) u) =
        ∑ u : Fin 3, (1 : ℤ) := by
      simpa using congrArg (fun f : Fin 3 → ℤ ↦ ∑ u : Fin 3, f u) hsum
    rw [zero_add] at hsum_tot
    simp only [Finset.sum_apply] at hsum_tot
    rw [Finset.sum_comm] at hsum_tot
    simp_rw [heven, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_tot
    change (k : ℤ) * 2 = 3 at hsum_tot
    omega
  exact ⟨hmem0, hmem1, ⟨hne, fun x hx _ ↦ hx.1 _, hDelta⟩, hBS, hDelta, hBSE, hno_int⟩

end DomainWitnesses

end Papers.arxiv_2303_06320
