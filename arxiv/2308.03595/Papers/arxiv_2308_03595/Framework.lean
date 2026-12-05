module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Rafael C. S.
   Schouery, "Solving Cutting Stock Problems via an Extended Ryan-Foster Branching Scheme and
   Fast Column Generation", arXiv:2308.03595, https://arxiv.org/abs/2308.03595. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03595.Defs
public import Papers.arxiv_2308_03595.ConflictPropagation
public import Papers.arxiv_2308_03595.NumericSafetyAndCRG
public import Papers.arxiv_2308_03595.HeuristicsAndOpt
public import Papers.arxiv_2308_03595.Ssp
public import Papers.arxiv_2308_03595.Ipms
public import Papers.arxiv_2308_03595.Ooebpp
public import Papers.arxiv_2308_03595.Ccbpp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Framework Integration, Numeric Bounds, Algorithm 1 (`alg::framework`), and Benchmark

Formalizes the remaining global properties and Algorithm 1 (`alg::framework`) of
`article.tex` (`arXiv:2308.03595`) under standard Lean axioms:

1. **CSP Volume Lower Bound (`article.tex:210`)**: `csp_volume_le_lmPrimalObj`,
   `csp_volume_lb_int`.
2. **CRG Optimality Certificate (`article.tex:154`)**: `crg_optimality_certificate`.
3. **Non-Binary Fallback Rule (`article.tex:168`)**: `fracPart`, `exists_max_fracPart_pattern`,
   `exists_max_size_pair_in_pattern`.
4. **Numeric Safety False-Positive `> 640` Bound (`article.tex:262`)**:
   `numeric_safety_640_constants`, `false_positive_error_gt_bound`, `false_positive_640_bound`.
5. **Heap Pricer Bound `B` & `z^safe` Accuracy (`article.tex:369`)**:
   `heap_pricer_bound_valid`, `heap_pricer_zSafe_diff_le`.
6. **Binary Pricing Threshold & Safety (`article.tex:181-185, 476`)**:
   `binary_pricing_threshold_implies_nonbinary`, `binary_pricing_dual_sound`,
   `binary_pricing_can_overestimate_lp`.
7. **Algorithm 1 (`alg::framework`, `article.tex:175-208`)**:
   `frameworkDFS`, `frameworkDFS_sound`, `framework_optimality`.
8. **Appendix D Benchmark Construction (`app::benchmark`, `article.tex:948-952`)**:
   `BenchIdx`, `BenchGen`, `ValidBenchGen`, `benchTriples_partition_full_bins`,
   `benchItem_complete_patterns_ge`, `exists_validBenchGen`, `bench_target_sizes`.
9. **Joint Non-Vacuity Witness**: `framework_joint_witness`.
-/

public section
namespace Papers.arxiv_2308_03595

/-! ### 1. CSP Volume Lower Bound (`article.tex:210`) -/

section VolumeBound
variable {ι : Type*} [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}

/-- Continuous volume bound `W_sum / W ≤ z(λ)` for any LM-primal-feasible `λ`
(`article.tex:210`). -/
theorem csp_volume_le_lmPrimalObj {cuts : Finset (Finset ι)} {lam : ValidPattern inst C → ℝ}
    (hP : IsLmPrimalFeasible inst C cuts lam) :
    (totalSize inst : ℝ) / (inst.capacity : ℝ) ≤ lmPrimalObj lam := by
  rw [isLmPrimalFeasible_def] at hP
  have hW : (0 : ℝ) < inst.capacity := Nat.cast_pos.mpr inst.cap_pos
  rw [div_le_iff₀ hW, totalSize_def, lmPrimalObj_def, Finset.sum_mul]; push_cast
  have hcov : (∑ i : ι, (inst.demand i : ℝ) * inst.size i) ≤
      ∑ i : ι, (∑ P : ValidPattern inst C, (P.1.count i : ℝ) * lam P) * inst.size i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hP.2.1 i) (Nat.cast_nonneg _)
  have hswap : (∑ i : ι, (∑ P : ValidPattern inst C, (P.1.count i : ℝ) * lam P) * inst.size i) =
      ∑ P : ValidPattern inst C, (patternWeight inst P.1 : ℝ) * lam P := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [patternWeight_def]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcap : (∑ P : ValidPattern inst C, (patternWeight inst P.1 : ℝ) * lam P) ≤
      ∑ P : ValidPattern inst C, lam P * inst.capacity := Finset.sum_le_sum fun P _ ↦ by
    have hw : (patternWeight inst P.1 : ℝ) ≤ inst.capacity :=
      Nat.cast_le.mpr (isValidPattern_iff.mp P.2).1
    exact (mul_le_mul_of_nonneg_right hw (hP.1 P)).trans_eq (mul_comm _ _)
  exact hcov.trans (hswap.symm ▸ hcap)

/-- **CSP Volume Lower Bound (`article.tex:210`)**: `⌈(∑ d_i w_i) / W⌉ ≤ scfIntObj x`. -/
theorem csp_volume_lb_int {cuts : Finset (Finset ι)} {x : ValidPattern inst C → ℕ}
    (hx : IsScfIntFeasible inst C cuts x) :
    ⌈(totalSize inst : ℝ) / (inst.capacity : ℝ)⌉ ≤ (scfIntObj x : ℤ) := by
  rw [isScfIntFeasible_def] at hx
  have hP : IsLmPrimalFeasible inst C cuts (fun P ↦ (x P : ℝ)) := by
    rw [isLmPrimalFeasible_def]
    refine ⟨fun _ ↦ Nat.cast_nonneg _, fun i ↦ by exact_mod_cast hx.1 i, fun T hT ↦ ?_⟩
    simpa [apply_ite (Nat.cast (R := ℝ))] using (Nat.cast_le (α := ℝ)).mpr (hx.2 T hT)
  have hvol := csp_volume_le_lmPrimalObj hP
  have hobj : lmPrimalObj (fun P : ValidPattern inst C ↦ (x P : ℝ)) = ((scfIntObj x : ℤ) : ℝ) := by
    rw [lmPrimalObj_def, scfIntObj_def]; push_cast; rfl
  exact Int.ceil_le.mpr (hobj ▸ hvol)

end VolumeBound

/-! ### 2. CRG Optimality Certificate (`article.tex:154`) -/

section CrgCertificate

/-- **CRG Optimality Certificate (`article.tex:154`)**: when RLM primal-dual optimal `(λ, (π, ρ))`
on `cuts₀ ⊆ sriTriples inst` has nonnegative reduced cost on all `P` and satisfies all weak SRIs
in `sriTriples inst`, extending `ρ` by `0` outside `cuts₀` yields global primal-dual optimality for
the full Master relaxation `LM`. -/
theorem crg_optimality_certificate {ι : Type*} [Fintype ι] [DecidableEq ι] {inst : CspInstance ι}
    {C : ConflictSpec ι} {cuts₀ : Finset (Finset ι)} (hsub : cuts₀ ⊆ sriTriples inst)
    {lam : ValidPattern inst C → ℝ} {pi : ι → ℝ} {rho : Finset ι → ℝ}
    (hP : IsLmPrimalFeasible inst C cuts₀ lam) (hpi : ∀ i, 0 ≤ pi i)
    (hrho : ∀ T ∈ cuts₀, rho T ≤ 0)
    (hgap : lmPrimalObj lam = lmDualObj inst cuts₀ pi rho)
    (hrc : ∀ P : ValidPattern inst C, 0 ≤ reducedCost inst C cuts₀ pi rho 1 P)
    (hcuts : ∀ T ∈ sriTriples inst,
      ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then lam P else 0) ≤ 1) :
    let rhoFull : Finset ι → ℝ := fun T ↦ if T ∈ cuts₀ then rho T else 0
    IsLmPrimalFeasible inst C (sriTriples inst) lam ∧
      IsLmDualFeasible inst C (sriTriples inst) pi rhoFull ∧
      lmPrimalObj lam = lmDualObj inst (sriTriples inst) pi rhoFull ∧
      (∀ lam', IsLmPrimalFeasible inst C (sriTriples inst) lam' →
        lmPrimalObj lam ≤ lmPrimalObj lam') ∧
      (∀ pi' rho', IsLmDualFeasible inst C (sriTriples inst) pi' rho' →
        lmDualObj inst (sriTriples inst) pi' rho' ≤
          lmDualObj inst (sriTriples inst) pi rhoFull) := by
  classical
  intro rhoFull
  rw [isLmPrimalFeasible_def] at hP
  have hPF : IsLmPrimalFeasible inst C (sriTriples inst) lam :=
    (isLmPrimalFeasible_def ..).mpr ⟨hP.1, hP.2.1, hcuts⟩
  have hsum_eq : ∀ f : Finset ι → ℝ, (∀ T ∉ cuts₀, f T = 0) →
      ∑ T ∈ sriTriples inst, f T = ∑ T ∈ cuts₀, f T := fun f hf ↦
    (Finset.sum_subset hsub fun T _ hT ↦ hf T hT).symm
  have hDF : IsLmDualFeasible inst C (sriTriples inst) pi rhoFull := by
    rw [isLmDualFeasible_def]; refine ⟨hpi, fun T _ ↦ ?_, fun P ↦ ?_⟩
    · dsimp [rhoFull]; split_ifs with hT; exacts [hrho T hT, le_rfl]
    · have hs : ∑ T ∈ sriTriples inst, (if sriPatterns T P.1 then rhoFull T else 0) =
          ∑ T ∈ cuts₀, if sriPatterns T P.1 then rho T else 0 := by
        rw [hsum_eq _ fun T hT ↦ by simp [rhoFull, hT]]
        exact Finset.sum_congr rfl fun T hT ↦ by simp [rhoFull, hT]
      rw [hs]; have hPrc := hrc P; rw [reducedCost_def] at hPrc; linarith
  have hobj_eq : lmDualObj inst (sriTriples inst) pi rhoFull = lmDualObj inst cuts₀ pi rho := by
    rw [lmDualObj_def, lmDualObj_def]; congr 1
    rw [hsum_eq _ fun T hT ↦ by simp [rhoFull, hT]]
    exact Finset.sum_congr rfl fun T hT ↦ by simp [rhoFull, hT]
  have hgap' : lmPrimalObj lam = lmDualObj inst (sriTriples inst) pi rhoFull :=
    hgap.trans hobj_eq.symm
  refine ⟨hPF, hDF, hgap', fun lam' hl' ↦ ?_, fun pi' rho' hd' ↦ ?_⟩
  · exact hgap'.symm ▸ lm_weak_duality hl' hDF
  · exact hgap' ▸ lm_weak_duality hPF hd'

end CrgCertificate

/-! ### 3. Non-Binary Highest-Fractional Fallback (`article.tex:168`) -/

section NonBinaryFallback

/-- Fractional part `λ_P - ⌊λ_P⌋` in `[0, 1)` (`article.tex:168`). -/
noncomputable def fracPart (r : ℝ) : ℝ := r - (⌊r⌋ : ℝ)

lemma fracPart_nonneg (r : ℝ) : 0 ≤ fracPart r := sub_nonneg.mpr (Int.floor_le r)
lemma fracPart_lt_one (r : ℝ) : fracPart r < 1 := by
  rw [fracPart]; linarith [Int.lt_floor_add_one r]
lemma fracPart_pos_iff (r : ℝ) : 0 < fracPart r ↔ ¬ ∃ z : ℤ, (z : ℝ) = r := by
  constructor
  · rintro h ⟨z, rfl⟩; simp [fracPart] at h
  · intro h; refine lt_of_le_of_ne (fracPart_nonneg r) fun h0 ↦ h ⟨⌊r⌋, ?_⟩
    rw [fracPart] at h0; linarith

/-- **Highest-Fractional Pattern Selection (`article.tex:168`)**: whenever `λ` has any fractional
component, there exists a pattern `P*` maximizing `λ_P - ⌊λ_P⌋` with `0 < fracPart (λ P*) < 1`. -/
theorem exists_max_fracPart_pattern {ι : Type*} [Fintype ι] {inst : CspInstance ι}
    {C : ConflictSpec ι} {lam : ValidPattern inst C → ℝ}
    (hfrac : ∃ P : ValidPattern inst C, ¬ ∃ z : ℤ, (z : ℝ) = lam P) :
    ∃ P_star : ValidPattern inst C,
      0 < fracPart (lam P_star) ∧ fracPart (lam P_star) < 1 ∧
      ∀ P : ValidPattern inst C, fracPart (lam P) ≤ fracPart (lam P_star) := by
  obtain ⟨P₀, hP₀⟩ := hfrac
  obtain ⟨P_star, _, hmax⟩ := Finset.univ.exists_max_image
    (fun P : ValidPattern inst C ↦ fracPart (lam P)) ⟨P₀, Finset.mem_univ _⟩
  have hpos : 0 < fracPart (lam P_star) :=
    lt_of_lt_of_le ((fracPart_pos_iff _).mpr hP₀) (hmax P₀ (Finset.mem_univ _))
  exact ⟨P_star, hpos, fracPart_lt_one _, fun P ↦ hmax P (Finset.mem_univ _)⟩

/-- Valid branching pair contained in pattern `P`: either `i = j` with `P.count i ≥ 2` or
`i ≠ j` with `P.count i ≥ 1` and `P.count j ≥ 1`. -/
def PatternBranchPair {ι : Type*} (P : CspPattern ι) (p : ι × ι) : Prop :=
  (p.1 = p.2 ∧ 2 ≤ P.count p.1) ∨ (p.1 ≠ p.2 ∧ 1 ≤ P.count p.1 ∧ 1 ≤ P.count p.2)

/-- **Highest-Sum-of-Sizes Pair Selection (`article.tex:168`)**: any valid pattern `P` containing
at least two item copies admits a `PatternBranchPair P (i*, j*)` maximizing `w_i + w_j` with
`w_{i*} + w_{j*} ≤ W`. -/
theorem exists_max_size_pair_in_pattern {ι : Type*} [Fintype ι]
    {inst : CspInstance ι} {C : ConflictSpec ι} {P : ValidPattern inst C}
    (h2 : 2 ≤ ∑ i : ι, P.1.count i) :
    ∃ p_star : ι × ι, PatternBranchPair P.1 p_star ∧
      inst.size p_star.1 + inst.size p_star.2 ≤ inst.capacity ∧
      ∀ p : ι × ι, PatternBranchPair P.1 p →
        inst.size p.1 + inst.size p.2 ≤ inst.size p_star.1 + inst.size p_star.2 := by
  classical
  let cands : Finset (ι × ι) := Finset.univ.filter (PatternBranchPair P.1)
  have hne : cands.Nonempty := by
    by_cases hex2 : ∃ i : ι, 2 ≤ P.1.count i
    · obtain ⟨i, hi⟩ := hex2
      exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨rfl, hi⟩⟩⟩
    · push Not at hex2
      have hpos_card : 2 ≤ (Finset.univ.filter fun i : ι ↦ 0 < P.1.count i).card := by
        by_contra hlt
        have hsum_le : ∑ i : ι, P.1.count i ≤ 1 := by
          have h1 : ∀ i : ι, P.1.count i ≤ 1 := fun i ↦ Nat.lt_succ_iff.mp (hex2 i)
          have hsplit : ∑ i : ι, P.1.count i =
              ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < P.1.count i), P.1.count i := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
              split_ifs with h0 <;> [rfl; omega]
          rw [hsplit]
          exact (Finset.sum_le_sum fun i _ ↦ h1 i).trans (by simp; omega)
        omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hpos_card)
      rw [Finset.mem_filter] at hi hj
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr ⟨hij, hi.2, hj.2⟩⟩⟩
  obtain ⟨p_star, hp_mem, hmax⟩ :=
    cands.exists_max_image (fun p : ι × ι ↦ inst.size p.1 + inst.size p.2) hne
  have hpair := (Finset.mem_filter.mp hp_mem).2
  have hcap : inst.size p_star.1 + inst.size p_star.2 ≤ inst.capacity := by
    have hw := (isValidPattern_iff.mp P.2).1; rw [patternWeight_def] at hw
    rcases hpair with ⟨heq, hc⟩ | ⟨hne', hc1, hc2⟩
    · have h1 := (Nat.mul_le_mul_right (inst.size p_star.1) hc).trans
        (Finset.single_le_sum (f := fun i ↦ P.1.count i * inst.size i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p_star.1))
      rw [← heq]; omega
    · have hsub := Finset.sum_le_sum_of_subset (Finset.subset_univ {p_star.1, p_star.2})
        (f := fun i ↦ P.1.count i * inst.size i)
      rw [Finset.sum_pair hne'] at hsub
      have ha : inst.size p_star.1 ≤ P.1.count p_star.1 * inst.size p_star.1 :=
        Nat.le_mul_of_pos_left _ hc1
      have hb : inst.size p_star.2 ≤ P.1.count p_star.2 * inst.size p_star.2 :=
        Nat.le_mul_of_pos_left _ hc2
      omega
  exact ⟨p_star, hpair, hcap, fun p hp ↦
    hmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)⟩

end NonBinaryFallback

/-! ### 4. Numeric Safety False-Positive `> 640` Bound (`article.tex:262`) -/

section FalsePositiveBound

/-- Numerical constant verification (`article.tex:262`):
`(1 / 2^38 - 2.5 * 10^-12) * 2^49 > 640`. -/
theorem numeric_safety_640_constants :
    (640 : ℝ) < (1 / ((2 ^ 38 : ℕ) : ℝ) - (2.5 : ℝ) * 10 ^ (-12 : ℤ)) * ((2 ^ 49 : ℕ) : ℝ) := by
  norm_num

/-- **False-Positive Conversion Error Bound (`article.tex:262`)**: if pattern `P` is feasible under
`(π, ρ)` up to tolerance `eps'`, yet triggers `reducedCost(π^int, ρ^int, K, P) < -K / M`, the
accumulated conversion error exceeds `(1 / M - eps') * K`. -/
theorem false_positive_error_gt_bound {ι : Type*} [Fintype ι] {inst : CspInstance ι}
    {C : ConflictSpec ι} {cuts : Finset (Finset ι)} {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {eps' : ℝ} {pi : ι → ℝ} {rho : Finset ι → ℝ} {pi_int : ι → ℤ} {rho_int : Finset ι → ℤ}
    {P : ValidPattern inst C}
    (hnonviol : -eps' ≤ reducedCost inst C cuts pi rho 1 P)
    (hfp : reducedCost inst C cuts (fun i ↦ (pi_int i : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P <
      -(K : ℝ) / M) :
    (1 / (M : ℝ) - eps') * (K : ℝ) < (K : ℝ) * reducedCost inst C cuts pi rho 1 P -
      reducedCost inst C cuts (fun i ↦ (pi_int i : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have h1 : -(eps' * (K : ℝ)) ≤ (K : ℝ) * reducedCost inst C cuts pi rho 1 P := by nlinarith
  have h2 : (1 / (M : ℝ) - eps') * (K : ℝ) = (K : ℝ) / M - eps' * (K : ℝ) := by field_simp
  rw [neg_div] at hfp
  rw [h2]; linarith

/-- Specialization to paper parameters `K = 2^49`, `M = 2^38`, `eps' = 2.5e-12`: accumulated
conversion error strictly exceeds `640` (`article.tex:262`). -/
theorem false_positive_640_bound {ι : Type*} [Fintype ι] {inst : CspInstance ι}
    {C : ConflictSpec ι} {cuts : Finset (Finset ι)} {pi : ι → ℝ} {rho : Finset ι → ℝ}
    {pi_int : ι → ℤ} {rho_int : Finset ι → ℤ} {P : ValidPattern inst C}
    (hnonviol : -((2.5 : ℝ) * 10 ^ (-12 : ℤ)) ≤ reducedCost inst C cuts pi rho 1 P)
    (hfp : reducedCost inst C cuts (fun i ↦ (pi_int i : ℝ)) (fun T ↦ (rho_int T : ℝ))
      (2 ^ 49) P < -((2 ^ 49 : ℕ) : ℝ) / ((2 ^ 38 : ℕ) : ℝ)) :
    (640 : ℝ) < ((2 ^ 49 : ℕ) : ℝ) * reducedCost inst C cuts pi rho 1 P -
      reducedCost inst C cuts (fun i ↦ (pi_int i : ℝ)) (fun T ↦ (rho_int T : ℝ))
        (2 ^ 49) P := by
  have h249 : ((2 ^ 49 : ℕ) : ℝ) = (2 ^ 49 : ℝ) := by norm_num
  have hfp' : reducedCost inst C cuts (fun i ↦ (pi_int i : ℝ)) (fun T ↦ (rho_int T : ℝ))
      ((2 ^ 49 : ℕ) : ℝ) P < -((2 ^ 49 : ℕ) : ℝ) / ((2 ^ 38 : ℕ) : ℝ) := by
    simpa only [← h249] using hfp
  have hres := numeric_safety_640_constants.trans
    (false_positive_error_gt_bound (K := 2 ^ 49) (M := 2 ^ 38) (by positivity) (by positivity)
      hnonviol hfp')
  simpa only [← h249] using hres

end FalsePositiveBound

/-! ### 5. Alternative Heap Pricer Bound `B` and `z^safe` Difference (`article.tex:369`) -/

section HeapPricerBound
variable {ι : Type*} [Fintype ι]

/-- **Heap Pricer Global Bound Validity (`article.tex:369`)**: `B`, the minimum of incumbent
reduced cost `rcInc` and unprocessed label lower bounds `lbs`, is a valid lower bound on every
pattern `P`. -/
theorem heap_pricer_bound_valid {inst : CspInstance ι} {C : ConflictSpec ι}
    {cuts : Finset (Finset ι)} {pi : ι → ℝ} {rho : Finset ι → ℝ} {K : ℝ}
    (rcInc B : ℝ) (lbs : Finset ℝ) (hB_inc : B ≤ rcInc) (hB_lbs : ∀ lb ∈ lbs, B ≤ lb)
    (hcov : ∀ P : ValidPattern inst C,
      rcInc ≤ reducedCost inst C cuts pi rho K P ∨
        ∃ lb ∈ lbs, lb ≤ reducedCost inst C cuts pi rho K P) :
    ∀ P : ValidPattern inst C, B ≤ reducedCost inst C cuts pi rho K P := fun P ↦
  (hcov P).elim (fun h ↦ hB_inc.trans h) fun ⟨_, hlb, hle⟩ ↦ (hB_lbs _ hlb).trans hle

/-- **Negligible Bound Gap at `-K * 10^-13` Halt (`article.tex:369`)**: when `B` satisfies
`-K * 10^-13 ≤ B ≤ K * cMin ≤ 0`, `zSafe` computed from `B` is valid (`≤ zSafe(cMin)`) and differs
from the exact `zSafe` by at most `lmDualObj * 10^-13`. -/
theorem heap_pricer_zSafe_diff_le {inst : CspInstance ι} (cuts : Finset (Finset ι))
    {K : ℕ} (hK : 0 < K) {pi_dim : ι → ℝ} {rho_dim : Finset ι → ℝ}
    (hD0 : 0 ≤ lmDualObj inst cuts pi_dim rho_dim) {B cMin : ℝ}
    (hB_ge : -(K : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ B)
    (hB_le : B ≤ (K : ℝ) * cMin) (hc_le0 : cMin ≤ 0) :
    zSafe inst cuts pi_dim rho_dim B K ≤ zSafe inst cuts pi_dim rho_dim ((K : ℝ) * cMin) K ∧
      zSafe inst cuts pi_dim rho_dim ((K : ℝ) * cMin) K -
        zSafe inst cuts pi_dim rho_dim B K ≤
        lmDualObj inst cuts pi_dim rho_dim * (10 : ℝ) ^ (-13 : ℤ) := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set D := lmDualObj inst cuts pi_dim rho_dim
  have hc_eq : (K : ℝ) * cMin / K = cMin := by field_simp
  have hB_le_c : B / K ≤ cMin := by rw [← hc_eq]; exact div_le_div_of_nonneg_right hB_le hKr.le
  have hB_ge' : -(10 : ℝ) ^ (-13 : ℤ) ≤ B / K := by
    rw [le_div_iff₀ hKr]; linarith
  have hc_den : 1 ≤ 1 - cMin := by linarith
  have hB_den : 1 - cMin ≤ 1 - B / K := by linarith
  have hpos_c : 0 < 1 - cMin := by linarith
  have hpos_B : 0 < 1 - B / K := by linarith
  have hle : zSafe inst cuts pi_dim rho_dim B K ≤
      zSafe inst cuts pi_dim rho_dim ((K : ℝ) * cMin) K := by
    rw [zSafe_apply, zSafe_apply, hc_eq]
    exact div_le_div_of_nonneg_left hD0 hpos_c hB_den
  refine ⟨hle, ?_⟩
  rw [zSafe_apply, zSafe_apply, hc_eq, div_sub_div _ _ hpos_c.ne' hpos_B.ne',
    div_le_iff₀ (mul_pos hpos_c hpos_B)]
  have hdiff : cMin - B / K ≤ (10 : ℝ) ^ (-13 : ℤ) := by linarith
  have h1 : D * (1 - B / K) - (1 - cMin) * D = D * (cMin - B / K) := by ring
  have h2 : D * (cMin - B / K) ≤ D * (10 : ℝ) ^ (-13 : ℤ) := mul_le_mul_of_nonneg_left hdiff hD0
  have h3 : 1 ≤ (1 - cMin) * (1 - B / K) := by nlinarith
  have h4 : 0 ≤ D * (10 : ℝ) ^ (-13 : ℤ) := mul_nonneg hD0 (by positivity)
  calc D * (1 - B / K) - (1 - cMin) * D
      = D * (cMin - B / K) := h1
    _ ≤ D * (10 : ℝ) ^ (-13 : ℤ) := h2
    _ = (D * (10 : ℝ) ^ (-13 : ℤ)) * 1 := (mul_one _).symm
    _ ≤ (D * (10 : ℝ) ^ (-13 : ℤ)) * ((1 - cMin) * (1 - B / K)) :=
        mul_le_mul_of_nonneg_left h3 h4

end HeapPricerBound

/-! ### 6. Binary Pricing Threshold & Safety (`article.tex:181-185, 476`) -/

section BinaryPricing

/-- **Binary Pricing Threshold (`article.tex:476`)**: enabling condition
`|I| < (5 / 6) * ∑ d'_i` implies some item has grouped demand `≥ 2`. -/
theorem binary_pricing_threshold_implies_nonbinary {ι : Type*} [Fintype ι] (d' : ι → ℕ)
    (hthr : (Fintype.card ι : ℝ) < (5 / 6 : ℝ) * ∑ i : ι, (d' i : ℝ)) :
    ∃ i : ι, 2 ≤ d' i := by
  by_contra hle1; push Not at hle1
  have hsum : (∑ i : ι, (d' i : ℝ)) ≤ Fintype.card ι := by
    calc (∑ i : ι, (d' i : ℝ)) ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by exact_mod_cast Nat.lt_succ_iff.mp (hle1 i)
      _ = Fintype.card ι := by simp
  have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  linarith

/-- Binary valid pattern subtype (`∀ i, P.1.count i ≤ 1`). -/
@[expose] def BinaryValidPattern {ι : Type*} [Fintype ι] (inst : CspInstance ι)
    (C : ConflictSpec ι) : Type _ :=
  {P : ValidPattern inst C // ∀ i : ι, P.1.count i ≤ 1}

/-- Scoped `Fintype` instance on `BinaryValidPattern inst C`. -/
noncomputable scoped instance instFintypeBinaryValidPattern {ι : Type*} [Fintype ι]
    (inst : CspInstance ι) (C : ConflictSpec ι) : Fintype (BinaryValidPattern inst C) := by
  classical exact Subtype.fintype _

/-- **Binary Pricing Embedding & Dual Restriction (`article.tex:181-185, 476`)**: every full CSP
dual-feasible `(π, ρ)` satisfies the dual constraints of binary pricing; primal feasibility under
binary patterns lifts to full CSP primal feasibility, so binary pricing alone can overestimate the
LP lower bound (requiring Lines 4–5 of `alg::framework` to re-solve without binary pricing). -/
theorem binary_pricing_dual_sound {ι : Type*} [Fintype ι] {inst : CspInstance ι}
    {C : ConflictSpec ι} {cuts : Finset (Finset ι)} {pi : ι → ℝ} {rho : Finset ι → ℝ}
    (hD : IsLmDualFeasible inst C cuts pi rho) (P : BinaryValidPattern inst C) :
    (∑ i : ι, (P.1.1.count i : ℝ) * pi i) +
      (∑ T ∈ cuts, if sriPatterns T P.1.1 then rho T else 0) ≤ 1 := by
  rw [isLmDualFeasible_def] at hD
  exact hD.2.2 P.1

/-- Witness showing binary pricing alone can strictly overestimate the CSP LP lower bound
(`article.tex:183-185, 476`): for `W = 2, w_0 = 1, d_0 = 2`, binary LM minimum is `2` while full
CSP LM minimum is `1`. -/
theorem binary_pricing_can_overestimate_lp :
    ∃ (inst : CspInstance (Fin 1)) (lamFull : ValidPattern inst (ConflictSpec.empty (Fin 1)) → ℝ),
      IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 1)) ∅ lamFull ∧
      lmPrimalObj lamFull = 1 ∧
      ∀ lamBin : BinaryValidPattern inst (ConflictSpec.empty (Fin 1)) → ℝ,
        (∀ P, 0 ≤ lamBin P) →
        (∀ i, (inst.demand i : ℝ) ≤ ∑ P, (P.1.1.count i : ℝ) * lamBin P) →
        2 ≤ ∑ P, lamBin P := by
  classical
  let inst : CspInstance (Fin 1) := ⟨2, fun _ ↦ 1, fun _ ↦ 2, by decide, fun _ ↦ by decide,
    fun _ ↦ by decide⟩
  let P2 : ValidPattern inst (ConflictSpec.empty (Fin 1)) := ⟨⟨fun _ ↦ 2⟩, isValidPattern_iff.mpr
    ⟨by simp [inst], fun _ ↦ by simp [inst],
      fun a b h ↦ absurd (Subsingleton.elim a b) h,
      fun _ h ↦ by simp at h⟩⟩
  let lamFull : ValidPattern inst (ConflictSpec.empty (Fin 1)) → ℝ :=
    fun P ↦ if P = P2 then 1 else 0
  refine ⟨inst, lamFull, (isLmPrimalFeasible_def ..).mpr ⟨fun P ↦ by dsimp [lamFull]; split_ifs <;>
    norm_num, fun i ↦ ?_, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩, ?_, fun lamBin hnn hcov ↦ ?_⟩
  · have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hsum : ∑ P : ValidPattern inst (ConflictSpec.empty (Fin 1)),
        (P.1.count 0 : ℝ) * lamFull P = (P2.1.count 0 : ℝ) * lamFull P2 :=
      Finset.sum_eq_single P2 (fun P _ hP ↦ by simp [lamFull, hP])
        (fun h ↦ absurd (Finset.mem_univ P2) h)
    rw [hsum]; dsimp only [lamFull]; split_ifs with h
    · simp [inst, P2]
    · exact absurd rfl h
  · rw [lmPrimalObj_def]
    have hsum : ∑ P : ValidPattern inst (ConflictSpec.empty (Fin 1)), lamFull P = lamFull P2 :=
      Finset.sum_eq_single P2 (fun P _ hP ↦ by simp [lamFull, hP])
        (fun h ↦ absurd (Finset.mem_univ P2) h)
    rw [hsum]; dsimp only [lamFull]; split_ifs with h
    · rfl
    · exact absurd rfl h
  · have h0 := hcov 0
    have hle : ∑ P : BinaryValidPattern inst (ConflictSpec.empty (Fin 1)),
        (P.1.1.count 0 : ℝ) * lamBin P ≤ ∑ P, lamBin P :=
      Finset.sum_le_sum fun P _ ↦ by
        have h1 : (P.1.1.count 0 : ℝ) ≤ 1 := by exact_mod_cast P.2 0
        exact (mul_le_mul_of_nonneg_right h1 (hnn P)).trans_eq (one_mul _)
    simp only [inst] at h0; norm_num at h0; linarith

end BinaryPricing

/-! ### 7. Algorithm 1 (`alg::framework`, `article.tex:175-208`) -/

section AlgorithmFramework
variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- State maintained during `alg::framework` (`article.tex:175-208`): incumbent solution, its value,
and DFS pruning node count. -/
@[ext] structure FrameworkState (τ : Type*) where
  /-- Current best feasible solution `λ^inc`. -/ incSol : Finset (Finset τ)
  /-- Incumbent objective `z(λ^inc)`. -/ incObj : ℕ

/-- A node/subtree pruning predicate is valid at `(w, W, p, T, inc)` if `z^safe` (or integer
infeasibility) excludes all improving grouped-feasible solutions across `T.leaves p`. -/
def ValidSafePruner (w : τ → ℕ) (W : ℕ) (prune : AncPath τ → ℕ → Bool) : Prop :=
  ∀ p inc, prune p inc = true → ∀ sol : Finset (Finset τ),
    IsGrpNodeFeasible w W (p.node w) sol → inc ≤ solObj sol

/-- At a non-conflicting branching pair `(i, j)`, `IsGrpNodeFeasible` at `branchLeft` implies
`IsGrpNodeFeasible` at the parent node. -/
lemma isGrpNodeFeasible_parent_of_branchLeft {w : τ → ℕ} {W : ℕ} {p : AncPath τ}
    (hp : p.Valid w W) {i j : Finset τ} (hi : i ∈ (p.node w).active)
    (hj : j ∈ (p.node w).active) (hij : i ≠ j)
    (hnocon : ¬ (p.node w).grpConflicts.HasConflict (superWeight w i) (superWeight w j))
    {sol : Finset (Finset τ)} (hsol : IsGrpNodeFeasible w W (branchLeft w (p.node w) i j) sol) :
    IsGrpNodeFeasible w W (p.node w) sol := by
  have hact := AncPath.valid_active_partition hp
  rw [isActivePartition_iff] at hact
  have hwij : superWeight w (i ∪ j) = superWeight w i + superWeight w j :=
    superWeight_union_disjoint w (hact.2.1 i hi j hj hij)
  have hmemL : ∀ {X : Finset τ}, X ∈ (p.node w).active → X ≠ i → X ≠ j →
      X ∈ (branchLeft w (p.node w) i j).active := fun {X} hX hXi hXj ↦ by
    rw [branchLeft_active]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hXj, Finset.mem_erase.mpr ⟨hXi, hX⟩⟩)
  have hneqU : ∀ {X : Finset τ}, X ∈ (p.node w).active → X ≠ i → X ≠ j → X ≠ i ∪ j :=
    fun {X} hX hXi _ hEq ↦ by
      obtain ⟨x, hx⟩ := hact.1 i hi
      have hxX : x ∈ X := hEq ▸ Finset.mem_union_left j hx
      exact Finset.disjoint_left.mp (hact.2.1 X hX i hi hXi) hxX hx
  rw [isGrpNodeFeasible_iff, respectsMerges_iff, respectsGrpConflicts_iff] at hsol ⊢
  refine ⟨hsol.1, fun S hS ↦ ?_, fun P hP A hA B hB hAB hAP hBP hcon ↦ ?_⟩
  · by_cases hSi : S = i
    · obtain ⟨P, hP, hU⟩ :=
        hsol.2.1 (i ∪ j) (by rw [branchLeft_active]; exact Finset.mem_insert_self _ _)
      rw [hSi]; exact ⟨P, hP, Finset.subset_union_left.trans hU⟩
    · by_cases hSj : S = j
      · obtain ⟨P, hP, hU⟩ :=
          hsol.2.1 (i ∪ j) (by rw [branchLeft_active]; exact Finset.mem_insert_self _ _)
        rw [hSj]; exact ⟨P, hP, Finset.subset_union_right.trans hU⟩
      · exact hsol.2.1 S (hmemL hS hSi hSj)
  · have hdisjSol := (isActivePartition_iff.mp (isBaseFeasible_iff.mp hsol.1).1).2.1
    have hsubU : ∀ {X}, X ∈ (p.node w).active → X = i ∨ X = j →
        ∀ {Q}, Q ∈ sol → X ⊆ Q → i ∪ j ⊆ Q := fun {X} hX hXij {Q} hQ hXQ ↦ by
      obtain ⟨PU, hPU, hU⟩ :=
        hsol.2.1 (i ∪ j) (by rw [branchLeft_active]; exact Finset.mem_insert_self _ _)
      obtain ⟨x, hx⟩ := hact.1 X hX
      have hXU : X ⊆ i ∪ j :=
        hXij.elim (· ▸ Finset.subset_union_left) (· ▸ Finset.subset_union_right)
      have hPQ : PU = Q := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisjSol PU hPU Q hQ hne) (hU (hXU hx)) (hXQ hx)
      exact hPQ ▸ hU
    by_cases hAij : A = i ∨ A = j <;> by_cases hBij : B = i ∨ B = j
    · rcases hAij with rfl | rfl <;> rcases hBij with rfl | rfl
      · exact (hAB rfl).elim
      · exact hnocon hcon
      · exact hnocon (ConflictSpec.hasConflict_symm hcon)
      · exact (hAB rfl).elim
    · have hBni : B ≠ i := fun h ↦ hBij (.inl h)
      have hBnj : B ≠ j := fun h ↦ hBij (.inr h)
      refine hsol.2.2 P hP (i ∪ j)
        (by rw [branchLeft_active]; exact Finset.mem_insert_self _ _)
        B (hmemL hB hBni hBnj) (hneqU hB hBni hBnj).symm (hsubU hA hAij hP hAP) hBP ?_
      rw [branchLeft_grpConflicts, groupedBranchLeft_hasConflict_iff, hwij]
      rcases hAij with rfl | rfl
      · exact .inr (.inl ⟨rfl, .inl hcon⟩)
      · exact .inr (.inl ⟨rfl, .inr hcon⟩)
    · have hAni : A ≠ i := fun h ↦ hAij (.inl h)
      have hAnj : A ≠ j := fun h ↦ hAij (.inr h)
      refine hsol.2.2 P hP A (hmemL hA hAni hAnj)
        (i ∪ j) (by rw [branchLeft_active]; exact Finset.mem_insert_self _ _)
        (hneqU hA hAni hAnj) hAP (hsubU hB hBij hP hBP) ?_
      rw [branchLeft_grpConflicts, groupedBranchLeft_hasConflict_iff, hwij]
      rcases hBij with rfl | rfl
      · exact .inr (.inr ⟨rfl, .inl (ConflictSpec.hasConflict_symm hcon)⟩)
      · exact .inr (.inr ⟨rfl, .inr (ConflictSpec.hasConflict_symm hcon)⟩)
    · have hAni : A ≠ i := fun h ↦ hAij (.inl h)
      have hAnj : A ≠ j := fun h ↦ hAij (.inr h)
      have hBni : B ≠ i := fun h ↦ hBij (.inl h)
      have hBnj : B ≠ j := fun h ↦ hBij (.inr h)
      refine hsol.2.2 P hP A (hmemL hA hAni hAnj) B (hmemL hB hBni hBnj) hAB hAP hBP ?_
      rw [branchLeft_grpConflicts, groupedBranchLeft_hasConflict_iff]
      exact .inl hcon

/-- At any right branch, `IsGrpNodeFeasible` at the child implies `IsGrpNodeFeasible` at the
parent. -/
lemma isGrpNodeFeasible_parent_of_branchRight {w : τ → ℕ} {W : ℕ} {n : BBNodeState τ}
    {i j : Finset τ} {sol : Finset (Finset τ)}
    (hsol : IsGrpNodeFeasible w W (branchRight w n i j) sol) :
    IsGrpNodeFeasible w W n sol := by
  rw [isGrpNodeFeasible_iff, respectsMerges_iff, respectsGrpConflicts_iff] at hsol ⊢
  refine ⟨hsol.1, by simpa [branchRight_active] using hsol.2.1,
    fun P hP A hA B hB hAB hAP hBP hcon ↦ ?_⟩
  refine hsol.2.2 P hP A (branchRight_active.symm ▸ hA) B (branchRight_active.symm ▸ hB)
    hAB hAP hBP ?_
  rw [branchRight_grpConflicts, groupedBranchRight_hasConflict_iff]
  exact .inl hcon

/-- Valid incumbent invariant for `alg::framework`. -/
def ValidIncumbent (w : τ → ℕ) (W : ℕ) (st : FrameworkState τ) : Prop :=
  IsBaseFeasible w W st.incSol ∧ st.incObj = solObj st.incSol

/-- Valid primal heuristic updater (`alg::framework` Line 6): preserves feasibility and never
increases incumbent objective. -/
def ValidHeuristic (w : τ → ℕ) (W : ℕ)
    (heur : AncPath τ → FrameworkState τ → FrameworkState τ) : Prop :=
  ∀ p st, ValidIncumbent w W st →
    ValidIncumbent w W (heur p st) ∧ (heur p st).incObj ≤ st.incObj

/-- Leaf optimality condition (`alg::framework`): whenever exploration stops at an unpruned
leaf node `l ∈ T.leaves p`, the node heuristic/LP-integrality check certifies `incObj ≤ solObj sol`
for every `l`-feasible solution `sol`. -/
def TreeLeafOptimal (w : τ → ℕ) (W : ℕ)
    (heur : AncPath τ → FrameworkState τ → FrameworkState τ)
    (prune : AncPath τ → ℕ → Bool) (p : AncPath τ) (T : BBTree τ) : Prop :=
  ∀ l ∈ T.leaves p, ∀ st, ValidIncumbent w W st → prune l st.incObj = false →
    prune l (heur l st).incObj = false →
    ∀ sol, IsGrpNodeFeasible w W (l.node w) sol → (heur l st).incObj ≤ solObj sol

/-- Non-conflicting branching tree invariant: at each branch `v(i, j)` (chosen with `δ_{ij} > 0`),
`i` and `j` do not already conflict in `grpConflicts`. -/
def NoConflictBranchTree (w : τ → ℕ) : AncPath τ → BBTree τ → Prop
  | _, .leaf => True
  | p, .branch i j L R =>
      ¬ (p.node w).grpConflicts.HasConflict (superWeight w i) (superWeight w j) ∧
      NoConflictBranchTree w (.step p i j .left) L ∧
      NoConflictBranchTree w (.step p i j .right) R

lemma isGrpNodeFeasible_parent_of_leaf {w : τ → ℕ} {W : ℕ} :
    ∀ {p : AncPath τ} {T : BBTree τ}, p.Valid w W → T.Valid w W p → NoConflictBranchTree w p T →
      ∀ {l : AncPath τ}, l ∈ T.leaves p → ∀ {sol : Finset (Finset τ)},
      IsGrpNodeFeasible w W (l.node w) sol → IsGrpNodeFeasible w W (p.node w) sol
  | _, .leaf, _, _, _, _, hl, _, hsol => by
      simp only [BBTree.leaves_leaf, List.mem_singleton] at hl; exact hl ▸ hsol
  | p, .branch i j L R, hp, hT, hnc, l, hl, sol, hsol => by
      rw [BBTree.valid_branch] at hT
      rcases hT with ⟨hi, hj, hij, hwij, hL, hR⟩
      dsimp only [NoConflictBranchTree] at hnc
      rcases hnc with ⟨hnc0, hncL, hncR⟩
      simp only [BBTree.leaves_branch, List.mem_append] at hl
      rcases hl with hlL | hlR
      · have hpL : (AncPath.step p i j .left).Valid w W :=
          AncPath.valid_step.mpr ⟨hp, hi, hj, hij, fun _ ↦ hwij⟩
        have hchild := isGrpNodeFeasible_parent_of_leaf hpL hL hncL hlL hsol
        rw [AncPath.node_left] at hchild
        exact isGrpNodeFeasible_parent_of_branchLeft hp hi hj hij hnc0 hchild
      · have hpR : (AncPath.step p i j .right).Valid w W :=
          AncPath.valid_step.mpr ⟨hp, hi, hj, hij, fun h ↦ by cases h⟩
        have hchild := isGrpNodeFeasible_parent_of_leaf hpR hR hncR hlR hsol
        rw [AncPath.node_right] at hchild
        exact isGrpNodeFeasible_parent_of_branchRight hchild

/-- Left-first Branch-Cut-and-Price DFS traversal of `alg::framework` (`article.tex:190-206`). -/
def frameworkDFS (w : τ → ℕ) (W : ℕ)
    (heur : AncPath τ → FrameworkState τ → FrameworkState τ)
    (prune : AncPath τ → ℕ → Bool) (p : AncPath τ) (T : BBTree τ)
    (st : FrameworkState τ) : FrameworkState τ :=
  if prune p st.incObj then st
  else
    let st1 := heur p st
    if prune p st1.incObj then st1
    else
      match T with
      | .leaf => st1
      | .branch i j L R =>
          let st2 := frameworkDFS w W heur prune (.step p i j .left) L st1
          frameworkDFS w W heur prune (.step p i j .right) R st2

lemma frameworkDFS_valid_and_le {w : τ → ℕ} {W : ℕ}
    {heur : AncPath τ → FrameworkState τ → FrameworkState τ}
    {prune : AncPath τ → ℕ → Bool} (hheur : ValidHeuristic w W heur) :
    ∀ (T : BBTree τ) (p : AncPath τ) (st : FrameworkState τ),
      ValidIncumbent w W st →
      ValidIncumbent w W (frameworkDFS w W heur prune p T st) ∧
        (frameworkDFS w W heur prune p T st).incObj ≤ st.incObj
  | T, p, st, hst => by
      unfold frameworkDFS
      by_cases h1 : prune p st.incObj = true
      · simp only [h1, ↓reduceIte]; exact ⟨hst, le_rfl⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : prune p (heur p st).incObj = true
        · simp only [h2, ↓reduceIte]; exact hheur p st hst
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          cases T with
          | leaf => exact hheur p st hst
          | branch i j L R =>
              obtain ⟨hst1, hle1⟩ := hheur p st hst
              obtain ⟨hst2, hle2⟩ :=
                frameworkDFS_valid_and_le hheur L (.step p i j .left) _ hst1
              obtain ⟨hst3, hle3⟩ :=
                frameworkDFS_valid_and_le hheur R (.step p i j .right) _ hst2
              exact ⟨hst3, hle3.trans (hle2.trans hle1)⟩

theorem frameworkDFS_sound {w : τ → ℕ} {W : ℕ}
    {heur : AncPath τ → FrameworkState τ → FrameworkState τ}
    {prune : AncPath τ → ℕ → Bool}
    (hheur : ValidHeuristic w W heur) (hprune : ValidSafePruner w W prune) :
    ∀ (T : BBTree τ) (p : AncPath τ), p.Valid w W → T.Valid w W p → NoConflictBranchTree w p T →
      TreeLeafOptimal w W heur prune p T →
      ∀ (st : FrameworkState τ), ValidIncumbent w W st →
      ∀ l ∈ T.leaves p, ∀ sol : Finset (Finset τ),
      IsGrpNodeFeasible w W (l.node w) sol →
      (frameworkDFS w W heur prune p T st).incObj ≤ solObj sol
  | T, p, hp, hT, hnc, hleaf, st, hst, l, hl, sol, hsol => by
      have hsolP := isGrpNodeFeasible_parent_of_leaf hp hT hnc hl hsol
      unfold frameworkDFS
      by_cases h1 : prune p st.incObj = true
      · simp only [h1, ↓reduceIte]; exact hprune p st.incObj h1 sol hsolP
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : prune p (heur p st).incObj = true
        · simp only [h2, ↓reduceIte]; exact hprune p (heur p st).incObj h2 sol hsolP
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          cases T with
          | leaf =>
              have hlp : l = p := by simpa [BBTree.leaves_leaf] using hl
              subst hlp
              exact hleaf _ hl st hst (Bool.eq_false_iff.mpr h1) (Bool.eq_false_iff.mpr h2) sol
                hsol
          | branch i j L R =>
              rw [BBTree.valid_branch] at hT
              rcases hT with ⟨hi, hj, hij, hwij, hL, hR⟩
              dsimp only [NoConflictBranchTree] at hnc
              rcases hnc with ⟨_, hncL, hncR⟩
              obtain ⟨hst1, _⟩ := hheur p st hst
              simp only [BBTree.leaves_branch, List.mem_append] at hl
              rcases hl with hlL | hlR
              · have hpL : (AncPath.step p i j .left).Valid w W :=
                  AncPath.valid_step.mpr ⟨hp, hi, hj, hij, fun _ ↦ hwij⟩
                have hleafL : TreeLeafOptimal w W heur prune (.step p i j .left) L :=
                  fun x hx ↦ hleaf x (by rw [BBTree.leaves_branch, List.mem_append]; exact .inl hx)
                have hLbd := frameworkDFS_sound hheur hprune L (.step p i j .left)
                  hpL hL hncL hleafL (heur p st) hst1 l hlL sol hsol
                have hst2 :=
                  (frameworkDFS_valid_and_le hheur (prune := prune) L (.step p i j .left)
                    (heur p st) hst1).1
                have hle :=
                  (frameworkDFS_valid_and_le hheur (prune := prune) R (.step p i j .right)
                    _ hst2).2
                exact hle.trans hLbd
              · have hpR : (AncPath.step p i j .right).Valid w W :=
                  AncPath.valid_step.mpr ⟨hp, hi, hj, hij, fun h ↦ by cases h⟩
                have hleafR : TreeLeafOptimal w W heur prune (.step p i j .right) R :=
                  fun x hx ↦ hleaf x (by rw [BBTree.leaves_branch, List.mem_append]; exact .inr hx)
                have hst2 :=
                  (frameworkDFS_valid_and_le hheur (prune := prune) L (.step p i j .left)
                    _ hst1).1
                exact frameworkDFS_sound hheur hprune R (.step p i j .right) hpR hR hncR hleafR
                  _ hst2 l hlR sol hsol

/-- **Algorithm 1 (`alg::framework`) Global Optimality (`article.tex:175-208`)**: combining initial
feasible incumbent, root CRG optimality without dual inequalities/binary pricing, conflict
propagation soundness, safe pruning (`z^safe`), and left-first DFS exploration guarantees global
CSP optimality of the returned incumbent solution. -/
theorem framework_optimality {w : τ → ℕ} {W : ℕ}
    {heur : AncPath τ → FrameworkState τ → FrameworkState τ}
    {prune : AncPath τ → ℕ → Bool} (hheur : ValidHeuristic w W heur)
    (hprune : ValidSafePruner w W prune)
    (T : BBTree τ) (hT : T.Valid w W .root) (hnc : NoConflictBranchTree w .root T)
    (hleaf : TreeLeafOptimal w W heur prune .root T)
    (stInit : FrameworkState τ) (hst : ValidIncumbent w W stInit) :
    let stFinal := frameworkDFS w W heur prune .root T stInit
    ValidIncumbent w W stFinal ∧ stFinal.incObj ≤ stInit.incObj ∧
      ∀ sol : Finset (Finset τ), IsBaseFeasible w W sol →
        solObj stFinal.incSol ≤ solObj sol := by
  intro stFinal
  obtain ⟨hstF, hleF⟩ := frameworkDFS_valid_and_le hheur T .root stInit hst
  refine ⟨hstF, hleF, fun sol hsol ↦ ?_⟩
  obtain ⟨l, hl, sol', _, _, hobjEq, hgrp'⟩ := (conflict_propagation_soundness T hT).2 sol hsol
  have hle := frameworkDFS_sound hheur hprune T .root (AncPath.valid_root.mpr trivial) hT hnc hleaf
    stInit hst l hl sol' hgrp'
  rw [← hstF.2]
  exact hle.trans hobjEq.le

/-- Root CRG phase (`alg::framework` Lines 3–5, `article.tex:181-185`): dual inequalities `(17)`
and binary pricing are safe dual warm-starts that are disabled before re-solving the root node,
certifying full Master LP optimality. -/
theorem root_phase_disables_dual_ineqs_and_binary_pricing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CspInstance ι} {C : ConflictSpec ι} {cuts₀ : Finset (Finset ι)}
    (hsub : cuts₀ ⊆ sriTriples inst) {lam : ValidPattern inst C → ℝ} {pi : ι → ℝ}
    {rho : Finset ι → ℝ} (hP : IsLmPrimalFeasible inst C cuts₀ lam) (hpi : ∀ i, 0 ≤ pi i)
    (hrho : ∀ T ∈ cuts₀, rho T ≤ 0) (hgap : lmPrimalObj lam = lmDualObj inst cuts₀ pi rho)
    (hrc : ∀ P : ValidPattern inst C, 0 ≤ reducedCost inst C cuts₀ pi rho 1 P)
    (hcuts : ∀ T ∈ sriTriples inst,
      ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then lam P else 0) ≤ 1)
    (Pbin : BinaryValidPattern inst C) :
    let rhoFull : Finset ι → ℝ := fun T ↦ if T ∈ cuts₀ then rho T else 0
    IsLmPrimalFeasible inst C (sriTriples inst) lam ∧
      IsLmDualFeasible inst C (sriTriples inst) pi rhoFull ∧
      (∀ lam', IsLmPrimalFeasible inst C (sriTriples inst) lam' →
        lmPrimalObj lam ≤ lmPrimalObj lam') ∧
      (∑ i : ι, (Pbin.1.1.count i : ℝ) * pi i) +
        (∑ T ∈ sriTriples inst, if sriPatterns T Pbin.1.1 then rhoFull T else 0) ≤ 1 := by
  classical
  intro rhoFull
  obtain ⟨hPF, hDF, _, hopt, _⟩ :=
    crg_optimality_certificate hsub hP hpi hrho hgap hrc hcuts
  exact ⟨hPF, hDF, hopt, binary_pricing_dual_sound hDF Pbin⟩

/-- Splay branch-removal step (`alg::framework` Lines 9–10, `article.tex:197-198`): when a valid
packing of size `≤ target` cannot be improved at the current node, `splayKeep` preserves
completeness along kept right branches and the reduced left path. -/
theorem splay_prune_step_sound (W target : ℕ) (d₀ : ℕ → ℤ) (prefixPath path : List SplayStep)
    (curr : ℕ × ℕ)
    (hcons : IsDemandConsistent d₀
      (prefixPath ++ maximalLSuffix path ++ [⟨curr.1, curr.2, .L, true⟩]))
    {P : List (Multiset ℕ)} (hP : ValidPacking W (demandsAfter d₀ prefixPath) P)
    (hlen : P.length ≤ target) :
    let keep := splayKeep d₀ prefixPath (maximalLSuffix path) curr
    (∃ (k : ℕ) (_ : k < keep.length) (P' : List (Multiset ℕ)),
      ValidPacking W (demandsAfter (demandsAfter d₀ prefixPath) (keep.take k)) P' ∧
      P'.length = P.length ∧ P'.length ≤ target ∧ NoPairInBins keep[k].u keep[k].v P') ∨
    (∃ P' : List (Multiset ℕ),
      ValidPacking W (demandsAfter (demandsAfter d₀ prefixPath) keep) P' ∧
      P'.length = P.length ∧ P'.length ≤ target) :=
  splayKeep_completeness W target d₀ prefixPath path curr hcons hP hlen

end AlgorithmFramework

/-! ### 8. Appendix D Benchmark Construction (`app::benchmark`, `article.tex:948-952`) -/

section BenchmarkAppD

/-- Item index set after `k` triple-splitting iterations starting from `l` base triples:
`(t, j, path)` with `t : Fin l`, `j : Fin 3`, and `path : Fin k → Fin 3`. -/
@[ext] structure BenchIdx (l k : ℕ) where
  /-- Base triple index and position `(t, j)`. -/ root : Fin l × Fin 3
  /-- Branch selection sequence across `k` splitting steps. -/ path : Fin k → Fin 3

/-- Equivalence between `BenchIdx l k` and `(Fin l × Fin 3) × (Fin k → Fin 3)`. -/
@[expose] def benchIdxEquiv (l k : ℕ) :
    BenchIdx l k ≃ (Fin l × Fin 3) × (Fin k → Fin 3) where
  toFun x := (x.root, x.path)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scoped decidable equality on `BenchIdx l k`. -/
scoped instance instDecidableEqBenchIdx (l k : ℕ) : DecidableEq (BenchIdx l k) := fun a b ↦
  decidable_of_iff (a.root = b.root ∧ ∀ i : Fin k, a.path i = b.path i)
    ⟨fun ⟨h1, h2⟩ ↦ BenchIdx.ext h1 (funext h2), fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩⟩

/-- Scoped `Fintype` instance on `BenchIdx l k`. -/
scoped instance instFintypeBenchIdx (l k : ℕ) : Fintype (BenchIdx l k) :=
  Fintype.ofEquiv _ (benchIdxEquiv l k).symm

/-- Exact item count formula `n = 3 * l * 3^k` (`article.tex:948`). -/
theorem benchIdx_card (l k : ℕ) : Fintype.card (BenchIdx l k) = 3 * l * 3 ^ k := by
  rw [Fintype.card_congr (benchIdxEquiv l k), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  ring

private def finInit {n : ℕ} (f : Fin (n + 1) → Fin 3) : Fin n → Fin 3 :=
  fun i ↦ f ⟨i.1, Nat.lt_succ_of_lt i.2⟩

private def finSnoc {n : ℕ} (f : Fin n → Fin 3) (c : Fin 3) : Fin (n + 1) → Fin 3 :=
  fun i ↦ if h : i.1 < n then f ⟨i.1, h⟩ else c

private lemma finInit_finSnoc {n : ℕ} (f : Fin n → Fin 3) (c : Fin 3) :
    finInit (finSnoc f c) = f := by
  ext ⟨i, hi⟩; simp [finInit, finSnoc, hi]

private lemma finSnoc_last {n : ℕ} (f : Fin n → Fin 3) (c : Fin 3) :
    finSnoc f c ⟨n, Nat.lt_succ_self n⟩ = c := by
  simp [finSnoc]

private lemma finSnoc_inj {n : ℕ} {f₁ f₂ : Fin n → Fin 3} {c₁ c₂ : Fin 3}
    (h : finSnoc f₁ c₁ = finSnoc f₂ c₂) : f₁ = f₂ ∧ c₁ = c₂ := by
  refine ⟨?_, ?_⟩
  · have := congrArg finInit h; simpa [finInit_finSnoc] using this
  · have := congrFun h ⟨n, Nat.lt_succ_self n⟩; simpa [finSnoc_last] using this

/-- Benchmark generator specification (`article.tex:948-950`) across `k` triple-splitting stages:
base triples `w0 t` sum to `capacity`, and each item `u` at stage `r < k` spawns two siblings
`wChild r hr u 0` and `wChild r hr u 1` completing a triple of total weight `capacity`. -/
structure BenchGen (l k : ℕ) where
  /-- Bin capacity `W`. -/ capacity : ℕ
  /-- Base triple item sizes (`r = 0`). -/ w0 : Fin l → Fin 3 → ℕ
  /-- Sibling pair sizes spawned at stage `r < k`. -/
  wChild : (r : ℕ) → r < k → BenchIdx l r → Fin 2 → ℕ
  w0_pos : ∀ t j, 0 < w0 t j
  w0_sum : ∀ t, (∑ j : Fin 3, w0 t j) = capacity
  wChild_pos : ∀ r hr u c, 0 < wChild r hr u c

/-- Size of an item `x : BenchIdx l r` (`r ≤ k`) in `BenchGen l k`. -/
def BenchGen.weight {l k : ℕ} (g : BenchGen l k) : ∀ {r : ℕ}, r ≤ k → BenchIdx l r → ℕ
  | 0, _, x => g.w0 x.root.1 x.root.2
  | r + 1, hr, x =>
      let c := x.path ⟨r, Nat.lt_succ_self r⟩
      let u : BenchIdx l r := ⟨x.root, finInit x.path⟩
      if c = 0 then g.weight (Nat.le_of_succ_le hr) u
      else if c = 1 then g.wChild r hr u 0
      else g.wChild r hr u 1

/-- Normalized benchmark generator where `wChild` sums with parent `g.weight u` to `capacity`. -/
structure ValidBenchGen (l k : ℕ) extends BenchGen l k where
  child_full : ∀ (r : ℕ) (hr : r < k) (u : BenchIdx l r),
    toBenchGen.weight (Nat.le_of_succ_le hr) u +
      wChild r hr u 0 + wChild r hr u 1 = capacity

lemma ValidBenchGen.weight_pos {l k : ℕ} (g : ValidBenchGen l k) :
    ∀ {r : ℕ} (hr : r ≤ k) (x : BenchIdx l r), 0 < g.toBenchGen.weight hr x
  | 0, _, _ => g.w0_pos _ _
  | r + 1, hr, x => by
      dsimp [BenchGen.weight]
      have hpos := g.weight_pos (Nat.le_of_succ_le hr) ⟨x.root, finInit x.path⟩
      have hc0 := g.wChild_pos r hr ⟨x.root, finInit x.path⟩ 0
      have hc1 := g.wChild_pos r hr ⟨x.root, finInit x.path⟩ 1
      split_ifs <;> assumption

/-- Extend an item `u : BenchIdx l r` (`r ≤ s`) to stage `s` by padding coordinates `≥ r`
with `0`. -/
def benchExtend {l r s : ℕ} (_hrs : r ≤ s) (x : BenchIdx l r) : BenchIdx l s :=
  ⟨x.root, fun i ↦ if hi : i.1 < r then x.path ⟨i.1, hi⟩ else 0⟩

lemma benchExtend_rfl {l r : ℕ} (x : BenchIdx l r) : benchExtend le_rfl x = x := by
  refine BenchIdx.ext rfl (funext fun i ↦ ?_); simp [benchExtend]

lemma benchExtend_trans {l r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (x : BenchIdx l r) :
    benchExtend (hrs.trans hst) x = benchExtend hst (benchExtend hrs x) := by
  refine BenchIdx.ext rfl (funext fun i ↦ ?_)
  dsimp [benchExtend]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

lemma benchExtend_inj {l r s : ℕ} (hrs : r ≤ s) :
    Function.Injective (benchExtend hrs (l := l)) := by
  intro a b h
  have hroot : (benchExtend hrs a).root = (benchExtend hrs b).root := congrArg BenchIdx.root h
  refine BenchIdx.ext hroot (funext fun i ↦ ?_)
  have hi := congrFun (congrArg BenchIdx.path h) ⟨i.1, i.2.trans_le hrs⟩
  simpa [benchExtend, i.2] using hi

lemma BenchGen.weight_extend {l k : ℕ} (g : BenchGen l k) {r s : ℕ} (hrs : r ≤ s) (hsk : s ≤ k)
    (x : BenchIdx l r) : g.weight hsk (benchExtend hrs x) = g.weight (hrs.trans hsk) x := by
  induction s with
  | zero =>
      have hr0 : r = 0 := by omega
      subst hr0; rfl
  | succ s ih =>
      by_cases hrs' : r = s + 1
      · subst hrs'; simp [benchExtend_rfl]
      · have hle : r ≤ s := Nat.lt_succ_iff.mp (lt_of_le_of_ne hrs hrs')
        have hlt : ¬ s < r := by omega
        have hinit : (⟨(benchExtend hrs x).root, finInit (benchExtend hrs x).path⟩ :
            BenchIdx l s) = benchExtend hle x :=
          BenchIdx.ext rfl (funext fun _ ↦ rfl)
        have hc0 : (benchExtend hrs x).path ⟨s, Nat.lt_succ_self s⟩ = 0 := by
          simp [benchExtend, hlt]
        dsimp [BenchGen.weight]
        simp only [hc0, ↓reduceIte, hinit]
        exact ih hle (Nat.le_of_succ_le hsk)

/-- **Appendix D Full-Bin Optimality (`article.tex:950`)**: the `l * 3^k` final triples partition
all `n = 3 * l * 3^k` benchmark items into full bins of total weight `capacity`. -/
theorem benchTriples_partition_full_bins {l k : ℕ} (g : ValidBenchGen l k) :
    ∃ bins : Finset (Finset (BenchIdx l k)),
      bins.card = l * 3 ^ k ∧
      (∀ B ∈ bins, (∑ x ∈ B, g.toBenchGen.weight le_rfl x) = g.capacity ∧ B.card = 3) ∧
      (∀ A ∈ bins, ∀ B ∈ bins, A ≠ B → Disjoint A B) ∧
      bins.biUnion id = Finset.univ := by
  cases k with
  | zero =>
      let mk0 : Fin l → Finset (BenchIdx l 0) := fun t ↦
        Finset.univ.image fun j : Fin 3 ↦ ⟨(t, j), Fin.elim0⟩
      have hinj : Function.Injective mk0 := fun t₁ t₂ h ↦ by
        have hm : (⟨(t₁, (0 : Fin 3)), Fin.elim0⟩ : BenchIdx l 0) ∈ mk0 t₂ :=
          h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
        exact (congrArg (Prod.fst ∘ BenchIdx.root) hj).symm
      refine ⟨Finset.univ.image mk0, by simp [Finset.card_image_of_injective _ hinj],
        fun B hB ↦ ?_, fun A hA B hB hAB ↦ ?_, ?_⟩
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hB
        have hinj3 : Function.Injective
            (fun j : Fin 3 ↦ (⟨(t, j), Fin.elim0⟩ : BenchIdx l 0)) :=
          fun a b h ↦ congrArg (Prod.snd ∘ BenchIdx.root) h
        rw [Finset.sum_image (fun a _ b _ h ↦ hinj3 h),
          Finset.card_image_of_injective _ hinj3, Finset.card_univ, Fintype.card_fin]
        exact ⟨g.w0_sum t, rfl⟩
      · obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hB
        have hne : t₁ ≠ t₂ := fun h ↦ hAB (congrArg mk0 h)
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, hm⟩ := Finset.mem_image.mp hx2
        exact hne (congrArg (Prod.fst ∘ BenchIdx.root) hm).symm
      · ext x; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ,
          true_and, iff_true]
        refine ⟨mk0 x.root.1, ⟨x.root.1, rfl⟩,
          Finset.mem_image.mpr ⟨x.root.2, Finset.mem_univ _, ?_⟩⟩
        exact BenchIdx.ext rfl (funext fun i ↦ i.elim0)
  | succ k' =>
      let mkS : BenchIdx l k' → Finset (BenchIdx l (k' + 1)) := fun u ↦
        Finset.univ.image fun c : Fin 3 ↦ ⟨u.root, finSnoc u.path c⟩
      have hinj : Function.Injective mkS := fun u₁ u₂ h ↦ by
        have hm : (⟨u₁.root, finSnoc u₁.path 0⟩ : BenchIdx l (k' + 1)) ∈ mkS u₂ :=
          h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hm
        exact BenchIdx.ext (congrArg BenchIdx.root hc).symm
          (finSnoc_inj (congrArg BenchIdx.path hc)).1.symm
      refine ⟨Finset.univ.image mkS, ?_, fun B hB ↦ ?_, fun A hA B hB hAB ↦ ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, benchIdx_card, pow_succ]
        ring
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB
        have hinj3 : Function.Injective
            (fun c : Fin 3 ↦ (⟨u.root, finSnoc u.path c⟩ : BenchIdx l (k' + 1))) :=
          fun a b h ↦ (finSnoc_inj (congrArg BenchIdx.path h)).2
        rw [Finset.sum_image (fun a _ b _ h ↦ hinj3 h),
          Finset.card_image_of_injective _ hinj3, Finset.card_univ, Fintype.card_fin]
        refine ⟨?_, rfl⟩
        simp only [Fin.sum_univ_three, BenchGen.weight, finInit_finSnoc, finSnoc_last,
          Fin.isValue]
        norm_num
        exact g.child_full k' (Nat.lt_succ_self k') u
      · obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hB
        have hne : u₁ ≠ u₂ := fun h ↦ hAB (congrArg mkS h)
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, hm⟩ := Finset.mem_image.mp hx2
        exact hne (BenchIdx.ext (congrArg BenchIdx.root hm).symm
          (finSnoc_inj (congrArg BenchIdx.path hm)).1.symm)
      · ext x; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ,
          true_and, iff_true]
        let u : BenchIdx l k' := ⟨x.root, finInit x.path⟩
        refine ⟨mkS u, ⟨u, rfl⟩, Finset.mem_image.mpr
          ⟨x.path ⟨k', Nat.lt_succ_self k'⟩, Finset.mem_univ _, ?_⟩⟩
        refine BenchIdx.ext rfl (funext fun ⟨i, hi⟩ ↦ ?_)
        dsimp [u, finSnoc, finInit]; split_ifs with h
        · rfl
        · have hik : i = k' := by omega
          subst hik; rfl

/-- Pattern (subset of `BenchIdx l k`) formed by lifting the stage-`s` triple of `benchExtend hrs u`
up to stage `k`. -/
def benchPatternAt {l k r : ℕ} (_hrk : r ≤ k) (u : BenchIdx l r) (s : ℕ) (hrs : r ≤ s)
    (hsk : s ≤ k) : Finset (BenchIdx l k) :=
  match s, hrs, hsk with
  | 0, _, hsk' =>
      Finset.univ.image fun j : Fin 3 ↦ benchExtend hsk' ⟨(u.root.1, j), Fin.elim0⟩
  | s' + 1, hrs', hsk' =>
      let p : BenchIdx l s' := ⟨u.root, finInit (benchExtend hrs' u).path⟩
      Finset.univ.image fun c : Fin 3 ↦ benchExtend hsk' ⟨p.root, finSnoc p.path c⟩

private lemma benchPatternAt_congr {l k r s₁ s₂ : ℕ} (hrk : r ≤ k) (u : BenchIdx l r)
    (h1 : r ≤ s₁) (hk1 : s₁ ≤ k) (h2 : r ≤ s₂) (hk2 : s₂ ≤ k) (hs : s₁ = s₂) :
    benchPatternAt hrk u s₁ h1 hk1 = benchPatternAt hrk u s₂ h2 hk2 := by
  subst hs; rfl

/-- **Appendix D Multiplicity of Full Bins (`article.tex:952`)**: every item `u` created at
iteration `r ≤ k` belongs to at least `k - r + 1` distinct complete (full-bin) patterns of total
size `capacity` in the final instance. -/
theorem benchItem_complete_patterns_ge {l k r : ℕ} (g : ValidBenchGen l k) (hrk : r ≤ k)
    (u : BenchIdx l r) :
    ∃ pats : Finset (Finset (BenchIdx l k)),
      pats.card = k - r + 1 ∧
      ∀ P ∈ pats, benchExtend hrk u ∈ P ∧ P.card = 3 ∧
        (∑ x ∈ P, g.toBenchGen.weight le_rfl x) = g.capacity := by
  let f : Fin (k - r + 1) → Finset (BenchIdx l k) := fun i ↦
    benchPatternAt hrk u (r + i.1) (Nat.le_add_right r i.1) (by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    wlog hlt : a.1 < b.1 generalizing a b with H
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with hba | hba
      · exact Fin.ext hba.symm
      · exact (H hab.symm hba).symm
    obtain ⟨sb, hsb⟩ : ∃ sb, r + b.1 = sb + 1 := ⟨r + b.1 - 1, by omega⟩
    have hsbk : sb + 1 ≤ k := by omega
    have hsb_lt : sb < k := by omega
    let p : BenchIdx l sb := ⟨u.root, finInit (benchExtend (show r ≤ sb + 1 by omega) u).path⟩
    have hmem : benchExtend hsbk ⟨p.root, finSnoc p.path 1⟩ ∈ f b := by
      dsimp [f]
      rw [benchPatternAt_congr hrk u (Nat.le_add_right r b.1) (by omega)
        (show r ≤ sb + 1 by omega) hsbk hsb]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    rw [← hab] at hmem
    have hc1 : (benchExtend hsbk ⟨p.root, finSnoc p.path 1⟩).path ⟨sb, hsb_lt⟩ = 1 := by
      simp [benchExtend, finSnoc]
    have hc0 : ∀ z ∈ f a, z.path ⟨sb, hsb_lt⟩ = 0 := by
      intro z hz; dsimp [f] at hz
      rcases Nat.eq_zero_or_pos (r + a.1) with hs0 | hspos
      · rw [benchPatternAt_congr hrk u (Nat.le_add_right r a.1) (by omega)
          (by omega) (Nat.zero_le k) hs0] at hz
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        simp [benchExtend]
      · obtain ⟨sa, hsa⟩ : ∃ sa, r + a.1 = sa + 1 := ⟨r + a.1 - 1, by omega⟩
        rw [benchPatternAt_congr hrk u (Nat.le_add_right r a.1) (by omega)
          (by omega) (by omega) hsa] at hz
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
        have hnot : ¬ sb ≤ sa := by omega
        simp [benchExtend, hnot]
    have hcontr := hc0 _ hmem
    rw [hc1] at hcontr; exact absurd hcontr (by decide)
  refine ⟨Finset.univ.image f,
    by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin],
    fun P hP ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
  dsimp [f]
  rcases Nat.eq_zero_or_pos (r + i.1) with hs0 | hspos
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [benchPatternAt_congr hrk u (Nat.le_add_right 0 i.1) (by omega)
      (Nat.le_refl 0) (Nat.zero_le k) hs0]
    dsimp [benchPatternAt]
    have hinj3 : Function.Injective
        (fun j : Fin 3 ↦ benchExtend (Nat.zero_le k) ⟨(u.root.1, j), Fin.elim0⟩) :=
      fun a b h ↦ congrArg (Prod.snd ∘ BenchIdx.root) (benchExtend_inj (Nat.zero_le k) h)
    refine ⟨Finset.mem_image.mpr ⟨u.root.2, Finset.mem_univ _, ?_⟩,
      by rw [Finset.card_image_of_injective _ hinj3, Finset.card_univ, Fintype.card_fin], ?_⟩
    · refine BenchIdx.ext rfl (funext fun _ ↦ rfl)
    · rw [Finset.sum_image (fun a _ b _ h ↦ hinj3 h)]
      simp_rw [g.toBenchGen.weight_extend (Nat.zero_le k) le_rfl, BenchGen.weight]
      exact g.w0_sum u.root.1
  · obtain ⟨s', hs'⟩ : ∃ s', r + i.1 = s' + 1 := ⟨r + i.1 - 1, by omega⟩
    have hrs' : r ≤ s' + 1 := by omega
    have hsk' : s' + 1 ≤ k := by omega
    rw [benchPatternAt_congr hrk u (Nat.le_add_right r i.1) (by omega) hrs' hsk' hs']
    dsimp [benchPatternAt]
    let us := benchExtend hrs' u
    let p : BenchIdx l s' := ⟨u.root, finInit us.path⟩
    have hinj3 : Function.Injective
        (fun c : Fin 3 ↦ benchExtend hsk' ⟨p.root, finSnoc p.path c⟩) :=
      fun a b h ↦ (finSnoc_inj (congrArg BenchIdx.path (benchExtend_inj hsk' h))).2
    refine ⟨Finset.mem_image.mpr ⟨us.path ⟨s', Nat.lt_succ_self s'⟩, Finset.mem_univ _, ?_⟩,
      by rw [Finset.card_image_of_injective _ hinj3, Finset.card_univ, Fintype.card_fin], ?_⟩
    · have hre : (⟨p.root, finSnoc p.path (us.path ⟨s', Nat.lt_succ_self s'⟩)⟩ :
          BenchIdx l (s' + 1)) = us := by
        refine BenchIdx.ext rfl (funext fun ⟨idx, hidx⟩ ↦ ?_)
        dsimp [p, finSnoc, finInit]; split_ifs with h
        · rfl
        · have he : idx = s' := by omega
          subst he; rfl
      rw [hre]; exact (benchExtend_trans hrs' hsk' u).symm
    · rw [Finset.sum_image (fun a _ b _ h ↦ hinj3 h)]
      simp_rw [g.toBenchGen.weight_extend hsk' le_rfl]
      simp only [Fin.sum_univ_three, BenchGen.weight, finInit_finSnoc, finSnoc_last,
        Fin.isValue]
      norm_num
      exact g.child_full s' hsk' p

private def stdBenchW0 (W : ℕ) (j : Fin 3) : ℕ :=
  if j = 0 then W / 5 else if j = 1 then W / 5 else W - 2 * (W / 5)

private def stdBenchWeight (l W : ℕ) : ∀ r, BenchIdx l r → ℕ
  | 0, x => stdBenchW0 W x.root.2
  | r + 1, x =>
      let wu := stdBenchWeight l W r ⟨x.root, finInit x.path⟩
      let c := x.path ⟨r, Nat.lt_succ_self r⟩
      if c = 0 then wu
      else if c = 1 then (W - wu) / 2
      else (W - wu) - (W - wu) / 2

private lemma stdBenchWeight_bounds {l W : ℕ} (hW : 5 ≤ W) :
    ∀ r (x : BenchIdx l r), 1 ≤ stdBenchWeight l W r x ∧ stdBenchWeight l W r x ≤ W - 2
  | 0, ⟨(_, j), _⟩ => by
      dsimp [stdBenchWeight, stdBenchW0]; fin_cases j <;> simp <;> omega
  | r + 1, x => by
      have ⟨h1, h2⟩ := stdBenchWeight_bounds hW r ⟨x.root, finInit x.path⟩
      dsimp [stdBenchWeight]
      obtain ⟨c, hc⟩ : ∃ c : Fin 3, x.path ⟨r, Nat.lt_succ_self r⟩ = c := ⟨_, rfl⟩
      fin_cases c <;> simp [hc] <;> omega

/-- Non-vacuous existence of `ValidBenchGen l k` for any `l, k` and `W ≥ 5`. -/
theorem exists_validBenchGen (l k W : ℕ) (hW : 5 ≤ W) :
    ∃ g : ValidBenchGen l k, g.capacity = W := by
  let g0 : BenchGen l k :=
    { capacity := W
      w0 := fun _ j ↦ stdBenchW0 W j
      wChild := fun r _ u c ↦
        let wu := stdBenchWeight l W r u
        if c = 0 then (W - wu) / 2 else (W - wu) - (W - wu) / 2
      w0_pos := fun t j ↦ by
        have h := (stdBenchWeight_bounds hW 0 ⟨(t, j), Fin.elim0⟩).1
        dsimp [stdBenchWeight] at h; omega
      w0_sum := fun _ ↦ by
        simp only [Fin.sum_univ_three, stdBenchW0, Fin.isValue]; norm_num; omega
      wChild_pos := fun r _ u c ↦ by
        have ⟨_, h2⟩ := stdBenchWeight_bounds hW r u
        fin_cases c <;> simp <;> omega }
  have hw_eq : ∀ r (hr : r ≤ k) (x : BenchIdx l r),
      g0.weight hr x = stdBenchWeight l W r x := by
    intro r hr x; induction r with
    | zero => rfl
    | succ r ih =>
        dsimp [BenchGen.weight, stdBenchWeight]
        obtain ⟨c, hc⟩ : ∃ c : Fin 3, x.path ⟨r, Nat.lt_succ_self r⟩ = c := ⟨_, rfl⟩
        fin_cases c <;> simp [hc, ih (Nat.le_of_succ_le hr), g0]
  refine ⟨⟨g0, fun r hr u ↦ ?_⟩, rfl⟩
  rw [hw_eq r (Nat.le_of_succ_le hr) u]
  have ⟨_, h2⟩ := stdBenchWeight_bounds hW r u
  dsimp [g0]; omega

/-- Exact target benchmark sizes `(n, W)` generated in Appendix D (`article.tex:952`):
`(216, 1000)` (`l = 8, k = 2`), `(405, 1500)` (`l = 5, k = 3`), and `(648, 2000)` (`l = 8, k = 3`).
-/
theorem bench_target_sizes :
    (Fintype.card (BenchIdx 8 2), 1000) = (216, 1000) ∧
    (Fintype.card (BenchIdx 5 3), 1500) = (405, 1500) ∧
    (Fintype.card (BenchIdx 8 3), 2000) = (648, 2000) := by
  simp [benchIdx_card]

end BenchmarkAppD

/-! ### 9. Joint Non-Vacuity Witness -/

section JointWitness

/-- Concrete non-degenerate joint witness on a 3-item, 4-token instance (`W = 7`, sizes `2, 4, 3`,
demands `2, 1, 1`): starts strictly suboptimal (`incObj = 3`), does not improve or prune at
`.root`, descends left to improve the incumbent to `2` at the unpruned left leaf, prunes the right
sibling leaf, and certifies global optimality `2` via `framework_optimality`. -/
theorem framework_joint_witness :
    ∃ (inst : CspInstance (Fin 3))
      (stInit : FrameworkState (OriginalItem inst))
      (T : BBTree (OriginalItem inst))
      (heur : AncPath (OriginalItem inst) → FrameworkState (OriginalItem inst) →
        FrameworkState (OriginalItem inst))
      (prune : AncPath (OriginalItem inst) → ℕ → Bool),
      inst.capacity = 7 ∧ inst.size = ![2, 4, 3] ∧ inst.demand = ![2, 1, 1] ∧
      stInit.incObj = 3 ∧ prune .root stInit.incObj = false ∧
      (heur .root stInit).incObj = 3 ∧
      ValidIncumbent (originalItemSize inst) inst.capacity stInit ∧
      ValidHeuristic (originalItemSize inst) inst.capacity heur ∧
      ValidSafePruner (originalItemSize inst) inst.capacity prune ∧
      TreeLeafOptimal (originalItemSize inst) inst.capacity heur prune .root T ∧
      T.Valid (originalItemSize inst) inst.capacity .root ∧
      NoConflictBranchTree (originalItemSize inst) .root T ∧
      (frameworkDFS (originalItemSize inst) inst.capacity heur prune .root T stInit).incObj = 2 ∧
      (∀ sol : Finset (Finset (OriginalItem inst)),
        IsBaseFeasible (originalItemSize inst) inst.capacity sol →
        solObj (frameworkDFS (originalItemSize inst) inst.capacity heur prune .root T
          stInit).incSol ≤ solObj sol) := by
  let inst : CspInstance (Fin 3) :=
    { capacity := 7, size := ![2, 4, 3], demand := ![2, 1, 1]
      cap_pos := by decide
      size_pos := fun i ↦ by fin_cases i <;> decide
      size_le := fun i ↦ by fin_cases i <;> decide }
  let t00 : OriginalItem inst := ⟨0, ⟨0, by decide⟩⟩
  let t01 : OriginalItem inst := ⟨0, ⟨1, by decide⟩⟩
  let t10 : OriginalItem inst := ⟨1, ⟨0, by decide⟩⟩
  let t20 : OriginalItem inst := ⟨2, ⟨0, by decide⟩⟩
  let w := originalItemSize inst
  let P1 : Finset (OriginalItem inst) := {t00, t01, t20}
  let P2 : Finset (OriginalItem inst) := {t10}
  let solOpt : Finset (Finset (OriginalItem inst)) := {P1, P2}
  let Q1 : Finset (OriginalItem inst) := {t00, t01}
  let Q3 : Finset (OriginalItem inst) := {t20}
  let solInit : Finset (Finset (OriginalItem inst)) := {Q1, P2, Q3}
  have tok_ne {a b : OriginalItem inst} (h : a.1.val ≠ b.1.val ∨ a.2.val ≠ b.2.val) :
      a ≠ b := fun e ↦ by subst e; exact h.elim (· rfl) (· rfl)
  have h01 : t00 ≠ t01 := tok_ne (.inr (by simp [t00, t01]))
  have h010 : t00 ≠ t10 := tok_ne (.inl (by simp [t00, t10]))
  have h020 : t00 ≠ t20 := tok_ne (.inl (by simp [t00, t20]))
  have h110 : t01 ≠ t10 := tok_ne (.inl (by simp [t01, t10]))
  have h120 : t01 ≠ t20 := tok_ne (.inl (by simp [t01, t20]))
  have h12 : t10 ≠ t20 := tok_ne (.inl (by simp [t10, t20]))
  have ht10 : t10 ∉ P1 := by simp [P1, h010.symm, h110.symm, h12]
  have hP12 : P1 ≠ P2 := fun h ↦ ht10 (h ▸ by simp [P2])
  have ht10Q : t10 ∉ Q1 := by simp [Q1, h010.symm, h110.symm]
  have ht20Q : t20 ∉ Q1 := by simp [Q1, h020.symm, h120.symm]
  have hQ12 : Q1 ≠ P2 := fun h ↦ ht10Q (h ▸ by simp [P2])
  have hQ13 : Q1 ≠ Q3 := fun h ↦ ht20Q (h ▸ by simp [Q3])
  have hQ23 : P2 ≠ Q3 := fun h ↦ h12 (by simpa [P2, Q3] using h)
  have hmem4 (t : OriginalItem inst) : t = t00 ∨ t = t01 ∨ t = t10 ∨ t = t20 := by
    rcases t with ⟨⟨i, _⟩, ⟨j, hj⟩⟩; rcases i with _ | _ | _ | i <;> dsimp [inst] at hj
    · rcases j with _ | _ | j; exacts [.inl rfl, .inr (.inl rfl), by omega]
    · rcases j with _ | j; exacts [.inr (.inr (.inl rfl)), by omega]
    · rcases j with _ | j; exacts [.inr (.inr (.inr rfl)), by omega]
    · omega
  have hw00 : w t00 = 2 := by dsimp [w]; rw [originalItemSize_apply]; rfl
  have hw01 : w t01 = 2 := by dsimp [w]; rw [originalItemSize_apply]; rfl
  have hw10 : w t10 = 4 := by dsimp [w]; rw [originalItemSize_apply]; rfl
  have hw20 : w t20 = 3 := by dsimp [w]; rw [originalItemSize_apply]; rfl
  have hmemSol Q (hQ : Q ∈ solOpt) : Q = P1 ∨ Q = P2 := by simpa [solOpt] using hQ
  have hBase : IsBaseFeasible w 7 solOpt := by
    rw [isBaseFeasible_iff, isActivePartition_iff]
    refine ⟨⟨fun Q hQ ↦ (hmemSol Q hQ).elim (· ▸ ⟨t00, by simp [P1]⟩) (· ▸ ⟨t10, by simp [P2]⟩),
      fun A hA B hB hAB ↦ by
        rcases hmemSol A hA with rfl | rfl <;> rcases hmemSol B hB with rfl | rfl
        exacts [(hAB rfl).elim, Finset.disjoint_singleton_right.mpr ht10,
          Finset.disjoint_singleton_left.mpr ht10, (hAB rfl).elim],
      by ext t; simp only [Finset.mem_biUnion, solOpt, Finset.mem_insert, Finset.mem_singleton,
           id_eq, Finset.mem_univ, iff_true]; rcases hmem4 t with rfl | rfl | rfl | rfl
         exacts [⟨P1, .inl rfl, by simp [P1]⟩, ⟨P1, .inl rfl, by simp [P1]⟩,
           ⟨P2, .inr rfl, by simp [P2]⟩, ⟨P1, .inl rfl, by simp [P1]⟩]⟩,
      fun P hP ↦ (hmemSol P hP).elim (fun h ↦ by
        rw [h, superWeight_def, Finset.sum_insert (by simp [h01, h020]),
          Finset.sum_pair h120, hw00, hw01, hw20]; decide)
        (fun h ↦ by rw [h, superWeight_singleton, hw10]; decide)⟩
  have hobj : solObj solOpt = 2 := by rw [solObj_def, Finset.card_pair hP12]
  have hmemInit Q (hQ : Q ∈ solInit) : Q = Q1 ∨ Q = P2 ∨ Q = Q3 := by simpa [solInit] using hQ
  have hBaseInit : IsBaseFeasible w 7 solInit := by
    rw [isBaseFeasible_iff, isActivePartition_iff]
    refine ⟨⟨fun Q hQ ↦ ?_, fun A hA B hB hAB ↦ ?_, by
        ext t; simp only [Finset.mem_biUnion, solInit, Finset.mem_insert, Finset.mem_singleton,
          id_eq, Finset.mem_univ, iff_true]; rcases hmem4 t with rfl | rfl | rfl | rfl
        exacts [⟨Q1, .inl rfl, by simp [Q1]⟩, ⟨Q1, .inl rfl, by simp [Q1]⟩,
          ⟨P2, .inr (.inl rfl), by simp [P2]⟩, ⟨Q3, .inr (.inr rfl), by simp [Q3]⟩]⟩,
      fun P hP ↦ ?_⟩
    · rcases hmemInit Q hQ with rfl | rfl | rfl
      exacts [⟨t00, by simp [Q1]⟩, ⟨t10, by simp [P2]⟩, ⟨t20, by simp [Q3]⟩]
    · rcases hmemInit A hA with rfl | rfl | rfl <;> rcases hmemInit B hB with rfl | rfl | rfl
      exacts [(hAB rfl).elim, Finset.disjoint_singleton_right.mpr ht10Q,
        Finset.disjoint_singleton_right.mpr ht20Q, Finset.disjoint_singleton_left.mpr ht10Q,
        (hAB rfl).elim, Finset.disjoint_singleton.mpr h12, Finset.disjoint_singleton_left.mpr ht20Q,
        Finset.disjoint_singleton.mpr h12.symm, (hAB rfl).elim]
    · rcases hmemInit P hP with rfl | rfl | rfl
      · rw [superWeight_def, Finset.sum_pair h01, hw00, hw01]; decide
      · rw [superWeight_singleton, hw10]; decide
      · rw [superWeight_singleton, hw20]; decide
  have hobjInit : solObj solInit = 3 := by
    rw [solObj_def, Finset.card_insert_of_notMem (by simp [hQ12, hQ13]), Finset.card_pair hQ23]
  have hlb : ∀ sol : Finset (Finset (OriginalItem inst)),
      IsBaseFeasible w 7 sol → 2 ≤ solObj sol := fun sol hsol ↦ by
    rw [isBaseFeasible_iff, isActivePartition_iff] at hsol
    have hsum_items : (∑ t : OriginalItem inst, w t) = 11 := by
      have huniv : (Finset.univ : Finset (OriginalItem inst)) = {t00, t01, t10, t20} := by
        ext t; simpa using hmem4 t
      rw [huniv, Finset.sum_insert (by simp [h01, h010, h020]),
        Finset.sum_insert (by simp [h110, h120]), Finset.sum_pair h12, hw00, hw01, hw10, hw20]
      norm_num
    have hpart : (∑ t : OriginalItem inst, w t) = ∑ P ∈ sol, superWeight w P := by
      rw [← hsol.1.2.2, Finset.sum_biUnion (t := id) (fun A hA B hB h ↦ hsol.1.2.1 A hA B hB h)]
      simp_rw [id_eq, superWeight_def]
    have hle : ∑ P ∈ sol, superWeight w P ≤ 7 * solObj sol := by
      calc ∑ P ∈ sol, superWeight w P ≤ ∑ _P ∈ sol, 7 := Finset.sum_le_sum fun P hP ↦ hsol.2 P hP
        _ = 7 * solObj sol := by rw [Finset.sum_const, smul_eq_mul, mul_comm, solObj_def]
    omega
  let stInit : FrameworkState (OriginalItem inst) := ⟨solInit, 3⟩
  let T : BBTree (OriginalItem inst) := .branch {t00} {t01} .leaf .leaf
  let heur : AncPath (OriginalItem inst) → FrameworkState (OriginalItem inst) →
      FrameworkState (OriginalItem inst) := fun p st ↦
    match p with
    | .root => st
    | .step _ _ _ _ => if 2 ≤ st.incObj then ⟨solOpt, 2⟩ else st
  let prune : AncPath (OriginalItem inst) → ℕ → Bool := fun p inc ↦
    match p with
    | .step _ _ _ .left => decide (inc ≤ 1)
    | _ => decide (inc ≤ 2)
  have hInc : ValidIncumbent w 7 stInit := ⟨hBaseInit, hobjInit.symm⟩
  have hHeur : ValidHeuristic w 7 heur := fun p st h ↦ by
    cases p with
    | root => exact ⟨h, le_rfl⟩
    | step _ _ _ _ =>
      dsimp [heur]; split_ifs with h2
      · exact ⟨⟨hBase, hobj.symm⟩, h2⟩
      · exact ⟨h, le_rfl⟩
  have hPrune : ValidSafePruner w 7 prune := fun p inc hp sol hsol ↦ by
    rw [isGrpNodeFeasible_iff] at hsol
    have hlb_sol := hlb sol hsol.1
    cases p with
    | root => simp only [prune, decide_eq_true_eq] at hp; omega
    | step _ _ _ d => cases d <;> simp only [prune, decide_eq_true_eq] at hp <;> omega
  have hLeaf : TreeLeafOptimal w 7 heur prune .root T := fun l hl st hst _ _ sol hsol ↦ by
    rw [isGrpNodeFeasible_iff] at hsol
    have hlb_sol := hlb sol hsol.1
    have hl_step : ∃ p i j d, l = .step p i j d := by
      simp only [T, BBTree.leaves_branch, BBTree.leaves_leaf, List.mem_append,
        List.mem_singleton] at hl
      rcases hl with rfl | rfl <;> exact ⟨_, _, _, _, rfl⟩
    rcases hl_step with ⟨p, i, j, d, rfl⟩
    dsimp [heur]; split_ifs with h2
    · exact hlb_sol
    · have hst_lb := hlb st.incSol hst.1; rw [← hst.2] at hst_lb; omega
  have hTV : T.Valid w 7 .root := by
    rw [BBTree.valid_branch]
    simp only [AncPath.node_root, rootBBNode_active, BBTree.valid_leaf, Finset.mem_image,
      Finset.mem_univ, true_and, and_true]
    exact ⟨⟨t00, rfl⟩, ⟨t01, rfl⟩, Finset.singleton_injective.ne h01,
      by rw [superWeight_singleton, superWeight_singleton, hw00, hw01]; decide⟩
  have hnc : NoConflictBranchTree w .root T := by
    simp [T, NoConflictBranchTree, ConflictSpec.hasConflict_def]
  have hopt := framework_optimality hHeur hPrune T hTV hnc hLeaf stInit hInc
  have hres : (frameworkDFS w 7 heur prune .root T stInit).incObj = 2 := by
    simp [frameworkDFS, heur, prune, stInit, T]
  exact ⟨inst, stInit, T, heur, prune, rfl, rfl, rfl, rfl, rfl, rfl, hInc, hHeur, hPrune, hLeaf,
    hTV, hnc, hres, hopt.2.2⟩

/-- Unconditional non-degenerate `Fin 3` joint witness (`W = 2`, `w = [1, 1, 1]`, `d = [1, 1, 1]`,
active SRI cut `cuts₀ = {univ}` with `ρ(univ) = -1 < 0`, `π = [1, 1, 1]`, `x` on `{0, 1}` and
`{2}`) jointly witnessing `crg_optimality_certificate`,
`root_phase_disables_dual_ineqs_and_binary_pricing`, and `csp_volume_lb_int`. -/
theorem crg_and_scfInt_joint_witness :
    ∃ (inst : CspInstance (Fin 3)) (cuts₀ : Finset (Finset (Fin 3)))
      (x : ValidPattern inst (ConflictSpec.empty (Fin 3)) → ℕ)
      (lam : ValidPattern inst (ConflictSpec.empty (Fin 3)) → ℝ)
      (pi : Fin 3 → ℝ) (rho : Finset (Fin 3) → ℝ)
      (Pbin : BinaryValidPattern inst (ConflictSpec.empty (Fin 3))),
      inst.capacity = 2 ∧ inst.size = ![1, 1, 1] ∧ inst.demand = ![1, 1, 1] ∧
      cuts₀ = {Finset.univ} ∧ (∀ P, lam P = (x P : ℝ)) ∧
      pi = ![1, 1, 1] ∧ rho Finset.univ = -1 ∧ rho Finset.univ < 0 ∧
      Pbin.1.1.count = ![1, 1, 0] ∧
      cuts₀ ⊆ sriTriples inst ∧
      IsScfIntFeasible inst (ConflictSpec.empty (Fin 3)) cuts₀ x ∧
      IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 3)) cuts₀ lam ∧
      (∀ i, 0 ≤ pi i) ∧ (∀ T ∈ cuts₀, rho T ≤ 0) ∧
      lmPrimalObj lam = lmDualObj inst cuts₀ pi rho ∧
      (∀ P : ValidPattern inst (ConflictSpec.empty (Fin 3)),
        0 ≤ reducedCost inst (ConflictSpec.empty (Fin 3)) cuts₀ pi rho 1 P) ∧
      (∀ T ∈ sriTriples inst,
        ∑ P : ValidPattern inst (ConflictSpec.empty (Fin 3)),
          (if sriPatterns T P.1 then lam P else 0) ≤ 1) ∧
      scfIntObj x = 2 ∧
      ⌈(totalSize inst : ℝ) / (inst.capacity : ℝ)⌉ ≤ (scfIntObj x : ℤ) ∧
      (let rhoFull : Finset (Fin 3) → ℝ := fun T ↦ if T ∈ cuts₀ then rho T else 0
       IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 3)) (sriTriples inst) lam ∧
       IsLmDualFeasible inst (ConflictSpec.empty (Fin 3)) (sriTriples inst) pi rhoFull ∧
       lmPrimalObj lam = lmDualObj inst (sriTriples inst) pi rhoFull ∧
       (∀ lam', IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 3)) (sriTriples inst) lam' →
         lmPrimalObj lam ≤ lmPrimalObj lam') ∧
       (∀ pi' rho', IsLmDualFeasible inst (ConflictSpec.empty (Fin 3)) (sriTriples inst) pi' rho' →
         lmDualObj inst (sriTriples inst) pi' rho' ≤
           lmDualObj inst (sriTriples inst) pi rhoFull) ∧
       (∑ i, (Pbin.1.1.count i : ℝ) * pi i +
         ∑ T ∈ sriTriples inst, if sriPatterns T Pbin.1.1 then rhoFull T else 0) ≤ 1) := by
  classical
  let inst : CspInstance (Fin 3) :=
    ⟨2, ![1, 1, 1], ![1, 1, 1], by decide, fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩
  let C := ConflictSpec.empty (Fin 3)
  let cuts₀ : Finset (Finset (Fin 3)) := {Finset.univ}
  let mkPat (c : Fin 3 → ℕ) (hw : ∑ i, c i * inst.size i ≤ 2) (hd : ∀ i, c i ≤ 1) :
      ValidPattern inst C :=
    ⟨⟨c⟩, by
      rw [isValidPattern_iff, patternWeight_def]
      refine ⟨hw, fun i ↦ (hd i).trans_eq (by fin_cases i <;> rfl),
        fun _ _ _ h ↦ ?_, fun _ h ↦ ?_⟩
      · simp [C] at h
      · simp [C] at h⟩
  let P01 := mkPat ![1, 1, 0] (by decide) (fun i ↦ by fin_cases i <;> decide)
  let P2 := mkPat ![0, 0, 1] (by decide) (fun i ↦ by fin_cases i <;> decide)
  have h01_2 : P01 ≠ P2 := fun h ↦ by
    have := congrArg (fun P : ValidPattern inst C ↦ P.1.count 0) h
    simp [P01, P2, mkPat] at this
  let x : ValidPattern inst C → ℕ := fun P ↦ if P = P01 then 1 else if P = P2 then 1 else 0
  let lam : ValidPattern inst C → ℝ := fun P ↦ (x P : ℝ)
  let pi : Fin 3 → ℝ := ![1, 1, 1]
  let rho : Finset (Fin 3) → ℝ := fun T ↦ if T = Finset.univ then -1 else 0
  let Pbin : BinaryValidPattern inst C := ⟨P01, fun i ↦ by fin_cases i <;> decide⟩
  have hsum2_nat (f : ValidPattern inst C → ℕ) (hf : ∀ P, P ≠ P01 → P ≠ P2 → f P = 0) :
      ∑ P : ValidPattern inst C, f P = f P01 + f P2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P01),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01_2.symm, Finset.mem_univ P2⟩),
      Finset.sum_eq_zero fun P hP ↦ hf P (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1
        (Finset.mem_erase.mp hP).1, add_zero]
  have hsub : cuts₀ ⊆ sriTriples inst :=
    Finset.singleton_subset_iff.mpr (mem_sriTriples_iff.mpr ⟨by decide, fun i _ ↦ by
      fin_cases i <;> rfl⟩)
  have hsri_eq : ∀ T ∈ sriTriples inst, T = Finset.univ := fun T hT ↦
    Finset.eq_of_subset_of_card_le (Finset.subset_univ T) (by simp [(mem_sriTriples_iff.mp hT).1])
  have hsri01 : sriPatterns Finset.univ P01.1 := by
    rw [sriPatterns_iff, card_filter_sri_eq_sum (fun i _ ↦ by fin_cases i <;> decide)]
    simp [Fin.sum_univ_three, P01, mkPat]
  have hnsri2 : ¬ sriPatterns Finset.univ P2.1 := by
    rw [sriPatterns_iff, card_filter_sri_eq_sum (fun i _ ↦ by fin_cases i <;> decide)]
    simp [Fin.sum_univ_three, P2, mkPat]
  have hx01 : x P01 = 1 := by simp [x]
  have hx2 : x P2 = 1 := by simp [x, h01_2.symm]
  have hx : IsScfIntFeasible inst C cuts₀ x := by
    rw [isScfIntFeasible_def]; refine ⟨fun i ↦ ?_, fun T hT ↦ ?_⟩
    · rw [hsum2_nat _ (fun P h1 h2 ↦ by simp [x, h1, h2]), hx01, hx2]
      fin_cases i <;> simp [P01, P2, mkPat, inst]
    · obtain rfl := Finset.mem_singleton.mp hT
      rw [hsum2_nat _ (fun P h1 h2 ↦ by simp [x, h1, h2]), hx01, hx2]
      simp only [hsri01, hnsri2, ↓reduceIte, add_zero, le_refl]
  have hx' := (isScfIntFeasible_def inst C cuts₀ x).mp hx
  have hP : IsLmPrimalFeasible inst C cuts₀ lam := by
    rw [isLmPrimalFeasible_def]
    refine ⟨fun _ ↦ Nat.cast_nonneg _,
      fun i ↦ by simpa [lam] using (Nat.cast_le (α := ℝ)).mpr (hx'.1 i), fun T hT ↦ ?_⟩
    simpa [lam, apply_ite (Nat.cast (R := ℝ))] using (Nat.cast_le (α := ℝ)).mpr (hx'.2 T hT)
  have hpi : ∀ i, 0 ≤ pi i := fun i ↦ by fin_cases i <;> norm_num [pi]
  have hrho : ∀ T ∈ cuts₀, rho T ≤ 0 := fun T hT ↦ by
    obtain rfl := Finset.mem_singleton.mp hT; norm_num [rho]
  have hobj_x : scfIntObj x = 2 := by
    rw [scfIntObj_def, hsum2_nat x (fun P h1 h2 ↦ by simp [x, h1, h2]), hx01, hx2]
  have hgap : lmPrimalObj lam = lmDualObj inst cuts₀ pi rho := by
    have hp : lmPrimalObj lam = 2 := by
      rw [lmPrimalObj_def, show (∑ P : ValidPattern inst C, lam P) = (scfIntObj x : ℝ) by
        rw [scfIntObj_def, Nat.cast_sum], hobj_x]; norm_num
    rw [hp, lmDualObj_def, Finset.sum_singleton, Fin.sum_univ_three]; simp [inst, pi, rho]
    norm_num
  have hrc : ∀ P : ValidPattern inst C, 0 ≤ reducedCost inst C cuts₀ pi rho 1 P := fun P ↦ by
    rw [reducedCost_def, Finset.sum_singleton, Fin.sum_univ_three]
    have hw : P.1.count 0 + P.1.count 1 + P.1.count 2 ≤ 2 := by
      simpa [patternWeight_def, Fin.sum_univ_three, inst] using (isValidPattern_iff.mp P.2).1
    have hd : ∀ i : Fin 3, P.1.count i ≤ 1 := fun i ↦
      ((isValidPattern_iff.mp P.2).2.1 i).trans_eq (by fin_cases i <;> rfl)
    have hpi_eq : ∀ i : Fin 3, pi i = 1 := fun i ↦ by fin_cases i <;> rfl
    rw [hpi_eq 0, hpi_eq 1, hpi_eq 2]
    by_cases hsri : sriPatterns Finset.univ P.1
    · simp only [hsri, ↓reduceIte, rho, mul_one]
      have : (P.1.count 0 : ℝ) + P.1.count 1 + P.1.count 2 ≤ 2 := by exact_mod_cast hw
      linarith
    · have hle1 : P.1.count 0 + P.1.count 1 + P.1.count 2 ≤ 1 := by
        rw [sriPatterns_iff, card_filter_sri_eq_sum (fun i _ ↦ hd i), Fin.sum_univ_three] at hsri
        omega
      simp only [hsri, ↓reduceIte, mul_one, sub_zero]
      have : (P.1.count 0 : ℝ) + P.1.count 1 + P.1.count 2 ≤ 1 := by exact_mod_cast hle1
      linarith
  have hP' := (isLmPrimalFeasible_def inst C cuts₀ lam).mp hP
  have hcuts : ∀ T ∈ sriTriples inst,
      ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then lam P else 0) ≤ 1 := fun T hT ↦
    (hsri_eq T hT).symm ▸ hP'.2.2 Finset.univ (Finset.mem_singleton_self _)
  have hcert := crg_optimality_certificate hsub hP hpi hrho hgap hrc hcuts
  have hroot :=
    root_phase_disables_dual_ineqs_and_binary_pricing hsub hP hpi hrho hgap hrc hcuts Pbin
  exact ⟨inst, cuts₀, x, lam, pi, rho, Pbin, rfl, rfl, rfl, rfl, fun _ ↦ rfl, rfl, by simp [rho],
    by simp [rho], rfl, hsub, hx, hP, hpi, hrho, hgap, hrc, hcuts, hobj_x, csp_volume_lb_int hx,
    hcert.1, hcert.2.1, hcert.2.2.1, hcert.2.2.2.1, hcert.2.2.2.2, hroot.2.2.2⟩

end JointWitness

end Papers.arxiv_2308_03595
