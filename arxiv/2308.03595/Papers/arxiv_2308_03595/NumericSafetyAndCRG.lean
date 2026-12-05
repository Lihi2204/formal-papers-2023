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
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numeric Safety, KP-T-C Pricing, Multi-Pattern Generation, SRI Clique Cuts, and Root Waste

Sections 4–5 (`sec::num_safe`, `sec::CRG`) and Appendix B (`app::waste`) of
`article.tex` (`arXiv:2308.03595`).

- **Main declarations**: `scaledDual`, `diminishedDual`, `zSafe`, `safe_lower_bound`,
  `safe_lower_bound_int`, `overflow_guard_pricer`, `overflow_guard_literal_16384_unsound`,
  `reducedCost_objective_scaling_tol`, `kptcObj`, `IsKptcFeasible`, `kptc_plus_sign_unsound`,
  `kptc_linear_conflict_excludes_grouped`, `kptc_min_eq_min_reducedCost`, `effectiveDemand`,
  `orderedItems`, `kpDp`, `searchMultiplePatterns`, `searchMultiplePatterns_sound`,
  `searchMultiplePatterns_complete`, `line360_emits_non_violated_example`,
  `sri_violated_imp_sum_affinity_gt_one`, `toExactCoverage`,
  `sri_clique_cut_no_bound_improvement`, `rootMaxWaste`, `root_waste_lemma`, `kpDpWaste`,
  `kpDpWaste_le_sel`.
- **Source correspondence**: `article.tex:245-263`, `274-282`, `296-370`, `375-378`, `884-903`.
- **Formalization notes (Case 1)**: `article.tex:250` (`-16384 ≤ ∑ ρ_T` overflows `rc`,
  `overflow_guard_literal_16384_unsound`), `275` (`+ ∑ ρ^int_T b_T` unsound when `ρ^int_T < 0`,
  `kptc_plus_sign_unsound`), `277` (`a_i + a_j ≤ 1` excludes grouped items,
  `kptc_linear_conflict_excludes_grouped`); `alg::enumeration:360` checks `< 0` vs `< -K/M`.
-/

public section
namespace Papers.arxiv_2308_03595

/-! ### 1. Scaled Integer Dual, Diminished Dual, and Safe Lower Bound -/

section NumericSafety
variable {ι : Type*}

/-- Scaled integer dual `(π^int, ρ^int)` with `π^int_i = ⌊K π_i⌋`, `ρ^int_T = ⌊K ρ_T⌋`. -/
noncomputable def scaledDual (K : ℕ) (pi : ι → ℝ) (rho : Finset ι → ℝ) :
    (ι → ℤ) × (Finset ι → ℤ) := (fun i ↦ ⌊(K : ℝ) * pi i⌋, fun T ↦ ⌊(K : ℝ) * rho T⌋)
@[simp] lemma scaledDual_fst (K : ℕ) (pi : ι → ℝ) (rho : Finset ι → ℝ) (i : ι) :
    (scaledDual K pi rho).1 i = ⌊(K : ℝ) * pi i⌋ := by rfl
@[simp] lemma scaledDual_snd (K : ℕ) (pi : ι → ℝ) (rho : Finset ι → ℝ) (T : Finset ι) :
    (scaledDual K pi rho).2 T = ⌊(K : ℝ) * rho T⌋ := by rfl
/-- Diminished dual `(π^dim, ρ^dim)` with `π^dim_i = π^int_i / K`, `ρ^dim_T = ρ^int_T / K`. -/
noncomputable def diminishedDual (K : ℕ) (pi : ι → ℝ) (rho : Finset ι → ℝ) :
    (ι → ℝ) × (Finset ι → ℝ) :=
  (fun i ↦ ((scaledDual K pi rho).1 i : ℝ) / K, fun T ↦ ((scaledDual K pi rho).2 T : ℝ) / K)
@[simp] lemma diminishedDual_fst (K : ℕ) (pi : ι → ℝ) (rho : Finset ι → ℝ) (i : ι) :
    (diminishedDual K pi rho).1 i = (⌊(K : ℝ) * pi i⌋ : ℝ) / K := by rfl
@[simp] lemma diminishedDual_snd (K : ℕ) (pi : ι → ℝ) (rho : Finset ι → ℝ) (T : Finset ι) :
    (diminishedDual K pi rho).2 T = (⌊(K : ℝ) * rho T⌋ : ℝ) / K := by rfl
theorem diminished_le_orig {K : ℕ} (hK : 0 < K) (pi : ι → ℝ) (rho : Finset ι → ℝ) :
    (∀ i, (diminishedDual K pi rho).1 i ≤ pi i) ∧
      (∀ T, (diminishedDual K pi rho).2 T ≤ rho T) :=
  let hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  ⟨fun i ↦ by rw [diminishedDual_fst, div_le_iff₀ hKr]; simpa [mul_comm] using Int.floor_le _,
   fun T ↦ by rw [diminishedDual_snd, div_le_iff₀ hKr]; simpa [mul_comm] using Int.floor_le _⟩
lemma diminished_pi_nonneg {K : ℕ} {pi : ι → ℝ} (hpi : ∀ i, 0 ≤ pi i) (rho : Finset ι → ℝ)
    (i : ι) : 0 ≤ (diminishedDual K pi rho).1 i := by
  rw [diminishedDual_fst]; refine div_nonneg ?_ (Nat.cast_nonneg K)
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg K) (hpi i))
lemma diminished_rho_nonpos (pi : ι → ℝ) {K : ℕ} {rho : Finset ι → ℝ} {T : Finset ι}
    (hrho : rho T ≤ 0) : (diminishedDual K pi rho).2 T ≤ 0 := by
  rw [diminishedDual_snd]; refine div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg K)
  exact_mod_cast Int.floor_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hrho)
theorem overflow_guard_constants : ((2 : ℤ) ^ 63 - 1) / (2 : ℤ) ^ 49 = 16383 ∧
    -((2 : ℤ) ^ 63) / (2 : ℤ) ^ 49 = -16384 := by norm_num
theorem objective_scaling_400_constants : ((10 : ℝ) ^ (-9 : ℤ)) / 400 = (2.5 : ℝ) *
    (10 : ℝ) ^ (-12 : ℤ) ∧ (2.5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ 1 / ((2 : ℕ) ^ 38 : ℝ) := by norm_num
section ExplicitInst
variable [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι) (cuts : Finset (Finset ι))

private lemma reducedCost_smul (c b : ℝ) (pi : ι → ℝ) (rho : Finset ι → ℝ)
    (P : ValidPattern inst C) : reducedCost inst C cuts (fun i ↦ c * pi i)
      (fun T ↦ c * rho T) (c * b) P = c * reducedCost inst C cuts pi rho b P := by
  rw [reducedCost_def, reducedCost_def, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1; · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

theorem reducedCost_scaled_eq {K : ℕ} (hK : 0 < K) (pi : ι → ℝ) (rho : Finset ι → ℝ)
    (P : ValidPattern inst C) : reducedCost inst C cuts (fun i ↦ ((scaledDual K pi rho).1 i : ℝ))
      (fun T ↦ ((scaledDual K pi rho).2 T : ℝ)) K P = (K : ℝ) * reducedCost inst C cuts
      (diminishedDual K pi rho).1 (diminishedDual K pi rho).2 1 P := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; rw [← reducedCost_smul inst C cuts K 1]
  simp only [diminishedDual_fst, diminishedDual_snd, mul_div_cancel₀ _ hKr, mul_one]; rfl

theorem reducedCost_scaled_lt_iff {K : ℕ} (hK : 0 < K) {M : ℝ} (pi : ι → ℝ) (rho : Finset ι → ℝ)
    (P : ValidPattern inst C) : reducedCost inst C cuts (fun i ↦ ((scaledDual K pi rho).1 i : ℝ))
      (fun T ↦ ((scaledDual K pi rho).2 T : ℝ)) K P < -(K : ℝ) / M ↔ reducedCost inst C cuts
      (diminishedDual K pi rho).1 (diminishedDual K pi rho).2 1 P < -1 / M := by
  rw [reducedCost_scaled_eq inst C cuts hK, show -(K : ℝ) / M = (K : ℝ) * (-1 / M) by ring,
    mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hK)]

/-- Safe lower bound `z^safe = z((π^dim, ρ^dim)) / (1 - B / K)` (`article.tex:245-247`). -/
noncomputable def zSafe (pi_dim : ι → ℝ) (rho_dim : Finset ι → ℝ) (B : ℝ) (K : ℕ) : ℝ :=
  lmDualObj inst cuts pi_dim rho_dim / (1 - B / K)
@[simp] lemma zSafe_apply (pi_dim : ι → ℝ) (rho_dim : Finset ι → ℝ) (B : ℝ) (K : ℕ) :
    zSafe inst cuts pi_dim rho_dim B K = lmDualObj inst cuts pi_dim rho_dim / (1 - B / K) := by
  rfl

theorem reducedCost_objective_scaling_tol {c : ℝ} (hc : 0 < c) (eps : ℝ) (pi : ι → ℝ)
    (rho : Finset ι → ℝ) (P : ValidPattern inst C) : reducedCost inst C cuts (fun i ↦ c * pi i)
      (fun T ↦ c * rho T) c P < -eps ↔ reducedCost inst C cuts pi rho 1 P < -(eps / c) := by
  have heq := reducedCost_smul inst C cuts c 1 pi rho P; rw [mul_one] at heq
  rw [heq, show -eps = c * -(eps / c) by rw [mul_neg, mul_div_cancel₀ _ hc.ne'],
    mul_lt_mul_iff_right₀ hc]
end ExplicitInst

section ImplicitInst
variable [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι} {cuts : Finset (Finset ι)}

theorem reducedCost_orig_le_diminished {K : ℕ} (hK : 0 < K) (pi : ι → ℝ) (rho : Finset ι → ℝ)
    (b : ℝ) (P : ValidPattern inst C) : reducedCost inst C cuts pi rho b P ≤
      reducedCost inst C cuts (diminishedDual K pi rho).1 (diminishedDual K pi rho).2 b P := by
  obtain ⟨hpi, hrho⟩ := diminished_le_orig hK pi rho; rw [reducedCost_def, reducedCost_def]
  have h1 : ∑ i : ι, (P.1.count i : ℝ) * (diminishedDual K pi rho).1 i ≤
      ∑ i : ι, (P.1.count i : ℝ) * pi i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpi i) (Nat.cast_nonneg _)
  have h2 : ∑ T ∈ cuts, (if sriPatterns T P.1 then (diminishedDual K pi rho).2 T else 0) ≤
      ∑ T ∈ cuts, if sriPatterns T P.1 then rho T else 0 :=
    Finset.sum_le_sum fun T _ ↦ by split_ifs <;> [exact hrho T; exact le_rfl]
  linarith

theorem reducedCost_orig_lt_neg_eps_of_scaled_lt {K : ℕ} (hK : 0 < K) {M eps : ℝ}
    (heps : eps ≤ 1 / M) (pi : ι → ℝ) (rho : Finset ι → ℝ) (P : ValidPattern inst C)
    (hlt : reducedCost inst C cuts (fun i ↦ ((scaledDual K pi rho).1 i : ℝ))
      (fun T ↦ ((scaledDual K pi rho).2 T : ℝ)) K P < -(K : ℝ) / M) :
    reducedCost inst C cuts pi rho 1 P < -eps := by
  have := (reducedCost_scaled_lt_iff inst C cuts hK pi rho P).mp hlt
  have := reducedCost_orig_le_diminished (inst := inst) (C := C) (cuts := cuts) hK pi rho 1 P
  linarith [show (-1 : ℝ) / M ≤ -eps by rw [neg_div]; exact neg_le_neg heps]

private lemma scfInt_to_lmPrimal {x : ValidPattern inst C → ℕ}
    (hx : IsScfIntFeasible inst C cuts x) : IsLmPrimalFeasible inst C cuts (fun P ↦ (x P : ℝ)) ∧
      lmPrimalObj (fun P ↦ (x P : ℝ)) = ((scfIntObj x : ℤ) : ℝ) := by
  rw [isScfIntFeasible_def] at hx; rw [isLmPrimalFeasible_def, lmPrimalObj_def, scfIntObj_def]
  exact ⟨⟨fun _ ↦ Nat.cast_nonneg _, fun i ↦ by exact_mod_cast hx.1 i, fun T hT ↦ by
    simpa [apply_ite (Nat.cast (R := ℝ))] using (Nat.cast_le (α := ℝ)).mpr (hx.2 T hT)⟩,
    by push_cast; rfl⟩

theorem scaled_diminished_isLmDualFeasible {K : ℕ} (hK : 0 < K) {pi_dim : ι → ℝ}
    {rho_dim : Finset ι → ℝ} {B : ℝ} (hpi : ∀ i, 0 ≤ pi_dim i) (hrho : ∀ T ∈ cuts, rho_dim T ≤ 0)
    (hB : ∀ P : ValidPattern inst C, B / K ≤ reducedCost inst C cuts pi_dim rho_dim 1 P)
    (hBK : B < K) : IsLmDualFeasible inst C cuts (fun i ↦ pi_dim i / (1 - B / K))
      (fun T ↦ rho_dim T / (1 - B / K)) := by
  have hden : 0 < 1 - B / (K : ℝ) := sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hK)).mpr hBK)
  refine (isLmDualFeasible_def ..).mpr ⟨fun i ↦ div_nonneg (hpi i) hden.le, fun T hT ↦
    div_nonpos_of_nonpos_of_nonneg (hrho T hT) hden.le, fun P ↦ ?_⟩
  have hP := hB P; rw [reducedCost_def] at hP
  have hrew : (∑ i : ι, (P.1.count i : ℝ) * (pi_dim i / (1 - B / (K : ℝ)))) + (∑ T ∈ cuts,
      if sriPatterns T P.1 then rho_dim T / (1 - B / (K : ℝ)) else 0) = ((∑ i : ι, (P.1.count i : ℝ)
      * pi_dim i) + (∑ T ∈ cuts, if sriPatterns T P.1 then rho_dim T else 0)) / (1 - B / K) := by
    rw [add_div, Finset.sum_div, Finset.sum_div]; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [div_eq_mul_inv]
  rw [hrew, div_le_one hden]; linarith

/-- **Safe Lower Bound Theorem (Baldacci et al. 2024, `article.tex:245-247`)**. -/
theorem safe_lower_bound {K : ℕ} (hK : 0 < K) {pi_dim : ι → ℝ} {rho_dim : Finset ι → ℝ} {B : ℝ}
    (hpi : ∀ i, 0 ≤ pi_dim i) (hrho : ∀ T ∈ cuts, rho_dim T ≤ 0)
    (hB : ∀ P : ValidPattern inst C, B / K ≤ reducedCost inst C cuts pi_dim rho_dim 1 P)
    (hBK : B < K) {lam : ValidPattern inst C → ℝ} (hP : IsLmPrimalFeasible inst C cuts lam) :
    zSafe inst cuts pi_dim rho_dim B K ≤ lmPrimalObj lam := by
  have hwd := lm_weak_duality hP (scaled_diminished_isLmDualFeasible hK hpi hrho hB hBK)
  rw [lmDualObj_def] at hwd; rw [zSafe_apply, lmDualObj_def, add_div, Finset.sum_div,
    Finset.sum_div]; simpa [mul_div_assoc] using hwd

theorem safe_lower_bound_int {K : ℕ} (hK : 0 < K) {pi_dim : ι → ℝ} {rho_dim : Finset ι → ℝ}
    {B : ℝ} (hpi : ∀ i, 0 ≤ pi_dim i) (hrho : ∀ T ∈ cuts, rho_dim T ≤ 0)
    (hB : ∀ P : ValidPattern inst C, B / K ≤ reducedCost inst C cuts pi_dim rho_dim 1 P)
    (hBK : B < K) {x : ValidPattern inst C → ℕ} (hx : IsScfIntFeasible inst C cuts x) :
    ⌈zSafe inst cuts pi_dim rho_dim B K⌉ ≤ (scfIntObj x : ℤ) := Int.ceil_le.mpr
  (let ⟨hl, ho⟩ := scfInt_to_lmPrimal hx; (safe_lower_bound hK hpi hrho hB hBK hl).trans_eq ho)

/-- **64-bit Overflow Guard (`article.tex:250`, repaired)**: uses `-16382 ≤ ∑ ρ_T` and
`cuts.card ≤ 2 ^ 49` so both `rSum` and `rc` fit in signed 64-bit `[-2^63, 2^63 - 1]`. -/
theorem overflow_guard_pricer {pi : ι → ℝ} {rho : Finset ι → ℝ} (hpi : ∀ i, 0 ≤ pi i)
    (hrho : ∀ T ∈ cuts, rho T ≤ 0) (hpi_sum : ∑ i : ι, (inst.demand i : ℝ) * pi i ≤ 16383)
    (hrho_sum : -(16382 : ℝ) ≤ ∑ T ∈ cuts, rho T) (hcuts_card : cuts.card ≤ 2 ^ 49)
    (P : ValidPattern inst C) : let s := scaledDual (2 ^ 49) pi rho
    let pSum : ℤ := ∑ i : ι, (P.1.count i : ℤ) * s.1 i; let rSum : ℤ := ∑ T ∈ cuts, s.2 T
    let rc : ℤ := (2 ^ 49 : ℤ) - pSum - ∑ T ∈ cuts, if sriPatterns T P.1 then s.2 T else 0
    (0 ≤ pSum ∧ pSum ≤ 2 ^ 63 - 1) ∧ (-(2 ^ 63 : ℤ) ≤ rSum ∧ rSum ≤ 0) ∧
    (-(2 ^ 63 : ℤ) ≤ rc ∧ rc ≤ 2 ^ 63 - 1) := by
  intro s pSum rSum rc; have h249 : (0 : ℝ) ≤ ((2 ^ 49 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpi_nn (i : ι) : 0 ≤ s.1 i := Int.floor_nonneg.mpr (mul_nonneg h249 (hpi i))
  have hrho_np : ∀ T ∈ cuts, s.2 T ≤ 0 := fun T hT ↦
    Int.floor_nonpos (mul_nonpos_of_nonneg_of_nonpos h249 (hrho T hT))
  have hpi_ub : pSum ≤ (2 : ℤ) ^ 63 - (2 : ℤ) ^ 49 := by
    have h1 : pSum ≤ ∑ i : ι, (inst.demand i : ℤ) * s.1 i := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ((isValidPattern_iff.mp P.2).2.1 i)) (hpi_nn i)
    have hle : ∑ i : ι, (inst.demand i : ℝ) * (s.1 i : ℝ) ≤
        ∑ i : ι, (inst.demand i : ℝ) * (((2 ^ 49 : ℕ) : ℝ) * pi i) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (by rw [scaledDual_fst]; exact Int.floor_le _) (Nat.cast_nonneg _)
    have hmul : ∑ i : ι, (inst.demand i : ℝ) * (((2 ^ 49 : ℕ) : ℝ) * pi i) =
        ((2 ^ 49 : ℕ) : ℝ) * ∑ i : ι, (inst.demand i : ℝ) * pi i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 := hle.trans (hmul.trans_le (mul_le_mul_of_nonneg_left hpi_sum h249))
    exact h1.trans (Int.cast_le (R := ℝ).mp (by push_cast; norm_num at h2 ⊢; exact h2))
  have hrho_lb : -((2 : ℤ) ^ 63 - (2 : ℤ) ^ 49 - 1) ≤ rSum := by
    by_cases hne : cuts.Nonempty
    · have hs := Finset.sum_lt_sum_of_nonempty hne fun T _ ↦ show ((2 ^ 49 : ℕ) : ℝ) * rho T -
        1 < (s.2 T : ℝ) by rw [scaledDual_snd]; exact Int.sub_one_lt_floor _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hs
      have : (cuts.card : ℝ) ≤ (562949953421312 : ℝ) := by exact_mod_cast hcuts_card
      have hb : ((-9222809086901354496 : ℤ) : ℝ) < (rSum : ℝ) := by
        simp only [rSum, Int.cast_sum]; norm_num at hs ⊢; linarith
      have := Int.cast_lt.mp hb; omega
    · rw [show rSum = 0 from Finset.sum_eq_zero fun T hT ↦ absurd ⟨T, hT⟩ hne]; norm_num
  have hps0 : 0 ≤ pSum := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) (hpi_nn i)
  have hrs0 : rSum ≤ 0 := Finset.sum_nonpos hrho_np
  have hsub_ge : rSum ≤ ∑ T ∈ cuts, if sriPatterns T P.1 then s.2 T else 0 :=
    Finset.sum_le_sum fun T hT ↦ by split_ifs <;> [exact le_rfl; exact hrho_np T hT]
  have hsub_le : (∑ T ∈ cuts, if sriPatterns T P.1 then s.2 T else 0) ≤ 0 :=
    Finset.sum_nonpos fun T hT ↦ by split_ifs <;> [exact hrho_np T hT; exact le_rfl]
  exact ⟨⟨hps0, by omega⟩, ⟨by omega, hrs0⟩, ⟨by omega, by omega⟩⟩

/-- **Case 1 formalization note (`article.tex:250`)**: literal `-16384 ≤ ∑ ρ_T` overflows signed
64-bit `rc ≤ 2^63 - 1` on a valid distinct-size CSP instance (`cuts = {univ}`, `ρ = -16384`). -/
theorem overflow_guard_literal_16384_unsound :
    ∃ (inst : CspInstance (Fin 3)) (C : ConflictSpec (Fin 3)) (cuts : Finset (Finset (Fin 3)))
      (pi : Fin 3 → ℝ) (rho : Finset (Fin 3) → ℝ) (P : ValidPattern inst C),
      Function.Injective inst.size ∧ (∀ i, 0 < inst.demand i) ∧
      (∀ T ∈ cuts, T ∈ sriTriples inst) ∧ (∀ i, 0 ≤ pi i) ∧ (∀ T ∈ cuts, rho T ≤ 0) ∧
      (∑ i : Fin 3, (inst.demand i : ℝ) * pi i ≤ 16383) ∧
      (-(16384 : ℝ) ≤ ∑ T ∈ cuts, rho T) ∧ cuts.card ≤ 2 ^ 49 ∧
      let s := scaledDual (2 ^ 49) pi rho
      (2 ^ 63 : ℤ) - 1 < (2 ^ 49 : ℤ) - (∑ i : Fin 3, (P.1.count i : ℤ) * s.1 i) -
        ∑ T ∈ cuts, if sriPatterns T P.1 then s.2 T else 0 := by
  let inst : CspInstance (Fin 3) := ⟨3, ![1, 2, 3], fun _ ↦ 1, by decide,
    (by intro i; fin_cases i <;> decide), (by intro i; fin_cases i <;> decide)⟩
  let P : ValidPattern inst (ConflictSpec.empty (Fin 3)) := ⟨⟨![1, 1, 0]⟩, isValidPattern_iff.mpr
    ⟨by rw [patternWeight_def]; simp [inst, Fin.sum_univ_three],
     (by intro i; fin_cases i <;> decide),
     fun _ _ _ h ↦ by rw [ConflictSpec.empty_graph] at h; exact False.elim h,
     fun _ h ↦ by rw [ConflictSpec.empty_selfConflict] at h; exact False.elim h⟩⟩
  have hsri : sriPatterns (Finset.univ : Finset (Fin 3)) P.1 := sriPatterns_iff.mpr (by decide)
  have hr : ⌊((2 ^ 49 : ℕ) : ℝ) * (-16384 : ℝ)⌋ = -(2 : ℤ) ^ 63 := by
    rw [show ((2 ^ 49 : ℕ) : ℝ) * (-16384 : ℝ) = ((-(2 : ℤ) ^ 63 : ℤ) : ℝ) by norm_num,
      Int.floor_intCast]
  refine ⟨inst, ConflictSpec.empty (Fin 3), {Finset.univ}, fun _ ↦ 0, fun _ ↦ -16384, P,
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [inst]),
    fun _ ↦ Nat.zero_lt_one, fun T hT ↦ ?_, fun _ ↦ le_rfl, fun _ _ ↦ by norm_num, by norm_num,
    by norm_num, by decide, ?_⟩
  · simp only [Finset.mem_singleton] at hT; subst hT
    exact mem_sriTriples_iff.mpr ⟨by decide, fun _ _ ↦ rfl⟩
  · simp only [scaledDual_fst, scaledDual_snd, mul_zero, Int.floor_zero,
      Finset.sum_const_zero, sub_zero, Finset.sum_singleton, hsri, ↓reduceIte, hr]; norm_num
end ImplicitInst
end NumericSafety
/-! ### 2. KP-T-C Pricing Formulation and Case 1 Repairs (`sec::pricing`) -/
section PricingKPTC
variable {ι : Type*} [Fintype ι]
/-- Repaired KP-T-C objective `K - ∑ π^int_i a_i - ∑ ρ^int_T b_T` (`article.tex:275`). -/
def kptcObj (cuts : Finset (Finset ι)) (pi_int : ι → ℤ) (rho_int : Finset ι → ℤ) (K : ℕ)
    (a : ι → ℕ) (b : Finset ι → ℕ) : ℤ :=
  (K : ℤ) - (∑ i : ι, pi_int i * (a i : ℤ)) - (∑ T ∈ cuts, rho_int T * (b T : ℤ))
@[simp] lemma kptcObj_apply (cuts : Finset (Finset ι)) (pi_int : ι → ℤ) (rho_int : Finset ι → ℤ)
    (K : ℕ) (a : ι → ℕ) (b : Finset ι → ℕ) : kptcObj cuts pi_int rho_int K a b =
      (K : ℤ) - (∑ i : ι, pi_int i * (a i : ℤ)) - (∑ T ∈ cuts, rho_int T * (b T : ℤ)) := by rfl
/-- Literal KP-T-C objective from `article.tex:275` with `+ ∑ ρ^int_T b_T`. -/
def kptcObjLiteral (cuts : Finset (Finset ι)) (pi_int : ι → ℤ) (rho_int : Finset ι → ℤ) (K : ℕ)
    (a : ι → ℕ) (b : Finset ι → ℕ) : ℤ :=
  (K : ℤ) - (∑ i : ι, pi_int i * (a i : ℤ)) + (∑ T ∈ cuts, rho_int T * (b T : ℤ))
/-- Repaired KP-T-C feasibility `(10)-(14)` for grouped items and self-conflicts. -/
def IsKptcFeasible (inst : CspInstance ι) (C : ConflictSpec ι) (cuts : Finset (Finset ι))
    (a : ι → ℕ) (b : Finset ι → ℕ) : Prop :=
  (∑ i : ι, a i * inst.size i ≤ inst.capacity) ∧ (∀ i, a i ≤ inst.demand i) ∧
    (∀ i j, i ≠ j → C.graph.Adj i j → a i = 0 ∨ a j = 0) ∧ (∀ i ∈ C.selfConflict, a i ≤ 1) ∧
    (∀ T ∈ cuts, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → a i + a j ≤ b T + 1) ∧ (∀ T ∈ cuts, b T ≤ 1)
@[simp] lemma isKptcFeasible_iff {inst : CspInstance ι} {C : ConflictSpec ι}
    {cuts : Finset (Finset ι)} {a : ι → ℕ} {b : Finset ι → ℕ} : IsKptcFeasible inst C cuts a b ↔
      ((∑ i : ι, a i * inst.size i ≤ inst.capacity) ∧ (∀ i, a i ≤ inst.demand i) ∧
      (∀ i j, i ≠ j → C.graph.Adj i j → a i = 0 ∨ a j = 0) ∧ (∀ i ∈ C.selfConflict, a i ≤ 1) ∧
      (∀ T ∈ cuts, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → a i + a j ≤ b T + 1) ∧
      (∀ T ∈ cuts, b T ≤ 1)) := by rfl
/-- **Case 1 formalization note (`article.tex:275`)**:
`+ ∑ ρ^int_T b_T` is unsound when `ρ^int_T < 0`. -/
theorem kptc_plus_sign_unsound :
    ∃ (inst : CspInstance (Fin 3)) (cuts : Finset (Finset (Fin 3))) (pi : Fin 3 → ℝ)
      (rho : Finset (Fin 3) → ℝ) (K : ℕ) (a : Fin 3 → ℕ) (b : Finset (Fin 3) → ℕ), 0 < K ∧
      Function.Injective inst.size ∧ (∀ i, 0 < inst.demand i) ∧
      (∀ T ∈ cuts, T ∈ sriTriples inst) ∧ IsLmDualFeasible inst (ConflictSpec.empty (Fin 3))
      cuts pi rho ∧ (∀ T ∈ cuts, (scaledDual K pi rho).2 T < 0) ∧
      IsKptcFeasible inst (ConflictSpec.empty (Fin 3)) cuts a b ∧
      ∀ P : ValidPattern inst (ConflictSpec.empty (Fin 3)),
        (kptcObjLiteral cuts (scaledDual K pi rho).1 (scaledDual K pi rho).2 K a b : ℝ) <
          reducedCost inst (ConflictSpec.empty (Fin 3)) cuts (fun i ↦
            ((scaledDual K pi rho).1 i : ℝ)) (fun T ↦ ((scaledDual K pi rho).2 T : ℝ)) K P := by
  classical
  let inst : CspInstance (Fin 3) := ⟨6, ![1, 2, 3], fun _ ↦ 1, by decide,
    (by intro i; fin_cases i <;> decide), (by intro i; fin_cases i <;> decide)⟩
  let cuts : Finset (Finset (Fin 3)) := {Finset.univ}
  let pi : Fin 3 → ℝ := fun _ ↦ 1 / 2; let rho : Finset (Fin 3) → ℝ := fun _ ↦ -1 / 2
  have hpi2 (i : Fin 3) : (scaledDual 2 pi rho).1 i = 1 := by rw [scaledDual_fst]; norm_num [pi]
  have hrho2 (T : Finset (Fin 3)) : (scaledDual 2 pi rho).2 T = -1 := by
    rw [scaledDual_snd]; norm_num [rho]
  have hcnt (P : ValidPattern inst (ConflictSpec.empty (Fin 3))) : (P.1.count 0 + P.1.count 1 +
      P.1.count 2 : ℝ) ≤ if sriPatterns Finset.univ P.1 then 3 else 1 := by
    have hc : ∀ i, P.1.count i ≤ 1 := fun i ↦ (isValidPattern_iff.mp P.2).2.1 i
    have hs : sriPatterns Finset.univ P.1 ↔ 2 ≤ P.1.count 0 + P.1.count 1 + P.1.count 2 := by
      simp [sriPatterns_iff, card_filter_sri_eq_sum (fun i _ ↦ hc i), Fin.sum_univ_three]
    split_ifs with h
    · exact_mod_cast (by have := hc 0; have := hc 1; have := hc 2; omega : _ ≤ 3)
    · exact_mod_cast (by by_contra hgt; exact h (hs.mpr (by omega)) : _ ≤ 1)
  refine ⟨inst, cuts, pi, rho, 2, fun _ ↦ 1, fun _ ↦ 1, by decide,
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [inst]),
    fun _ ↦ Nat.zero_lt_one, fun T hT ↦ by
      simp only [cuts, Finset.mem_singleton] at hT; subst hT
      exact mem_sriTriples_iff.mpr ⟨by decide, fun _ _ ↦ rfl⟩,
    (isLmDualFeasible_def _ _ _ _ _).mpr ⟨fun _ ↦ by norm_num [pi], fun _ _ ↦ by norm_num [rho],
      fun P ↦ by have hbd := hcnt P; simp only [cuts, Finset.sum_singleton, rho, pi,
        Fin.sum_univ_three]; split_ifs at * <;> linarith⟩,
    fun T _ ↦ by rw [hrho2]; decide, isKptcFeasible_iff.mpr ⟨by simp [inst, Fin.sum_univ_three],
      fun _ ↦ le_rfl, fun _ _ _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ _ _ _ _ _ _ ↦ by decide, fun _ _ ↦ le_rfl⟩, fun P ↦ ?_⟩
  have hlit : kptcObjLiteral cuts (scaledDual 2 pi rho).1 (scaledDual 2 pi rho).2 2 (fun _ ↦ 1)
      (fun _ ↦ 1) = -2 := by
    rw [kptcObjLiteral, Finset.sum_singleton, Fin.sum_univ_three]; simp only [hpi2, hrho2]; norm_num
  have hbd := hcnt P; rw [hlit, reducedCost_def, Finset.sum_singleton, Fin.sum_univ_three]
  simp only [hpi2, hrho2]; push_cast; split_ifs at * <;> linarith
/-- **Case 1 formalization note (`article.tex:277`, eq. (11))**:
`a_i + a_j ≤ 1` excludes grouped items. -/
theorem kptc_linear_conflict_excludes_grouped :
    ∃ (inst : CspInstance (Fin 2)) (C : ConflictSpec (Fin 2)) (P : ValidPattern inst C),
      Function.Injective inst.size ∧ (∀ i, 0 < inst.demand i) ∧
      C.graph.Adj 0 1 ∧ ¬ (P.1.count 0 + P.1.count 1 ≤ 1) :=
  ⟨⟨3, ![1, 2], ![2, 1], by decide, (by intro i; fin_cases i <;> decide),
    (by intro i; fin_cases i <;> decide)⟩, ⟨⊤, ∅⟩,
    ⟨⟨![2, 0]⟩, isValidPattern_iff.mpr ⟨by rw [patternWeight_def]; simp [Fin.sum_univ_two],
      (by intro i; fin_cases i <;> decide),
      fun i j hij _ ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      fun _ h ↦ False.elim h⟩⟩,
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all),
    (by intro i; fin_cases i <;> decide), by decide, by simp⟩

section
variable {inst : CspInstance ι} {C : ConflictSpec ι} {cuts : Finset (Finset ι)}

theorem kptc_reducedCost_le_kptcObj (hcuts : ∀ T ∈ cuts, T ∈ sriTriples inst) {pi_int : ι → ℤ}
    {rho_int : Finset ι → ℤ} (hrho : ∀ T ∈ cuts, rho_int T ≤ 0) {K : ℕ} {a : ι → ℕ}
    {b : Finset ι → ℕ} (hfeas : IsKptcFeasible inst C cuts a b) :
    ∃ P : ValidPattern inst C, P.1.count = a ∧ reducedCost inst C cuts (fun i ↦ (pi_int i : ℝ))
      (fun T ↦ (rho_int T : ℝ)) K P ≤ (kptcObj cuts pi_int rho_int K a b : ℝ) := by
  classical
  rcases isKptcFeasible_iff.mp hfeas with ⟨hw, hd, hadj, hself, hsri, hb⟩
  let P : ValidPattern inst C :=
    ⟨⟨a⟩, isValidPattern_iff.mpr ⟨by rw [patternWeight_def]; exact hw, hd, hadj, hself⟩⟩
  refine ⟨P, rfl, ?_⟩; rw [reducedCost_def, kptcObj_apply]; push_cast
  have hpi : ∑ i : ι, (P.1.count i : ℝ) * pi_int i = ∑ i : ι, (pi_int i : ℝ) * a i :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [P, mul_comm]
  have hsr : ∑ T ∈ cuts, (rho_int T : ℝ) * b T ≤ ∑ T ∈ cuts, (if sriPatterns T P.1 then
      (rho_int T : ℝ) else 0) := Finset.sum_le_sum fun T hT ↦ by
    have hrhoT : (rho_int T : ℝ) ≤ 0 := by exact_mod_cast hrho T hT
    split_ifs with hp
    · rw [sriPatterns_iff] at hp
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hp)
      rw [Finset.mem_filter] at hi hj; have hT3 := (mem_sriTriples_iff.mp (hcuts T hT)).2
      have := hi.2; have := hj.2; have := hd i; have := hd j; have := hT3 i hi.1
      have := hT3 j hj.1; have := hsri T hT i hi.1 j hj.1 hij; have := hb T hT
      have hPi : P.1.count i = a i := rfl; have hPj : P.1.count j = a j := rfl
      rw [show b T = 1 by omega]; simp
    · simpa using mul_nonpos_of_nonpos_of_nonneg hrhoT (Nat.cast_nonneg _)
  linarith

theorem exists_isKptcFeasible_eq_reducedCost (hcuts : ∀ T ∈ cuts, T ∈ sriTriples inst)
    (pi_int : ι → ℤ) (rho_int : Finset ι → ℤ) (K : ℕ) (P : ValidPattern inst C) :
    ∃ b : Finset ι → ℕ, IsKptcFeasible inst C cuts P.1.count b ∧ (kptcObj cuts pi_int rho_int K
      P.1.count b : ℝ) = reducedCost inst C cuts (fun i ↦ (pi_int i : ℝ))
      (fun T ↦ (rho_int T : ℝ)) K P := by
  classical
  let b : Finset ι → ℕ := fun T ↦ if sriPatterns T P.1 then 1 else 0
  have hP := isValidPattern_iff.mp P.2
  refine ⟨b, isKptcFeasible_iff.mpr ⟨by rw [← patternWeight_def]; exact hP.1, hP.2.1, hP.2.2.1,
    hP.2.2.2, fun T hT i hi j hj hij ↦ ?_, fun _ _ ↦ by dsimp [b]; split_ifs <;> decide⟩, ?_⟩
  · dsimp [b]; have hT3 := (mem_sriTriples_iff.mp (hcuts T hT)).2
    have := (hT3 i hi) ▸ hP.2.1 i; have := (hT3 j hj) ▸ hP.2.1 j
    split_ifs with hsri; · omega
    · rw [sriPatterns_iff] at hsri; by_contra hgt; refine hsri ((Finset.card_pair hij).symm.trans_le
        (Finset.card_le_card fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> simp [Finset.mem_filter, hi, hj] <;> omega))
  · rw [kptcObj_apply, reducedCost_def]; push_cast
    have h1 : ∑ i : ι, (pi_int i : ℝ) * P.1.count i = ∑ i : ι, (P.1.count i : ℝ) * pi_int i :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ T ∈ cuts, (rho_int T : ℝ) * b T = ∑ T ∈ cuts, (if sriPatterns T P.1 then
      (rho_int T : ℝ) else 0) := Finset.sum_congr rfl fun T _ ↦ by dsimp [b]; split_ifs <;> simp
    linarith

/-- **Equivalence of KP-T-C and Minimum Reduced Cost (`article.tex:274-282`)**. -/
theorem kptc_min_eq_min_reducedCost (hcuts : ∀ T ∈ cuts, T ∈ sriTriples inst) {pi_int : ι → ℤ}
    {rho_int : Finset ι → ℤ} (hrho : ∀ T ∈ cuts, rho_int T ≤ 0) (K : ℕ) :
    ∃ (P_star : ValidPattern inst C) (a_star : ι → ℕ) (b_star : Finset ι → ℕ),
      IsKptcFeasible inst C cuts a_star b_star ∧ (∀ P : ValidPattern inst C, reducedCost inst C
        cuts (fun i ↦ (pi_int i : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P_star ≤ reducedCost inst C cuts
        (fun i ↦ (pi_int i : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P) ∧
      (∀ a b, IsKptcFeasible inst C cuts a b → kptcObj cuts pi_int rho_int K a_star b_star ≤
        kptcObj cuts pi_int rho_int K a b) ∧ (kptcObj cuts pi_int rho_int K a_star b_star : ℝ) =
        reducedCost inst C cuts (fun i ↦ (pi_int i : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P_star := by
  classical
  let P0 : ValidPattern inst C := ⟨⟨fun _ ↦ 0⟩, isValidPattern_iff.mpr
    ⟨by simp, fun _ ↦ Nat.zero_le _, fun _ _ _ _ ↦ Or.inl rfl, fun _ _ ↦ Nat.zero_le _⟩⟩
  obtain ⟨P_star, _, hmin⟩ := Finset.univ.exists_min_image (fun P : ValidPattern inst C ↦
    reducedCost inst C cuts (fun i ↦ (pi_int i : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P)
    ⟨P0, Finset.mem_univ _⟩
  obtain ⟨b_star, hfeas, heq⟩ := exists_isKptcFeasible_eq_reducedCost hcuts pi_int rho_int K P_star
  refine ⟨P_star, P_star.1.count, b_star, hfeas, fun P ↦ hmin P (Finset.mem_univ _),
    fun a b hab ↦ ?_, heq⟩
  obtain ⟨Q, _, hQ⟩ := kptc_reducedCost_le_kptcObj hcuts hrho hab
  exact_mod_cast (heq.trans_le ((hmin Q (Finset.mem_univ _)).trans hQ))
end
end PricingKPTC

/-! ### 3. Multiple Patterns Generation (`sec::recover`, `alg::enumeration`) -/

section MultiplePatternGen
variable {ι : Type*}

/-- Effective demand (`article.tex:297`): `min d_i ⌊W / w_i⌋`, capped at `1` on self-conflict. -/
noncomputable def effectiveDemand (inst : CspInstance ι) (C : ConflictSpec ι) (i : ι) : ℕ := by
  classical
  exact min (inst.demand i) (if i ∈ C.selfConflict then 1 else inst.capacity / inst.size i)

theorem effectiveDemand_selfConflict_eq_one {inst : CspInstance ι} {C : ConflictSpec ι} {i : ι}
    (hpos : 0 < inst.demand i) (hself : i ∈ C.selfConflict) : effectiveDemand inst C i = 1 := by
  classical
  dsimp [effectiveDemand]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hself h)]; omega

theorem isValidPattern_iff_effectiveDemand [Fintype ι] {inst : CspInstance ι}
    {C : ConflictSpec ι} {P : CspPattern ι} : IsValidPattern inst C P ↔ patternWeight inst P ≤
      inst.capacity ∧ (∀ i, P.count i ≤ effectiveDemand inst C i) ∧
      (∀ i j, i ≠ j → C.graph.Adj i j → P.count i = 0 ∨ P.count j = 0) ∧
      (∀ i ∈ C.selfConflict, P.count i ≤ 1) := by
  classical
  rw [isValidPattern_iff]; refine ⟨fun ⟨hw, hd, hadj, hself⟩ ↦ ⟨hw, fun i ↦ ?_, hadj, hself⟩,
    fun ⟨hw, hed, hadj, hself⟩ ↦ ⟨hw, fun i ↦ (hed i).trans (min_le_left _ _), hadj, hself⟩⟩
  dsimp [effectiveDemand]; refine le_min (hd i) ?_; split_ifs with hsc
  · exact hself i hsc
  · refine (Nat.le_div_iff_mul_le (inst.size_pos i)).mpr ?_; rw [patternWeight_def] at hw
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hw

/-- Sort items in non-increasing order of `inst.size`. -/
def sortDescBySize (inst : CspInstance ι) (l : List ι) : List ι :=
  l.mergeSort (fun a b ↦ decide (inst.size b ≤ inst.size a))
private lemma pairwise_sortDescBySize (inst : CspInstance ι) (l : List ι) :
    (sortDescBySize inst l).Pairwise (fun a b ↦ inst.size b ≤ inst.size a) := by
  dsimp [sortDescBySize]
  simpa using List.pairwise_mergeSort (le := fun a b ↦ decide (inst.size b ≤ inst.size a))
    (fun {a b c} h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l

section
variable [Fintype ι]
private def inNegCut (cuts : Finset (Finset ι)) (rho_int : Finset ι → ℤ) (i : ι) : Prop :=
  ∃ T ∈ cuts, rho_int T < 0 ∧ i ∈ T
/-- Size-sorted list of items satisfying predicate `p`, replicated by `effectiveDemand`. -/
noncomputable def orderedBlock (inst : CspInstance ι) (C : ConflictSpec ι) (p : ι → Prop) :
    List ι := by
  classical
  exact sortDescBySize inst ((Finset.univ.toList).flatMap fun i ↦
    if p i then List.replicate (effectiveDemand inst C i) i else [])
/-- Block `I_3`: items not in negative-dual SRI cuts and without conflicts. -/
noncomputable def orderedI3 (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (rho_int : Finset ι → ℤ) : List ι :=
  orderedBlock inst C fun i ↦ ¬ inNegCut cuts rho_int i ∧ ¬ (∃ j, C.HasConflict i j)
/-- Block `I_2`: items not in negative-dual SRI cuts that have a conflict. -/
noncomputable def orderedI2 (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (rho_int : Finset ι → ℤ) : List ι :=
  orderedBlock inst C fun i ↦ ¬ inNegCut cuts rho_int i ∧ (∃ j, C.HasConflict i j)
/-- Block `I_1`: items appearing in some negative-dual SRI cut. -/
noncomputable def orderedI1 (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (rho_int : Finset ι → ℤ) : List ι :=
  orderedBlock inst C fun i ↦ inNegCut cuts rho_int i
/-- Partitioned and size-ordered item sequence `I_3 ++ I_2 ++ I_1` (`article.tex:299`). -/
noncomputable def orderedItems (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (rho_int : Finset ι → ℤ) : List ι :=
  orderedI3 inst C cuts rho_int ++ orderedI2 inst C cuts rho_int ++ orderedI1 inst C cuts rho_int

private lemma count_orderedBlock [BEq ι] [LawfulBEq ι] (inst : CspInstance ι)
    (C : ConflictSpec ι) (p : ι → Prop) (a : ι) :
    (p a → (orderedBlock inst C p).count a = effectiveDemand inst C a) ∧
    (¬ p a → (orderedBlock inst C p).count a = 0) := by
  classical
  dsimp [orderedBlock, sortDescBySize]; rw [(List.mergeSort_perm _ _).count_eq]
  suffices h : ∀ l : List ι, l.Nodup → (l.flatMap fun i ↦ if p i then List.replicate
      (effectiveDemand inst C i) i else []).count a = if a ∈ l ∧ p a then
      effectiveDemand inst C a else 0 by
    rw [h _ (Finset.nodup_toList _)]; by_cases hp : p a <;> simp [hp]
  intro l hl; induction l with | nil => simp | cons x xs ih =>
    rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩; rw [List.flatMap_cons, List.count_append, ih hxs]
    by_cases hax : a = x
    · subst hax; simp [hx]; split_ifs <;> simp
    · simp [List.mem_cons, hax]; split_ifs <;> simp [List.count_replicate, Ne.symm hax]

lemma orderedItems_count [BEq ι] [LawfulBEq ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (rho_int : Finset ι → ℤ) (a : ι) :
    (orderedItems inst C cuts rho_int).count a = effectiveDemand inst C a := by
  dsimp [orderedItems, orderedI3, orderedI2, orderedI1]; rw [List.count_append, List.count_append]
  have h3 := count_orderedBlock inst C
    (fun i ↦ ¬ inNegCut cuts rho_int i ∧ ¬ (∃ j, C.HasConflict i j)) a
  have h2 := count_orderedBlock inst C
    (fun i ↦ ¬ inNegCut cuts rho_int i ∧ (∃ j, C.HasConflict i j)) a
  have h1 := count_orderedBlock inst C (inNegCut cuts rho_int) a
  by_cases hs : inNegCut cuts rho_int a
  · rw [h3.2 (·.1 hs), h2.2 (·.1 hs), h1.1 hs]; omega
  · by_cases hc : ∃ j, C.HasConflict a j
    · rw [h3.2 (·.2 hc), h2.1 ⟨hs, hc⟩, h1.2 hs]; omega
    · rw [h3.1 ⟨hs, hc⟩, h2.2 (fun h ↦ hc h.2), h1.2 hs]; omega
end

/-- Knapsack DP lower bound `dp(i, r)` (`T = E = ∅`, `article.tex:301`). -/
def kpDp (L : List ι) (inst : CspInstance ι) (pi_int : ι → ℤ) (K : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => (K : ℤ)
  | i + 1, r => match L[i]? with
    | none => kpDp L inst pi_int K i r
    | some u => if inst.size u ≤ r then min (kpDp L inst pi_int K i r)
        (kpDp L inst pi_int K i (r - inst.size u) - pi_int u) else kpDp L inst pi_int K i r

lemma kpDp_cap_zero (L : List ι) (inst : CspInstance ι) (pi_int : ι → ℤ) (K : ℕ) :
    ∀ i, kpDp L inst pi_int K i 0 = (K : ℤ) := by
  intro i; induction i with | zero => rfl | succ i ih =>
    dsimp [kpDp]; cases L[i]? with
    | none => exact ih
    | some u => dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h
        (Nat.not_le_of_gt (inst.size_pos u))]; exact ih

/-- Total size of selected indices `S` in item sequence `L`. -/
def selWeight (L : List ι) (inst : CspInstance ι) (S : Finset ℕ) : ℕ :=
  ∑ j ∈ S, (L[j]?.map inst.size).getD 0
/-- Total integer dual weight `π^int` of selected indices `S` in `L`. -/
def selPiSum (L : List ι) (pi_int : ι → ℤ) (S : Finset ℕ) : ℤ :=
  ∑ j ∈ S, (L[j]?.map pi_int).getD 0
/-- Pattern formed by selected indices `S` in item sequence `L`. -/
def selPattern (L : List ι) (S : Finset ℕ) [DecidableEq ι] : CspPattern ι :=
  ⟨fun u ↦ (S.filter fun j ↦ L[j]? = some u).card⟩
/-- Pattern obtained by adding one copy of item `u` to `P`. -/
def addItemPat [DecidableEq ι] (P : CspPattern ι) (u : ι) : CspPattern ι :=
  ⟨fun v ↦ P.count v + if v = u then 1 else 0⟩
/-- Pointwise sum of two cutting patterns. -/
def addPat (P Q : CspPattern ι) : CspPattern ι := ⟨fun u ↦ P.count u + Q.count u⟩
/-- Partial pattern dual value `v(Pbar)` (`article.tex:303`). -/
def patValue [Fintype ι] (cuts : Finset (Finset ι)) (pi_int : ι → ℤ)
    (rho_int : Finset ι → ℤ) (Pbar : CspPattern ι) : ℤ :=
  (∑ u : ι, (Pbar.count u : ℤ) * pi_int u) + ∑ T ∈ cuts, if sriPatterns T Pbar then rho_int T else 0

private lemma patternWeight_addItemPat [Fintype ι] [DecidableEq ι] (inst : CspInstance ι)
    (P : CspPattern ι) (u : ι) : patternWeight inst (addItemPat P u) = patternWeight inst P +
      inst.size u := by simp only [patternWeight_def, addItemPat, add_mul, Finset.sum_add_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sel_sum_eq [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (L : List ι) {S : Finset ℕ} (hS : ∀ j ∈ S, j < L.length) (f : ι → M) :
    ∑ j ∈ S, (L[j]?.map f).getD 0 = ∑ u : ι, (selPattern L S).count u • f u := by
  have h1 : ∑ j ∈ S, (L[j]?.map f).getD 0 = ∑ j ∈ S, ∑ u : ι, if L[j]? = some u then f u else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [List.getElem?_eq_getElem (hS j hj)]; simp
  rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ by
    dsimp [selPattern]; rw [← Finset.sum_filter, Finset.sum_const]

lemma kpDp_le_sel (L : List ι) (inst : CspInstance ι) (pi_int : ι → ℤ) (K : ℕ) :
    ∀ (i r : ℕ) (S : Finset ℕ), (∀ j ∈ S, j < i) → selWeight L inst S ≤ r →
      kpDp L inst pi_int K i r ≤ (K : ℤ) - selPiSum L pi_int S := by
  intro i; induction i with
  | zero => intro r S hS _; obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦
      Nat.not_lt_zero j (hS j hj); simp [kpDp, selPiSum]
  | succ i ih =>
    intro r S hS hw; dsimp [kpDp]; by_cases hi : i ∈ S
    · have hS' : ∀ j ∈ S.erase i, j < i := fun j hj ↦
        let hm := Finset.mem_erase.mp hj; Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hS j hm.2)) hm.1
      have hws : selWeight L inst S = (L[i]?.map inst.size).getD 0 +
        selWeight L inst (S.erase i) := (Finset.add_sum_erase S _ hi).symm
      have hps : selPiSum L pi_int S = (L[i]?.map pi_int).getD 0 +
        selPiSum L pi_int (S.erase i) := (Finset.add_sum_erase S _ hi).symm
      cases hLi : L[i]? with
      | none => rw [hLi, Option.map_none, Option.getD_none, zero_add] at hws hps
                rw [hws] at hw; rw [hps]; exact ih r _ hS' hw
      | some u => rw [hLi, Option.map_some, Option.getD_some] at hws hps
                  have hi2 := ih (r - inst.size u) _ hS' (by omega)
                  dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : inst.size u ≤ r) h]
                  exact (min_le_right _ _).trans (by linarith)
    · have ih' := ih r S (fun j hj ↦ Nat.lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (hS j hj)) (fun h ↦ hi (h ▸ hj))) hw
      cases L[i]? with
      | none => exact ih'
      | some _ => dsimp only; split_ifs <;> [exact (min_le_left _ _).trans ih'; exact ih']

/-- **DP Soundness Lower Bound (`article.tex:303`)**. -/
theorem kpDp_lower_bound_completion [Fintype ι] [DecidableEq ι] {inst : CspInstance ι}
    {C : ConflictSpec ι} {cuts : Finset (Finset ι)} {L : List ι} {pi_int : ι → ℤ}
    {rho_int : Finset ι → ℤ} (hrho : ∀ T ∈ cuts, rho_int T ≤ 0) {K i r : ℕ} (hi : i ≤ L.length)
    (Pbar : CspPattern ι) {S : Finset ℕ} (hS : ∀ j ∈ S, j < i) (hw : selWeight L inst S ≤ r)
    (hval : IsValidPattern inst C (addPat Pbar (selPattern L S))) :
    let P : ValidPattern inst C := ⟨addPat Pbar (selPattern L S), hval⟩
    ((kpDp L inst pi_int K i r - patValue cuts pi_int rho_int Pbar : ℤ) : ℝ) ≤
      reducedCost inst C cuts (fun u ↦ (pi_int u : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P := by
  intro P
  have hpi : selPiSum L pi_int S = ∑ u : ι, ((selPattern L S).count u : ℤ) * pi_int u := by
    simpa [selPiSum, nsmul_eq_mul] using sel_sum_eq L (fun j hj ↦ (hS j hj).trans_le hi) pi_int
  have hpi_full : (∑ u : ι, (P.1.count u : ℝ) * pi_int u) =
      ((∑ u : ι, (Pbar.count u : ℤ) * pi_int u + selPiSum L pi_int S : ℤ) : ℝ) := by
    rw [hpi]; push_cast; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by
      have hc : P.1.count u = Pbar.count u + (selPattern L S).count u := rfl
      rw [hc]; push_cast; ring
  have hrho_le : ∑ T ∈ cuts, (if sriPatterns T P.1 then (rho_int T : ℝ) else 0) ≤
      ∑ T ∈ cuts, (if sriPatterns T Pbar then (rho_int T : ℝ) else 0) := by
    refine Finset.sum_le_sum fun T hT ↦ ?_; split_ifs with h1 h2 h2 <;> try exact le_rfl
    · exact_mod_cast hrho T hT
    · rw [sriPatterns_iff] at h1 h2; refine absurd (h2.trans (Finset.card_le_card fun u hu ↦ ?_)) h1
      rw [Finset.mem_filter] at hu ⊢
      have hc : P.1.count u = Pbar.count u + (selPattern L S).count u := rfl; exact ⟨hu.1, by omega⟩
  have hdpR := Int.cast_le (R := ℝ).mpr (kpDp_le_sel L inst pi_int K i r S hS hw)
  rw [reducedCost_def, hpi_full]; dsimp [patValue]; push_cast at hdpR ⊢; linarith

/-- Exactness of `kpDp` on the `I_3` prefix (`article.tex:306`). -/
theorem kpDp_exact_on_I3 [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    {cuts : Finset (Finset ι)} {pi_int : ι → ℤ} {rho_int : Finset ι → ℤ} (K : ℕ) :
    let L := orderedItems inst C cuts rho_int
    ∀ (i r : ℕ), i ≤ (orderedI3 inst C cuts rho_int).length → ∃ S : Finset ℕ,
      (∀ j ∈ S, j < i) ∧ selWeight L inst S ≤ r ∧ kpDp L inst pi_int K i r =
        (K : ℤ) - selPiSum L pi_int S := by
  intro L i r hi; induction i generalizing r with
  | zero => exact ⟨∅, fun j hj ↦ by simp at hj, Nat.zero_le _, by simp [kpDp, selPiSum]⟩
  | succ i ih =>
    have hil := Nat.le_of_succ_le hi; have hltL : i < L.length := Nat.lt_of_lt_of_le hi
      (by dsimp [L, orderedItems]; simp only [List.length_append]; omega)
    let u := L[i]'hltL; have hLi : L[i]? = some u := List.getElem?_eq_getElem hltL
    obtain ⟨S0, hS0, hw0, hdp0⟩ := ih r hil; by_cases hur : inst.size u ≤ r
    · obtain ⟨S1, hS1, hw1, hdp1⟩ := ih (r - inst.size u) hil
      by_cases hmin :
          kpDp L inst pi_int K i r ≤ kpDp L inst pi_int K i (r - inst.size u) - pi_int u
      · exact ⟨S0, fun j hj ↦ Nat.lt_succ_of_lt (hS0 j hj), hw0, by
          dsimp [kpDp]; rw [hLi]; dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hur h, min_eq_left hmin, hdp0]⟩
      · have hi_not : i ∉ S1 := fun h ↦ Nat.lt_irrefl i (hS1 i h)
        refine ⟨insert i S1, fun j hj ↦ (Finset.mem_insert.mp hj).elim (· ▸ Nat.lt_succ_self _)
          (fun hm ↦ Nat.lt_succ_of_lt (hS1 j hm)), ?_, ?_⟩
        · dsimp [selWeight] at hw1 ⊢; rw [Finset.sum_insert hi_not, hLi, Option.map_some,
            Option.getD_some]; omega
        · dsimp [kpDp, selPiSum] at hdp1 ⊢; rw [hLi]; dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hur h, min_eq_right (le_of_not_ge hmin),
            Finset.sum_insert hi_not, hLi, Option.map_some, Option.getD_some]; omega
    · exact ⟨S0, fun j hj ↦ Nat.lt_succ_of_lt (hS0 j hj), hw0, by
        dsimp [kpDp]; rw [hLi]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hur, hdp0]⟩

/-- Largest prefix length `< j` whose last item has size `≠ w`. -/
def skipSameSize (L : List ι) (inst : CspInstance ι) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, w => match L[j]? with
    | none => j + 1
    | some u => if inst.size u = w then skipSameSize L inst j w else j + 1
lemma skipSameSize_le (L : List ι) (inst : CspInstance ι) (w : ℕ) :
    ∀ j, skipSameSize L inst j w ≤ j := by
  intro j; induction j with | zero => exact le_rfl | succ j ih =>
    dsimp [skipSameSize]; cases L[j]? with | none => exact le_rfl | some _ =>
      dsimp only; split_ifs <;> [exact ih.trans (Nat.le_succ _); exact le_rfl]
private lemma take_succ_of_getElem? {L : List ι} {i : ℕ} {u : ι} (h : L[i]? = some u) :
    L.take (i + 1) = L.take i ++ [u] := by rw [List.take_add_one, h]; rfl
private lemma take_count_skipSameSize [DecidableEq ι] (L : List ι) {inst : CspInstance ι}
    (w : ℕ) {x : ι} (hx : inst.size x ≠ w) :
    ∀ j, (L.take j).count x = (L.take (skipSameSize L inst j w)).count x := by
  intro j; induction j with | zero => rfl | succ j ih =>
    dsimp [skipSameSize]; cases hLj : L[j]? with | none => rfl | some v =>
      dsimp only; split_ifs with hv
      · have h0 : ([v] : List ι).count x = 0 :=
          List.count_eq_zero.mpr (by simp [show x ≠ v from fun h ↦ hx (h ▸ hv)])
        rw [take_succ_of_getElem? hLj, List.count_append, h0, add_zero]; exact ih
      · rfl
/-- Number of patterns in pool `B` containing item `j`. -/
def poolCount (j : ι) (B : List (CspPattern ι)) : ℕ := (B.filter fun P ↦ 0 < P.count j).length
private def nrExceeded (nrMax : Option ℕ) (nr : ℕ) : Prop := nrMax.elim False (· < nr)
private def diversityReached (zeta : Option ℕ) (Pbar : CspPattern ι)
    (B : List (CspPattern ι)) : Prop :=
  zeta.elim False (fun z ↦ ∃ j, 0 < Pbar.count j ∧ 2 * z ≤ poolCount j B)
/-- **MultiplePatternGeneration** (`alg::enumeration`, `article.tex:312-365`). -/
noncomputable def multiplePatternGen [Fintype ι] [DecidableEq ι] (inst : CspInstance ι)
    (C : ConflictSpec ι) (cuts : Finset (Finset ι)) (L : List ι) (pi_int : ι → ℤ)
    (rho_int : Finset ι → ℤ) (K : ℕ) (τL τR : ℝ) (nrMax zeta : Option ℕ) :
    ℕ → CspPattern ι → ℕ → List (CspPattern ι) × ℕ → List (CspPattern ι) × ℕ
  | 0, Pbar, _, (B, nr) => (Pbar :: B, nr)
  | i + 1, Pbar, r, (B, nr) => by
    classical
    exact if r = 0 then (Pbar :: B, nr)
      else if nrExceeded nrMax (nr + 1) ∧ ¬ B.isEmpty then (B, nr + 1)
      else match L[i]? with
        | none => (B, nr + 1)
        | some u =>
          let ok := inst.size u ≤ r ∧ ∀ v, 0 < Pbar.count v → ¬ C.HasConflict u v
          let state1 := if ok ∧ ((kpDp L inst pi_int K i (r - inst.size u) -
              patValue cuts pi_int rho_int (addItemPat Pbar u) : ℤ) : ℝ) < τL then
            multiplePatternGen inst C cuts L pi_int rho_int K τL τR nrMax zeta
              i (addItemPat Pbar u) (r - inst.size u) (B, nr + 1) else (B, nr + 1)
          if ok ∧ diversityReached zeta Pbar state1.1 then state1
          else if ((kpDp L inst pi_int K (skipSameSize L inst i (inst.size u)) r -
              patValue cuts pi_int rho_int Pbar : ℤ) : ℝ) < τR then
            multiplePatternGen inst C cuts L pi_int rho_int K τL τR nrMax zeta
              (skipSameSize L inst i (inst.size u)) Pbar r state1 else state1
termination_by i => i
decreasing_by · exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_le (skipSameSize_le _ _ _ _)
/-- Top-level call to `multiplePatternGen` starting from empty pattern and full capacity `W`. -/
noncomputable def searchMultiplePatterns [Fintype ι] [DecidableEq ι] (inst : CspInstance ι)
    (C : ConflictSpec ι) (cuts : Finset (Finset ι)) (L : List ι) (pi_int : ι → ℤ)
    (rho_int : Finset ι → ℤ) (K : ℕ) (τL τR : ℝ) (nrMax zeta : Option ℕ) :
    List (CspPattern ι) := by
  classical
  let P0 : CspPattern ι := ⟨fun _ ↦ 0⟩
  exact if ((kpDp L inst pi_int K L.length inst.capacity -
      patValue cuts pi_int rho_int P0 : ℤ) : ℝ) < max τL τR then (multiplePatternGen inst C cuts
    L pi_int rho_int K τL τR nrMax zeta L.length P0 inst.capacity ([], 0)).1 else []
private lemma reducedCost_eq_K_sub_patValue [Fintype ι] {inst : CspInstance ι}
    {C : ConflictSpec ι} {cuts : Finset (Finset ι)} (pi_int : ι → ℤ) (rho_int : Finset ι → ℤ)
    (K : ℕ) (P : ValidPattern inst C) : reducedCost inst C cuts (fun i ↦ (pi_int i : ℝ))
      (fun T ↦ (rho_int T : ℝ)) K P = (((K : ℤ) - patValue cuts pi_int rho_int P.1 : ℤ) : ℝ) := by
  rw [reducedCost_def]; dsimp [patValue]; push_cast; linarith
private lemma addItemPat_take_count [DecidableEq ι] {L : List ι} {i : ℕ} {u : ι}
    (hLi : L[i]? = some u) (Pbar : CspPattern ι) (x : ι) : (addItemPat Pbar u).count x +
      (L.take i).count x = Pbar.count x + (L.take (i + 1)).count x := by
  rw [take_succ_of_getElem? hLi, List.count_append]; dsimp [addItemPat]; by_cases hxu : x = u
  · subst hxu; rw [List.count_singleton_self]; simp only [↓reduceIte]; omega
  · have h0 : ([u] : List ι).count x = 0 := List.count_eq_zero.mpr (by simp [hxu])
    rw [h0, add_zero]; simp [hxu]
private lemma take_count_le_of_le [BEq ι] (L : List ι) (x : ι) :
    ∀ {k i : ℕ}, k ≤ i → (L.take k).count x ≤ (L.take i).count x := by
  intro k i h; induction k generalizing i L with | zero => simp | succ k ih =>
    cases i with | zero => exact absurd h (Nat.not_succ_le_zero _) | succ i =>
      cases L with | nil => simp | cons a as =>
        simp only [List.take_succ_cons, List.count_cons]
        exact Nat.add_le_add_right (ih as (Nat.le_of_succ_le_succ h)) _
section MpgAux
variable [Fintype ι] [DecidableEq ι]

private def IsPartialState (inst : CspInstance ι) (C : ConflictSpec ι) (L : List ι) (i : ℕ)
    (Pbar : CspPattern ι) (r : ℕ) : Prop := i ≤ L.length ∧ patternWeight inst Pbar + r =
  inst.capacity ∧ (∀ u, Pbar.count u + (L.take i).count u ≤ effectiveDemand inst C u) ∧
  IsValidPattern inst C Pbar

private lemma isPartialState_addItem {inst : CspInstance ι} {C : ConflictSpec ι} {L : List ι}
    {i r : ℕ} {Pbar : CspPattern ι} {u : ι} (hst : IsPartialState inst C L (i + 1) Pbar r)
    (hLi : L[i]? = some u) (hok : inst.size u ≤ r ∧ ∀ v, 0 < Pbar.count v → ¬ C.HasConflict u v) :
    IsPartialState inst C L i (addItemPat Pbar u) (r - inst.size u) := by
  rcases hst with ⟨hiL, hwr, hdem, hval⟩; have hP := isValidPattern_iff_effectiveDemand.mp hval
  have hdem' (x : ι) : (addItemPat Pbar u).count x + (L.take i).count x ≤
      effectiveDemand inst C x := by rw [addItemPat_take_count hLi]; exact hdem x
  refine ⟨Nat.le_of_lt hiL, by rw [patternWeight_addItemPat]; omega, hdem',
    isValidPattern_iff_effectiveDemand.mpr ⟨by rw [patternWeight_addItemPat]; omega,
      fun x ↦ (Nat.le_add_right _ _).trans (hdem' x), fun a b hab hadj ↦ ?_, fun a ha ↦ ?_⟩⟩
  · dsimp [addItemPat]; by_cases ha : a = u <;> by_cases hb : b = u
    · exact absurd (ha.trans hb.symm) hab
    · subst ha; by_cases h0 : Pbar.count b = 0 <;> [exact Or.inr (by simp [hab.symm, h0]);
        exact absurd ((C.hasConflict_iff_of_ne hab).mpr hadj) (hok.2 b (Nat.pos_of_ne_zero h0))]
    · subst hb; by_cases h0 : Pbar.count a = 0 <;> [exact Or.inl (by simp [hab, h0]);
        exact absurd ((C.hasConflict_iff_of_ne hab.symm).mpr hadj.symm)
          (hok.2 a (Nat.pos_of_ne_zero h0))]
    · rcases hP.2.2.1 a b hab hadj with h | h <;> [left; right] <;> simp [ha, hb, h]
  · dsimp [addItemPat]; split_ifs with ha0
    · subst ha0; by_contra hgt
      exact absurd ((C.hasConflict_self_iff a).mpr ha) (hok.2 a (by omega))
    · simpa using hP.2.2.2 a ha

section MpgParams
variable (inst : CspInstance ι) (C : ConflictSpec ι) (cuts : Finset (Finset ι)) (L : List ι)
  (pi_int : ι → ℤ) (rho_int : Finset ι → ℤ) (K : ℕ) (τL τR : ℝ) (nrMax zeta : Option ℕ)

private lemma multiplePatternGen_sound_aux (i : ℕ) (Pbar : CspPattern ι) (r : ℕ)
    (B : List (CspPattern ι)) (nr : ℕ) (hst : IsPartialState inst C L i Pbar r)
    (hdp : ((kpDp L inst pi_int K i r - patValue cuts pi_int rho_int Pbar : ℤ) : ℝ) < max τL τR)
    (hB : ∀ Q ∈ B, ∃ P : ValidPattern inst C, P.1 = Q ∧ reducedCost inst C cuts
      (fun u ↦ (pi_int u : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P < max τL τR) :
    ∀ Q ∈ (multiplePatternGen inst C cuts L pi_int rho_int K τL τR nrMax zeta
        i Pbar r (B, nr)).1, ∃ P : ValidPattern inst C, P.1 = Q ∧ reducedCost inst C cuts
      (fun u ↦ (pi_int u : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P < max τL τR := by
  classical
  induction i using Nat.strong_induction_on generalizing Pbar r B nr with | ind i ih =>
  have hval := hst.2.2.2; cases i with
  | zero =>
    rw [multiplePatternGen.eq_1]; intro Q hQ; rcases List.mem_cons.mp hQ with rfl | hm
    · let P : ValidPattern inst C := ⟨Q, hval⟩
      exact ⟨P, rfl, by rw [reducedCost_eq_K_sub_patValue]; simpa [kpDp] using hdp⟩
    · exact hB Q hm
  | succ i =>
    rw [multiplePatternGen.eq_2]; intro Q hQ; by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte] at hQ; rcases List.mem_cons.mp hQ with rfl | hm
      · let P : ValidPattern inst C := ⟨Q, hval⟩
        exact ⟨P, rfl, by
          rw [reducedCost_eq_K_sub_patValue, ← kpDp_cap_zero L inst pi_int K (i + 1), ← hr0]
          exact hdp⟩
      · exact hB Q hm
    · by_cases hlim : nrExceeded nrMax (nr + 1) ∧ ¬ B.isEmpty = true
      · simp only [hr0, hlim, ↓reduceIte] at hQ; exact hB Q hQ
      · have hiL : i < L.length := hst.1; let u := L[i]'hiL
        have hLi : L[i]? = some u := List.getElem?_eq_getElem hiL
        simp only [hr0, hlim, ↓reduceIte, hLi] at hQ
        set st1 := if (inst.size u ≤ r ∧ ∀ v, 0 < Pbar.count v → ¬ C.HasConflict u v) ∧
              ((kpDp L inst pi_int K i (r - inst.size u) - patValue cuts pi_int rho_int
                (addItemPat Pbar u) : ℤ) : ℝ) < τL then
            multiplePatternGen inst C cuts L pi_int rho_int K τL τR nrMax zeta i
              (addItemPat Pbar u) (r - inst.size u) (B, nr + 1) else (B, nr + 1)
        have hB1 : ∀ Q' ∈ st1.1, ∃ P : ValidPattern inst C, P.1 = Q' ∧ reducedCost inst C cuts
            (fun u ↦ (pi_int u : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P < max τL τR := fun Q' hQ' ↦ by
          dsimp only [st1] at hQ'; split_ifs at hQ' with hL
          · exact ih i (Nat.lt_succ_self i) _ _ B (nr + 1) (isPartialState_addItem hst hLi hL.1)
              (hL.2.trans_le (le_max_left _ _)) hB Q' hQ'
          · exact hB Q' hQ'
        split_ifs at hQ with _ hdpR
        · exact hB1 Q hQ
        · have hkle := (skipSameSize_le L inst (inst.size u) i).trans (Nat.le_succ i)
          have hstk : IsPartialState inst C L (skipSameSize L inst i (inst.size u)) Pbar r :=
            ⟨le_trans hkle hiL, hst.2.1, fun x ↦ (Nat.add_le_add_left
              (take_count_le_of_le L x hkle) _).trans (hst.2.2.1 x), hval⟩
          exact ih _ (Nat.lt_succ_of_le (skipSameSize_le L inst (inst.size u) i)) Pbar r st1.1
            st1.2 hstk (hdpR.trans_le (le_max_right _ _)) hB1 Q hQ
        · exact hB1 Q hQ
private lemma mem_multiplePatternGen_of_mem (i : ℕ) (Pbar : CspPattern ι) (r : ℕ)
    (B : List (CspPattern ι)) (nr : ℕ) {Q : CspPattern ι} (hQ : Q ∈ B) :
    Q ∈ (multiplePatternGen inst C cuts L pi_int rho_int K τL τR nrMax zeta
      i Pbar r (B, nr)).1 := by
  classical
  induction i using Nat.strong_induction_on generalizing Pbar r B nr with | ind i ih =>
  cases i with | zero => rw [multiplePatternGen.eq_1]; exact List.mem_cons_of_mem _ hQ | succ i =>
    rw [multiplePatternGen.eq_2]; by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]; exact List.mem_cons_of_mem _ hQ
    · by_cases hlim : nrExceeded nrMax (nr + 1) ∧ ¬ B.isEmpty = true
      · simp only [hr0, hlim, ↓reduceIte]; exact hQ
      · simp only [hr0, hlim, ↓reduceIte]; cases L[i]? with | none => exact hQ | some u =>
          dsimp only
          set st1 := if (inst.size u ≤ r ∧ ∀ v, 0 < Pbar.count v → ¬ C.HasConflict u v) ∧
                ((kpDp L inst pi_int K i (r - inst.size u) - patValue cuts pi_int rho_int
                  (addItemPat Pbar u) : ℤ) : ℝ) < τL then
              multiplePatternGen inst C cuts L pi_int rho_int K τL τR nrMax zeta i
                (addItemPat Pbar u) (r - inst.size u) (B, nr + 1) else (B, nr + 1)
          have h1 : Q ∈ st1.1 := by
            dsimp only [st1]; split_ifs <;> [exact ih i (Nat.lt_succ_self i) _ _ B _ hQ; exact hQ]
          split_ifs
          · exact h1
          · exact ih _ (Nat.lt_succ_of_le (skipSameSize_le L inst (inst.size u) i)) _ _ _ _ h1
          · exact h1
end MpgParams
end MpgAux

/-- **Soundness of `searchMultiplePatterns` (`article.tex:303, 320, 341, 360`)**. -/
theorem searchMultiplePatterns_sound [Fintype ι] [DecidableEq ι] (inst : CspInstance ι)
    (C : ConflictSpec ι) (cuts : Finset (Finset ι)) (pi_int : ι → ℤ) (rho_int : Finset ι → ℤ)
    (K : ℕ) (τL τR : ℝ) (nrMax zeta : Option ℕ) {Q : CspPattern ι}
    (hQ : Q ∈ searchMultiplePatterns inst C cuts (orderedItems inst C cuts rho_int)
      pi_int rho_int K τL τR nrMax zeta) : ∃ P : ValidPattern inst C, P.1 = Q ∧ reducedCost inst
      C cuts (fun u ↦ (pi_int u : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P < max τL τR := by
  classical
  dsimp [searchMultiplePatterns] at hQ; split_ifs at hQ with hdp0
  · let L := orderedItems inst C cuts rho_int
    have hst0 : IsPartialState inst C L L.length ⟨fun _ ↦ 0⟩ inst.capacity :=
      ⟨le_rfl, by rw [patternWeight_def]; simp, fun u ↦ by
        simp only [List.take_length, zero_add]; exact (orderedItems_count inst C cuts rho_int u).le,
        isValidPattern_iff.mpr ⟨by simp, fun _ ↦ Nat.zero_le _,
          fun _ _ _ _ ↦ Or.inl rfl, fun _ _ ↦ Nat.zero_le _⟩⟩
    exact multiplePatternGen_sound_aux inst C cuts L pi_int rho_int K τL τR nrMax zeta
      L.length ⟨fun _ ↦ 0⟩ inst.capacity [] 0 hst0 hdp0 (fun _ h ↦ by simp at h) Q hQ
  · simp at hQ

private lemma exists_sel_of_le_take_count [DecidableEq ι] (L : List ι) :
    ∀ (i : ℕ) (diff : ι → ℕ), i ≤ L.length → (∀ u, diff u ≤ (L.take i).count u) →
      ∃ S : Finset ℕ, (∀ j ∈ S, j < i) ∧ (∀ u, (selPattern L S).count u = diff u)
  | 0, diff, _, hle => ⟨∅, fun j hj ↦ by simp at hj, fun u ↦ by
      have := hle u; simp only [List.take_zero, List.count_nil, Nat.le_zero] at this
      simp [selPattern, this]⟩
  | i + 1, diff, hiL, hle => by
    let u := L[i]'hiL; have hLi : L[i]? = some u := List.getElem?_eq_getElem hiL
    let diff' : ι → ℕ := fun x ↦ if x = u ∧ 0 < diff u then diff u - 1 else diff x
    have hle' (x : ι) : diff' x ≤ (L.take i).count x := by
      have hx := hle x; rw [take_succ_of_getElem? hLi, List.count_append] at hx; dsimp [diff']
      by_cases hxu : x = u
      · subst hxu; rw [List.count_singleton_self] at hx; simp only [true_and]; split_ifs <;> omega
      · have hc0 : ([u] : List ι).count x = 0 := List.count_eq_zero.mpr (by simp [hxu])
        rw [hc0, add_zero] at hx; simp [hxu, hx]
    obtain ⟨S', hS', hpat⟩ := exists_sel_of_le_take_count L i diff' (Nat.le_of_lt hiL) hle'
    by_cases hdu : 0 < diff u
    · have hi_not : i ∉ S' := fun h ↦ Nat.lt_irrefl i (hS' i h)
      refine ⟨insert i S', fun j hj ↦ (Finset.mem_insert.mp hj).elim (· ▸ Nat.lt_succ_self _)
        (fun hm ↦ Nat.lt_succ_of_lt (hS' j hm)), fun x ↦ ?_⟩
      dsimp [selPattern]; rw [Finset.filter_insert, hLi]
      have hx := hpat x; dsimp [selPattern, diff'] at hx; by_cases hxu : x = u
      · subst hxu; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          Finset.card_insert_of_notMem (by simp [hi_not])]; simp [hdu] at hx; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Option.some.inj h).symm hxu]; simpa [hxu] using hx
    · exact ⟨S', fun j hj ↦ Nat.lt_succ_of_lt (hS' j hj), fun x ↦ by
        have hx := hpat x; dsimp [diff'] at hx; simpa [hdu] using hx⟩

section CompleteAux
variable [Fintype ι] [DecidableEq ι] {inst : CspInstance ι} {C : ConflictSpec ι}
  {cuts : Finset (Finset ι)}

private lemma kpDp_lt_of_reachable {L : List ι} {pi_int : ι → ℤ} {rho_int : Finset ι → ℤ}
    (hrho : ∀ T ∈ cuts, rho_int T ≤ 0) (K : ℕ) (P : ValidPattern inst C) {i r : ℕ}
    (hi : i ≤ L.length) (Pbar : CspPattern ι) (hwr : patternWeight inst Pbar + r = inst.capacity)
    (hcov : ∀ x, Pbar.count x ≤ P.1.count x ∧ P.1.count x ≤ Pbar.count x + (L.take i).count x) :
    ((kpDp L inst pi_int K i r - patValue cuts pi_int rho_int Pbar : ℤ) : ℝ) ≤
      reducedCost inst C cuts (fun u ↦ (pi_int u : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P := by
  obtain ⟨S, hS, hpat⟩ := exists_sel_of_le_take_count L i
    (fun x ↦ P.1.count x - Pbar.count x) hi (fun x ↦ by have := (hcov x).2; omega)
  have hadd : addPat Pbar (selPattern L S) = P.1 := by
    ext x; dsimp [addPat]; rw [hpat x]; have := (hcov x).1; omega
  have hwS : selWeight L inst S ≤ r := by
    have hsw : selWeight L inst S = patternWeight inst (selPattern L S) := by
      rw [patternWeight_def]; simpa [selWeight, smul_eq_mul] using
        sel_sum_eq L (fun j hj ↦ (hS j hj).trans_le hi) inst.size
    have hsum : patternWeight inst (selPattern L S) + patternWeight inst Pbar =
        patternWeight inst P.1 := by
      rw [← hadd, patternWeight_def, patternWeight_def, patternWeight_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [addPat]; ring
    have := (isValidPattern_iff.mp P.2).1; omega
  have hval : IsValidPattern inst C (addPat Pbar (selPattern L S)) := hadd ▸ P.2
  have hdp := kpDp_lower_bound_completion (pi_int := pi_int) (K := K) hrho hi Pbar hS hwS hval
  rwa [show (⟨addPat Pbar (selPattern L S), hval⟩ : ValidPattern inst C) = P from
    ValidPattern.ext hadd] at hdp

private lemma multiplePatternGen_complete_aux (hinj : Function.Injective inst.size) {L : List ι}
    {pi_int : ι → ℤ} {rho_int : Finset ι → ℤ} (hrho : ∀ T ∈ cuts, rho_int T ≤ 0) (K : ℕ)
    (τL τR : ℝ) (P : ValidPattern inst C) (hred : reducedCost inst C cuts (fun u ↦ (pi_int u : ℝ))
      (fun T ↦ (rho_int T : ℝ)) K P < min τL τR) (i : ℕ) (Pbar : CspPattern ι) (r : ℕ)
    (B : List (CspPattern ι)) (nr : ℕ) (hiL : i ≤ L.length)
    (hwr : patternWeight inst Pbar + r = inst.capacity)
    (hcov : ∀ x, Pbar.count x ≤ P.1.count x ∧ P.1.count x ≤ Pbar.count x + (L.take i).count x) :
    P.1 ∈ (multiplePatternGen inst C cuts L pi_int rho_int K τL τR none none
      i Pbar r (B, nr)).1 := by
  classical
  induction i using Nat.strong_induction_on generalizing Pbar r B nr with | ind i ih =>
  cases i with
  | zero =>
    rw [multiplePatternGen.eq_1]
    have heq : Pbar = P.1 := by ext x; have := hcov x; simp at this; omega
    subst heq; exact List.mem_cons_self
  | succ i =>
    rw [multiplePatternGen.eq_2]; by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]
      have heq : Pbar = P.1 := by
        ext x; by_contra hne
        have hsum : patternWeight inst Pbar < patternWeight inst P.1 := by
          rw [patternWeight_def, patternWeight_def]; exact Finset.sum_lt_sum (fun y _ ↦
            Nat.mul_le_mul_right _ (hcov y).1) ⟨x, Finset.mem_univ x,
              Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_ne (hcov x).1 hne) (inst.size_pos x)⟩
        have := (isValidPattern_iff.mp P.2).1; omega
      subst heq; exact List.mem_cons_self
    · have hlim : ¬ (nrExceeded none (nr + 1) ∧ ¬ B.isEmpty = true) := (·.1)
      let u := L[i]'hiL; have hLi : L[i]? = some u := List.getElem?_eq_getElem hiL
      simp only [hr0, hlim, ↓reduceIte, hLi, diversityReached, Option.elim_none, and_false]
      set st1 := if (inst.size u ≤ r ∧ ∀ v, 0 < Pbar.count v → ¬ C.HasConflict u v) ∧
            ((kpDp L inst pi_int K i (r - inst.size u) -
              patValue cuts pi_int rho_int (addItemPat Pbar u) : ℤ) : ℝ) < τL then
          multiplePatternGen inst C cuts L pi_int rho_int K τL τR none none
            i (addItemPat Pbar u) (r - inst.size u) (B, nr + 1) else (B, nr + 1)
      by_cases hneed : Pbar.count u < P.1.count u
      · have hur : inst.size u ≤ r := by
          have hwt : patternWeight inst (addItemPat Pbar u) ≤ patternWeight inst P.1 := by
            rw [patternWeight_def, patternWeight_def]; refine Finset.sum_le_sum fun x _ ↦
              Nat.mul_le_mul_right _ (by dsimp [addItemPat]; split_ifs with hx <;>
                [exact hx ▸ hneed; exact (hcov x).1])
          have := patternWeight_addItemPat inst Pbar u; have := (isValidPattern_iff.mp P.2).1; omega
        have hwr1 : patternWeight inst (addItemPat Pbar u) + (r - inst.size u) =
            inst.capacity := by rw [patternWeight_addItemPat]; omega
        have hconf : ∀ v, 0 < Pbar.count v → ¬ C.HasConflict u v := fun v hv hc ↦ by
          rw [ConflictSpec.hasConflict_def] at hc; rcases hc with ⟨rfl, hsc⟩ | ⟨huv, hadj⟩
          · have := (isValidPattern_iff.mp P.2).2.2.2 u hsc; omega
          · have := Nat.lt_of_lt_of_le hv (hcov v).1; have := Nat.zero_lt_of_lt hneed
            rcases (isValidPattern_iff.mp P.2).2.2.1 u v huv hadj with h0 | h0 <;> omega
        have hcov1 (x : ι) : (addItemPat Pbar u).count x ≤ P.1.count x ∧ P.1.count x ≤
            (addItemPat Pbar u).count x + (L.take i).count x :=
          ⟨by dsimp [addItemPat]; split_ifs with hx <;> [exact hx ▸ hneed; exact (hcov x).1],
           by rw [addItemPat_take_count hLi]; exact (hcov x).2⟩
        have hdpL := (kpDp_lt_of_reachable hrho K P (Nat.le_of_lt hiL) (addItemPat Pbar u)
          hwr1 hcov1).trans_lt (hred.trans_le (min_le_left _ _))
        have hmem1 : P.1 ∈ st1.1 := by
          dsimp only [st1]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨⟨hur, hconf⟩, hdpL⟩ h]
          exact ih i (Nat.lt_succ_self i) _ (r - inst.size u) B (nr + 1)
            (Nat.le_of_lt hiL) hwr1 hcov1
        split_ifs
        · exact mem_multiplePatternGen_of_mem inst C cuts L pi_int rho_int K τL τR none none
            _ Pbar r _ _ hmem1
        · exact hmem1
      · have hP_eq_u : Pbar.count u = P.1.count u := by have := (hcov u).1; omega
        let k := skipSameSize L inst i (inst.size u)
        have hki := skipSameSize_le L inst (inst.size u) i
        have hcov_k (x : ι) : Pbar.count x ≤ P.1.count x ∧
            P.1.count x ≤ Pbar.count x + (L.take k).count x := by
          refine ⟨(hcov x).1, ?_⟩; by_cases hxu : x = u
          · subst hxu; omega
          · have hc0 : ([u] : List ι).count x = 0 := List.count_eq_zero.mpr (by simp [hxu])
            rw [← take_count_skipSameSize L _ (fun h ↦ hxu (hinj h)) i,
              ← add_zero ((L.take i).count x), ← hc0, ← List.count_append,
              ← take_succ_of_getElem? hLi]; exact (hcov x).2
        have hdpR := (kpDp_lt_of_reachable hrho K P (hki.trans (Nat.le_of_lt hiL)) Pbar hwr
          hcov_k).trans_lt (hred.trans_le (min_le_right _ _))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hdpR h]
        exact ih k (Nat.lt_succ_of_le hki) Pbar r st1.1 st1.2 (hki.trans (Nat.le_of_lt hiL))
          hwr hcov_k

/-- **Completeness of exhaustive `searchMultiplePatterns` (`article.tex:303, 308`)**. -/
theorem searchMultiplePatterns_complete (hinj : Function.Injective inst.size) (pi_int : ι → ℤ)
    {rho_int : Finset ι → ℤ} (hrho : ∀ T ∈ cuts, rho_int T ≤ 0) (K : ℕ) (τL τR : ℝ)
    (P : ValidPattern inst C) (hred : reducedCost inst C cuts (fun u ↦ (pi_int u : ℝ))
      (fun T ↦ (rho_int T : ℝ)) K P < min τL τR) : P.1 ∈ searchMultiplePatterns inst C cuts
      (orderedItems inst C cuts rho_int) pi_int rho_int K τL τR none none := by
  classical
  let L := orderedItems inst C cuts rho_int; let P0 : CspPattern ι := ⟨fun _ ↦ 0⟩
  have hcov : ∀ x, P0.count x ≤ P.1.count x ∧
      P.1.count x ≤ P0.count x + (L.take L.length).count x := fun x ↦ ⟨Nat.zero_le _, by
    simp only [P0, zero_add, List.take_length]; rw [orderedItems_count]
    exact (isValidPattern_iff_effectiveDemand.mp P.2).2.1 x⟩
  have hdp0 : ((kpDp L inst pi_int K L.length inst.capacity -
      patValue cuts pi_int rho_int P0 : ℤ) : ℝ) < max τL τR :=
    (kpDp_lt_of_reachable hrho K P le_rfl P0 (by rw [patternWeight_def]; simp [P0]) hcov).trans_lt
      (hred.trans_le ((min_le_left _ _).trans (le_max_left _ _)))
  dsimp [searchMultiplePatterns]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hdp0 h]
  exact multiplePatternGen_complete_aux hinj hrho K τL τR P hred L.length P0 inst.capacity [] 0
    le_rfl (by rw [patternWeight_def]; simp [P0]) hcov

theorem searchMultiplePatterns_empty_certifies (hinj : Function.Injective inst.size)
    (pi_int : ι → ℤ) {rho_int : Finset ι → ℤ} (hrho : ∀ T ∈ cuts, rho_int T ≤ 0) (K : ℕ)
    (τL τR : ℝ) (hempty : searchMultiplePatterns inst C cuts (orderedItems inst C cuts rho_int)
      pi_int rho_int K τL τR none none = []) : ∀ P : ValidPattern inst C, min τL τR ≤
      reducedCost inst C cuts (fun u ↦ (pi_int u : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P := by
  intro P; by_contra hlt; push Not at hlt
  have := searchMultiplePatterns_complete hinj pi_int hrho K τL τR P hlt; rw [hempty] at this
  simp at this
end CompleteAux

/-- **Line 360 behavior (`alg::enumeration`, `article.tex:360`)**: `< 0` on the right branch
while checking `< -K/M` on the left branch admits a pattern with `-K/M ≤ c̄_P < 0`. -/
theorem line360_emits_non_violated_example :
    ∃ (inst : CspInstance (Fin 2)) (C : ConflictSpec (Fin 2)) (cuts : Finset (Finset (Fin 2)))
      (pi_int : Fin 2 → ℤ) (rho_int : Finset (Fin 2) → ℤ) (K M : ℕ) (P : ValidPattern inst C),
      0 < K ∧ 0 < M ∧ P.1 ∈ searchMultiplePatterns inst C cuts (orderedItems inst C cuts rho_int)
        pi_int rho_int K (-(K : ℝ) / M) 0 none none ∧
      -(K : ℝ) / M ≤ reducedCost inst C cuts (fun u ↦ (pi_int u : ℝ))
        (fun T ↦ (rho_int T : ℝ)) K P ∧
      reducedCost inst C cuts (fun u ↦ (pi_int u : ℝ)) (fun T ↦ (rho_int T : ℝ)) K P < 0 := by
  classical
  let inst : CspInstance (Fin 2) := ⟨3, fun i ↦ if i = 0 then 2 else 1, fun _ ↦ 1,
    by decide, fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  let C := ConflictSpec.empty (Fin 2)
  let pi_int : Fin 2 → ℤ := fun i ↦ if i = 0 then 7 else 5
  let rho_int : Finset (Fin 2) → ℤ := fun _ ↦ 0
  have hnc (x j : Fin 2) : ¬ C.HasConflict x j := by
    rw [ConflictSpec.hasConflict_def, ConflictSpec.empty_selfConflict, ConflictSpec.empty_graph]
    simp
  have hsc (x : Fin 2) : x ∉ C.selfConflict := fun h ↦ by
    dsimp [C] at h; rw [ConflictSpec.empty_selfConflict] at h; exact h
  have hnil {l : List (Fin 2)} (h : ∀ x, l.count x = 0) : l = [] := by
    cases l with | nil => rfl | cons x _ => have := h x; simp at this
  have hI3 : orderedI3 inst C ∅ rho_int = [0, 1] := by
    have hc (x : Fin 2) : (orderedI3 inst C ∅ rho_int).count x = 1 := by
      dsimp [orderedI3, inNegCut]; rw [(count_orderedBlock inst C _ x).1
        ⟨fun ⟨_, hT, _⟩ ↦ Finset.notMem_empty _ hT, fun ⟨j, hj⟩ ↦ hnc x j hj⟩]
      fin_cases x <;> simp [effectiveDemand, inst, hsc]
    have hperm : (orderedI3 inst C ∅ rho_int).Perm [0, 1] :=
      List.perm_iff_count.mpr fun x ↦ by rw [hc x]; fin_cases x <;> rfl
    have hpw : (orderedI3 inst C ∅ rho_int).Pairwise (fun a b ↦ inst.size b ≤ inst.size a) := by
      dsimp [orderedI3, orderedBlock]; exact pairwise_sortDescBySize inst _
    have hlen : (orderedI3 inst C ∅ rho_int).length = 2 := hperm.length_eq
    match h : orderedI3 inst C ∅ rho_int with
    | [] | [_] | _ :: _ :: _ :: _ => simp [h] at hlen
    | [x, y] => rw [h, List.pairwise_cons] at hpw; have hxy := hpw.1 y (by simp)
                have hne : x ≠ y := fun h0 ↦ by have := hc x; rw [h, h0] at this; simp at this
                fin_cases x <;> fin_cases y <;>
                  first | exact absurd rfl hne | rfl | (simp [inst] at hxy)
  have hord : orderedItems inst C ∅ rho_int = [0, 1] := by
    dsimp [orderedItems]; rw [hI3, show orderedI2 inst C ∅ rho_int = [] from hnil fun x ↦
      (count_orderedBlock inst C _ x).2 fun ⟨_, j, hj⟩ ↦ hnc x j hj, show orderedI1 inst C ∅
      rho_int = [] from hnil fun x ↦ (count_orderedBlock inst C _ x).2 fun ⟨_, hT, _⟩ ↦
        Finset.notMem_empty _ hT]; rfl
  let Q : CspPattern (Fin 2) := addItemPat ⟨fun _ ↦ 0⟩ 1
  have hQc : Q.count = fun i ↦ if i = 1 then 1 else 0 := by ext i; dsimp [Q, addItemPat]; simp
  let P : ValidPattern inst C := ⟨Q, isValidPattern_iff.mpr ⟨by rw [patternWeight_def]; simp [hQc,
    inst], fun i ↦ by rw [hQc]; fin_cases i <;> decide, fun _ _ _ h ↦ by
      rw [ConflictSpec.empty_graph] at h; exact False.elim h,
    fun _ h ↦ by rw [ConflictSpec.empty_selfConflict] at h; exact False.elim h⟩⟩
  have hrc : reducedCost inst C ∅ (fun u ↦ (pi_int u : ℝ)) (fun T ↦ (rho_int T : ℝ))
      (4 : ℕ) P = -1 := by rw [reducedCost_def]; simp [P, hQc, pi_int]; norm_num
  have hpatQ : patValue ∅ pi_int rho_int Q = 5 := by dsimp [patValue]; simp [hQc, pi_int]
  refine ⟨inst, C, ∅, pi_int, rho_int, 4, 2, P, by decide, by decide, ?_, by rw [hrc]; norm_num,
    by rw [hrc]; norm_num⟩
  change Q ∈ searchMultiplePatterns inst C ∅ (orderedItems inst C ∅ rho_int) pi_int rho_int 4
    (-(4 : ℝ) / 2) 0 none none; rw [hord]; dsimp [searchMultiplePatterns]
  have hdp0 : ((kpDp [0, 1] inst pi_int 4 2 3 - patValue ∅ pi_int rho_int ⟨fun _ ↦ 0⟩ : ℤ) : ℝ)
      < max (-(4 : ℝ) / 2) 0 := by simp [kpDp, patValue, inst, pi_int]
  have h0 (st : List (CspPattern (Fin 2)) × ℕ) : (multiplePatternGen inst C ∅ [0, 1] pi_int
      rho_int 4 (-(4 : ℝ) / 2) 0 none none 0 Q 2 st).1 = Q :: st.1 := by
    rcases st with ⟨B, nr⟩; rw [multiplePatternGen.eq_1]
  have hdiv (Pbar : CspPattern (Fin 2)) (B1 : List (CspPattern (Fin 2))) :
      ¬ diversityReached none Pbar B1 := by simp [diversityReached]
  have hQ1 : Q ∈ (multiplePatternGen inst C ∅ [0, 1] pi_int rho_int 4
      (-(4 : ℝ) / 2) 0 none none 1 Q 2 ([], 1)).1 := by
    have hdpR : ((kpDp [0, 1] inst pi_int 4 0 2 - patValue ∅ pi_int rho_int Q : ℤ) : ℝ) < 0 := by
      rw [show kpDp [0, 1] inst pi_int 4 0 2 = 4 from rfl, hpatQ]; norm_num
    rw [multiplePatternGen.eq_2]; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
      show ¬ (nrExceeded none (1 + 1) ∧ ¬ ([]: List (CspPattern (Fin 2))).isEmpty = true) by
        simp [nrExceeded], show ([0, 1] : List (Fin 2))[0]? = some 0 from rfl, hdiv, and_false,
      show skipSameSize [0, 1] inst 0 (inst.size 0) = 0 from rfl, hdpR]
    rw [h0]; exact List.mem_cons_self
  have hsz1 : inst.size 1 = 1 := rfl
  have hok1 : inst.size 1 ≤ 3 ∧ ∀ v : Fin 2, 0 < (⟨fun _ ↦ 0⟩ : CspPattern (Fin 2)).count v →
      ¬ C.HasConflict 1 v := ⟨by simp [inst], fun _ h ↦ absurd h (lt_irrefl 0)⟩
  have hdpL1 : ((kpDp [0, 1] inst pi_int 4 1 (3 - inst.size 1) - patValue ∅ pi_int rho_int
      (addItemPat ⟨fun _ ↦ 0⟩ 1) : ℤ) : ℝ) < -(4 : ℝ) / 2 := by
    change ((kpDp [0, 1] inst pi_int 4 1 (3 - inst.size 1) - patValue ∅ pi_int rho_int Q : ℤ) :
      ℝ) < -(4 : ℝ) / 2
    rw [hsz1, show (3 - 1 : ℕ) = 2 from rfl, show kpDp [0, 1] inst pi_int 4 1 2 = -3 from rfl,
      hpatQ]; norm_num
  have hskip1 : skipSameSize [0, 1] inst 1 (inst.size 1) = 1 := rfl
  have hdpR1 : ((kpDp [0, 1] inst pi_int 4 1 3 - patValue ∅ pi_int rho_int ⟨fun _ ↦ 0⟩ : ℤ) : ℝ)
      < 0 := by rw [show kpDp [0, 1] inst pi_int 4 1 3 = -3 from rfl]; simp [patValue]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hdp0 h, show inst.capacity = 3 from rfl,
    multiplePatternGen.eq_2]; simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte,
    show ¬ (nrExceeded none (0 + 1) ∧ ¬ ([]: List (CspPattern (Fin 2))).isEmpty = true) by
      simp [nrExceeded], show ([0, 1] : List (Fin 2))[1]? = some 1 from rfl, hdiv, and_false,
    hok1, hdpL1, true_and, hskip1, hdpR1]
  exact mem_multiplePatternGen_of_mem inst C ∅ [0, 1] pi_int rho_int 4
    (-(4 : ℝ) / 2) 0 none none _ _ _ _ _ (by simpa [hsz1, Q] using hQ1)
end MultiplePatternGen

/-! ### 4. SRI Clique Cut Lemma (`sec::cutting_generation`) -/

section SRICliqueCut
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {inst : CspInstance ι} {C : ConflictSpec ι}

/-- **SRI Clique Cut Lemma, Part (a) (`article.tex:375-378`)**. -/
theorem sri_violation_le_sum_affinity {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hi : inst.demand i = 1) (hj : inst.demand j = 1) (hk : inst.demand k = 1)
    {lam : ValidPattern inst C → ℝ} (hnn : ∀ P, 0 ≤ lam P) :
    ∑ P : ValidPattern inst C, (if sriPatterns {i, j, k} P.1 then lam P else 0) ≤
      affinity lam i j + affinity lam j k + affinity lam k i := by
  rw [affinity_ne lam hij, affinity_ne lam hjk, affinity_ne lam hki,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun P _ ↦ ?_
  have hd := (isValidPattern_iff.mp P.2).2.1
  have hai := hi ▸ hd i; have haj := hj ▸ hd j; have hak := hk ▸ hd k; have hl := hnn P
  split_ifs with hsri
  · rw [sriPatterns_iff, card_filter_sri_eq_sum (fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption), Finset.sum_insert (by simp [hij, hki.symm]),
      Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at hsri
    have hp : (1 : ℝ) ≤ (P.1.count i : ℝ) * P.1.count j + P.1.count j * P.1.count k +
        P.1.count k * P.1.count i := by exact_mod_cast (by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hai with _ | _ <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp haj with _ | _ <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hak with _ | _ <;> simp_all :
      1 ≤ P.1.count i * P.1.count j + P.1.count j * P.1.count k + P.1.count k * P.1.count i)
    have := mul_le_mul_of_nonneg_right hp hl; linarith
  · positivity

theorem sri_violated_imp_sum_affinity_gt_one {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k)
    (hki : k ≠ i) (hi : inst.demand i = 1) (hj : inst.demand j = 1) (hk : inst.demand k = 1)
    {lam : ValidPattern inst C → ℝ} (hnn : ∀ P, 0 ≤ lam P)
    (hviol : 1 < ∑ P : ValidPattern inst C, (if sriPatterns {i, j, k} P.1 then lam P else 0)) :
    1 < affinity lam i j + affinity lam j k + affinity lam k i :=
  hviol.trans_le (sri_violation_le_sum_affinity hij hjk hki hi hj hk hnn)

section StripAux
private noncomputable abbrev cov (u : ι) (lam : ValidPattern inst C → ℝ) : ℝ :=
  ∑ P : ValidPattern inst C, (P.1.count u : ℝ) * lam P
private noncomputable abbrev theta (u : ι) (lam : ValidPattern inst C → ℝ) : ℝ :=
  (inst.demand u : ℝ) / cov u lam

private def stripPat (u : ι) (P : ValidPattern inst C) : ValidPattern inst C :=
  ⟨⟨fun v ↦ if v = u then 0 else P.1.count v⟩, by
    have hP := isValidPattern_iff.mp P.2; rw [isValidPattern_iff, patternWeight_def]
    refine ⟨(Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_right _ (by
        dsimp; split_ifs <;> [exact Nat.zero_le _; exact le_rfl])).trans
        (by rw [← patternWeight_def]; exact hP.1),
      fun v ↦ by dsimp; split_ifs <;> [exact Nat.zero_le _; exact hP.2.1 v],
      fun a b hab hadj ↦ by rcases hP.2.2.1 a b hab hadj with h | h <;> [left; right] <;>
        dsimp <;> split_ifs <;> simp [*],
      fun v hv ↦ by dsimp; split_ifs <;> [exact Nat.zero_le _; exact hP.2.2.2 v hv]⟩⟩
private noncomputable def stripOne (u : ι) (lam : ValidPattern inst C → ℝ)
    (Q : ValidPattern inst C) : ℝ := by
  classical
  exact if cov u lam ≤ inst.demand u then lam Q else theta u lam * lam Q +
    (1 - theta u lam) * ∑ P : ValidPattern inst C, if Q = stripPat u P then lam P else 0
private lemma stripOne_sum_eq (u : ι) (lam : ValidPattern inst C → ℝ)
    (hgt : (inst.demand u : ℝ) < cov u lam) (f : ValidPattern inst C → ℝ) :
    ∑ Q : ValidPattern inst C, f Q * stripOne u lam Q =
      theta u lam * (∑ P, f P * lam P) + (1 - theta u lam) * (∑ P, f (stripPat u P) * lam P) := by
  classical
  have h1 (Q) : f Q * stripOne u lam Q = theta u lam * (f Q * lam Q) +
      (1 - theta u lam) * ∑ P, if Q = stripPat u P then f Q * lam P else 0 := by
    dsimp [stripOne]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]
    have hm : f Q * (∑ P, if Q = stripPat u P then lam P else 0) =
        ∑ P, if Q = stripPat u P then f Q * lam P else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [mul_add, ← hm]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; congr 1
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun P _ ↦ by simp
private lemma stripOne_sum_le (u : ι) {lam : ValidPattern inst C → ℝ} (hnn : ∀ P, 0 ≤ lam P)
    (hgt : (inst.demand u : ℝ) < cov u lam) {f : ValidPattern inst C → ℝ}
    (hf : ∀ P, f (stripPat u P) ≤ f P) :
    ∑ Q : ValidPattern inst C, f Q * stripOne u lam Q ≤ ∑ P : ValidPattern inst C, f P * lam P := by
  have hS : 0 < cov u lam := lt_of_le_of_lt (Nat.cast_nonneg _) hgt
  have hm := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_right (hf P) (hnn P)) (sub_nonneg.mpr ((div_lt_one hS).mpr hgt).le)
  rw [stripOne_sum_eq u lam hgt f]; linarith
private lemma stripOne_preserves {cuts : Finset (Finset ι)} (u : ι)
    {lam : ValidPattern inst C → ℝ} (hP : IsLmPrimalFeasible inst C cuts lam) :
    IsLmPrimalFeasible inst C cuts (stripOne u lam) ∧ lmPrimalObj (stripOne u lam) =
      lmPrimalObj lam ∧ cov u (stripOne u lam) = inst.demand u ∧
      (∀ v, v ≠ u → cov v (stripOne u lam) = cov v lam) ∧
      (∀ a b, a ≠ b → affinity (stripOne u lam) a b ≤ affinity lam a b) := by
  classical
  rw [isLmPrimalFeasible_def] at hP ⊢; by_cases hle : cov u lam ≤ inst.demand u
  · rw [show stripOne u lam = lam from funext fun Q ↦ ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    exact ⟨hP, rfl, le_antisymm hle (hP.2.1 u), fun _ _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩
  · have hgt : (inst.demand u : ℝ) < cov u lam := lt_of_not_ge hle
    have hS : 0 < cov u lam := lt_of_le_of_lt (Nat.cast_nonneg _) hgt
    have h1θ : 0 ≤ 1 - theta u lam := sub_nonneg.mpr ((div_lt_one hS).mpr hgt).le
    have hnn (Q) : 0 ≤ stripOne u lam Q := by
      dsimp [stripOne]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      exact add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hS.le) (hP.1 Q))
        (mul_nonneg h1θ (Finset.sum_nonneg fun P _ ↦ by split_ifs <;> [exact hP.1 P; exact le_rfl]))
    have hcov (w) : cov w (stripOne u lam) = if w = u then (inst.demand u : ℝ) else cov w lam := by
      have hs := stripOne_sum_eq u lam hgt (fun Q ↦ (Q.1.count w : ℝ))
      dsimp [cov] at hs ⊢; by_cases hwu : w = u
      · subst hwu; simp only [↓reduceIte, hs]; simp_rw [show ∀ P : ValidPattern inst C,
          (stripPat w P).1.count w = 0 from fun P ↦ by simp [stripPat], Nat.cast_zero, zero_mul,
          Finset.sum_const_zero, mul_zero, add_zero]; dsimp [theta, cov]
        rw [div_mul_cancel₀ _ hS.ne']
      · simp_rw [show ∀ P : ValidPattern inst C, (stripPat u P).1.count w = P.1.count w from
          fun P ↦ by simp [stripPat, hwu]] at hs; simp only [hwu, ↓reduceIte]; rw [hs]; ring
    have hsri (T) (hT : T ∈ cuts) :
        ∑ Q, (if sriPatterns T Q.1 then stripOne u lam Q else 0) ≤ 1 := by
      have hm := stripOne_sum_le u hP.1 hgt (f := fun Q ↦ if sriPatterns T Q.1 then (1 : ℝ) else 0)
        fun P ↦ by split_ifs with h1 h2 h2 <;> try exact le_rfl
                   · rw [sriPatterns_iff] at h1 h2; refine absurd (h1.trans (Finset.card_le_card
                       fun v hv ↦ ?_)) h2; rw [Finset.mem_filter] at hv ⊢
                     exact ⟨hv.1, by dsimp [stripPat] at hv; split_ifs at hv <;> omega⟩
                   · norm_num
      simpa [ite_mul] using hm.trans (by simpa [ite_mul] using hP.2.2 T hT)
    have haff (a b) (hab : a ≠ b) : affinity (stripOne u lam) a b ≤ affinity lam a b := by
      rw [affinity_ne _ hab, affinity_ne _ hab]; simpa [mul_assoc] using stripOne_sum_le u hP.1 hgt
        (f := fun Q ↦ (Q.1.count a : ℝ) * Q.1.count b) fun P ↦ mul_le_mul
          (Nat.cast_le.mpr (by dsimp [stripPat]; split_ifs <;> omega))
          (Nat.cast_le.mpr (by dsimp [stripPat]; split_ifs <;> omega))
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine ⟨⟨hnn, fun v ↦ by by_cases hvu : v = u <;> simp [hcov, hvu, hP.2.1 v], hsri⟩, ?_,
      by simpa using hcov u, fun v hv ↦ by simpa [hv] using hcov v, haff⟩
    have hs := stripOne_sum_eq u lam hgt (fun _ ↦ 1)
    simp only [one_mul, lmPrimalObj_def] at hs ⊢; rw [hs]; ring
private noncomputable def stripList :
    List ι → (ValidPattern inst C → ℝ) → (ValidPattern inst C → ℝ)
  | [], lam => lam | u :: us, lam => stripList us (stripOne u lam)
private lemma stripList_cov_of_notMem {cuts : Finset (Finset ι)} (v : ι) :
    ∀ (l : List ι) (lam : ValidPattern inst C → ℝ), IsLmPrimalFeasible inst C cuts lam → v ∉ l →
      cov v (stripList l lam) = cov v lam
  | [], _, _, _ => rfl
  | w :: ws, lam, hP, hvn => by
    obtain ⟨h1, _, _, hv1, _⟩ := stripOne_preserves w hP
    exact (stripList_cov_of_notMem v ws _ h1 (fun h ↦ hvn (List.mem_cons_of_mem _ h))).trans
      (hv1 v (fun h ↦ hvn (h ▸ List.mem_cons_self)))
private lemma stripList_preserves {cuts : Finset (Finset ι)} :
    ∀ (l : List ι) (lam : ValidPattern inst C → ℝ), IsLmPrimalFeasible inst C cuts lam →
      IsLmPrimalFeasible inst C cuts (stripList l lam) ∧ lmPrimalObj (stripList l lam) =
        lmPrimalObj lam ∧ (∀ u ∈ l, cov u (stripList l lam) = inst.demand u) ∧
        (∀ a b, a ≠ b → affinity (stripList l lam) a b ≤ affinity lam a b)
  | [], lam, hP => ⟨hP, rfl, fun _ h ↦ by simp at h, fun _ _ _ ↦ le_rfl⟩
  | u :: us, lam, hP => by
    obtain ⟨h1, hobj1, hu1, _, haff1⟩ := stripOne_preserves u hP
    obtain ⟨h2, hobj2, hus2, haff2⟩ := stripList_preserves us (stripOne u lam) h1
    refine ⟨h2, hobj2.trans hobj1, fun v hv ↦ ?_,
      fun a b hab ↦ (haff2 a b hab).trans (haff1 a b hab)⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · by_cases hm : v ∈ us; · exact hus2 v hm
      · exact (stripList_cov_of_notMem v us _ h1 hm).trans hu1
    · exact hus2 v hmem
end StripAux

/-- Equal-objective exact-coverage conversion preserving LM feasibility (`article.tex:378`). -/
noncomputable def toExactCoverage (inst : CspInstance ι) (C : ConflictSpec ι)
    (lam : ValidPattern inst C → ℝ) : ValidPattern inst C → ℝ := stripList Finset.univ.toList lam
theorem toExactCoverage_spec {cuts : Finset (Finset ι)} {lam : ValidPattern inst C → ℝ}
    (hP : IsLmPrimalFeasible inst C cuts lam) : IsLmPrimalFeasible inst C cuts
      (toExactCoverage inst C lam) ∧ lmPrimalObj (toExactCoverage inst C lam) = lmPrimalObj lam ∧
      (∀ u, ∑ P, (P.1.count u : ℝ) * toExactCoverage inst C lam P = inst.demand u) ∧
      (∀ a b, a ≠ b → affinity (toExactCoverage inst C lam) a b ≤ affinity lam a b) :=
  let ⟨h1, h2, h3, h4⟩ := stripList_preserves Finset.univ.toList lam hP
  ⟨h1, h2, fun u ↦ h3 u (Finset.mem_toList.mpr (Finset.mem_univ u)), h4⟩

/-- **SRI Clique Cut Lemma, Part (b) (`article.tex:375-378`)**. -/
theorem sri_clique_cut_no_bound_improvement {cuts : Finset (Finset ι)} {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (hi : inst.demand i = 1) (hj : inst.demand j = 1)
    (hk : inst.demand k = 1) {lam : ValidPattern inst C → ℝ}
    (hP : IsLmPrimalFeasible inst C cuts lam) (h1pos : (affinity lam i j ≤ 0 ∧
      affinity lam j k ≤ 0) ∨ (affinity lam j k ≤ 0 ∧ affinity lam k i ≤ 0) ∨
      (affinity lam k i ≤ 0 ∧ affinity lam i j ≤ 0)) : let lam' := toExactCoverage inst C lam
    IsLmPrimalFeasible inst C (insert {i, j, k} cuts) lam' ∧
      (∀ u, ∑ P, (P.1.count u : ℝ) * lam' P = inst.demand u) ∧
      lmPrimalObj lam' = lmPrimalObj lam := by
  intro lam'; obtain ⟨hP', hobj, hexact, haff⟩ := toExactCoverage_spec hP
  have hP'_un := (isLmPrimalFeasible_def inst C cuts lam').mp hP'
  have hpair (a b) (hab : a ≠ b) (ha : inst.demand a = 1) (hb : inst.demand b = 1) :
      affinity lam' a b ≤ 1 := by
    rw [affinity_ne _ hab]
    have hle : ∑ P : ValidPattern inst C, (P.1.count a : ℝ) * P.1.count b * lam' P ≤
        ∑ P : ValidPattern inst C, (P.1.count a : ℝ) * lam' P := Finset.sum_le_sum fun P _ ↦ by
      have hcb : (P.1.count b : ℝ) ≤ 1 := by
        exact_mod_cast (by have := (isValidPattern_iff.mp P.2).2.1 b; omega : P.1.count b ≤ 1)
      exact mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left hcb (Nat.cast_nonneg (P.1.count a))) (hP'_un.1 P)
    exact hle.trans_eq (by rw [hexact a, ha]; norm_num)
  have hsum_le : affinity lam' i j + affinity lam' j k + affinity lam' k i ≤ 1 := by
    rcases h1pos with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [hpair i j hij hi hj,
      hpair j k hjk hj hk, hpair k i hki hk hi, haff i j hij, haff j k hjk, haff k i hki]
  have hsri_cut := (sri_violation_le_sum_affinity hij hjk hki hi hj hk hP'_un.1).trans hsum_le
  rw [isLmPrimalFeasible_def]; exact ⟨⟨hP'_un.1, hP'_un.2.1, fun T hT ↦
    (Finset.mem_insert.mp hT).elim (· ▸ hsri_cut) (hP'_un.2.2 T)⟩, hexact, hobj⟩
end SRICliqueCut

/-! ### 5. Waste Optimization at Root (`app::waste`, `rule::root`, `lemma:root`) -/

section RootWaste
variable {ι : Type*}

/-- Max allowed waste `R^r_max = z(λ') * W - W_sum` (`rule::root`, `article.tex:891`). -/
def rootMaxWaste (W Ws : ℕ) (z_lam' : ℝ) : ℝ := z_lam' * (W : ℝ) - (Ws : ℝ)
@[simp] lemma rootMaxWaste_apply (W Ws : ℕ) (z_lam' : ℝ) :
    rootMaxWaste W Ws z_lam' = z_lam' * (W : ℝ) - (Ws : ℝ) := by rfl

/-- Waste-restricted LM primal feasibility (`article.tex:891`). -/
def IsWasteRestrictedLmPrimalFeasible [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (Rmax : ℝ) (lam : ValidPattern inst C → ℝ) : Prop :=
  IsLmPrimalFeasible inst C cuts lam ∧
    ∀ P : ValidPattern inst C, Rmax < (patternWaste inst P.1 : ℝ) → lam P = 0
@[simp] lemma isWasteRestrictedLmPrimalFeasible_iff [Fintype ι] {inst : CspInstance ι}
    {C : ConflictSpec ι} {cuts : Finset (Finset ι)} {Rmax : ℝ} {lam : ValidPattern inst C → ℝ} :
    IsWasteRestrictedLmPrimalFeasible inst C cuts Rmax lam ↔ IsLmPrimalFeasible inst C cuts lam ∧
      ∀ P : ValidPattern inst C, Rmax < (patternWaste inst P.1 : ℝ) → lam P = 0 := by rfl

section
variable [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι} {cuts : Finset (Finset ι)}

theorem rootMaxWaste_nonneg_of_feasible {lam : ValidPattern inst C → ℝ}
    (hP : IsLmPrimalFeasible inst C cuts lam) :
    0 ≤ rootMaxWaste inst.capacity (totalSize inst) (lmPrimalObj lam) := by
  rw [isLmPrimalFeasible_def] at hP
  rw [rootMaxWaste_apply, sub_nonneg, totalSize_def, lmPrimalObj_def, Finset.sum_mul]; push_cast
  have h1 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_right
    (hP.2.1 i) (Nat.cast_nonneg (inst.size i))).trans_eq
    (by simp_rw [Finset.sum_mul]; exact Finset.sum_comm)
  refine h1.trans (Finset.sum_le_sum fun P _ ↦ ?_)
  have hw : (∑ i : ι, (P.1.count i : ℝ) * inst.size i) ≤ inst.capacity := by
    have := (isValidPattern_iff.mp P.2).1; rw [patternWeight_def] at this; exact_mod_cast this
  have hrew : ∑ i : ι, (P.1.count i : ℝ) * lam P * inst.size i =
      (∑ i, (P.1.count i : ℝ) * inst.size i) * lam P := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hrew ▸ (mul_le_mul_of_nonneg_right hw (hP.1 P)).trans_eq (mul_comm _ _)

theorem waste_restricted_safe_lower_bound {Rmax : ℝ} {K : ℕ} (hK : 0 < K) {pi_dim : ι → ℝ}
    {rho_dim : Finset ι → ℝ} {B : ℝ} (hpi : ∀ i, 0 ≤ pi_dim i) (hrho : ∀ T ∈ cuts, rho_dim T ≤ 0)
    (hB : ∀ P : ValidPattern inst C, (patternWaste inst P.1 : ℝ) ≤ Rmax →
      B / K ≤ reducedCost inst C cuts pi_dim rho_dim 1 P) (hBK : B < K)
    {lam : ValidPattern inst C → ℝ} (hP : IsWasteRestrictedLmPrimalFeasible inst C cuts Rmax lam) :
    zSafe inst cuts pi_dim rho_dim B K ≤ lmPrimalObj lam := by
  rw [isWasteRestrictedLmPrimalFeasible_iff] at hP
  have hP0 := (isLmPrimalFeasible_def inst C cuts lam).mp hP.1
  have hden : 0 < 1 - B / (K : ℝ) := sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hK)).mpr hBK)
  have hdual : lmDualObj inst cuts pi_dim rho_dim ≤ ∑ P : ValidPattern inst C, ((∑ i : ι,
      (P.1.count i : ℝ) * pi_dim i) + (∑ T ∈ cuts, if sriPatterns T P.1 then rho_dim T else 0)) *
      lam P := by
    have ha := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_right (hP0.2.1 i) (hpi i)
    have hb := Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonpos_right (hP0.2.2 T hT) (hrho T hT)
    simp_rw [one_mul] at hb; rw [lmDualObj_def]; refine (add_le_add ha hb).trans_eq ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := cuts), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_; rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have h2 : ∑ P : ValidPattern inst C, ((∑ i : ι, (P.1.count i : ℝ) * pi_dim i) +
      (∑ T ∈ cuts, if sriPatterns T P.1 then rho_dim T else 0)) * lam P ≤
      (1 - B / (K : ℝ)) * lmPrimalObj lam := by
    rw [lmPrimalObj_def, Finset.mul_sum]; refine Finset.sum_le_sum fun P _ ↦ ?_
    by_cases hR : (patternWaste inst P.1 : ℝ) ≤ Rmax
    · have hBP := hB P hR; rw [reducedCost_def] at hBP
      exact mul_le_mul_of_nonneg_right (by linarith) (hP0.1 P)
    · simp [hP.2 P (lt_of_not_ge hR)]
  rw [zSafe_apply, div_le_iff₀' hden]; exact hdual.trans h2

/-- **Root Waste Lemma (`lemma:root`, `article.tex:896-900`)**. -/
theorem root_waste_lemma {z_lam' z_safe_R : ℝ}
    (hlb : ∀ lam : ValidPattern inst C → ℝ, IsWasteRestrictedLmPrimalFeasible inst C cuts
      (rootMaxWaste inst.capacity (totalSize inst) z_lam') lam → z_safe_R ≤ lmPrimalObj lam)
    (hceil : ⌈z_safe_R⌉ ≤ ⌈z_lam'⌉) {x : ValidPattern inst C → ℕ}
    (hx : IsScfIntFeasible inst C cuts x) : ⌈z_safe_R⌉ ≤ (scfIntObj x : ℤ) := by
  let Rmax := rootMaxWaste inst.capacity (totalSize inst) z_lam'
  by_cases hall : ∀ P : ValidPattern inst C, 0 < x P → (patternWaste inst P.1 : ℝ) ≤ Rmax
  · obtain ⟨hlam0, hobj⟩ := scfInt_to_lmPrimal hx
    exact Int.ceil_le.mpr ((hlb _ (isWasteRestrictedLmPrimalFeasible_iff.mpr ⟨hlam0, fun P hR ↦ by
      by_contra hne; exact absurd (hall P (Nat.pos_of_ne_zero (by simpa using hne)))
        hR.not_ge⟩)).trans_eq hobj)
  · push Not at hall; obtain ⟨P0, hP0pos, hP0gt⟩ := hall; rw [isScfIntFeasible_def] at hx
    have hcov_wt : (totalSize inst : ℝ) ≤ ∑ P : ValidPattern inst C, (x P : ℝ) *
        patternWeight inst P.1 := by
      rw [totalSize_def]; push_cast
      refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by
        have h := (Nat.cast_le (α := ℝ)).mpr (hx.1 i); push_cast at h; exact h)
        (Nat.cast_nonneg _)).trans_eq ?_
      simp_rw [Finset.sum_mul, patternWeight_def]; push_cast; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun P _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hwaste_gt : Rmax < ∑ P : ValidPattern inst C, (x P : ℝ) * patternWaste inst P.1 := by
      have h1 : (patternWaste inst P0.1 : ℝ) ≤ (x P0 : ℝ) * patternWaste inst P0.1 := by
        nlinarith [show (1 : ℝ) ≤ x P0 from by exact_mod_cast hP0pos,
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ patternWaste inst P0.1)]
      exact hP0gt.trans_le (h1.trans (Finset.single_le_sum (f := fun P : ValidPattern inst C ↦
        (x P : ℝ) * patternWaste inst P.1) (fun P _ ↦ by positivity) (Finset.mem_univ P0)))
    have hW : ((scfIntObj x : ℤ) : ℝ) * inst.capacity = (∑ P : ValidPattern inst C,
        (x P : ℝ) * patternWeight inst P.1) + ∑ P, (x P : ℝ) * patternWaste inst P.1 := by
      rw [scfIntObj_def]; push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      have hcap : (patternWeight inst P.1 : ℝ) + patternWaste inst P.1 = inst.capacity := by
        exact_mod_cast patternWeight_add_waste_eq P.2
      rw [← hcap]; ring
    have hvol : z_lam' * inst.capacity < ((scfIntObj x : ℤ) : ℝ) * inst.capacity := by
      have : (totalSize inst : ℝ) + Rmax = z_lam' * inst.capacity := by
        dsimp [Rmax]; rw [rootMaxWaste_apply]; ring
      linarith
    exact hceil.trans (Int.ceil_le.mpr ((mul_lt_mul_iff_left₀ (Nat.cast_pos.mpr inst.cap_pos)).mp
      hvol).le)
end
/-- Waste-restricted DP (`article.tex:902`): `dp(0, r) = K` if `r ≤ Rmax`, else `⊤`. -/
noncomputable def kpDpWaste (L : List ι) (inst : CspInstance ι) (pi_int : ι → ℤ) (K : ℕ)
    (Rmax : ℝ) : ℕ → ℕ → WithTop ℤ
  | 0, r => by classical exact if (r : ℝ) ≤ Rmax then ((K : ℤ) : WithTop ℤ) else ⊤
  | i + 1, r => match L[i]? with
    | none => kpDpWaste L inst pi_int K Rmax i r
    | some u => if inst.size u ≤ r then min (kpDpWaste L inst pi_int K Rmax i r)
        (match kpDpWaste L inst pi_int K Rmax i (r - inst.size u) with
          | ⊤ => ⊤ | (v : ℤ) => ((v - pi_int u : ℤ) : WithTop ℤ))
      else kpDpWaste L inst pi_int K Rmax i r
theorem kpDpWaste_le_sel (L : List ι) (inst : CspInstance ι) (pi_int : ι → ℤ) (K : ℕ)
    (Rmax : ℝ) : ∀ (i r : ℕ) (S : Finset ℕ), (∀ j ∈ S, j < i) → selWeight L inst S ≤ r →
      ((r - selWeight L inst S : ℕ) : ℝ) ≤ Rmax →
      kpDpWaste L inst pi_int K Rmax i r ≤ (((K : ℤ) - selPiSum L pi_int S : ℤ) : WithTop ℤ) := by
  intro i; induction i with
  | zero =>
    classical intro r S hS _ hR
    obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ Nat.not_lt_zero j (hS j hj)
    dsimp [kpDpWaste]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [selWeight] using hR) h]
    simp [selPiSum]
  | succ i ih =>
    intro r S hS hw hR; dsimp [kpDpWaste]; by_cases hi : i ∈ S
    · have hS' : ∀ j ∈ S.erase i, j < i := fun j hj ↦
        let hm := Finset.mem_erase.mp hj; Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hS j hm.2)) hm.1
      have hws : selWeight L inst S = (L[i]?.map inst.size).getD 0 +
        selWeight L inst (S.erase i) := (Finset.add_sum_erase S _ hi).symm
      have hps : selPiSum L pi_int S = (L[i]?.map pi_int).getD 0 +
        selPiSum L pi_int (S.erase i) := (Finset.add_sum_erase S _ hi).symm
      cases hLi : L[i]? with
      | none => rw [hLi, Option.map_none, Option.getD_none, zero_add] at hws hps
                rw [hws] at hw hR; rw [hps]; exact ih r _ hS' hw hR
      | some u =>
        rw [hLi, Option.map_some, Option.getD_some] at hws hps
        have hR' : ((r - inst.size u - selWeight L inst (S.erase i) : ℕ) : ℝ) ≤ Rmax := by
          rwa [Nat.sub_sub, ← hws]
        have ih' := ih (r - inst.size u) _ hS' (by omega) hR'
        dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : inst.size u ≤ r) h]
        refine (min_le_right _ _).trans ?_
        cases hdp : kpDpWaste L inst pi_int K Rmax i (r - inst.size u) with
        | top => rw [hdp] at ih'; exact absurd ih' (not_le_of_gt (WithTop.coe_lt_top _))
        | coe v => rw [hdp, WithTop.coe_le_coe] at ih'; exact WithTop.coe_le_coe.mpr (by linarith)
    · have ih' := ih r S (fun j hj ↦ Nat.lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (hS j hj)) (fun h ↦ hi (h ▸ hj))) hw hR
      cases L[i]? with | none => exact ih' | some _ =>
        dsimp only; split_ifs <;> [exact (min_le_left _ _).trans ih'; exact ih']
end RootWaste
end Papers.arxiv_2308_03595
