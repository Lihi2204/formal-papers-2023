module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2305_00722.AssociatedFans
public import Papers.arxiv_2305_00722.EgyptianFraction

import Mathlib.Algebra.DirectSum.Module
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_00722.FundamentalEquation

/-!
# Jordan's Theorem on Finite Linear Groups (`arXiv:2305.00722`, Sections 1, 2, and 4)

Formalization of Section 4 (`\label{sec4}`, lines 417–449) and the main theorems and remarks from
Sections 1–2 (lines 128–130, 177, 210–257) of Emmanuel Breuillard's exposition of Jordan's original
proof of his theorem on finite subgroups of $\mathrm{GL}_n(\mathbb{C})$ (`arXiv:2305.00722`),
proved under standard Lean axioms:

1. **Explicit inductive bounds** (`jordanMN`, `jordanM`, `jordanN`, `jordanJ`): explicit dimension
   constants independent of the base field $K$ and universe level, with positivity lemmas.
2. **Full induction (`jordanIndHyp_all`)**: completing the proof of Theorem `\ref{main2}` via
   `jordan_fundamental_equation`, `normal_and_relIndex_le_of_q_eq_g`, `egyptian_fraction_bound`,
   and `equivalence_main1_to_main2`.
3. **Main theorems (`thm_main2_field`, `thm_main2`, `thm_main2_exists`, `thm_main1_field`,
   `thm_main1_of_ringHom`, `thm_main1_of_algClosure`, `thm_main1`)**: Jordan's theorem in both the
   maximal $M$-fan form and the normal abelian subgroup form over arbitrary fields (when elements
   are diagonalizable over $K$, a field extension $L$, or $\overline{K}$) and over $\mathbb{C}$.
4. **Remarks 5 and 6 (`IsPrimitiveLinearGroup`, `remark5_primitivity`,
   `remark6_rootTorus_normalizer`)**: scalar reduction for primitive finite linear groups and
   normalizer/index properties of the minimal root torus $S_{\mathcal{F}}$.
-/

public section

namespace Papers.arxiv_2305_00722

open Matrix

/-! ### 1. Monotonicity of `egyptianBound` and explicit Jordan constants -/

section BoundsAndConstants

/-- Left monotonicity of `egyptianBound` in the term count `k` whenever `1 ≤ a`. -/
theorem egyptianBound_mono_left {k₁ k₂ a : ℕ} (ha : 1 ≤ a) (hk : k₁ ≤ k₂) :
    egyptianBound k₁ a ≤ egyptianBound k₂ a := by
  rw [egyptianBound_def, egyptianBound_def]
  have hbase : k₁.factorial * a ≤ k₂.factorial * a :=
    Nat.mul_le_mul_right a (Nat.factorial_le hk)
  have hpow : 2 ^ k₁ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hk
  have hbase_pos : 1 ≤ k₂.factorial * a := Nat.mul_pos (Nat.factorial_pos k₂) ha
  calc (k₁.factorial * a) ^ (2 ^ k₁)
      ≤ (k₂.factorial * a) ^ (2 ^ k₁) := Nat.pow_le_pow_left hbase _
    _ ≤ (k₂.factorial * a) ^ (2 ^ k₂) := Nat.pow_le_pow_right hbase_pos hpow

/-- Mutual explicit inductive constants `(M(n), N(n))` for Jordan's theorem in dimension `n`. -/
@[expose] def jordanMN : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | 1 => (2, 1)
  | m + 2 =>
    let M_prev : ℕ → ℕ := fun r ↦ if _ : r < m + 2 then (jordanMN r).1 else 2
    let N_prev : ℕ → ℕ := fun r ↦ if _ : r < m + 2 then (jordanMN r).2 else 1
    let M₀ := jordanStepM M_prev N_prev (m + 2)
    let N₀ := jordanStepFanIndex N_prev (m + 2) M₀
    let B := (m + 2).factorial * N₀
    let K₀ := 2 * B
    let A := B.factorial
    let J := max B (egyptianBound K₀ A)
    let M_fin := max M₀ (J + 1)
    let N_fin := J * (M_fin - 1) ^ (m + 1)
    (M_fin, N_fin)

@[simp] theorem jordanMN_zero : jordanMN 0 = (2, 1) := by rw [jordanMN]
@[simp] theorem jordanMN_one : jordanMN 1 = (2, 1) := by rw [jordanMN]

/-- Recursive step equation for `jordanMN (m + 2)`. -/
theorem jordanMN_succ_succ (m : ℕ) :
    jordanMN (m + 2) =
      let M_prev : ℕ → ℕ := fun r ↦ if _ : r < m + 2 then (jordanMN r).1 else 2
      let N_prev : ℕ → ℕ := fun r ↦ if _ : r < m + 2 then (jordanMN r).2 else 1
      let M₀ := jordanStepM M_prev N_prev (m + 2)
      let N₀ := jordanStepFanIndex N_prev (m + 2) M₀
      let B := (m + 2).factorial * N₀
      let K₀ := 2 * B
      let A := B.factorial
      let J := max B (egyptianBound K₀ A)
      let M_fin := max M₀ (J + 1)
      let N_fin := J * (M_fin - 1) ^ (m + 1)
      (M_fin, N_fin) := by
  rw [jordanMN]

/-- Explicit fan threshold constant `M(n)` in Jordan's theorem (Theorem `\ref{main2}`). -/
@[expose] def jordanM (n : ℕ) : ℕ := (jordanMN n).1

@[simp] theorem jordanM_zero : jordanM 0 = 2 := by rw [jordanM, jordanMN_zero]
@[simp] theorem jordanM_one : jordanM 1 = 2 := by rw [jordanM, jordanMN_one]

/-- Explicit fan/subgroup index bound `N(n)` in Jordan's theorem (Theorems `\ref{main1}`,
`\ref{main2}`). -/
@[expose] def jordanN (n : ℕ) : ℕ := (jordanMN n).2

@[simp] theorem jordanN_zero : jordanN 0 = 1 := by rw [jordanN, jordanMN_zero]
@[simp] theorem jordanN_one : jordanN 1 = 1 := by rw [jordanN, jordanMN_one]

/-- Intermediate abelian-index bound `J(n)` used at dimension `n` before passing via the
equivalence lemma to `(jordanM n, jordanN n)`. -/
@[expose] def jordanJ : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 =>
    let M_prev : ℕ → ℕ := fun r ↦ if r < m + 2 then jordanM r else 2
    let N_prev : ℕ → ℕ := fun r ↦ if r < m + 2 then jordanN r else 1
    let M₀ := jordanStepM M_prev N_prev (m + 2)
    let N₀ := jordanStepFanIndex N_prev (m + 2) M₀
    let B := (m + 2).factorial * N₀
    let K₀ := 2 * B
    let A := B.factorial
    max B (egyptianBound K₀ A)

@[simp] theorem jordanJ_zero : jordanJ 0 = 1 := rfl
@[simp] theorem jordanJ_one : jordanJ 1 = 1 := rfl

private lemma fn_M_prev_eq (m : ℕ) :
    (fun r ↦ if _ : r < m + 2 then (jordanMN r).1 else 2) =
      fun r ↦ if r < m + 2 then jordanM r else 2 := by
  funext r; split_ifs <;> rfl

private lemma fn_N_prev_eq (m : ℕ) :
    (fun r ↦ if _ : r < m + 2 then (jordanMN r).2 else 1) =
      fun r ↦ if r < m + 2 then jordanN r else 1 := by
  funext r; split_ifs <;> rfl

private lemma stepNCent_prev_eq_jordan (m : ℕ) :
    jordanStepNCent (fun r ↦ if r < m + 2 then jordanN r else 1) (m + 2) =
      jordanStepNCent jordanN (m + 2) := by
  refine Finset.sup_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Ioo] at hr
  have hr1 : r < m + 2 := hr.2
  have hr2 : m + 2 - r < m + 2 := by omega
  simp [hr1, hr2]

private lemma stepM_prev_eq_jordan (m : ℕ) :
    jordanStepM (fun r ↦ if r < m + 2 then jordanM r else 2)
        (fun r ↦ if r < m + 2 then jordanN r else 1) (m + 2) =
      jordanStepM jordanM jordanN (m + 2) := by
  have hRed : jordanStepRed (fun r ↦ if r < m + 2 then jordanM r else 2) (m + 2) =
      jordanStepRed jordanM (m + 2) := by
    refine Finset.sup_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ioo] at hr
    have hr1 : r < m + 2 := hr.2
    have hr2 : m + 2 - r < m + 2 := by omega
    simp [hr1, hr2]
  exact congrArg (max 2) (congrArg₂ max hRed (congrArg (· + 1) (stepNCent_prev_eq_jordan m)))

private lemma stepFanIndex_prev_eq_jordan (m M : ℕ) :
    jordanStepFanIndex (fun r ↦ if r < m + 2 then jordanN r else 1) (m + 2) M =
      jordanStepFanIndex jordanN (m + 2) M :=
  congrArg (· * (M - 1) ^ (m + 2 - 1)) (stepNCent_prev_eq_jordan m)

/-- Recursive formula for `jordanJ (m + 2)` in terms of `jordanM` and `jordanN`. -/
theorem jordanJ_succ_succ (m : ℕ) :
    jordanJ (m + 2) =
      let M₀ := jordanStepM jordanM jordanN (m + 2)
      let N₀ := jordanStepFanIndex jordanN (m + 2) M₀
      let B := (m + 2).factorial * N₀
      max B (egyptianBound (2 * B) B.factorial) := by
  rw [jordanJ]
  dsimp only
  rw [stepM_prev_eq_jordan, stepFanIndex_prev_eq_jordan]

/-- Recursive formula for `jordanM (m + 2)`. -/
theorem jordanM_succ_succ (m : ℕ) :
    jordanM (m + 2) = max (jordanStepM jordanM jordanN (m + 2)) (jordanJ (m + 2) + 1) := by
  rw [jordanM, jordanMN_succ_succ, jordanJ_succ_succ]
  dsimp only
  rw [fn_M_prev_eq, fn_N_prev_eq, stepM_prev_eq_jordan, stepFanIndex_prev_eq_jordan]

/-- Recursive formula for `jordanN (m + 2)`. -/
theorem jordanN_succ_succ (m : ℕ) :
    jordanN (m + 2) = jordanJ (m + 2) * (jordanM (m + 2) - 1) ^ (m + 1) := by
  rw [jordanN, jordanMN_succ_succ, jordanM_succ_succ, jordanJ_succ_succ]
  dsimp only
  rw [fn_M_prev_eq, fn_N_prev_eq, stepM_prev_eq_jordan, stepFanIndex_prev_eq_jordan]


/-- Lower bound `2 ≤ jordanM n` for all `n`. -/
theorem two_le_jordanM (n : ℕ) : 2 ≤ jordanM n := by
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [jordanM_succ_succ]
    exact (two_le_of_jordanStepM_le le_rfl).trans (le_max_left _ _)

/-- Positivity `1 ≤ jordanJ n` for all `n`. -/
theorem one_le_jordanJ (n : ℕ) : 1 ≤ jordanJ n := by
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [jordanJ_succ_succ]
    dsimp only
    exact (egyptianBound_pos (Nat.factorial_pos _)).trans (le_max_right _ _)

/-- Positivity `1 ≤ jordanN n` for all `n`. -/
theorem one_le_jordanN (n : ℕ) : 1 ≤ jordanN n := by
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [jordanN_succ_succ]
    have hM : 2 ≤ jordanM (m + 2) := two_le_jordanM (m + 2)
    exact Nat.mul_pos (one_le_jordanJ (m + 2)) (Nat.one_le_pow _ _ (by omega))

end BoundsAndConstants

/-! ### 2. Full inductive proof of Theorem `\ref{main2}` over arbitrary fields -/

section FullInduction

private lemma scalarSubgroup_normalizer {n : ℕ} {K : Type*} [Field K]
    (G : Subgroup (GL (Fin n) K)) :
    G ≤ Subgroup.normalizer (scalarSubgroup G : Set (GL (Fin n) K)) := by
  intro g _
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hc : g * x = x * g := Subgroup.mem_center_iff.mp (scalarSubgroup_le_center G hx) g
    have heq : g * x * g⁻¹ = x := by rw [hc]; group
    rwa [heq]
  · have hc : g * (g * x * g⁻¹) = (g * x * g⁻¹) * g :=
      Subgroup.mem_center_iff.mp (scalarSubgroup_le_center G hx) g
    have heq : x = g * x * g⁻¹ := calc
      x = g⁻¹ * (g * x * g⁻¹) * g := by group
      _ = g⁻¹ * ((g * x * g⁻¹) * g) := by rw [mul_assoc]
      _ = g⁻¹ * (g * (g * x * g⁻¹)) := by rw [hc]
      _ = g * x * g⁻¹ := by group
    rwa [heq]

private lemma le_egyptianBound_self (k a : ℕ) : a ≤ egyptianBound k a := by
  rw [egyptianBound_def]
  have ha_le : a ≤ k.factorial * a := Nat.le_mul_of_pos_left a (Nat.factorial_pos k)
  exact ha_le.trans (Nat.le_self_pow (Nat.ne_of_gt Nat.one_le_two_pow) _)

/-- **Section 4 inductive theorem**: for every `n : ℕ` and every universe `u`, `JordanIndHyp.{u}`
holds at dimension `n` with the explicit constants `(jordanM n, jordanN n)`. -/
theorem jordanIndHyp_all.{u} (n : ℕ) : JordanIndHyp.{u} n (jordanM n) (jordanN n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simpa using jordanIndHyp_zero.{u}
    · simpa using jordanIndHyp_one.{u}
    · refine ⟨two_le_jordanM (m + 2), one_le_jordanN (m + 2), ?_⟩
      intro K _ G _ hdiag
      let M_prev : ℕ → ℕ := fun r ↦ if r < m + 2 then jordanM r else 2
      let N_prev : ℕ → ℕ := fun r ↦ if r < m + 2 then jordanN r else 1
      have hIH : ∀ r, 0 < r → r < m + 2 → JordanIndHyp.{u} r (M_prev r) (N_prev r) := by
        intro r _ hr
        simpa [M_prev, N_prev, hr] using ih r hr
      let M₀ := jordanStepM M_prev N_prev (m + 2)
      let N₀ := jordanStepFanIndex N_prev (m + 2) M₀
      let B := (m + 2).factorial * N₀
      let K₀ := 2 * B
      let A := B.factorial
      let J := max B (egyptianBound K₀ A)
      let M_fin := max M₀ (J + 1)
      let N_fin := J * (M_fin - 1) ^ (m + 1)
      have hM₀_eq : M₀ = jordanStepM jordanM jordanN (m + 2) := stepM_prev_eq_jordan m
      have hN₀_eq : N₀ = jordanStepFanIndex jordanN (m + 2) M₀ :=
        stepFanIndex_prev_eq_jordan m M₀
      have hJ_eq : J = jordanJ (m + 2) := by
        rw [jordanJ_succ_succ]
        dsimp only
        rw [← hM₀_eq, ← hN₀_eq]
      have hMfin_eq : M_fin = jordanM (m + 2) := by
        rw [jordanM_succ_succ]
        dsimp only [M_fin]
        rw [← hM₀_eq, hJ_eq]
      have hNfin_eq : N_fin = jordanN (m + 2) := by
        rw [jordanN_succ_succ]
        dsimp only [N_fin]
        rw [hJ_eq, hMfin_eq]
      obtain ⟨k₁, k₂, k₃, lam, nu, mu, omega, q, ℱ, a, b, hg_pos, _, _, _, homega_q,
          hk_bound, ha_pos, ha_le, _, _, _, heq, hnn⟩ :=
        jordan_fundamental_equation (by omega : 2 ≤ m + 2) G hdiag hIH (le_refl M₀)
      let Φ := scalarSubgroup G
      let g := Φ.relIndex G
      have hΦ_G : Φ ≤ G := inf_le_right
      have hΦ_comm : IsMulCommutative Φ :=
        IsMFan.isMulCommutative (isMFan_scalarSubgroup (by omega : 2 ≤ 2) G)
      have hΦ_norm : G ≤ Subgroup.normalizer (Φ : Set (GL (Fin (m + 2)) K)) :=
        scalarSubgroup_normalizer G
      have hA_exists : ∃ A_sub : Subgroup (GL (Fin (m + 2)) K),
          A_sub ≤ G ∧ IsMulCommutative A_sub ∧
            G ≤ Subgroup.normalizer (A_sub : Set (GL (Fin (m + 2)) K)) ∧
            A_sub.relIndex G ≤ J := by
        by_cases hk₃ : k₃ = 0
        · refine ⟨Φ, hΦ_G, hΦ_comm, hΦ_norm, ?_⟩
          rw [hk₃, Finset.range_zero, Finset.sum_empty, zero_sub, ← neg_div] at hnn
          have hg_rat_pos : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
          have ha_rat_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha_pos
          have hmul_rat : (g : ℚ) * (-(b : ℚ)) = (a : ℚ) := by
            rw [div_eq_div_iff hg_rat_pos.ne' ha_rat_pos.ne', one_mul, mul_comm] at hnn
            exact hnn.symm
          have hmul_int : (g : ℤ) * (-b) = (a : ℤ) := by exact_mod_cast hmul_rat
          have hnegb_pos : (1 : ℤ) ≤ -b := by
            by_contra hle
            have h1 : -b ≤ 0 := Int.le_of_lt_add_one (not_le.mp hle)
            have h2 : (g : ℤ) * (-b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) h1
            have h3 : (1 : ℤ) ≤ (a : ℤ) := Int.ofNat_le.mpr ha_pos
            linarith only [hmul_int, h2, h3]
          have hg_le_a : g ≤ a := by
            have h1 : (g : ℤ) ≤ (a : ℤ) := calc
              (g : ℤ) = (g : ℤ) * 1 := (mul_one _).symm
              _ ≤ (g : ℤ) * (-b) := mul_le_mul_of_nonneg_left hnegb_pos (Nat.cast_nonneg g)
              _ = (a : ℤ) := hmul_int
            exact Int.ofNat_le.mp h1
          have hg_le_J : g ≤ J :=
            hg_le_a.trans (ha_le.trans ((le_egyptianBound_self K₀ A).trans (le_max_right _ _)))
          exact hg_le_J
        · have hk₃_pos : 1 ≤ k₃ := Nat.pos_of_ne_zero hk₃
          by_cases hqi : ∃ i < k₃, q i = g
          · obtain ⟨i, hi, hqi_eq⟩ := hqi
            obtain ⟨_, _, _, _, hmax_i, hΦ_lt_i, _, hq_def, _, hidx_NF_i⟩ := homega_q i hi
            have hnorm_i := normal_and_relIndex_le_of_q_eq_g G (ℱ i) hmax_i hΦ_lt_i.le
              (hq_def.symm.trans hqi_eq) hidx_NF_i
            exact ⟨ℱ i, hnorm_i.1, hnorm_i.2.1, hnorm_i.2.2.1,
              hnorm_i.2.2.2.trans (le_max_left _ _)⟩
          · push Not at hqi
            have hq_bounds : ∀ i < k₃, 1 ≤ q i ∧ q i < g := by
              intro i hi
              obtain ⟨hω_pos, _, h2ω_q, hdvd, _⟩ := homega_q i hi
              exact ⟨by omega, lt_of_le_of_ne (Nat.le_of_dvd hg_pos hdvd) (hqi i hi)⟩
            have hterm_ge2 : ∀ i < k₃, (2 : ℚ) ≤ (g : ℚ) * (1 / (q i : ℚ)) := by
              intro i hi
              obtain ⟨hq_pos, hq_lt⟩ := hq_bounds i hi
              obtain ⟨_, _, _, hdvd, _⟩ := homega_q i hi
              have hdiv_ge2 : 2 ≤ g / q i := by
                have hmul : q i * (g / q i) = g := Nat.mul_div_cancel' hdvd
                by_contra hlt
                have hle1 : g / q i ≤ 1 := by omega
                have : g ≤ q i := by
                  calc g = q i * (g / q i) := hmul.symm
                    _ ≤ q i * 1 := Nat.mul_le_mul_left _ hle1
                    _ = q i := mul_one _
                omega
              have hq_rat_pos : (0 : ℚ) < (q i : ℚ) := Nat.cast_pos.mpr hq_pos
              have h2q : (2 : ℚ) * (q i : ℚ) ≤ (g : ℚ) := by
                exact_mod_cast (show 2 * q i ≤ g by
                  calc 2 * q i ≤ (g / q i) * q i := Nat.mul_le_mul_right _ hdiv_ge2
                    _ = g := Nat.div_mul_cancel hdvd)
              calc (2 : ℚ) = (2 * (q i : ℚ)) * (1 / (q i : ℚ)) := by
                    field_simp [hq_rat_pos.ne']
                _ ≤ (g : ℚ) * (1 / (q i : ℚ)) :=
                    mul_le_mul_of_nonneg_right h2q (by positivity)
            have hsum_ge2 : (2 : ℚ) ≤ ∑ i ∈ Finset.range k₃, (g : ℚ) * (1 / (q i : ℚ)) := by
              have h0_mem : 0 ∈ Finset.range k₃ := Finset.mem_range.mpr hk₃_pos
              calc (2 : ℚ) ≤ (g : ℚ) * (1 / (q 0 : ℚ)) := hterm_ge2 0 hk₃_pos
                _ ≤ ∑ i ∈ Finset.range k₃, (g : ℚ) * (1 / (q i : ℚ)) :=
                    Finset.single_le_sum (f := fun i ↦ (g : ℚ) * (1 / (q i : ℚ)))
                      (fun i _ ↦ by positivity) h0_mem
            have hgba_ge1 : (1 : ℚ) ≤ (g : ℚ) * ((b : ℚ) / (a : ℚ)) := by
              linarith only [heq, hsum_ge2]
            have hb_rat_pos : (0 : ℚ) < (b : ℚ) := by
              have hg_rat_pos : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
              have ha_rat_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha_pos
              have hdiv_pos : (0 : ℚ) < (b : ℚ) / (a : ℚ) :=
                (mul_pos_iff_of_pos_left hg_rat_pos).mp (lt_of_lt_of_le zero_lt_one hgba_ge1)
              exact (div_pos_iff_of_pos_right ha_rat_pos).mp hdiv_pos
            have hb_int_pos : (0 : ℤ) < b := by exact_mod_cast hb_rat_pos
            have hb_toNat_pos : 1 ≤ b.toNat := by
              have h : ((0 : ℕ) : ℤ) < (b.toNat : ℤ) := by
                rw [Int.toNat_of_nonneg hb_int_pos.le]; exact hb_int_pos
              exact Int.ofNat_lt.mp h
            have hb_cast : ((b.toNat : ℕ) : ℚ) = (b : ℚ) := by
              have : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb_int_pos.le
              exact_mod_cast this
            have hnn' : (1 : ℚ) / (g : ℚ) =
                (∑ i ∈ Finset.range k₃, (1 : ℚ) / (q i : ℚ)) - (b.toNat : ℚ) / (a : ℚ) := by
              rw [hb_cast]; exact hnn
            have hg_le_egy : g ≤ egyptianBound k₃ a :=
              egyptian_fraction_bound hk₃_pos hg_pos ha_pos hb_toNat_pos hq_bounds hnn'
            have hk₃_le_K₀ : k₃ ≤ K₀ := by
              calc k₃ ≤ k₁ + k₂ + k₃ := Nat.le_add_left k₃ (k₁ + k₂)
                _ ≤ 2 * (m + 2).factorial * N₀ := hk_bound
                _ = K₀ := by dsimp only [K₀, B]; ring
            have hg_le_J : g ≤ J :=
              hg_le_egy.trans ((egyptianBound_mono_left ha_pos hk₃_le_K₀).trans
                ((egyptianBound_mono_right K₀ ha_le).trans (le_max_right _ _)))
            exact ⟨Φ, hΦ_G, hΦ_comm, hΦ_norm, hg_le_J⟩
      obtain ⟨A_sub, hAG, _, hAnorm, hAidx⟩ := hA_exists
      have hM_ge2 : 2 ≤ M_fin := (two_le_of_jordanStepM_le (le_refl M₀)).trans (le_max_left _ _)
      have hJM : J < M_fin := Nat.lt_of_lt_of_le (Nat.lt_succ_self J) (le_max_right _ _)
      obtain ⟨_, _, _, _, hmax, huniq, _, hidx⟩ :=
        equivalence_main1_to_main2 G A_sub hdiag hAG hAnorm hAidx hM_ge2 hJM
      have hidx' : (sSup {F | F ≤ G ∧ IsMFan M_fin F}).relIndex G ≤ N_fin := by
        simpa [N_fin] using hidx
      rw [hMfin_eq] at hmax huniq
      rw [hMfin_eq, hNfin_eq] at hidx'
      exact ⟨sSup {F | F ≤ G ∧ IsMFan (jordanM (m + 2)) F}, hmax, huniq, hidx'⟩

end FullInduction

/-! ### 3. Main theorems: Theorems `\ref{main1}` and `\ref{main2}` -/

section MainTheorems

/-- Arbitrary-field version of Theorem `\ref{main2}`: for every field `K : Type u` and every
finite subgroup `G ≤ GL (Fin n) K` consisting of diagonalizable elements, `G` admits a unique
maximal `(jordanM n)`-fan `ℱ`, and `[G : ℱ] ≤ jordanN n`. -/
theorem thm_main2_field.{u} (n : ℕ) :
    ∀ (K : Type u) [Field K] (G : Subgroup (GL (Fin n) K)) [Finite G],
      (∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable) →
      ∃ ℱ : Subgroup (GL (Fin n) K),
        IsMaximalMFan (jordanM n) G ℱ ∧
        (∀ F' : Subgroup (GL (Fin n) K), IsMaximalMFan (jordanM n) G F' → F' = ℱ) ∧
        ℱ.relIndex G ≤ jordanN n :=
  (jordanIndHyp_all.{u} n).2.2

/-- **Theorem `\ref{main2}` (lines 210–213)**: over every algebraically closed field `K : Type u`,
any finite subgroup `G ≤ GL (Fin n) K` of diagonalizable elements contains a unique maximal
`(jordanM n)`-fan `ℱ`, with `[G : ℱ] ≤ jordanN n`, `2 ≤ jordanM n`, and `1 ≤ jordanN n`. -/
theorem thm_main2.{u} (n : ℕ) :
    2 ≤ jordanM n ∧ 1 ≤ jordanN n ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (G : Subgroup (GL (Fin n) K)) [Finite G],
        (∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable) →
        ∃ ℱ : Subgroup (GL (Fin n) K),
          IsMaximalMFan (jordanM n) G ℱ ∧
          (∀ F' : Subgroup (GL (Fin n) K), IsMaximalMFan (jordanM n) G F' → F' = ℱ) ∧
          ℱ.relIndex G ≤ jordanN n :=
  ⟨two_le_jordanM n, one_le_jordanN n,
    fun K _ _ G _ hdiag ↦ thm_main2_field.{u} n K G hdiag⟩

/-- Existential statement of **Theorem `\ref{main2}` (lines 210–213)**: for each `n : ℕ`, there
exist `M, N ≥ 1` depending only on `n` such that every finite diagonalizable subgroup
`G ≤ GL (Fin n) K` over an algebraically closed field `K : Type u` has a unique maximal `M`-fan
`ℱ` of index `[G : ℱ] ≤ N`. -/
theorem thm_main2_exists.{u} (n : ℕ) :
    ∃ M N : ℕ, 1 ≤ M ∧ 1 ≤ N ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (G : Subgroup (GL (Fin n) K)) [Finite G],
        (∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable) →
        ∃ ℱ : Subgroup (GL (Fin n) K),
          IsMaximalMFan M G ℱ ∧
          (∀ F' : Subgroup (GL (Fin n) K), IsMaximalMFan M G F' → F' = ℱ) ∧
          ℱ.relIndex G ≤ N :=
  let ⟨hM2, hN1, h⟩ := thm_main2.{u} n
  ⟨jordanM n, jordanN n, by omega, hN1, h⟩

/-- Ambient subgroup form of Jordan's theorem over an arbitrary field `K`: if every element of a
finite subgroup `G ≤ GL (Fin n) K` is diagonalizable over `K`, then `G` admits an abelian subgroup
`A ≤ G` normalized by `G` with `A.relIndex G ≤ jordanN n`. -/
theorem thm_main1_field_subgroup.{u} {n : ℕ} (K : Type u) [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable) :
    ∃ A : Subgroup (GL (Fin n) K),
      A ≤ G ∧ IsMulCommutative A ∧
        G ≤ Subgroup.normalizer (A : Set (GL (Fin n) K)) ∧ A.relIndex G ≤ jordanN n := by
  obtain ⟨ℱ, hmax, huniq, hidx⟩ := thm_main2_field.{u} n K G hdiag
  exact ⟨ℱ, hmax.1, IsMFan.isMulCommutative hmax.2.1, hmax.normal_of_unique huniq, hidx⟩

/-- Arbitrary-field version of **Theorem `\ref{main1}`**: if every element of a finite subgroup
`G ≤ GL (Fin n) K` is diagonalizable over `K`, then `G` has a normal abelian subgroup `A` of
index at most `jordanN n`. -/
theorem thm_main1_field.{u} {n : ℕ} (K : Type u) [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable) :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ jordanN n := by
  obtain ⟨ℱ, hℱG, hℱ_comm, hℱ_norm, hidx⟩ := thm_main1_field_subgroup.{u} K G hdiag
  let A : Subgroup G := ℱ.subgroupOf G
  have hA_norm : A.Normal :=
    { conj_mem := fun x hx y ↦ by
        exact (Subgroup.mem_normalizer_iff.mp (hℱ_norm y.2) x.1).mp hx }
  have hA_comm : IsMulCommutative A := by
    refine ⟨⟨fun x y ↦ Subtype.ext (Subtype.ext ?_)⟩⟩
    exact congrArg (Subtype.val : ℱ → GL (Fin n) K)
      (IsMulCommutative.is_comm.comm (⟨x.1.1, x.2⟩ : ℱ) ⟨y.1.1, y.2⟩)
  exact ⟨A, hA_norm, hA_comm, hidx⟩

/-- Extension-field version of **Theorem `\ref{main1}` (Section 2, line 177)**: if a finite
subgroup `G ≤ GL (Fin n) K` becomes diagonalizable after base change along a field homomorphism
`f : K →+* L`, then `G` admits a normal abelian subgroup `A` of index at most `jordanN n`. -/
theorem thm_main1_of_ringHom.{u, v} {n : ℕ} {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, ((g : Matrix (Fin n) (Fin n) K).map f).IsDiagonalizable) :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ jordanN n := by
  let φ : GL (Fin n) K →* GL (Fin n) L := Units.map f.mapMatrix.toMonoidHom
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply Units.ext
    ext i j
    exact f.injective (congrFun (congrFun
      (congrArg (fun u : GL (Fin n) L ↦ (u : Matrix (Fin n) (Fin n) L)) hxy) i) j)
  let G' : Subgroup (GL (Fin n) L) := G.map φ
  let e : G ≃* G' := G.equivMapOfInjective φ hφ_inj
  have hG'_fin : Finite G' := Finite.of_equiv G e.toEquiv
  have hdiag' : ∀ g' ∈ G', (g' : Matrix (Fin n) (Fin n) L).IsDiagonalizable := by
    rintro g' ⟨g, hg, rfl⟩
    exact hdiag g hg
  obtain ⟨A', hA'_norm, hA'_comm, hA'_idx⟩ := thm_main1_field.{v} L G' hdiag'
  let A : Subgroup G := A'.comap e.toMonoidHom
  have hA_norm : A.Normal := Subgroup.Normal.comap hA'_norm e.toMonoidHom
  have hA_comm : IsMulCommutative A := by
    refine ⟨⟨fun x y ↦ Subtype.ext (e.injective ?_)⟩⟩
    have hc := congrArg (Subtype.val : A' → G')
      (IsMulCommutative.is_comm.comm (⟨e x.1, x.2⟩ : A') ⟨e y.1, y.2⟩)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
    exact hc
  have hA_idx : A.index ≤ jordanN n := by
    rwa [Subgroup.index_comap_of_surjective A' e.surjective]
  exact ⟨A, hA_norm, hA_comm, hA_idx⟩

/-- Algebraic-closure version of **Theorem `\ref{main1}` (Section 2, line 177)**: if every
element of a finite subgroup `G ≤ GL (Fin n) K` is diagonalizable over `AlgebraicClosure K`,
then `G` admits a normal abelian subgroup `A` of index at most `jordanN n`. -/
theorem thm_main1_of_algClosure.{u} {n : ℕ} (K : Type u) [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G,
      ((g : Matrix (Fin n) (Fin n) K).map (algebraMap K (AlgebraicClosure K))).IsDiagonalizable) :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ jordanN n :=
  thm_main1_of_ringHom.{u, u} (algebraMap K (AlgebraicClosure K)) G hdiag

/-- Ambient normal-subgroup form of **Theorem `\ref{main1}` (lines 128–130)** over `ℂ`. -/
theorem thm_main1_subgroup (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)) [Finite G] :
    ∃ A : Subgroup (GL (Fin n) ℂ),
      A ≤ G ∧ IsMulCommutative A ∧
        G ≤ Subgroup.normalizer (A : Set (GL (Fin n) ℂ)) ∧ A.relIndex G ≤ jordanN n :=
  thm_main1_field_subgroup ℂ G fun _ hg ↦ isDiagonalizable_of_mem_finite_subgroup_complex G hg

/-- **Theorem `\ref{main1}` (Jordan's theorem, lines 128–130)**: every finite subgroup
`G ≤ GL (Fin n) ℂ` contains a normal abelian subgroup `A` of index at most `jordanN n`. -/
theorem thm_main1 (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)) [Finite G] :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ jordanN n :=
  thm_main1_field ℂ G fun _ hg ↦ isDiagonalizable_of_mem_finite_subgroup_complex G hg

end MainTheorems

/-! ### 4. Remarks 5 and 6: Primitivity and Normalizer of $S_{\mathcal{F}}$ -/

section Remarks

/-- A subgroup `G ≤ GL (Fin n) K` acts *primitively* on `Fin n → K` (Section 2, Remark 5,
line 250) if it does not permute the components of any nontrivial direct sum decomposition
`K^n = V₁ ⊕ ... ⊕ Vₖ` (`k ≥ 2`, `Vᵢ ≠ ⊥`). -/
@[expose] def IsPrimitiveLinearGroup {n : ℕ} {K : Type*} [Field K]
    (G : Subgroup (GL (Fin n) K)) : Prop :=
  ¬ ∃ (k : ℕ) (_ : 2 ≤ k) (V : Fin k → Submodule K (Fin n → K)),
      DirectSum.IsInternal V ∧ (∀ i, V i ≠ ⊥) ∧
        ∀ g ∈ G, ∀ i, ∃ j, (V i).map (g : Matrix (Fin n) (Fin n) K).mulVecLin = V j

private lemma scalar_range_of_le_one {n : ℕ} {K : Type*} [Field K] (hn : n ≤ 1)
    (s : GL (Fin n) K) :
    s ∈ (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact ⟨1, Subsingleton.elim _ _⟩
  · have h00 : (s : Matrix (Fin 1) (Fin 1) K) 0 0 ≠ 0 := by
      simpa [Matrix.det_fin_one] using (Matrix.GeneralLinearGroup.det s).ne_zero
    refine ⟨Units.mk0 ((s : Matrix (Fin 1) (Fin 1) K) 0 0) h00, Units.ext ?_⟩
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.scalar_apply]

/-- **Section 2, Remark 5 (line 250)**: if `G ≤ GL (Fin n) K` is a finite primitive subgroup of
diagonalizable elements and `ℱ` is its unique maximal `(jordanM n)`-fan, then the minimal root
torus `minimalRootTorus ℱ` consists solely of scalar matrices, `ℱ ≤ scalarSubgroup G`, and
`(scalarSubgroup G).relIndex G ≤ jordanN n`. -/
theorem remark5_primitivity.{u} {n : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    (hprim : IsPrimitiveLinearGroup G)
    {ℱ : Subgroup (GL (Fin n) K)} (hmax : IsMaximalMFan (jordanM n) G ℱ) :
    minimalRootTorus ℱ ≤ (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range ∧
      ℱ ≤ scalarSubgroup G ∧ (scalarSubgroup G).relIndex G ≤ jordanN n := by
  classical
  obtain ⟨ℱ₀, hmax₀, huniq₀, hidx₀⟩ := thm_main2_field.{u} n K G hdiag
  have hℱ_eq : ℱ = ℱ₀ := huniq₀ ℱ hmax
  subst hℱ_eq
  let S := minimalRootTorus ℱ
  have hG_norm_ℱ : G ≤ Subgroup.normalizer (ℱ : Set (GL (Fin n) K)) :=
    hmax₀.normal_of_unique huniq₀
  have hG_norm_S : G ≤ Subgroup.normalizer (S : Set (GL (Fin n) K)) :=
    hG_norm_ℱ.trans (remark6_normalizer_minimalRootTorus ℱ G).1
  have hS_range : S ≤ (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range := by
    by_cases hn1 : n ≤ 1
    · intro s _; exact scalar_range_of_le_one hn1 s
    · have hn_pos : 0 < n := by omega
      have hS_diag : IsSimultaneouslyDiagonalizable (S : Set (GL (Fin n) K)) :=
        (isRootTorus_minimalRootTorus
          (IsMFan.isSimultaneouslyDiagonalizable hmax₀.2.1)).isSimultaneouslyDiagonalizable
      obtain ⟨P, d, hPd⟩ := hS_diag
      let W : (S → K) → Submodule K (Fin n → K) := fun χ ↦
        ⨅ s : S, Module.End.eigenspace (s.1 : Matrix (Fin n) (Fin n) K).mulVecLin (χ s)
      have hmem_W : ∀ (χ : S → K) (v : Fin n → K),
          v ∈ W χ ↔ ∀ s : S, (s.1 : Matrix (Fin n) (Fin n) K) *ᵥ v = χ s • v := by
        intro χ v
        simp only [W, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
      let χ_pt : Fin n → (S → K) := fun i s ↦ (d s.1 i : K)
      let b : Fin n → (Fin n → K) := fun i ↦ (P : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1
      have hPPinv : (P : Matrix (Fin n) (Fin n) K) * (↑P⁻¹ : Matrix (Fin n) (Fin n) K) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hPinv_mul : ∀ v : Fin n → K,
          (P : Matrix (Fin n) (Fin n) K) *ᵥ ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v) = v := by
        intro v; rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
      have hP_inv_b : ∀ i : Fin n,
          (↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ b i = Pi.single i 1 := by
        intro i; dsimp only [b]
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      have hb_ne_zero : ∀ i : Fin n, b i ≠ 0 := by
        intro i h0
        have h1 := congrArg (fun v ↦ ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v) i) h0
        rw [hP_inv_b i, Matrix.mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at h1
        exact one_ne_zero h1
      have hb_mem : ∀ i : Fin n, b i ∈ W (χ_pt i) := by
        intro i; rw [hmem_W]; intro s
        have hs_mat : (s.1 : Matrix (Fin n) (Fin n) K) * (P : Matrix (Fin n) (Fin n) K) =
            (P : Matrix (Fin n) (Fin n) K) *
              (glDiagonal (d s.1) : Matrix (Fin n) (Fin n) K) := by
          have h1 : s.1 * P = P * glDiagonal (d s.1) := by rw [← hPd s.1 s.2]; group
          simpa [Units.val_mul] using congrArg Units.val h1
        have hcol : (glDiagonal (d s.1) : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1 =
            χ_pt i s • Pi.single i 1 := by
          ext j
          rcases eq_or_ne j i with rfl | hji
          · simp [coe_glDiagonal, Matrix.mulVec_diagonal, χ_pt]
          · simp [coe_glDiagonal, Matrix.mulVec_diagonal, hji]
        rw [show b i = (P : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1 from rfl,
          Matrix.mulVec_mulVec, hs_mat, ← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_smul]
      have hcoord_eq : ∀ (χ : S → K) (v : Fin n → K), v ∈ W χ → ∀ i : Fin n,
          ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v) i ≠ 0 → χ = χ_pt i := by
        intro χ v hv i hwi
        rw [hmem_W] at hv; funext s
        have h1 : (glDiagonal (d s.1) : Matrix (Fin n) (Fin n) K) =
            (↑P⁻¹ : Matrix (Fin n) (Fin n) K) * (s.1 : Matrix (Fin n) (Fin n) K) *
              (P : Matrix (Fin n) (Fin n) K) := by
          simpa [Units.val_mul] using (congrArg Units.val (hPd s.1 s.2)).symm
        have hdiag_mat : (glDiagonal (d s.1) : Matrix (Fin n) (Fin n) K) *ᵥ
            ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v) =
            χ s • ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v) := by
          rw [h1, ← Matrix.mulVec_mulVec, hPinv_mul, ← Matrix.mulVec_mulVec, hv s,
            Matrix.mulVec_smul]
        have hi := congrFun hdiag_mat i
        simp only [coe_glDiagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
        exact (mul_right_cancel₀ hwi hi).symm
      let Ω : Set (S → K) := {χ : S → K | W χ ≠ ⊥}
      have hΩ_sub : Ω ⊆ Set.range χ_pt := by
        intro χ hχ
        have hex : ∃ v ∈ W χ, v ≠ 0 := by
          by_contra hall; push Not at hall
          exact hχ ((Submodule.eq_bot_iff _).mpr hall)
        obtain ⟨v, hvW, hv0⟩ := hex
        have hw0 : (↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v ≠ 0 := fun hw ↦
          hv0 (by rw [← hPinv_mul v, hw, Matrix.mulVec_zero])
        have hex_i : ∃ i : Fin n, ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v) i ≠ 0 := by
          by_contra hall; push Not at hall; exact hw0 (funext hall)
        obtain ⟨i, hi⟩ := hex_i
        exact ⟨i, (hcoord_eq χ v hvW i hi).symm⟩
      have hΩ_fin : Finite Ω := (Set.finite_range χ_pt).subset hΩ_sub |>.to_subtype
      let _ : Fintype Ω := Fintype.ofFinite Ω
      let k := Fintype.card Ω
      let e : Fin k ≃ Ω := (Fintype.equivFin Ω).symm
      let V : Fin k → Submodule K (Fin n → K) := fun c ↦ W (e c).1
      have hV_ne : ∀ c : Fin k, V c ≠ ⊥ := fun c ↦ (e c).2
      have hV_top : iSup V = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hdecomp : v = ∑ i : Fin n,
            ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v) i • b i := by
          calc v = (P : Matrix (Fin n) (Fin n) K) *ᵥ
                  ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v) := (hPinv_mul v).symm
            _ = (P : Matrix (Fin n) (Fin n) K) *ᵥ
                  (∑ i : Fin n, ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v) i •
                    Pi.single i 1) := by
                  congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
            _ = ∑ i : Fin n, ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v) i • b i := by
                  rw [Matrix.mulVec_sum]
                  exact Finset.sum_congr rfl fun i _ ↦ Matrix.mulVec_smul _ _ _
        rw [hdecomp]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
        have hχi : χ_pt i ∈ Ω := fun hbot ↦ hb_ne_zero i (by
          have := hb_mem i; rw [hbot, Submodule.mem_bot] at this; exact this)
        exact Submodule.mem_iSup_of_mem (e.symm ⟨χ_pt i, hχi⟩)
          (by rw [e.apply_symm_apply]; exact hb_mem i)
      have hV_indep : iSupIndep V := by
        rw [iSupIndep_def]; intro c₀
        rw [disjoint_iff, Submodule.eq_bot_iff]
        rintro v ⟨hvc₀, hv_rest⟩
        let N : Submodule K (Fin n → K) :=
          { carrier := {u | ∀ i : Fin n, χ_pt i = (e c₀).1 →
              ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ u) i = 0}
            add_mem' := fun hu₁ hu₂ i hi ↦ by
              simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
              rw [Matrix.mulVec_add, Pi.add_apply, hu₁ i hi, hu₂ i hi, add_zero]
            zero_mem' := fun i _ ↦ by simp
            smul_mem' := fun a _ hu i hi ↦ by
              simp only [Set.mem_ofPred_eq] at hu ⊢
              rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hu i hi, mul_zero] }
        have hrest_le_N : (⨆ c, ⨆ (_ : c ≠ c₀), V c) ≤ N := by
          refine iSup_le fun c ↦ iSup_le fun hne u hu i hi ↦ ?_
          by_contra hwi
          exact hne (e.injective (Subtype.ext ((hcoord_eq (e c).1 u hu i hwi).trans hi)))
        have hvN : v ∈ N := hrest_le_N hv_rest
        have hw0 : (↑P⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v = 0 := by
          ext i
          by_cases hi : χ_pt i = (e c₀).1
          · exact hvN i hi
          · by_contra hwi; exact hi (hcoord_eq (e c₀).1 v hvc₀ i hwi).symm
        rw [← hPinv_mul v, hw0, Matrix.mulVec_zero]
      have hV_int : DirectSum.IsInternal V :=
        (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).mpr ⟨hV_indep, hV_top⟩
      have hV_perm : ∀ g ∈ G, ∀ c : Fin k, ∃ j : Fin k,
          (V c).map (g : Matrix (Fin n) (Fin n) K).mulVecLin = V j := by
        intro g hg c
        have hg_norm : ∀ s : S, g⁻¹ * s.1 * g ∈ S := fun s ↦ by
          have := (Subgroup.mem_normalizer_iff.mp (hG_norm_S (G.inv_mem hg)) s.1).mp s.2
          simpa [mul_assoc] using this
        have hg'_norm : ∀ s : S, g * s.1 * g⁻¹ ∈ S := fun s ↦
          (Subgroup.mem_normalizer_iff.mp (hG_norm_S hg) s.1).mp s.2
        let χ' : S → K := fun s ↦ (e c).1 ⟨g⁻¹ * s.1 * g, hg_norm s⟩
        have hmap_sub : ∀ (u : GL (Fin n) K) (hu_norm : ∀ s : S, u⁻¹ * s.1 * u ∈ S)
            (ψ : S → K),
            (W ψ).map (u : Matrix (Fin n) (Fin n) K).mulVecLin ≤
              W (fun s ↦ ψ ⟨u⁻¹ * s.1 * u, hu_norm s⟩) := by
          intro u hu_norm ψ
          rintro _ ⟨v, hv, rfl⟩
          simp only [SetLike.mem_coe, hmem_W] at hv ⊢
          intro s
          have hu_mat : (s.1 : Matrix (Fin n) (Fin n) K) * (u : Matrix (Fin n) (Fin n) K) =
              (u : Matrix (Fin n) (Fin n) K) *
                ((u⁻¹ * s.1 * u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
            simpa [Units.val_mul] using
              congrArg Units.val (show s.1 * u = u * (u⁻¹ * s.1 * u) by group)
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hu_mat, ← Matrix.mulVec_mulVec,
            hv ⟨u⁻¹ * s.1 * u, hu_norm s⟩, Matrix.mulVec_smul]
        have hmap_eq : (V c).map (g : Matrix (Fin n) (Fin n) K).mulVecLin = W χ' := by
          refine le_antisymm (hmap_sub g hg_norm (e c).1) ?_
          have hback : (W χ').map (g⁻¹ : GL (Fin n) K).1.mulVecLin ≤ V c := by
            have h1 := hmap_sub g⁻¹ (fun s ↦ by simpa using hg'_norm s) χ'
            refine h1.trans (le_of_eq ?_)
            congr 1; funext s; exact congrArg (e c).1 (Subtype.ext (by group))
          have h2 := Submodule.map_mono (f := (g : Matrix (Fin n) (Fin n) K).mulVecLin) hback
          rw [← Submodule.map_comp] at h2
          have hid : (g : Matrix (Fin n) (Fin n) K).mulVecLin.comp
              ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVecLin = LinearMap.id := by
            apply LinearMap.ext
            intro v
            rw [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
              Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
              Units.val_one, Matrix.one_mulVec]
          rwa [hid, Submodule.map_id] at h2
        have hχ'_Ω : χ' ∈ Ω := by
          intro hbot
          apply hV_ne c
          rw [Submodule.eq_bot_iff]
          intro v hv
          have hmem : (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W χ' := by
            rw [← hmap_eq]; exact Submodule.mem_map_of_mem hv
          rw [hbot, Submodule.mem_bot] at hmem
          have h3 := congrArg (fun u ↦ ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ u)
            hmem
          simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using h3
        refine ⟨e.symm ⟨χ', hχ'_Ω⟩, ?_⟩
        rw [hmap_eq]
        change W χ' = W (e (e.symm ⟨χ', hχ'_Ω⟩)).1
        rw [e.apply_symm_apply]
      have hk_le1 : k ≤ 1 := by
        by_contra hk2; exact hprim ⟨k, by omega, V, hV_int, hV_ne, hV_perm⟩
      have hsub_Ω : Subsingleton Ω := Fintype.card_le_one_iff_subsingleton.mp hk_le1
      have hχ_const : ∀ i : Fin n, χ_pt i = χ_pt ⟨0, hn_pos⟩ := by
        intro i
        have hχi : χ_pt i ∈ Ω := fun hbot ↦ hb_ne_zero i (by
          have := hb_mem i; rw [hbot, Submodule.mem_bot] at this; exact this)
        have hχ0 : χ_pt ⟨0, hn_pos⟩ ∈ Ω := fun hbot ↦ hb_ne_zero ⟨0, hn_pos⟩ (by
          have := hb_mem ⟨0, hn_pos⟩; rw [hbot, Submodule.mem_bot] at this; exact this)
        exact congrArg Subtype.val
          (Subsingleton.elim (⟨χ_pt i, hχi⟩ : Ω) ⟨χ_pt ⟨0, hn_pos⟩, hχ0⟩)
      intro s hs
      let c₀ : Kˣ := d s ⟨0, hn_pos⟩
      have hds_const : d s = fun _ ↦ c₀ := by
        funext i; exact Units.ext (congrFun (hχ_const i) ⟨s, hs⟩)
      refine ⟨c₀, ?_⟩
      calc Matrix.GeneralLinearGroup.scalar (Fin n) c₀
          = P * Matrix.GeneralLinearGroup.scalar (Fin n) c₀ * P⁻¹ := by
              rw [← Matrix.GeneralLinearGroup.scalar_commute]; group
        _ = P * glDiagonal (d s) * P⁻¹ := by rw [hds_const, glDiagonal_const]
        _ = P * (P⁻¹ * s * P) * P⁻¹ := by rw [hPd s hs]
        _ = s := by group
  have hℱ_le_sc : ℱ ≤ scalarSubgroup G :=
    le_inf (fun _ hf ↦ hS_range (le_minimalRootTorus ℱ hf)) hmax₀.1
  have hℱ_ne0 : ℱ.relIndex G ≠ 0 := by
    have hG_ne0 : Nat.card G ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨1, G.one_mem⟩, ‹Finite G›⟩
    exact ne_zero_of_dvd_ne_zero hG_ne0 (Subgroup.relIndex_dvd_card ℱ G)
  exact ⟨hS_range, hℱ_le_sc, (Subgroup.relIndex_le_of_le_left hℱ_le_sc hℱ_ne0).trans hidx₀⟩

/-- Existential form of **Section 2, Remark 5 (line 250)** for a finite primitive linear group
`G ≤ GL (Fin n) K` of diagonalizable elements. -/
theorem remark5_primitivity_exists.{u} {n : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    (hprim : IsPrimitiveLinearGroup G) :
    ∃ ℱ : Subgroup (GL (Fin n) K),
      IsMaximalMFan (jordanM n) G ℱ ∧
        minimalRootTorus ℱ ≤ (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range ∧
        ℱ ≤ scalarSubgroup G ∧ (scalarSubgroup G).relIndex G ≤ jordanN n := by
  obtain ⟨ℱ, hmax, _, _⟩ := thm_main2_field.{u} n K G hdiag
  exact ⟨ℱ, hmax, remark5_primitivity G hdiag hprim hmax⟩

/-- **Section 2, Remark 6 (lines 256–257)**: for the unique maximal `(jordanM n)`-fan `ℱ` of a
finite diagonalizable subgroup `G ≤ GL (Fin n) K`, `minimalRootTorus ℱ` is a root torus normalized
by `G` with `(G ⊓ minimalRootTorus ℱ).relIndex G ≤ jordanN n`. -/
theorem remark6_rootTorus_normalizer.{u} {n : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {ℱ : Subgroup (GL (Fin n) K)} (hmax : IsMaximalMFan (jordanM n) G ℱ) :
    IsRootTorus (minimalRootTorus ℱ) ∧
      G ≤ Subgroup.normalizer (minimalRootTorus ℱ : Set (GL (Fin n) K)) ∧
      (G ⊓ minimalRootTorus ℱ).relIndex G ≤ jordanN n := by
  obtain ⟨ℱ₀, hmax₀, huniq₀, hidx₀⟩ := thm_main2_field.{u} n K G hdiag
  have hℱ_eq : ℱ = ℱ₀ := huniq₀ ℱ hmax
  subst hℱ_eq
  have hG_norm_ℱ : G ≤ Subgroup.normalizer (ℱ : Set (GL (Fin n) K)) :=
    hmax₀.normal_of_unique huniq₀
  have hrem := remark6_normalizer_minimalRootTorus ℱ G
  have hGℱ_ne0 : (G ⊓ ℱ).relIndex G ≠ 0 := by
    have hG_ne0 : Nat.card G ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨1, G.one_mem⟩, ‹Finite G›⟩
    rw [inf_of_le_right hmax₀.1]
    exact ne_zero_of_dvd_ne_zero hG_ne0 (Subgroup.relIndex_dvd_card ℱ G)
  have hidx_S : (G ⊓ minimalRootTorus ℱ).relIndex G ≤ jordanN n := by
    have h1 := hrem.2 hGℱ_ne0
    rw [inf_of_le_right hmax₀.1] at h1
    exact h1.trans hidx₀
  exact ⟨isRootTorus_minimalRootTorus (IsMFan.isSimultaneouslyDiagonalizable hmax₀.2.1),
    hG_norm_ℱ.trans hrem.1, hidx_S⟩

/-- Existential form of **Section 2, Remark 6 (lines 256–257)** for a finite diagonalizable
subgroup `G ≤ GL (Fin n) K`. -/
theorem remark6_exists_rootTorus_normalizer.{u} {n : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable) :
    ∃ ℱ : Subgroup (GL (Fin n) K),
      IsMaximalMFan (jordanM n) G ℱ ∧
        IsRootTorus (minimalRootTorus ℱ) ∧
        G ≤ Subgroup.normalizer (minimalRootTorus ℱ : Set (GL (Fin n) K)) ∧
        (G ⊓ minimalRootTorus ℱ).relIndex G ≤ jordanN n := by
  obtain ⟨ℱ, hmax, _, _⟩ := thm_main2_field.{u} n K G hdiag
  exact ⟨ℱ, hmax, remark6_rootTorus_normalizer G hdiag hmax⟩

end Remarks

end Papers.arxiv_2305_00722
