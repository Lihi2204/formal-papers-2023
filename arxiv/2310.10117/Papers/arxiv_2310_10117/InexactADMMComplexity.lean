module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Le Peng, Ju Sun, "Federated
   Learning with Convex Global and Local Constraints", arXiv:2310.10117 (v1),
   https://arxiv.org/abs/2310.10117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2310_10117.InexactADMMBounds

/-!
# Inexact ADMM Subproblem Solver: Linear Convergence and Inner Complexity

Geometric recurrence (`lem:induct`), linear convergence of the ADMM potential `admmPotential`
(`lem:St-rec`), and explicit plus asymptotic $\mathcal{O}(|\log \tau|)$ iteration complexity for
Algorithm 2 (`thm:complexity-alg1`, `iter-alg1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `seq_geometric_recurrence_le`, `exists_seq_geometric_recurrence_counterexample`:
  geometric recurrence lemma (with `0 ≤ a 0` guard and explicit counterexample) (`lem:induct`).
- `admmRateR`, `admmContractFactor`, `admmPotentialErrCoeff`,
  `FiniteSumComposite.admmPotential_geometric_le`: contraction parameters and potential decay
  (`lem:St-rec`, `def:rrq`, `F-geo-converge`).
- `admmStopConst`, `admmIterBound`, `FiniteSumComposite.admmResidual_le_of_uniformLip`,
  `FiniteSumComposite.innerStopCond_admmIterBound_of_uniformLip`,
  `FiniteSumComposite.innerStopCond_le_admmIterBound_of_uniformLip`,
  `FiniteSumComposite.inner_complexity_bigO`: explicit iteration-complexity bound parameterized by
  a local Lipschitz constant `L` and unconditional `O(|log τ|)` complexity (`thm:complexity-alg1`,
  `iter-alg1`).

## Source correspondence

- `main.tex:923-945`: `seq_geometric_recurrence_le`.
- `main.tex:968-1006`:
  `admmRateR`, `admmContractFactor`, `admmPotentialErrCoeff`, `admmPotential_geometric_le`.
- `main.tex:441-443, 1009-1074`:
  `admmStopConst`, `admmIterBound`, `admmResidual_le_of_uniformLip`,
  `innerStopCond_le_admmIterBound_of_uniformLip`, `inner_complexity_bigO`.

## Formalization Notes

See `README.md#formalization-notes`:
- Missing `d` factor in `admmPotentialErrCoeff` and `admmStopConst` (`F-geo-converge`, `b`).
- Omitted nonnegativity `0 ≤ a 0` in `lem:induct`, witnessed by
  `exists_seq_geometric_recurrence_counterexample`.
- Nonempty-client guard `0 < n` in `admmRateR` (`def:rrq`).
- `O(|log τ|)` bound for `τ = 1`: offset `C₁ + C₂ |log τ|` holds on `(0, 1]`, and `C |log τ|`
  holds on `(0, 1/2]`.
-/

public section

namespace Papers.arxiv_2310_10117

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ s ∈ Finset.range m, r ^ s ≤ 1 / (1 - r) := by
  have hid : (1 - r) * ∑ s ∈ Finset.range m, r ^ s = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hrm : 0 ≤ r ^ m := pow_nonneg hr0 m
  exact (le_div_iff₀' (sub_pos.mpr hr1)).mpr (by linarith)

/-! ### Geometric Recurrence and Potential Decay (`lem:induct`, `lem:St-rec`) -/

section GeometricRecurrence

/-- Unconditional geometric recurrence bound without assuming `0 ≤ a 0`. -/
theorem seq_geometric_recurrence_le_raw {r c q : ℝ} {a : ℕ → ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrec : ∀ t : ℕ, (1 + r) * a (t + 1) ≤ a t + c * q ^ (2 * t)) (t : ℕ) :
    a t ≤ (1 / (1 + r)) ^ t * a 0 + (max q (1 / (1 + r))) ^ t * (c / (1 - q)) := by
  let M : ℝ := max q (1 / (1 + r))
  have h1r_pos : 0 < 1 + r := by linarith
  have hinv_pos : 0 < 1 / (1 + r) := div_pos one_pos h1r_pos
  have hinv_le : 1 / (1 + r) ≤ M := le_max_right _ _
  have hq_le : q ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := hinv_pos.le.trans hinv_le
  have hind : ∀ s : ℕ,
      a s ≤ (1 / (1 + r)) ^ s * a 0 + c * M ^ s * ∑ i ∈ Finset.range s, q ^ i := by
    intro s; induction s with
    | zero => simp
    | succ s ih =>
      have hm := mul_le_mul_of_nonneg_left (hrec s) hinv_pos.le
      rw [← mul_assoc, show (1 / (1 + r)) * (1 + r) = 1 by field_simp [h1r_pos.ne'], one_mul]
        at hm
      have h1 := mul_le_mul_of_nonneg_left ih hinv_pos.le
      have hM_step : (1 / (1 + r)) * (c * M ^ s * ∑ i ∈ Finset.range s, q ^ i) ≤
          c * M ^ (s + 1) * ∑ i ∈ Finset.range s, q ^ i := by
        rw [pow_succ']
        have hle := mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (mul_nonneg hc
          (pow_nonneg hM_nn s)) (Finset.sum_nonneg fun (i : ℕ) (_ : i ∈ Finset.range s) ↦
            pow_nonneg hq0 i))
        linarith
      have hpow : (1 / (1 + r)) * ((1 / (1 + r)) ^ s * a 0) = (1 / (1 + r)) ^ (s + 1) * a 0 := by
        rw [pow_succ']; ring
      have hprod := mul_le_mul hinv_le (pow_le_pow_left₀ hq0 hq_le s) (pow_nonneg hq0 s) hM_nn
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hprod (pow_nonneg hq0 s)) hc
      have hlhs : c * ((1 / (1 + r)) * q ^ s * q ^ s) = (1 / (1 + r)) * (c * q ^ (2 * s)) := by
        rw [two_mul, pow_add]; ring
      have hrhs : c * (M * M ^ s * q ^ s) = c * M ^ (s + 1) * q ^ s := by rw [pow_succ']; ring
      rw [Finset.sum_range_succ, mul_add]; linarith
  have hlast := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hq0 hq1 t)
    (mul_nonneg hc (pow_nonneg hM_nn t))
  rw [show c * M ^ t * (1 / (1 - q)) = M ^ t * (c / (1 - q)) by ring] at hlast
  exact (hind t).trans (add_le_add le_rfl hlast)

/-- Geometric recurrence lemma (`lem:induct`), repaired with the required initial-value
nonnegativity hypothesis `0 ≤ a 0`. -/
theorem seq_geometric_recurrence_le {r c q : ℝ} {a : ℕ → ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1) (ha0 : 0 ≤ a 0)
    (hrec : ∀ t : ℕ, (1 + r) * a (t + 1) ≤ a t + c * q ^ (2 * t)) (t : ℕ) :
    a t ≤ (max q (1 / (1 + r))) ^ t * (a 0 + c / (1 - q)) := by
  have hraw := seq_geometric_recurrence_le_raw hr hc hq0 hq1 hrec t
  have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg zero_le_one (by linarith)) (le_max_right q (1 / (1 + r))) t) ha0
  linarith

/-- Explicit counterexample showing that literal `lem:induct` fails without `0 ≤ a 0`. -/
theorem exists_seq_geometric_recurrence_counterexample :
    ∃ (r c q : ℝ) (a : ℕ → ℝ),
      0 < r ∧ 0 < c ∧ q ∈ Set.Ioo 0 1 ∧
      (∀ t : ℕ, (1 + r) * a (t + 1) ≤ a t + c * q ^ (2 * t)) ∧
      (max q (1 / (1 + r))) ^ 1 * (a 0 + c / (1 - q)) < a 1 := by
  refine ⟨1, 1, 3 / 4, fun t ↦ -100 * (1 / 2 : ℝ) ^ t, one_pos, one_pos,
    ⟨by norm_num, by norm_num⟩, fun t ↦ ?_, ?_⟩
  · have hq : 0 ≤ (1 : ℝ) * (3 / 4 : ℝ) ^ (2 * t) := by positivity
    dsimp only; rw [pow_succ']; linarith
  · norm_num

/-- Auxiliary contraction parameter $r$ (`def:rrq`), returning `1` when `n = 0`. -/
noncomputable def admmRateR {n : ℕ} (σ : ℝ) (ρ : Fin n → ℝ) (L : ℝ) : ℝ :=
  if hn : 0 < n then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i ↦ σ * ρ i / ((ρ i) ^ 2 + 2 * L ^ 2))
  else 1

/-- Definitional unfolding of `admmRateR`. -/
theorem admmRateR_def {n : ℕ} (σ : ℝ) (ρ : Fin n → ℝ) (L : ℝ) :
    admmRateR σ ρ L =
      if hn : 0 < n then
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun i ↦ σ * ρ i / ((ρ i) ^ 2 + 2 * L ^ 2))
      else 1 := (rfl)

/-- Positivity of `admmRateR`. -/
theorem admmRateR_pos {n : ℕ} {σ : ℝ} {ρ : Fin n → ℝ} (hσ : 0 < σ)
    (hρ : ∀ i, 0 < ρ i) (L : ℝ) : 0 < admmRateR σ ρ L := by
  rw [admmRateR_def]; split_ifs with hn
  · rw [Finset.lt_inf'_iff]; intro i _
    have hρi := hρ i; exact div_pos (mul_pos hσ hρi) (by positivity)
  · exact one_pos

/-- Componentwise upper bound for `admmRateR`. -/
theorem admmRateR_le {n : ℕ} (σ : ℝ) (ρ : Fin n → ℝ) (L : ℝ) (i : Fin n) :
    admmRateR σ ρ L ≤ σ * ρ i / ((ρ i) ^ 2 + 2 * L ^ 2) := by
  rw [admmRateR_def]; split_ifs with hn
  · exact Finset.inf'_le _ (Finset.mem_univ i)
  · exact absurd i.pos hn

/-- Contraction rate factor $q_r = \max\{q, 1 / (1 + r)\}$ (`def:rrq`). -/
noncomputable def admmContractFactor {n : ℕ} (q σ : ℝ) (ρ : Fin n → ℝ) (L : ℝ) : ℝ :=
  max q (1 / (1 + admmRateR σ ρ L))

/-- Definitional unfolding of `admmContractFactor`. -/
theorem admmContractFactor_def {n : ℕ} (q σ : ℝ) (ρ : Fin n → ℝ) (L : ℝ) :
    admmContractFactor q σ ρ L = max q (1 / (1 + admmRateR σ ρ L)) := (rfl)

/-- Positivity of `admmContractFactor`. -/
theorem admmContractFactor_pos {n : ℕ} (q : ℝ) {σ : ℝ} {ρ : Fin n → ℝ}
    (hσ : 0 < σ) (hρ : ∀ i, 0 < ρ i) (L : ℝ) :
    0 < admmContractFactor q σ ρ L := by
  rw [admmContractFactor_def]
  have hr := admmRateR_pos hσ hρ L
  exact lt_of_lt_of_le (div_pos one_pos (by linarith)) (le_max_right _ _)

/-- Strict upper bound `admmContractFactor < 1`. -/
theorem admmContractFactor_lt_one {n : ℕ} {q σ : ℝ} {ρ : Fin n → ℝ}
    (hq1 : q < 1) (hσ : 0 < σ) (hρ : ∀ i, 0 < ρ i) (L : ℝ) :
    admmContractFactor q σ ρ L < 1 := by
  rw [admmContractFactor_def, max_lt_iff]
  have hr := admmRateR_pos hσ hρ L
  exact ⟨hq1, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Lower bounds `q ≤ admmContractFactor` and `1 / (1 + admmRateR) ≤ admmContractFactor`. -/
theorem le_admmContractFactor {n : ℕ} (q σ : ℝ) (ρ : Fin n → ℝ) (L : ℝ) :
    q ≤ admmContractFactor q σ ρ L ∧
      1 / (1 + admmRateR σ ρ L) ≤ admmContractFactor q σ ρ L := by
  rw [admmContractFactor_def]; exact ⟨le_max_left _ _, le_max_right _ _⟩

/-- Error coefficient multiplying `q^(2t)` in the potential recurrence (`lem:St-rec`), with the
repaired ambient dimension factor `d`. -/
noncomputable def admmPotentialErrCoeff (d n : ℕ) (σ : ℝ) (ρ : Fin n → ℝ) (L : ℝ) : ℝ :=
  (d : ℝ) * (((n + 1 : ℝ) / (2 * σ)) + ∑ i : Fin n, σ / ((ρ i) ^ 2 + 2 * L ^ 2))

/-- Definitional unfolding of `admmPotentialErrCoeff`. -/
theorem admmPotentialErrCoeff_def (d n : ℕ) (σ : ℝ) (ρ : Fin n → ℝ) (L : ℝ) :
    admmPotentialErrCoeff d n σ ρ L =
      (d : ℝ) * (((n + 1 : ℝ) / (2 * σ)) + ∑ i : Fin n, σ / ((ρ i) ^ 2 + 2 * L ^ 2)) := (rfl)

/-- Nonnegativity of `admmPotentialErrCoeff`. -/
theorem admmPotentialErrCoeff_nonneg (d n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (ρ : Fin n → ℝ) (L : ℝ) : 0 ≤ admmPotentialErrCoeff d n σ ρ L := by
  rw [admmPotentialErrCoeff_def]
  exact mul_nonneg (Nat.cast_nonneg d) (add_nonneg (div_nonneg (by positivity) (by linarith))
    (Finset.sum_nonneg fun i _ ↦ div_nonneg hσ (by positivity)))

/-- Linear convergence bound on the ADMM potential $S_t$ (`lem:St-rec`), parameterized by any
uniform gradient Lipschitz modulus `L` on `innerCompactSet`. -/
theorem FiniteSumComposite.admmPotential_geometric_le {d n : ℕ} (F : FiniteSumComposite d n)
    {σ q L : ℝ} {ρ : Fin n → ℝ} {wTilde0 wTildeStar : PrimalSpace d}
    {w : ℕ → PrimalSpace d} {u lam : ℕ → Fin n → PrimalSpace d}
    (hF : F.IsRegular σ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hρ : ∀ i, 0 < ρ i)
    (hwStar : IsMinOn F.totalObj Set.univ wTildeStar)
    (horb : F.IsInexactADMMOrbit wTilde0 q ρ w u lam)
    (hL_lip : ∀ i : Fin (n + 1), ∀ x ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar,
      ∀ y ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar,
        ‖gradient (F.P i) x - gradient (F.P i) y‖ ≤ L * ‖x - y‖)
    (t : ℕ) :
    admmPotential ρ wTildeStar (fun i ↦ -gradient (F.P i.succ) wTildeStar) (u t) (lam t) ≤
      (admmContractFactor q σ ρ L) ^ t *
        (admmPotential ρ wTildeStar (fun i ↦ -gradient (F.P i.succ) wTildeStar) (u 0) (lam 0) +
          admmPotentialErrCoeff d n σ ρ L / (1 - q)) := by
  obtain ⟨hσ, _, _, _, _⟩ := (F.isRegular_iff σ).mp hF
  let lamStar : Fin n → PrimalSpace d := fun i ↦ -gradient (F.P i.succ) wTildeStar
  let S : ℕ → ℝ := fun s ↦ admmPotential ρ wTildeStar lamStar (u s) (lam s)
  have hS_rec : ∀ s : ℕ,
      (1 + admmRateR σ ρ L) * S (s + 1) ≤ S s + admmPotentialErrCoeff d n σ ρ L * q ^ (2 * s) :=
    fun s ↦ by
      have hly := F.admmLyapunov_step_le hF hρ hq0 hwStar horb s
      have hw_nn : 0 ≤ (σ / 2) * ‖w (s + 1) - wTildeStar‖ ^ 2 := by positivity
      have hwu_nn : 0 ≤ ∑ i : Fin n, (ρ i / 2) * ‖w (s + 1) - u s i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hρ i]) (sq_nonneg _)
      have hpot_lb : ∀ i : Fin n,
          admmRateR σ ρ L * ((ρ i / 2) * ‖wTildeStar - u (s + 1) i‖ ^ 2 +
              (1 / (2 * ρ i)) * ‖lamStar i - lam (s + 1) i‖ ^ 2) -
            (σ / ((ρ i) ^ 2 + 2 * L ^ 2)) * (d : ℝ) * (q ^ s) ^ 2 ≤
          (σ / 2) * ‖u (s + 1) i - wTildeStar‖ ^ 2 := fun i ↦ by
        obtain ⟨he_eq, _, he_sq⟩ := F.admmClientSub_opt_relation hF ρ horb s i
        have hu_mem := (F.admm_iterates_bound hF hq0 hq1 hρ hwStar horb s).2.2.2 i
        have hgrad_lip := hL_lip i.succ (u (s + 1) i) hu_mem wTildeStar
          (wTildeStar_mem_innerCompactSet F σ q ρ wTilde0 wTildeStar)
        have hdiff_eq : lamStar i - lam (s + 1) i =
            (gradient (F.P i.succ) (u (s + 1) i) - gradient (F.P i.succ) wTildeStar) -
              gradient (F.admmClientSub ρ (w (s + 1)) (lam s) i) (u (s + 1) i) := by
          dsimp [lamStar]; rw [he_eq]; abel
        have hnorm_le := (congrArg norm hdiff_eq).le.trans (norm_sub_le _ _)
        have hgrad_sq :
            ‖gradient (F.P i.succ) (u (s + 1) i) - gradient (F.P i.succ) wTildeStar‖ ^ 2 ≤
              L ^ 2 * ‖wTildeStar - u (s + 1) i‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hgrad_lip 2
          rwa [mul_pow, norm_sub_rev (u (s + 1) i) wTildeStar] at hsq
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        have hlam_sq : ‖lamStar i - lam (s + 1) i‖ ^ 2 ≤
            2 * L ^ 2 * ‖wTildeStar - u (s + 1) i‖ ^ 2 + 2 * (d : ℝ) * (q ^ s) ^ 2 := by
          nlinarith [sq_nonneg (‖gradient (F.P i.succ) (u (s + 1) i) -
            gradient (F.P i.succ) wTildeStar‖ -
            ‖gradient (F.admmClientSub ρ (w (s + 1)) (lam s) i) (u (s + 1) i)‖)]
        let V := (ρ i / 2) * ‖wTildeStar - u (s + 1) i‖ ^ 2 +
          (1 / (2 * ρ i)) * ‖lamStar i - lam (s + 1) i‖ ^ 2
        have hρi := hρ i; have hden : 0 < (ρ i) ^ 2 + 2 * L ^ 2 := by positivity
        have hV_nn : 0 ≤ V := add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg (by positivity) (sq_nonneg _))
        have hV_ub : V ≤ ((ρ i ^ 2 + 2 * L ^ 2) / (2 * ρ i)) * ‖wTildeStar - u (s + 1) i‖ ^ 2 +
            (1 / ρ i) * (d : ℝ) * (q ^ s) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hlam_sq
            (show (0 : ℝ) ≤ 1 / (2 * ρ i) by positivity)
          have hcomb : (ρ i / 2) * ‖wTildeStar - u (s + 1) i‖ ^ 2 +
              (1 / (2 * ρ i)) * (2 * L ^ 2 * ‖wTildeStar - u (s + 1) i‖ ^ 2 +
                2 * (d : ℝ) * (q ^ s) ^ 2) =
              ((ρ i ^ 2 + 2 * L ^ 2) / (2 * ρ i)) * ‖wTildeStar - u (s + 1) i‖ ^ 2 +
                (1 / ρ i) * (d : ℝ) * (q ^ s) ^ 2 := by field_simp [hρi.ne']; ring
          dsimp [V]; linarith
        have hstep1 : (σ * ρ i / ((ρ i) ^ 2 + 2 * L ^ 2)) * V -
            (σ / ((ρ i) ^ 2 + 2 * L ^ 2)) * (d : ℝ) * (q ^ s) ^ 2 ≤
            (σ / 2) * ‖u (s + 1) i - wTildeStar‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hV_ub
            (show (0 : ℝ) ≤ σ * ρ i / ((ρ i) ^ 2 + 2 * L ^ 2) by positivity)
          have hrhs1 : (σ * ρ i / ((ρ i) ^ 2 + 2 * L ^ 2)) *
              (((ρ i ^ 2 + 2 * L ^ 2) / (2 * ρ i)) * ‖wTildeStar - u (s + 1) i‖ ^ 2 +
                (1 / ρ i) * (d : ℝ) * (q ^ s) ^ 2) =
              (σ / 2) * ‖wTildeStar - u (s + 1) i‖ ^ 2 +
                (σ / ((ρ i) ^ 2 + 2 * L ^ 2)) * (d : ℝ) * (q ^ s) ^ 2 := by
            field_simp [hρi.ne', hden.ne']
          rw [norm_sub_rev (u (s + 1) i) wTildeStar]; linarith
        exact (sub_le_sub_right (mul_le_mul_of_nonneg_right (admmRateR_le σ ρ L i) hV_nn) _).trans
          hstep1
      have hpot_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpot_lb i
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hpot_sum
      rw [← admmPotential_def] at hpot_sum
      have herr_eq : (∑ i : Fin n, σ / ((ρ i) ^ 2 + 2 * L ^ 2)) * (d : ℝ) * (q ^ s) ^ 2 +
          ((n + 1 : ℝ) * d / (2 * σ)) * (q ^ s) ^ 2 =
          admmPotentialErrCoeff d n σ ρ L * q ^ (2 * s) := by
        rw [admmPotentialErrCoeff_def, show (q ^ s) ^ 2 = q ^ (2 * s) by ring]; ring
      linarith
  exact seq_geometric_recurrence_le (admmRateR_pos hσ hρ L)
    (admmPotentialErrCoeff_nonneg d n hσ.le ρ L) hq0 hq1
    (admmPotential_nonneg (fun i ↦ (hρ i).le) _ _ _ _) hS_rec t

end GeometricRecurrence

/-! ### Iteration Complexity of Algorithm 2 (`thm:complexity-alg1`) -/

section InnerComplexity

/-- Prefactor $b$ appearing in the inner-residual decay bound `(n + 1 + b) q_r^{t/2}`
(`thm:complexity-alg1`). -/
noncomputable def admmStopConst {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) (L : ℝ) : ℝ :=
  (2 / Real.sqrt σ * ∑ i : Fin n, (L + ρ i) + Real.sqrt (2 * ∑ i : Fin n, ρ i)) *
    (Real.sqrt (admmPotential ρ wTildeStar (fun i ↦ -gradient (F.P i.succ) wTildeStar)
        (fun _ ↦ wTilde0) (fun i ↦ -gradient (F.P i.succ) wTilde0) +
      admmPotentialErrCoeff d n σ ρ L / (1 - q)) +
    Real.sqrt (((n + 1 : ℝ) * d) / (2 * σ)))

/-- Definitional unfolding of `admmStopConst`. -/
theorem admmStopConst_def {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) (L : ℝ) :
    admmStopConst F σ q ρ wTilde0 wTildeStar L =
      (2 / Real.sqrt σ * ∑ i : Fin n, (L + ρ i) + Real.sqrt (2 * ∑ i : Fin n, ρ i)) *
        (Real.sqrt (admmPotential ρ wTildeStar (fun i ↦ -gradient (F.P i.succ) wTildeStar)
            (fun _ ↦ wTilde0) (fun i ↦ -gradient (F.P i.succ) wTilde0) +
          admmPotentialErrCoeff d n σ ρ L / (1 - q)) +
        Real.sqrt (((n + 1 : ℝ) * d) / (2 * σ))) := (rfl)

/-- Nonnegativity of `admmStopConst`. -/
theorem admmStopConst_nonneg {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {L : ℝ} (hL : 0 ≤ L)
    (wTilde0 wTildeStar : PrimalSpace d) :
    0 ≤ admmStopConst F σ q ρ wTilde0 wTildeStar L := by
  rw [admmStopConst_def]
  exact mul_nonneg (add_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ add_nonneg hL (hρ i))) (Real.sqrt_nonneg _))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Explicit upper bound on the stopping iteration index `T` (`iter-alg1`), so Algorithm 2
terminates in at most `admmIterBound + 1` iterations. -/
noncomputable def admmIterBound {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) (L τ : ℝ) : ℕ :=
  Nat.ceil (2 * Real.log (τ / ((n + 1 : ℝ) + admmStopConst F σ q ρ wTilde0 wTildeStar L)) /
    Real.log (admmContractFactor q σ ρ L))

/-- Definitional unfolding of `admmIterBound`. -/
theorem admmIterBound_def {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) (L τ : ℝ) :
    admmIterBound F σ q ρ wTilde0 wTildeStar L τ =
      Nat.ceil (2 * Real.log (τ / ((n + 1 : ℝ) + admmStopConst F σ q ρ wTilde0 wTildeStar L)) /
        Real.log (admmContractFactor q σ ρ L)) := (rfl)

/-- Geometric decay bound on the inner stopping residual of Algorithm 2 (`upbd:epst-local`). -/
theorem FiniteSumComposite.admmResidual_le_of_uniformLip {d n : ℕ} (F : FiniteSumComposite d n)
    {σ q L : ℝ} {ρ : Fin n → ℝ} {wTilde0 wTildeStar : PrimalSpace d}
    {w : ℕ → PrimalSpace d} {u lam : ℕ → Fin n → PrimalSpace d}
    (hF : F.IsRegular σ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hρ : ∀ i, 0 < ρ i) (hL : 0 ≤ L)
    (hwStar : IsMinOn F.totalObj Set.univ wTildeStar)
    (horb : F.IsInexactADMMOrbit wTilde0 q ρ w u lam)
    (hL_lip : ∀ i : Fin (n + 1), ∀ x ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar,
      ∀ y ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar,
        ‖gradient (F.P i) x - gradient (F.P i) y‖ ≤ L * ‖x - y‖)
    (t : ℕ) :
    FiniteSumComposite.innerStepTol q t +
        ∑ i : Fin n, F.admmLocalErr ρ (w (t + 1)) (lam t) (u t) i ≤
      ((n + 1 : ℝ) + admmStopConst F σ q ρ wTilde0 wTildeStar L) *
        (Real.sqrt (admmContractFactor q σ ρ L)) ^ t := by
  obtain ⟨hσ, _, _, _, _⟩ := (F.isRegular_iff σ).mp hF
  obtain ⟨_, hu0, hlam0, hstep⟩ := (F.isInexactADMMOrbit_iff wTilde0 q ρ w u lam).mp horb
  obtain ⟨_, hcli, _⟩ := hstep t
  let lamStar : Fin n → PrimalSpace d := fun i ↦ -gradient (F.P i.succ) wTildeStar
  let M : ℝ := admmPotential ρ wTildeStar lamStar (fun _ ↦ wTilde0)
    (fun i ↦ -gradient (F.P i.succ) wTilde0) + admmPotentialErrCoeff d n σ ρ L / (1 - q)
  let E : ℝ := ((n + 1 : ℝ) * d) / (2 * σ)
  let qr : ℝ := admmContractFactor q σ ρ L
  have hM_nn : 0 ≤ M := add_nonneg (admmPotential_nonneg (fun i ↦ (hρ i).le) _ _ _ _)
    (div_nonneg (admmPotentialErrCoeff_nonneg d n hσ.le ρ L) (by linarith))
  have hE_nn : 0 ≤ E := by positivity
  have hqr_pos : 0 < qr := admmContractFactor_pos q hσ hρ L
  have hqr_lt : qr < 1 := admmContractFactor_lt_one hq1 hσ hρ L
  have hq_le_sqrt : q ≤ Real.sqrt qr := (le_admmContractFactor q σ ρ L).1.trans
    (Real.le_sqrt_of_sq_le (by nlinarith [hqr_pos, hqr_lt]))
  have hqt_le : q ^ t ≤ (Real.sqrt qr) ^ t := pow_le_pow_left₀ hq0 hq_le_sqrt t
  have hpot_t : admmPotential ρ wTildeStar lamStar (u t) (lam t) ≤ M * qr ^ t := by
    have hgeo := F.admmPotential_geometric_le hF hq0 hq1 hρ hwStar horb hL_lip t
    rw [show u 0 = fun _ ↦ wTilde0 from funext hu0,
      show lam 0 = fun i ↦ -gradient (F.P i.succ) wTilde0 from funext hlam0] at hgeo
    exact hgeo.trans_eq (mul_comm _ _)
  have hcomb_rhs :
      admmPotential ρ wTildeStar lamStar (u t) (lam t) + E * (q ^ t) ^ 2 ≤
        ((Real.sqrt M + Real.sqrt E) * (Real.sqrt qr) ^ t) ^ 2 := by
    have hsqrt_M : (Real.sqrt M * (Real.sqrt qr) ^ t) ^ 2 = M * qr ^ t := by
      rw [mul_pow, Real.sq_sqrt hM_nn, ← pow_mul, mul_comm t 2, pow_mul, Real.sq_sqrt hqr_pos.le]
    have hsqrt_E : (Real.sqrt E * q ^ t) ^ 2 = E * (q ^ t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hE_nn]
    have hcross : 0 ≤ 2 * (Real.sqrt M * (Real.sqrt qr) ^ t) * (Real.sqrt E * q ^ t) := by
      positivity
    have h1 : M * qr ^ t + E * (q ^ t) ^ 2 ≤
        (Real.sqrt M * (Real.sqrt qr) ^ t + Real.sqrt E * q ^ t) ^ 2 := by nlinarith
    have h2 : Real.sqrt M * (Real.sqrt qr) ^ t + Real.sqrt E * q ^ t ≤
        (Real.sqrt M + Real.sqrt E) * (Real.sqrt qr) ^ t := by
      linarith [mul_le_mul_of_nonneg_left hqt_le (Real.sqrt_nonneg E)]
    have h2_sq := pow_le_pow_left₀ (by positivity) h2 2; linarith
  have hly := F.admmLyapunov_step_le hF hρ hq0 hwStar horb t
  have hpot_nn := admmPotential_nonneg (fun j ↦ (hρ j).le) wTildeStar lamStar
    (u (t + 1)) (lam (t + 1))
  have hwu_bound : ∀ i : Fin n,
      ‖w (t + 1) - u (t + 1) i‖ ≤
        (2 / Real.sqrt σ) * ((Real.sqrt M + Real.sqrt E) * (Real.sqrt qr) ^ t) := fun i ↦ by
    have htri : ‖w (t + 1) - u (t + 1) i‖ ≤
        ‖w (t + 1) - wTildeStar‖ + ‖u (t + 1) i - wTildeStar‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (w (t + 1) - wTildeStar) (u (t + 1) i - wTildeStar)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq : ‖w (t + 1) - u (t + 1) i‖ ^ 2 ≤
        2 * ‖w (t + 1) - wTildeStar‖ ^ 2 + 2 * ‖u (t + 1) i - wTildeStar‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w (t + 1) - wTildeStar‖ - ‖u (t + 1) i - wTildeStar‖)]
    have hdiff_sq := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ σ / 4 by positivity)
    have hsingle := mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun j _ ↦ sq_nonneg ‖u (t + 1) j - wTildeStar‖) (Finset.mem_univ i))
      (show (0 : ℝ) ≤ σ / 2 by positivity)
    have hdrop2 : 0 ≤ ∑ j : Fin n, (ρ j / 2) * ‖w (t + 1) - u t j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by linarith [hρ j]) (sq_nonneg _)
    have hsq_le : ((Real.sqrt σ / 2) * ‖w (t + 1) - u (t + 1) i‖) ^ 2 ≤
        ((Real.sqrt M + Real.sqrt E) * (Real.sqrt qr) ^ t) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hσ.le]; linarith
    have hpos1 : 0 ≤ (Real.sqrt σ / 2) * ‖w (t + 1) - u (t + 1) i‖ := by positivity
    have hpos2 : 0 ≤ (Real.sqrt M + Real.sqrt E) * (Real.sqrt qr) ^ t := by positivity
    have hmul := mul_le_mul_of_nonneg_left (by nlinarith : (Real.sqrt σ / 2) *
      ‖w (t + 1) - u (t + 1) i‖ ≤ (Real.sqrt M + Real.sqrt E) * (Real.sqrt qr) ^ t)
      (show (0 : ℝ) ≤ 2 / Real.sqrt σ by positivity)
    rwa [← mul_assoc, show (2 / Real.sqrt σ) * (Real.sqrt σ / 2) = 1 by
      field_simp [(Real.sqrt_pos.mpr hσ).ne'], one_mul] at hmul
  have hwut_sum_bound : ∑ i : Fin n, ρ i * ‖w (t + 1) - u t i‖ ≤
      Real.sqrt (2 * ∑ i : Fin n, ρ i) * ((Real.sqrt M + Real.sqrt E) * (Real.sqrt qr) ^ t) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ Real.sqrt (ρ i)) (fun i ↦ Real.sqrt (ρ i) * ‖w (t + 1) - u t i‖)
    simp_rw [show ∀ i : Fin n, Real.sqrt (ρ i) * (Real.sqrt (ρ i) * ‖w (t + 1) - u t i‖) =
        ρ i * ‖w (t + 1) - u t i‖ from fun i ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hρ i).le],
      show ∀ i : Fin n, (Real.sqrt (ρ i)) ^ 2 = ρ i from fun i ↦ Real.sq_sqrt (hρ i).le,
      show ∀ i : Fin n, (Real.sqrt (ρ i) * ‖w (t + 1) - u t i‖) ^ 2 =
        2 * ((ρ i / 2) * ‖w (t + 1) - u t i‖ ^ 2) from fun i ↦ by
          rw [mul_pow, Real.sq_sqrt (hρ i).le]; ring, ← Finset.mul_sum] at hcs
    have hdrop1 : 0 ≤ (σ / 2) * (‖w (t + 1) - wTildeStar‖ ^ 2 +
        ∑ i : Fin n, ‖u (t + 1) i - wTildeStar‖ ^ 2) :=
      mul_nonneg (by positivity)
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hsum_ρ_nn : 0 ≤ ∑ i : Fin n, ρ i := Finset.sum_nonneg fun i _ ↦ (hρ i).le
    have hdrop_s : ∑ i : Fin n, (ρ i / 2) * ‖w (t + 1) - u t i‖ ^ 2 ≤
        ((Real.sqrt M + Real.sqrt E) * (Real.sqrt qr) ^ t) ^ 2 := by linarith
    have hsq_le : (∑ i : Fin n, ρ i * ‖w (t + 1) - u t i‖) ^ 2 ≤
        (Real.sqrt (2 * ∑ i : Fin n, ρ i) *
          ((Real.sqrt M + Real.sqrt E) * (Real.sqrt qr) ^ t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hdrop_s
        (show (0 : ℝ) ≤ 2 * ∑ i : Fin n, ρ i by linarith)]
    have hpos1 : 0 ≤ ∑ i : Fin n, ρ i * ‖w (t + 1) - u t i‖ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hρ i).le (norm_nonneg _)
    have hpos2 : 0 ≤ Real.sqrt (2 * ∑ i : Fin n, ρ i) *
        ((Real.sqrt M + Real.sqrt E) * (Real.sqrt qr) ^ t) := by positivity
    nlinarith
  have hlocal_bound : ∀ i : Fin n,
      F.admmLocalErr ρ (w (t + 1)) (lam t) (u t) i ≤
        q ^ t + (L + ρ i) * ‖w (t + 1) - u (t + 1) i‖ + ρ i * ‖w (t + 1) - u t i‖ := fun i ↦ by
    rw [FiniteSumComposite.admmLocalErr_def]
    let g_w := gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (w (t + 1))
    let g_u := gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i)
    have htri : linfNorm (g_w - ρ i • (w (t + 1) - u t i)) ≤
        linfNorm g_u + linfNorm (g_w - g_u) + linfNorm (ρ i • (w (t + 1) - u t i)) := by
      rw [show g_w - ρ i • (w (t + 1) - u t i) =
        g_u + (g_w - g_u) + (-(ρ i • (w (t + 1) - u t i))) by abel]
      refine (linfNorm_add_le _ _).trans (add_le_add (linfNorm_add_le _ _) ?_)
      rw [linfNorm_neg]
    have h1 : linfNorm g_u ≤ q ^ t := by
      simpa only [g_u, FiniteSumComposite.innerStepTol_def] using hcli i
    have h2 : linfNorm (g_w - g_u) ≤ (L + ρ i) * ‖w (t + 1) - u (t + 1) i‖ := by
      have hdiff : g_w - g_u =
          (gradient (F.P i.succ) (w (t + 1)) - gradient (F.P i.succ) (u (t + 1) i)) +
            ρ i • (w (t + 1) - u (t + 1) i) := by
        dsimp [g_w, g_u]; rw [F.gradient_admmClientSub_self hF, F.gradient_admmClientSub hF]
        simp only [smul_sub]; abel
      have hb := F.admm_iterates_bound hF hq0 hq1 hρ hwStar horb t
      have hlip_i := hL_lip i.succ (w (t + 1)) hb.2.2.1 (u (t + 1) i) (hb.2.2.2 i)
      refine (linfNorm_le_norm _).trans ?_; rw [hdiff]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (hρ i).le]; linarith
    have h3 : linfNorm (ρ i • (w (t + 1) - u t i)) ≤ ρ i * ‖w (t + 1) - u t i‖ :=
      (linfNorm_le_norm _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (hρ i).le])
    linarith
  have hsum_err := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlocal_bound i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_err
  have hsum_wu := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hwu_bound i) (add_nonneg hL (hρ i).le)).trans_eq
    (by rw [← Finset.sum_mul])
  rw [FiniteSumComposite.innerStepTol_def, admmStopConst_def]
  have hqt_mul := mul_le_mul_of_nonneg_left hqt_le (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity)
  linarith

/-- Concrete termination witness: Algorithm 2 satisfies `(sbpb:stop)` at iteration
`T = admmIterBound F σ q ρ wTilde0 wTildeStar L τ`. -/
theorem FiniteSumComposite.innerStopCond_admmIterBound_of_uniformLip {d n : ℕ}
    (F : FiniteSumComposite d n) {σ q L τ : ℝ} {ρ : Fin n → ℝ}
    {wTilde0 wTildeStar : PrimalSpace d} {w : ℕ → PrimalSpace d}
    {u lam : ℕ → Fin n → PrimalSpace d}
    (hF : F.IsRegular σ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hρ : ∀ i, 0 < ρ i)
    (hL : 0 ≤ L) (hτ : 0 < τ) (hwStar : IsMinOn F.totalObj Set.univ wTildeStar)
    (horb : F.IsInexactADMMOrbit wTilde0 q ρ w u lam)
    (hL_lip : ∀ i : Fin (n + 1), ∀ x ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar,
      ∀ y ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar,
        ‖gradient (F.P i) x - gradient (F.P i) y‖ ≤ L * ‖x - y‖) :
    F.innerStopCond q ρ w u lam τ (admmIterBound F σ q ρ wTilde0 wTildeStar L τ) := by
  obtain ⟨hσ, _, _, _, _⟩ := (F.isRegular_iff σ).mp hF
  let A : ℝ := (n + 1 : ℝ) + admmStopConst F σ q ρ wTilde0 wTildeStar L
  let qr : ℝ := admmContractFactor q σ ρ L
  let T : ℕ := admmIterBound F σ q ρ wTilde0 wTildeStar L τ
  have hA_pos : 0 < A := by
    have hb := admmStopConst_nonneg F σ q (fun i ↦ (hρ i).le) hL wTilde0 wTildeStar
    dsimp [A]; linarith
  have hqr_pos : 0 < qr := admmContractFactor_pos q hσ hρ L
  have hlog_qr : Real.log qr < 0 := Real.log_neg hqr_pos (admmContractFactor_lt_one hq1 hσ hρ L)
  have hT_ge : 2 * Real.log (τ / A) / Real.log qr ≤ (T : ℝ) := by
    dsimp [T, A, qr]; rw [admmIterBound_def]; exact Nat.le_ceil _
  have hlog_le : ((T : ℝ) / 2) * Real.log qr ≤ Real.log (τ / A) := by
    have hmul := mul_le_mul_of_nonneg_right hT_ge (show (0 : ℝ) ≤ (-Real.log qr) / 2 by linarith)
    have hlhs :
        (2 * Real.log (τ / A) / Real.log qr) * ((-Real.log qr) / 2) = -Real.log (τ / A) := by
      calc _ = -(Real.log (τ / A) * (Real.log qr / Real.log qr)) := by ring
        _ = -Real.log (τ / A) := by rw [div_self hlog_qr.ne, mul_one]
    linarith [show (T : ℝ) * ((-Real.log qr) / 2) = -(((T : ℝ) / 2) * Real.log qr) by ring]
  have hexp_le : (Real.sqrt qr) ^ T ≤ τ / A := by
    have hexp_lhs : Real.exp (((T : ℝ) / 2) * Real.log qr) = (Real.sqrt qr) ^ T := by
      rw [show ((T : ℝ) / 2) * Real.log qr = (T : ℝ) * (Real.log qr / 2) by ring,
        ← Real.log_sqrt hqr_pos.le, Real.exp_nat_mul, Real.exp_log (Real.sqrt_pos.mpr hqr_pos)]
    rw [← hexp_lhs, ← Real.exp_log (div_pos hτ hA_pos), Real.exp_le_exp]; exact hlog_le
  have hres := F.admmResidual_le_of_uniformLip hF hq0 hq1 hρ hL hwStar horb hL_lip T
  rw [F.innerStopCond_iff]
  have hmul := mul_le_mul_of_nonneg_left hexp_le hA_pos.le
  rw [mul_div_cancel₀ _ hA_pos.ne'] at hmul; exact hres.trans hmul

/-- Parameterized iteration complexity of Algorithm 2: for any `τ > 0` and any uniform Lipschitz
constant `L ≥ 0` on `innerCompactSet`, Algorithm 2 terminates at some
`T ≤ admmIterBound ... τ`. -/
theorem FiniteSumComposite.innerStopCond_le_admmIterBound_of_uniformLip {d n : ℕ}
    (F : FiniteSumComposite d n) {σ q L τ : ℝ} {ρ : Fin n → ℝ}
    {wTilde0 wTildeStar : PrimalSpace d} {w : ℕ → PrimalSpace d}
    {u lam : ℕ → Fin n → PrimalSpace d}
    (hF : F.IsRegular σ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hρ : ∀ i, 0 < ρ i)
    (hL : 0 ≤ L) (hτ : 0 < τ) (hwStar : IsMinOn F.totalObj Set.univ wTildeStar)
    (horb : F.IsInexactADMMOrbit wTilde0 q ρ w u lam)
    (hL_lip : ∀ i : Fin (n + 1), ∀ x ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar,
      ∀ y ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar,
        ‖gradient (F.P i) x - gradient (F.P i) y‖ ≤ L * ‖x - y‖) :
    ∃ T ≤ admmIterBound F σ q ρ wTilde0 wTildeStar L τ,
      F.innerStopCond q ρ w u lam τ T :=
  ⟨admmIterBound F σ q ρ wTilde0 wTildeStar L τ, le_rfl,
    F.innerStopCond_admmIterBound_of_uniformLip hF hq0 hq1 hρ hL hτ hwStar horb hL_lip⟩

/-- Unconditional $\mathcal{O}(|\log \tau|)$ iteration complexity and output stationarity of
Algorithm 2 (`thm:complexity-alg1`), obtaining `L > 0` via compactness of `innerCompactSet`. -/
theorem FiniteSumComposite.inner_complexity_bigO {d n : ℕ} (F : FiniteSumComposite d n)
    {σ q : ℝ} {ρ : Fin n → ℝ} {wTilde0 wTildeStar : PrimalSpace d}
    {w : ℕ → PrimalSpace d} {u lam : ℕ → Fin n → PrimalSpace d}
    (hF : F.IsRegular σ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hρ : ∀ i, 0 < ρ i)
    (hwStar : IsMinOn F.totalObj Set.univ wTildeStar)
    (horb : F.IsInexactADMMOrbit wTilde0 q ρ w u lam) :
    (∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∃ T : ℕ,
      (T + 1 : ℝ) ≤ C₁ + C₂ * |Real.log τ| ∧
      F.innerStopCond q ρ w u lam τ T ∧
      linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d)) F.totalObj (w (T + 1))) ≤
        ENNReal.ofReal τ) ∧
    (∃ C > (0 : ℝ), ∀ τ ∈ Set.Ioc (0 : ℝ) (1 / 2 : ℝ), ∃ T : ℕ,
      (T + 1 : ℝ) ≤ C * |Real.log τ| ∧
      F.innerStopCond q ρ w u lam τ T ∧
      linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d)) F.totalObj (w (T + 1))) ≤
        ENNReal.ofReal τ) := by
  obtain ⟨hσ, _, _, _, _⟩ := (F.isRegular_iff σ).mp hF
  obtain ⟨L, hL_pos, hL_lip⟩ := F.uniformLipOn_grad hF
    (isCompact_innerCompactSet F σ q ρ wTilde0 wTildeStar)
  let A : ℝ := (n + 1 : ℝ) + admmStopConst F σ q ρ wTilde0 wTildeStar L
  let qr : ℝ := admmContractFactor q σ ρ L
  have hb := admmStopConst_nonneg F σ q (fun i ↦ (hρ i).le) hL_pos.le wTilde0 wTildeStar
  have hA_ge_one : 1 ≤ A := by
    have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    dsimp [A]; linarith
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos hA_ge_one
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA_ge_one
  have hden_pos : 0 < -Real.log qr := neg_pos.mpr
    (Real.log_neg (admmContractFactor_pos q hσ hρ L) (admmContractFactor_lt_one hq1 hσ hρ L))
  let C₂ : ℝ := 2 / (-Real.log qr)
  let C₁ : ℝ := 2 + 2 * Real.log A / (-Real.log qr)
  have hpart1 : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∃ T : ℕ,
      (T + 1 : ℝ) ≤ C₁ + C₂ * |Real.log τ| ∧ F.innerStopCond q ρ w u lam τ T ∧
      linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d)) F.totalObj (w (T + 1))) ≤
        ENNReal.ofReal τ := by
    rintro τ ⟨hτ0, hτ1⟩
    let T : ℕ := admmIterBound F σ q ρ wTilde0 wTildeStar L τ
    have hstop := F.innerStopCond_admmIterBound_of_uniformLip hF hq0 hq1 hρ hL_pos.le hτ0
      hwStar horb hL_lip
    have hstat := F.linfEDist_subdifferential_totalObj_le_of_innerStopCond hF hρ hq0 horb hstop
    have hx_eq : 2 * Real.log (τ / A) / Real.log qr =
        2 * Real.log A / (-Real.log qr) + (2 / (-Real.log qr)) * |Real.log τ| := by
      rw [Real.log_div hτ0.ne' hA_pos.ne', abs_of_nonpos (Real.log_nonpos hτ0.le hτ1)]
      field_simp [hden_pos.ne']; ring
    have hceil : (T : ℝ) < 2 * Real.log (τ / A) / Real.log qr + 1 := by
      dsimp [T, A, qr]; rw [admmIterBound_def]
      exact Nat.ceil_lt_add_one (by rw [hx_eq]; positivity)
    refine ⟨T, ?_, hstop, hstat⟩; dsimp [C₁, C₂]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := C₁ / Real.log 2 + C₂
  refine ⟨⟨C₁, by dsimp [C₁]; positivity, C₂, by dsimp [C₂]; positivity, hpart1⟩,
    ⟨C, by dsimp [C, C₁, C₂]; positivity, fun τ ⟨hτ0, hτhalf⟩ ↦ ?_⟩⟩
  obtain ⟨T, hT_le, hstop, hstat⟩ := hpart1 τ ⟨hτ0, hτhalf.trans (by norm_num)⟩
  have hlog_tau_ge : Real.log 2 ≤ |Real.log τ| := by
    have hlog_le : Real.log τ ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log hτ0 hτhalf
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [abs_of_nonpos (hlog_le.trans (by linarith))]; linarith
  have hC₁_le := mul_le_mul_of_nonneg_left hlog_tau_ge (show (0 : ℝ) ≤ C₁ / Real.log 2 by
    dsimp [C₁]; positivity)
  rw [div_mul_cancel₀ _ hlog2_pos.ne'] at hC₁_le
  exact ⟨T, by dsimp [C]; linarith, hstop, hstat⟩

end InnerComplexity

end Papers.arxiv_2310_10117
