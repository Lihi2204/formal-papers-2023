module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sudhan Majhi, Shubhabrata
   Paul, "A Direct Construction of Optimal 2D-ZCACS with Flexible Array Size and Large Set
   Size", arXiv:2301.02400 (v1), https://arxiv.org/abs/2301.02400. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02400.PathOrbits
import Mathlib.Tactic.Linarith

/-!
# Unconditional Off-Zero-Lag Vanishing for $\mathbf{A}^t$ (`arXiv:2301.02400v1`)

This module combines $\theta$-orbit cancellation on root-digit mismatches with path-prefix orbit
cancellation on matched-root pairs to prove unconditionally (for all exponents $k_i, r_j \ge 1$)
that the constituent array sets $\mathbf{A}^t$ from Section 2 of `arXiv:2301.02400v1` satisfy
$\mathcal{C}(\mathbf{A}^t, \mathbf{A}^{t'})(\tau_1, \tau_2) = 0$ for every nonzero shift
$(\tau_1, \tau_2) \neq (0, 0)$.

## Main declarations

* `cccArrayA_off_zero_lag_term_theta`: pointwise $\theta$-sum cancellation whenever any row or
  column root digit differs between $(\gamma_1, \mu_1)$ and $(\gamma_2, \mu_2)$.
* `cccArrayA_codeCrossCorr2D_of_ne_zero`: complete off-zero-lag vanishing of
  `InformationTheory.codeCrossCorr2D` for `cccArrayA` at $(\tau_1, \tau_2) \neq (0, 0)$.

## Source correspondence

* `sn-article.tex`:
  - Section 2, Lemma 3 (`\label{KB}`, `sn-article.tex:336-342`): off-zero-lag 2D-CCC vanishing
    of $\mathbf{A}^t$ (`cccArrayA_codeCrossCorr2D_of_ne_zero`).

## Formalization Notes

None (off-zero-lag vanishing holds for all $k_i, r_j \ge 1$; the zero-lag collision for
$k_i \ge 2$ or $r_j \ge 2$ is isolated in `Lemmas.lean`).
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2301_02400

section OffZeroLagVanishing

/-- Sum over `θ` cancels at any entry pair `(γ₁, μ₁), (γ₂, μ₂)` differing on at least one
root digit `γ_{i₀, π_{i₀}(0)}` or `μ_{j₀, σ_{j₀}(0)}`. -/
theorem cccArrayA_off_zero_lag_term_theta {a b : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hk : ∀ i, 1 ≤ k i) (hr : ∀ j, 1 ≤ r j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (t t' : Fin (alphaVal p k q r))
    (γ₁ γ₂ : Fin (innerRowLen p m)) (μ₁ μ₂ : Fin (innerColLen q n))
    (hdiff : (∃ i₀ : Fin a,
        innerRowCoord p m hp γ₁ i₀ (π i₀ ⟨0, hm i₀⟩) ≠
          innerRowCoord p m hp γ₂ i₀ (π i₀ ⟨0, hm i₀⟩)) ∨
      (∃ j₀ : Fin b,
        innerColCoord q n hq μ₁ j₀ (σ j₀ ⟨0, hn j₀⟩) ≠
          innerColCoord q n hq μ₂ j₀ (σ j₀ ⟨0, hn j₀⟩))) :
    (∑ θ : Fin (alphaVal p k q r),
      cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
        star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂)) = 0 := by
  have hlam : 0 < lambdaVal p q := lambdaVal_pos hp hq
  rcases hdiff with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · have hp2 : 2 ≤ p i₀ := two_le_of_fin_ne hi₀
    refine sum_eq_zero_of_fin_orbit (hp i₀) Finset.univ _
      (fun v θ ↦ shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun v _ _ _ _ heq ↦ shiftThetaRow_injective p k q r hp hq i₀ (hk i₀) v heq)
      (fun θ _ ↦ ?_)
    let δ : ℤ := (innerRowCoord p m hp γ₁ i₀ (π i₀ ⟨0, hm i₀⟩) : ℤ) -
      (innerRowCoord p m hp γ₂ i₀ (π i₀ ⟨0, hm i₀⟩) : ℤ)
    have hδ : ¬ ((p i₀ : ℤ) ∣ δ) := not_dvd_fin_sub hi₀
    let baseInt : ℤ :=
      (mvfF p m q n hp hq π σ d c γ₁ μ₁ - mvfF p m q n hp hq π σ d c γ₂ μ₂) +
      (∑ i ∈ Finset.univ.erase i₀, ((lambdaVal p q / p i : ℕ) : ℤ) *
        ((innerRowCoord p m hp γ₁ i (π i ⟨0, hm i⟩) : ℤ) -
          (innerRowCoord p m hp γ₂ i (π i ⟨0, hm i⟩) : ℤ)) *
        ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) +
      (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
        ((innerColCoord q n hq μ₁ j (σ j ⟨0, hn j⟩) : ℤ) -
          (innerColCoord q n hq μ₂ j (σ j ⟨0, hn j⟩) : ℤ)) *
        ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) +
      (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
        ((innerRowCoord p m hp γ₁ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).1 i : ℤ) -
         (innerRowCoord p m hp γ₂ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t').1 i : ℤ))) +
      (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
        ((innerColCoord q n hq μ₁ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).2 j : ℤ) -
         (innerColCoord q n hq μ₂ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t').2 j : ℤ)))
    have hsplit_eq : ∀ v : Fin (p i₀),
        aFun p m k q n r hp hq hm hn π σ d c dTheta t
          (shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v) γ₁ μ₁ -
        aFun p m k q n r hp hq hm hn π σ d c dTheta t'
          (shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v) γ₂ μ₂ =
        baseInt + ((lambdaVal p q / p i₀ : ℕ) : ℤ) * δ *
          (((thetaEquiv p k q r hp hq
            (shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v)).1 i₀).val : ℤ) := by
      intro v
      have hsh := thetaEquiv_shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v
      rw [aFun_def, aFun_def]
      dsimp only [baseInt, δ]
      rw [hsh.2.2]
      have hsum_i :
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₁ i (π i ⟨0, hm i⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq
              (shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v)).1 i : ℤ)) -
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₂ i (π i ⟨0, hm i⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq
              (shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v)).1 i : ℤ)) =
          (∑ i ∈ Finset.univ.erase i₀, ((lambdaVal p q / p i : ℕ) : ℤ) *
            ((innerRowCoord p m hp γ₁ i (π i ⟨0, hm i⟩) : ℤ) -
              (innerRowCoord p m hp γ₂ i (π i ⟨0, hm i⟩) : ℤ)) *
            ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) +
          ((lambdaVal p q / p i₀ : ℕ) : ℤ) *
            ((innerRowCoord p m hp γ₁ i₀ (π i₀ ⟨0, hm i₀⟩) : ℤ) -
              (innerRowCoord p m hp γ₂ i₀ (π i₀ ⟨0, hm i₀⟩) : ℤ)) *
            (((thetaEquiv p k q r hp hq
              (shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v)).1 i₀).val : ℤ) := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hsh.2.1 i (Finset.ne_of_mem_erase hi)]
          ring
        · ring
      have hsum_j :
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₁ j (σ j ⟨0, hn j⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) -
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₂ j (σ j ⟨0, hn j⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) =
          ∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            ((innerColCoord q n hq μ₁ j (σ j ⟨0, hn j⟩) : ℤ) -
              (innerColCoord q n hq μ₂ j (σ j ⟨0, hn j⟩) : ℤ)) *
            ((thetaEquiv p k q r hp hq θ).2 j : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum_t1 :
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₁ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t).1 i : ℤ)) -
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₂ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t').1 i : ℤ)) =
          ∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            ((innerRowCoord p m hp γ₁ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t).1 i : ℤ) -
             (innerRowCoord p m hp γ₂ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t').1 i : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hsum_t2 :
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₁ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t).2 j : ℤ)) -
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₂ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t').2 j : ℤ)) =
          ∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            ((innerColCoord q n hq μ₁ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t).2 j : ℤ) -
             (innerColCoord q n hq μ₂ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t').2 j : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hterm_eq : ∀ v : Fin (p i₀),
        cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t
            (shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v) γ₁ μ₁ *
          star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t'
            (shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v) γ₂ μ₂) =
        InformationTheory.rootOfUnity (lambdaVal p q) hlam
          ((baseInt : ZMod (lambdaVal p q)) +
            ((lambdaVal p q / p i₀ : ℕ) : ZMod (lambdaVal p q)) * (δ : ZMod (lambdaVal p q)) *
              ((((thetaEquiv p k q r hp hq
                (shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v)).1 i₀).val : ℕ) :
                ZMod (lambdaVal p q))) := by
      intro v
      rw [cccArrayA_apply, cccArrayA_apply, omegaRoot_zpow_sub_eq, hsplit_eq v,
        Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    simp_rw [hterm_eq]
    exact sum_rootOfUnity_div_shift_zero (hp i₀) hp2 (dvd_lambdaVal_left p q i₀) hlam
      (baseInt : ZMod (lambdaVal p q)) hδ _
      (((thetaEquiv p k q r hp hq θ).1 i₀).val : ZMod (p i₀))
      (fun v ↦ (thetaEquiv_shiftThetaRow p k q r hp hq i₀ (hk i₀) θ v).1)
  · have hq2 : 2 ≤ q j₀ := two_le_of_fin_ne hj₀
    refine sum_eq_zero_of_fin_orbit (hq j₀) Finset.univ _
      (fun v θ ↦ shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun v _ _ _ _ heq ↦ shiftThetaCol_injective p k q r hp hq j₀ (hr j₀) v heq)
      (fun θ _ ↦ ?_)
    let δ : ℤ := (innerColCoord q n hq μ₁ j₀ (σ j₀ ⟨0, hn j₀⟩) : ℤ) -
      (innerColCoord q n hq μ₂ j₀ (σ j₀ ⟨0, hn j₀⟩) : ℤ)
    have hδ : ¬ ((q j₀ : ℤ) ∣ δ) := not_dvd_fin_sub hj₀
    let baseInt : ℤ :=
      (mvfF p m q n hp hq π σ d c γ₁ μ₁ - mvfF p m q n hp hq π σ d c γ₂ μ₂) +
      (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
        ((innerRowCoord p m hp γ₁ i (π i ⟨0, hm i⟩) : ℤ) -
          (innerRowCoord p m hp γ₂ i (π i ⟨0, hm i⟩) : ℤ)) *
        ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) +
      (∑ j ∈ Finset.univ.erase j₀, ((lambdaVal p q / q j : ℕ) : ℤ) *
        ((innerColCoord q n hq μ₁ j (σ j ⟨0, hn j⟩) : ℤ) -
          (innerColCoord q n hq μ₂ j (σ j ⟨0, hn j⟩) : ℤ)) *
        ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) +
      (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
        ((innerRowCoord p m hp γ₁ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).1 i : ℤ) -
         (innerRowCoord p m hp γ₂ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t').1 i : ℤ))) +
      (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
        ((innerColCoord q n hq μ₁ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).2 j : ℤ) -
         (innerColCoord q n hq μ₂ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t').2 j : ℤ)))
    have hsplit_eq : ∀ v : Fin (q j₀),
        aFun p m k q n r hp hq hm hn π σ d c dTheta t
          (shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v) γ₁ μ₁ -
        aFun p m k q n r hp hq hm hn π σ d c dTheta t'
          (shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v) γ₂ μ₂ =
        baseInt + ((lambdaVal p q / q j₀ : ℕ) : ℤ) * δ *
          (((thetaEquiv p k q r hp hq
            (shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v)).2 j₀).val : ℤ) := by
      intro v
      have hsh := thetaEquiv_shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v
      rw [aFun_def, aFun_def]
      dsimp only [baseInt, δ]
      rw [hsh.2.2]
      have hsum_i :
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₁ i (π i ⟨0, hm i⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) -
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₂ i (π i ⟨0, hm i⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) =
          ∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            ((innerRowCoord p m hp γ₁ i (π i ⟨0, hm i⟩) : ℤ) -
              (innerRowCoord p m hp γ₂ i (π i ⟨0, hm i⟩) : ℤ)) *
            ((thetaEquiv p k q r hp hq θ).1 i : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hsum_j :
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₁ j (σ j ⟨0, hn j⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq
              (shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v)).2 j : ℤ)) -
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₂ j (σ j ⟨0, hn j⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq
              (shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v)).2 j : ℤ)) =
          (∑ j ∈ Finset.univ.erase j₀, ((lambdaVal p q / q j : ℕ) : ℤ) *
            ((innerColCoord q n hq μ₁ j (σ j ⟨0, hn j⟩) : ℤ) -
              (innerColCoord q n hq μ₂ j (σ j ⟨0, hn j⟩) : ℤ)) *
            ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) +
          ((lambdaVal p q / q j₀ : ℕ) : ℤ) *
            ((innerColCoord q n hq μ₁ j₀ (σ j₀ ⟨0, hn j₀⟩) : ℤ) -
              (innerColCoord q n hq μ₂ j₀ (σ j₀ ⟨0, hn j₀⟩) : ℤ)) *
            (((thetaEquiv p k q r hp hq
              (shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v)).2 j₀).val : ℤ) := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hsh.2.1 j (Finset.ne_of_mem_erase hj)]
          ring
        · ring
      have hsum_t1 :
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₁ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t).1 i : ℤ)) -
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₂ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t').1 i : ℤ)) =
          ∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            ((innerRowCoord p m hp γ₁ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t).1 i : ℤ) -
             (innerRowCoord p m hp γ₂ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t').1 i : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hsum_t2 :
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₁ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t).2 j : ℤ)) -
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₂ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t').2 j : ℤ)) =
          ∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            ((innerColCoord q n hq μ₁ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t).2 j : ℤ) -
             (innerColCoord q n hq μ₂ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t').2 j : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hterm_eq : ∀ v : Fin (q j₀),
        cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t
            (shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v) γ₁ μ₁ *
          star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t'
            (shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v) γ₂ μ₂) =
        InformationTheory.rootOfUnity (lambdaVal p q) hlam
          ((baseInt : ZMod (lambdaVal p q)) +
            ((lambdaVal p q / q j₀ : ℕ) : ZMod (lambdaVal p q)) * (δ : ZMod (lambdaVal p q)) *
              ((((thetaEquiv p k q r hp hq
                (shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v)).2 j₀).val : ℕ) :
                ZMod (lambdaVal p q))) := by
      intro v
      rw [cccArrayA_apply, cccArrayA_apply, omegaRoot_zpow_sub_eq, hsplit_eq v,
        Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    simp_rw [hterm_eq]
    exact sum_rootOfUnity_div_shift_zero (hq j₀) hq2 (dvd_lambdaVal_right p q j₀) hlam
      (baseInt : ZMod (lambdaVal p q)) hδ _
      (((thetaEquiv p k q r hp hq θ).2 j₀).val : ZMod (q j₀))
      (fun v ↦ (thetaEquiv_shiftThetaCol p k q r hp hq j₀ (hr j₀) θ v).1)

/-- For arbitrary positive exponents $k_i, r_j \ge 1$, the constituent array sets $\mathbf{A}^t$
from Section 2 of `arXiv:2301.02400v1` satisfy zero 2D aperiodic cross-correlation at every
non-zero shift $(\tau_1, \tau_2) \neq (0, 0)$. -/
theorem cccArrayA_codeCrossCorr2D_of_ne_zero {a b : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hk : ∀ i, 1 ≤ k i) (hr : ∀ j, 1 ≤ r j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (t t' : Fin (alphaVal p k q r)) {τ₁ τ₂ : ℤ} (hτ : ¬ (τ₁ = 0 ∧ τ₂ = 0)) :
    InformationTheory.codeCrossCorr2D
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t)
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t') τ₁ τ₂ = 0 := by
  classical
  rw [InformationTheory.codeCrossCorr2D_apply]
  simp only [Matrix.aperiodicCrossCorr2D_apply']
  let P (γ₁ γ₂ : Fin (innerRowLen p m)) (μ₁ μ₂ : Fin (innerColLen q n)) : Prop :=
    (γ₂ : ℤ) = (γ₁ : ℤ) + τ₁ ∧ (μ₂ : ℤ) = (μ₁ : ℤ) + τ₂
  let R (γ₁ γ₂ : Fin (innerRowLen p m)) (μ₁ μ₂ : Fin (innerColLen q n)) : Prop :=
    (∀ i : Fin a, innerRowCoord p m hp γ₁ i (π i ⟨0, hm i⟩) =
      innerRowCoord p m hp γ₂ i (π i ⟨0, hm i⟩)) ∧
    (∀ j : Fin b, innerColCoord q n hq μ₁ j (σ j ⟨0, hn j⟩) =
      innerColCoord q n hq μ₂ j (σ j ⟨0, hn j⟩))
  have hsplit_inner : ∀ θ γ₁ γ₂ μ₁ μ₂,
      (if P γ₁ γ₂ μ₁ μ₂ then
        cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
          star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂) else 0) =
      (if P γ₁ γ₂ μ₁ μ₂ ∧ ¬ R γ₁ γ₂ μ₁ μ₂ then
        cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
          star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂) else 0) +
      (if P γ₁ γ₂ μ₁ μ₂ ∧ R γ₁ γ₂ μ₁ μ₂ then
        cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
          star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂) else 0) := by
    intro θ γ₁ γ₂ μ₁ μ₂
    by_cases hP : P γ₁ γ₂ μ₁ μ₂ <;> by_cases hR : R γ₁ γ₂ μ₁ μ₂ <;> simp [hP, hR]
  have hsplit_sum :
      (∑ θ : Fin (alphaVal p k q r), ∑ γ₁ : Fin (innerRowLen p m), ∑ γ₂ : Fin (innerRowLen p m),
        ∑ μ₁ : Fin (innerColLen q n), ∑ μ₂ : Fin (innerColLen q n),
          if P γ₁ γ₂ μ₁ μ₂ then
            cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
              star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂) else 0) =
      (∑ θ : Fin (alphaVal p k q r), ∑ γ₁ : Fin (innerRowLen p m), ∑ γ₂ : Fin (innerRowLen p m),
        ∑ μ₁ : Fin (innerColLen q n), ∑ μ₂ : Fin (innerColLen q n),
          if P γ₁ γ₂ μ₁ μ₂ ∧ ¬ R γ₁ γ₂ μ₁ μ₂ then
            cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
              star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂) else 0) +
      (∑ θ : Fin (alphaVal p k q r), ∑ γ₁ : Fin (innerRowLen p m), ∑ γ₂ : Fin (innerRowLen p m),
        ∑ μ₁ : Fin (innerColLen q n), ∑ μ₂ : Fin (innerColLen q n),
          if P γ₁ γ₂ μ₁ μ₂ ∧ R γ₁ γ₂ μ₁ μ₂ then
            cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
              star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ₂ _ ↦ hsplit_inner θ γ₁ γ₂ μ₁ μ₂
  change (∑ θ : Fin (alphaVal p k q r), ∑ γ₁ : Fin (innerRowLen p m),
      ∑ γ₂ : Fin (innerRowLen p m), ∑ μ₁ : Fin (innerColLen q n),
      ∑ μ₂ : Fin (innerColLen q n),
        if P γ₁ γ₂ μ₁ μ₂ then
          cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
            star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂) else 0) = 0
  rw [hsplit_sum]
  have hpart1 :
      (∑ θ : Fin (alphaVal p k q r), ∑ γ₁ : Fin (innerRowLen p m), ∑ γ₂ : Fin (innerRowLen p m),
        ∑ μ₁ : Fin (innerColLen q n), ∑ μ₂ : Fin (innerColLen q n),
          if P γ₁ γ₂ μ₁ μ₂ ∧ ¬ R γ₁ γ₂ μ₁ μ₂ then
            cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
              star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂) else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun γ₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun γ₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun μ₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun μ₂ _ ↦ ?_
    by_cases hPR : P γ₁ γ₂ μ₁ μ₂ ∧ ¬ R γ₁ γ₂ μ₁ μ₂
    · simp only [ite_eq_left hPR]
      have hdiff : (∃ i₀ : Fin a,
          innerRowCoord p m hp γ₁ i₀ (π i₀ ⟨0, hm i₀⟩) ≠
            innerRowCoord p m hp γ₂ i₀ (π i₀ ⟨0, hm i₀⟩)) ∨
        (∃ j₀ : Fin b,
          innerColCoord q n hq μ₁ j₀ (σ j₀ ⟨0, hn j₀⟩) ≠
            innerColCoord q n hq μ₂ j₀ (σ j₀ ⟨0, hn j₀⟩)) := by
        by_contra hnone
        push Not at hnone
        exact hPR.2 hnone
      exact cccArrayA_off_zero_lag_term_theta p m k q n r hp hq hm hn hk hr π σ d c dTheta t t'
        γ₁ γ₂ μ₁ μ₂ hdiff
    · simp only [ite_eq_right hPR, Finset.sum_const_zero]
  have hpart2 :
      (∑ θ : Fin (alphaVal p k q r), ∑ γ₁ : Fin (innerRowLen p m), ∑ γ₂ : Fin (innerRowLen p m),
        ∑ μ₁ : Fin (innerColLen q n), ∑ μ₂ : Fin (innerColLen q n),
          if P γ₁ γ₂ μ₁ μ₂ ∧ R γ₁ γ₂ μ₁ μ₂ then
            cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
              star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂) else 0) = 0 := by
    refine Finset.sum_eq_zero fun θ _ ↦ ?_
    let term (γ₁ γ₂ : Fin (innerRowLen p m)) (μ₁ μ₂ : Fin (innerColLen q n)) : ℂ :=
      cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ₁ *
        star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ₂)
    let Qrow (γ : Fin (innerRowLen p m) × Fin (innerRowLen p m)) : Prop :=
      (γ.2 : ℤ) = (γ.1 : ℤ) + τ₁ ∧
        ∀ i : Fin a, innerRowCoord p m hp γ.1 i (π i ⟨0, hm i⟩) =
          innerRowCoord p m hp γ.2 i (π i ⟨0, hm i⟩)
    let Qcol (μ : Fin (innerColLen q n) × Fin (innerColLen q n)) : Prop :=
      (μ.2 : ℤ) = (μ.1 : ℤ) + τ₂ ∧
        ∀ j : Fin b, innerColCoord q n hq μ.1 j (σ j ⟨0, hn j⟩) =
          innerColCoord q n hq μ.2 j (σ j ⟨0, hn j⟩)
    have hrewrite :
        (∑ γ₁ : Fin (innerRowLen p m), ∑ γ₂ : Fin (innerRowLen p m),
          ∑ μ₁ : Fin (innerColLen q n), ∑ μ₂ : Fin (innerColLen q n),
            if P γ₁ γ₂ μ₁ μ₂ ∧ R γ₁ γ₂ μ₁ μ₂ then term γ₁ γ₂ μ₁ μ₂ else 0) =
        ∑ γ : Fin (innerRowLen p m) × Fin (innerRowLen p m),
          ∑ μ : Fin (innerColLen q n) × Fin (innerColLen q n),
            if Qrow γ ∧ Qcol μ then term γ.1 γ.2 μ.1 μ.2 else 0 := by
      rw [Fintype.sum_prod_type (fun γ : Fin (innerRowLen p m) × Fin (innerRowLen p m) ↦
        ∑ μ : Fin (innerColLen q n) × Fin (innerColLen q n),
          if Qrow γ ∧ Qcol μ then term γ.1 γ.2 μ.1 μ.2 else 0)]
      refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ ?_
      rw [Fintype.sum_prod_type (fun μ : Fin (innerColLen q n) × Fin (innerColLen q n) ↦
        if Qrow (γ₁, γ₂) ∧ Qcol μ then term (γ₁, γ₂).1 (γ₁, γ₂).2 μ.1 μ.2 else 0)]
      refine Finset.sum_congr rfl fun μ₁ _ ↦ Finset.sum_congr rfl fun μ₂ _ ↦ ?_
      simp only [P, R, Qrow, Qcol]
      congr 1
      exact propext (by tauto)
    rw [hrewrite]
    by_cases hτ1 : τ₁ ≠ 0
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      by_cases hμ : Qcol μ
      · simp only [hμ, and_true, ← Finset.sum_filter]
        exact cccArrayA_off_zero_lag_sum_row p m k q n r hp hq hm hn π σ d c dTheta
          t t' θ μ.1 μ.2 hμ.2 τ₁ hτ1
      · refine Finset.sum_eq_zero fun γ _ ↦ ?_
        exact ite_eq_right (fun h ↦ hμ h.2)
    · have hτ2 : τ₂ ≠ 0 := fun h ↦ hτ ⟨not_ne_iff.mp hτ1, h⟩
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      by_cases hγ : Qrow γ
      · simp only [hγ, true_and, ← Finset.sum_filter]
        exact cccArrayA_off_zero_lag_sum_col p m k q n r hp hq hm hn π σ d c dTheta
          t t' θ γ.1 γ.2 hγ.2 τ₂ hτ2
      · refine Finset.sum_eq_zero fun μ _ ↦ ?_
        exact ite_eq_right (fun h ↦ hγ h.1)
  rw [hpart1, hpart2, add_zero]

end OffZeroLagVanishing

end Papers.arxiv_2301_02400
