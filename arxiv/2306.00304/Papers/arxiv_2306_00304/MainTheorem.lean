module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinsuke Iwao, "On flagged $K$-theoretic
   symmetric polynomials", arXiv:2306.00304 (v1), https://arxiv.org/abs/2306.00304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00304.MainModes

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Fermionic Description of Flagged Skew Grothendieck Polynomials

This module completes the proof of Theorem `\ref{thm:main}` (`\eqref{eq:main_expression}`) of
`arXiv:2306.00304v1` (`main.tex:460-746`), expressing Matsumura's determinantal flagged skew
Grothendieck polynomial `G_{\lambda/\mu, [[f/g]]}(x)` as the shifted-vacuum expectation value
`mainFermionicVev`. All declarations hold under standard Lean axioms.

## Main declarations

* `flaggedSkewGrothendieckDouble_eq_mainFermionicVev`: Theorem `\ref{thm:main}` for arbitrary
  `lam mu : Fin r → ℕ` and `f g : Fin r → ℤ`.
* `flaggedSkewGrothendieckDoubleYD_eq_mainFermionicVev`: `YoungDiagram` specialization of
  Theorem `\ref{thm:main}`.

## Source correspondence

* Section 3.2, Theorem `\ref{thm:main}` (`main.tex:460-478`, `\eqref{eq:main_expression}`):
  `flaggedSkewGrothendieckDouble_eq_mainFermionicVev`,
  `flaggedSkewGrothendieckDoubleYD_eq_mainFermionicVev`.
* Proof steps `\eqref{eq:determinant}`--`\eqref{eq:entry}` (`main.tex:570-746`): finite truncation
  of `prodFin (conjA ...)` and `revProdFin (conjB ...)` on `shiftedVacuum (-r)`, multilinear
  Wick's theorem `wick_shifted_dual_end_sum` over `PowerSeries R`, two-point reduction, and
  algebraic residue extraction via `extractTNegOne_tSeries_mul_invTSubZ`.

## Formalization Notes

None in Section 3.2 (see `Remarks.lean` and `README.md#formalization-notes` for Section 3.3
`\eqref{eq:des_Glm}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00304

open FreeFermion

/-! ### Finite truncation of `prodFin` and `revProdFin` on `FockSpace R` -/

section FiniteTruncation

variable {R : Type*} [CommRing R]

private lemma prodFin_eval_eq_trunc {r : ℕ} (d : ℕ)
    (U : Fin r → PowerSeries (Module.End R (FockSpace R)))
    (S : Fin r → Laurentβ R) (a : Fin r → ℤ) (op : ℤ → Module.End R (FockSpace R)) (step : ℤ)
    (hstep : step * step = 1)
    (hS : ∀ (i : Fin r) (c : ℕ) {n : ℤ}, n < -(c : ℤ) → (PowerSeries.coeff c (S i)).coeff n = 0)
    (hvanish : ∀ w : FockSpace R, ∃ M : ℤ, ∀ m : ℤ, M < step * m → op m w = 0)
    (hU : ∀ (i : Fin r) (c : ℕ) (w : FockSpace R),
      PowerSeries.coeff c (U i) w =
        ∑ᶠ m : ℤ, (PowerSeries.coeff c (S i)).coeff (step * (m - a i)) • op m w)
    (v : FockSpace R) :
    ∃ T : Finset ℤ,
      ∀ (T' : Finset ℤ), T ⊆ T' →
        ∀ e ≤ d, PowerSeries.coeff e (prodFin U) v =
          PowerSeries.coeff e (prodFin fun i : Fin r ↦ PowerSeries.mk fun c ↦
            ∑ m ∈ T', (PowerSeries.coeff c (S i)).coeff (step * (m - a i)) • op m) v := by
  induction r generalizing d with
  | zero =>
    refine ⟨∅, fun T' _ e _ ↦ ?_⟩
    simp only [prodFin_zero]
  | succ r ih =>
    let U0 : Fin r → PowerSeries (Module.End R (FockSpace R)) := fun i ↦ U i.succ
    let S0 : Fin r → Laurentβ R := fun i ↦ S i.succ
    let a0 : Fin r → ℤ := fun i ↦ a i.succ
    obtain ⟨T0, hT0⟩ := ih d U0 S0 a0 (fun i c {_} hn ↦ hS i.succ c hn) (fun i ↦ hU i.succ)
    have hfin_bound : ∀ k : ℕ, ∃ M : ℤ, ∀ e ≤ k, ∀ m : ℤ, M < step * m →
        op m (PowerSeries.coeff e (prodFin U0) v) = 0 := by
      intro k
      induction k with
      | zero =>
        obtain ⟨M, hM⟩ := hvanish (PowerSeries.coeff 0 (prodFin U0) v)
        exact ⟨M, fun e he ↦ by obtain rfl : e = 0 := Nat.eq_zero_of_le_zero he; exact hM⟩
      | succ k ihk =>
        obtain ⟨M1, hM1⟩ := ihk
        obtain ⟨M2, hM2⟩ := hvanish (PowerSeries.coeff (k + 1) (prodFin U0) v)
        refine ⟨max M1 M2, fun e he m hm ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le he with hlt | rfl
        · exact hM1 e (Nat.lt_succ_iff.mp hlt) m (lt_of_le_of_lt (le_max_left _ _) hm)
        · exact hM2 m (lt_of_le_of_lt (le_max_right _ _) hm)
    obtain ⟨M_head, hM_head⟩ := hfin_bound d
    have hstep_cases : step = 1 ∨ step = -1 := by
      have h1 : (step - 1) * (step + 1) = 0 := by linear_combination hstep
      rcases mul_eq_zero.mp h1 with hsub | hadd
      · exact Or.inl (by lia)
      · exact Or.inr (by lia)
    let lo_head : ℤ := min (a 0 - (d : ℤ)) (-M_head)
    let hi_head : ℤ := max (a 0 + (d : ℤ)) M_head
    refine ⟨T0 ∪ Finset.Icc lo_head hi_head, fun T' hsub e he ↦ ?_⟩
    have hT0' : Finset.Icc lo_head hi_head ⊆ T' :=
      Finset.Subset.trans Finset.subset_union_right hsub
    have hTsub : T0 ⊆ T' := Finset.Subset.trans Finset.subset_union_left hsub
    let F_fun : Fin (r + 1) → PowerSeries (Module.End R (FockSpace R)) := fun i ↦
      PowerSeries.mk fun c ↦
        ∑ m ∈ T', (PowerSeries.coeff c (S i)).coeff (step * (m - a i)) • op m
    have htail : ∀ e2 ≤ d, PowerSeries.coeff e2 (prodFin U0) v =
        PowerSeries.coeff e2 (prodFin fun i : Fin r ↦ F_fun i.succ) v :=
      hT0 T' hTsub
    rw [prodFin_succ U, prodFin_succ F_fun, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← htail ab.2 (by omega)]
    rw [hU 0 ab.1 (PowerSeries.coeff ab.2 (prodFin U0) v)]
    have hcoeff0 : PowerSeries.coeff ab.1 (F_fun 0) =
        ∑ m ∈ T', (PowerSeries.coeff ab.1 (S 0)).coeff (step * (m - a 0)) • op m := by
      simp [F_fun]
    rw [hcoeff0, LinearMap.sum_apply]
    simp_rw [LinearMap.smul_apply]
    have hsup : (Function.support fun m : ℤ ↦
        (PowerSeries.coeff ab.1 (S 0)).coeff (step * (m - a 0)) •
          op m (PowerSeries.coeff ab.2 (prodFin U0) v)) ⊆ ↑T' := by
      intro m hm
      rw [Function.mem_support] at hm
      apply hT0'
      rw [Finset.mem_Icc]
      rcases hstep_cases with rfl | rfl
      · refine ⟨?_, ?_⟩
        · by_contra hlt
          apply hm
          rw [hS 0 ab.1 (by dsimp [lo_head] at hlt; lia), zero_smul]
        · by_contra hgt
          apply hm
          rw [hM_head ab.2 (by omega) m (by dsimp [hi_head] at hgt; lia), smul_zero]
      · refine ⟨?_, ?_⟩
        · by_contra hlt
          apply hm
          rw [hM_head ab.2 (by omega) m (by dsimp [lo_head] at hlt; lia), smul_zero]
        · by_contra hgt
          apply hm
          rw [hS 0 ab.1 (by dsimp [hi_head] at hgt; lia), zero_smul]
    exact finsum_eq_sum_of_support_subset _ hsup

private lemma revProdFin_eval_eq_trunc {r : ℕ} (d : ℕ)
    (U : Fin r → PowerSeries (Module.End R (FockSpace R)))
    (S : Fin r → Laurentβ R) (a : Fin r → ℤ) (op : ℤ → Module.End R (FockSpace R)) (step : ℤ)
    (hstep : step * step = 1)
    (hS : ∀ (i : Fin r) (c : ℕ) {n : ℤ}, n < -(c : ℤ) → (PowerSeries.coeff c (S i)).coeff n = 0)
    (hvanish : ∀ w : FockSpace R, ∃ M : ℤ, ∀ m : ℤ, M < step * m → op m w = 0)
    (hU : ∀ (i : Fin r) (c : ℕ) (w : FockSpace R),
      PowerSeries.coeff c (U i) w =
        ∑ᶠ m : ℤ, (PowerSeries.coeff c (S i)).coeff (step * (m - a i)) • op m w)
    (v : FockSpace R) :
    ∃ T : Finset ℤ,
      ∀ (T' : Finset ℤ), T ⊆ T' →
        ∀ e ≤ d, PowerSeries.coeff e (revProdFin U) v =
          PowerSeries.coeff e (revProdFin fun i : Fin r ↦ PowerSeries.mk fun c ↦
            ∑ m ∈ T', (PowerSeries.coeff c (S i)).coeff (step * (m - a i)) • op m) v := by
  obtain ⟨T, hT⟩ := prodFin_eval_eq_trunc d (fun i ↦ U i.rev) (fun i ↦ S i.rev) (fun i ↦ a i.rev)
    op step hstep (fun i c {n} hn ↦ hS i.rev c hn) hvanish (fun i c w ↦ hU i.rev c w) v
  refine ⟨T, fun T' hsub e he ↦ ?_⟩
  rw [revProdFin_eq_prodFin_rev, revProdFin_eq_prodFin_rev]
  exact hT T' hsub e he

end FiniteTruncation

/-! ### Multilinear Wick expansion for `PowerSeries` mode sums -/

section PowerSeriesWick

variable {R : Type*} [CommRing R]

private lemma prodFin_sum_powerSeries {r : ℕ} (T : Finset ℤ)
    (c : Fin r → ℤ → PowerSeries R) (op : Fin r → ℤ → Module.End R (FockSpace R)) :
    (prodFin fun i : Fin r ↦ PowerSeries.mk fun e ↦
        ∑ p ∈ T, PowerSeries.coeff e (c i p) • op i p) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ T),
        centralSeries (∏ i : Fin r, c i (p i)) *
          PowerSeries.C (prodFin fun i : Fin r ↦ op i (p i)) := by
  let P_poly : Fin r → PowerSeries (Module.End R (FockSpace R)) := fun i ↦
    ∑ p ∈ T, centralSeries (c i p) * PowerSeries.C (op i p)
  have hP : (fun i : Fin r ↦ PowerSeries.mk fun e ↦ ∑ p ∈ T, PowerSeries.coeff e (c i p) • op i p) =
      P_poly := by
    funext i
    refine PowerSeries.ext fun e ↦ ?_
    rw [PowerSeries.coeff_mk, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [PowerSeries.coeff_mul_C, coeff_centralSeries, ← Algebra.smul_def]
  rw [hP, prodFin_sum (fun _ ↦ T) (fun i p ↦ centralSeries (c i p) * PowerSeries.C (op i p))]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  clear hP P_poly
  induction r with
  | zero => simp [prodFin_zero]
  | succ r ih =>
    have hps : (fun i : Fin r ↦ p i.succ) ∈ Fintype.piFinset (fun _ : Fin r ↦ T) :=
      Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hp i.succ
    rw [prodFin_succ, Fin.prod_univ_succ, map_mul, ih (fun i ↦ c i.succ) (fun i ↦ op i.succ)
      (fun i ↦ p i.succ) hps, prodFin_succ, map_mul]
    set c0 := centralSeries (E := Module.End R (FockSpace R)) (c 0 (p 0))
    set o0 := PowerSeries.C (op 0 (p 0))
    set ctail := centralSeries (E := Module.End R (FockSpace R)) (∏ i : Fin r, c i.succ (p i.succ))
    set otail := PowerSeries.C (prodFin fun i : Fin r ↦ op i.succ (p i.succ))
    calc
      c0 * o0 * (ctail * otail) = c0 * (o0 * ctail) * otail := by simp only [mul_assoc]
      _ = c0 * (ctail * o0) * otail := by rw [(commute_centralSeries _ o0).symm.eq]
      _ = (c0 * ctail) * (o0 * otail) := by simp only [mul_assoc]

private lemma revProdFin_sum_powerSeries {r : ℕ} (T : Finset ℤ)
    (c : Fin r → ℤ → PowerSeries R) (op : Fin r → ℤ → Module.End R (FockSpace R)) :
    (revProdFin fun j : Fin r ↦ PowerSeries.mk fun e ↦
        ∑ q ∈ T, PowerSeries.coeff e (c j q) • op j q) =
      ∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T),
        centralSeries (∏ j : Fin r, c j (q j)) *
          PowerSeries.C (revProdFin fun j : Fin r ↦ op j (q j)) := by
  let P_poly : Fin r → PowerSeries (Module.End R (FockSpace R)) := fun j ↦
    ∑ q ∈ T, centralSeries (c j q) * PowerSeries.C (op j q)
  have hP : (fun j : Fin r ↦ PowerSeries.mk fun e ↦ ∑ q ∈ T, PowerSeries.coeff e (c j q) • op j q) =
      P_poly := by
    funext j
    refine PowerSeries.ext fun e ↦ ?_
    rw [PowerSeries.coeff_mk, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [PowerSeries.coeff_mul_C, coeff_centralSeries, ← Algebra.smul_def]
  rw [hP, revProdFin_sum (fun _ ↦ T) (fun j q ↦ centralSeries (c j q) * PowerSeries.C (op j q))]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  clear hP P_poly
  induction r with
  | zero => simp [revProdFin_zero]
  | succ r ih =>
    have hqs : (fun j : Fin r ↦ q j.succ) ∈ Fintype.piFinset (fun _ : Fin r ↦ T) :=
      Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hq j.succ
    rw [revProdFin_succ, Fin.prod_univ_succ, map_mul, ih (fun j ↦ c j.succ) (fun j ↦ op j.succ)
      (fun j ↦ q j.succ) hqs, revProdFin_succ, map_mul]
    set c0 := centralSeries (E := Module.End R (FockSpace R)) (c 0 (q 0))
    set o0 := PowerSeries.C (op 0 (q 0))
    set ctail := centralSeries (E := Module.End R (FockSpace R)) (∏ j : Fin r, c j.succ (q j.succ))
    set otail := PowerSeries.C (revProdFin fun j : Fin r ↦ op j.succ (q j.succ))
    calc
      ctail * otail * (c0 * o0) = ctail * (otail * c0) * o0 := by simp only [mul_assoc]
      _ = ctail * (c0 * otail) * o0 := by rw [(commute_centralSeries _ otail).symm.eq]
      _ = (c0 * ctail) * (otail * o0) := by
          rw [← mul_assoc ctail c0, centralSeries_mul_comm, mul_assoc]

private lemma det_sum_mul_sum_powerSeries {r : ℕ} (T1 T2 : Finset ℤ)
    (a b : Fin r → ℤ → PowerSeries R) (c : ℤ → ℤ → R) :
    Matrix.det (Matrix.of fun i j : Fin r ↦
        ∑ p ∈ T1, ∑ q ∈ T2, (c p q) • (a i p * b j q)) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ T1),
        ∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T2),
          (Matrix.of fun i j : Fin r ↦ c (p i) (q j)).det •
            ((∏ i : Fin r, a i (p i)) * (∏ j : Fin r, b j (q j))) := by
  rw [Matrix.det_apply]
  have hexpand : ∀ σ : Equiv.Perm (Fin r),
      (∏ i : Fin r, ∑ p ∈ T1, ∑ q ∈ T2, (c p q) • (a (σ i) p * b i q)) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ T1),
          ∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T2),
            (∏ i : Fin r, c (p (σ i)) (q i)) •
              ((∏ i : Fin r, a i (p i)) * (∏ j : Fin r, b j (q j))) := by
    intro σ
    rw [Finset.prod_univ_sum]
    have hinner : ∀ p' : Fin r → ℤ,
        (∏ i : Fin r, ∑ q ∈ T2, (c (p' i) q) • (a (σ i) (p' i) * b i q)) =
          ∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T2),
            ∏ i : Fin r, (c (p' i) (q i)) • (a (σ i) (p' i) * b i (q i)) := by
      intro p'
      rw [Finset.prod_univ_sum]
    simp_rw [hinner]
    let e : (Fin r → ℤ) ≃ (Fin r → ℤ) :=
      { toFun := fun p' i ↦ p' (σ⁻¹ i)
        invFun := fun p i ↦ p (σ i)
        left_inv := fun p' ↦ by ext i; simp
        right_inv := fun p ↦ by ext i; simp }
    refine Finset.sum_equiv e (fun p' ↦ ?_) (fun p' _ ↦ ?_)
    · simp only [Fintype.mem_piFinset, e, Equiv.coe_fn_mk]
      exact ⟨fun h i ↦ h (σ⁻¹ i), fun h i ↦ by simpa using h (σ i)⟩
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [e, Equiv.coe_fn_mk, Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
      have hpa : (∏ i : Fin r, a (σ i) (p' i)) = ∏ i : Fin r, a i (p' (σ⁻¹ i)) := by
        simpa using (Equiv.prod_comp σ fun k ↦ a k (p' (σ⁻¹ k)))
      have hpc : (∏ i : Fin r, algebraMap R (PowerSeries R) (c (p' (σ⁻¹ (σ i))) (q i))) =
          ∏ i : Fin r, algebraMap R (PowerSeries R) (c (p' i) (q i)) := by
        simp
      rw [hpa, hpc]
  simp only [Matrix.of_apply, hexpand]
  have hpush : ∀ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ) •
          (∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ T1),
            ∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T2),
              (∏ i : Fin r, c (p (σ i)) (q i)) •
                ((∏ i : Fin r, a i (p i)) * (∏ j : Fin r, b j (q j)))) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ T1),
          ∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T2),
            (Equiv.Perm.sign σ) •
              ((∏ i : Fin r, c (p (σ i)) (q i)) •
                ((∏ i : Fin r, a i (p i)) * (∏ j : Fin r, b j (q j)))) := fun σ ↦ by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.smul_sum
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.det_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Algebra.smul_def, map_mul, map_prod]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : PowerSeries R) =
      algebraMap R (PowerSeries R) ((algebraMap ℤ R) (Equiv.Perm.sign σ : ℤ)) := by
    simp
  rw [hsign]
  ring

private lemma vevSeries_trunc_wick (s : ℤ) {r : ℕ} (T1 T2 : Finset ℤ)
    (cA cB : Fin r → ℤ → PowerSeries R) :
    vevSeries (shiftedDualVacuum R s)
        ((revProdFin fun j : Fin r ↦
            PowerSeries.mk fun e ↦ ∑ q ∈ T2, PowerSeries.coeff e (cB j q) • psiStarEnd q) *
          (prodFin fun i : Fin r ↦
            PowerSeries.mk fun e ↦ ∑ p ∈ T1, PowerSeries.coeff e (cA i p) • psiEnd p))
        (shiftedVacuum s) =
      Matrix.det (Matrix.of fun i j : Fin r ↦
        ∑ p ∈ T1, ∑ q ∈ T2,
          vev (shiftedDualVacuum R s)
              ((psiStarEnd (R := R) q * psiEnd (R := R) p) (shiftedVacuum s)) •
            (cA i p * cB j q)) := by
  rw [revProdFin_sum_powerSeries T2 cB (fun _ q ↦ psiStarEnd q),
    prodFin_sum_powerSeries T1 cA (fun _ p ↦ psiEnd p)]
  let fB : (Fin r → ℤ) → PowerSeries (Module.End R (FockSpace R)) := fun q ↦
    centralSeries (∏ j : Fin r, cB j (q j)) *
      PowerSeries.C (revProdFin fun j : Fin r ↦ psiStarEnd (q j))
  let fA : (Fin r → ℤ) → PowerSeries (Module.End R (FockSpace R)) := fun p ↦
    centralSeries (∏ i : Fin r, cA i (p i)) *
      PowerSeries.C (prodFin fun i : Fin r ↦ psiEnd (p i))
  have hsum2 :
      ((∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T2), fB q) *
          ∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ T1), fA p) =
        ∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T2),
          ∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ T1), fB q * fA p := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.mul_sum _ fA (fB q)
  have hsum_vev : ∀ (s0 : Finset (Fin r → ℤ))
      (F : (Fin r → ℤ) → PowerSeries (Module.End R (FockSpace R))),
      vevSeries (shiftedDualVacuum R s) (∑ x ∈ s0, F x) (shiftedVacuum s) =
        ∑ x ∈ s0, vevSeries (shiftedDualVacuum R s) (F x) (shiftedVacuum s) := by
    intro s0 F
    induction s0 using Finset.cons_induction with
    | empty => simp
    | cons a s0 ha ih => rw [Finset.sum_cons, Finset.sum_cons, vevSeries_add, ih]
  rw [hsum2, hsum_vev]
  have hterm : ∀ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T2),
      vevSeries (shiftedDualVacuum R s)
        (∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ T1), fB q * fA p)
        (shiftedVacuum s) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ T1),
        vev (shiftedDualVacuum R s)
            ((revProdFin (fun j : Fin r ↦ psiStarEnd (R := R) (q j)) *
              prodFin (fun i : Fin r ↦ psiEnd (R := R) (p i))) (shiftedVacuum s)) •
          ((∏ i : Fin r, cA i (p i)) * (∏ j : Fin r, cB j (q j))) := by
    intro q _
    rw [hsum_vev]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    set cBq := ∏ j : Fin r, cB j (q j)
    set cAp := ∏ i : Fin r, cA i (p i)
    set oBq := PowerSeries.C (revProdFin fun j : Fin r ↦ psiStarEnd (R := R) (q j))
    set oAp := PowerSeries.C (prodFin fun i : Fin r ↦ psiEnd (R := R) (p i))
    have hrearr : fB q * fA p = centralSeries (cAp * cBq) * (oBq * oAp) := by
      change (centralSeries cBq * oBq) * (centralSeries cAp * oAp) = _
      calc
        (centralSeries cBq * oBq) * (centralSeries cAp * oAp)
          = centralSeries cBq * (oBq * centralSeries cAp) * oAp := by simp only [mul_assoc]
        _ = centralSeries cBq * (centralSeries cAp * oBq) * oAp := by
            rw [(commute_centralSeries cAp oBq).symm.eq]
        _ = (centralSeries cBq * centralSeries cAp) * (oBq * oAp) := by simp only [mul_assoc]
        _ = centralSeries (cAp * cBq) * (oBq * oAp) := by
            rw [← map_mul, mul_comm cBq cAp]
    have hmul : oBq * oAp = PowerSeries.C
        (revProdFin (fun j : Fin r ↦ psiStarEnd (R := R) (q j)) *
          prodFin (fun i : Fin r ↦ psiEnd (R := R) (p i))) := by
      rw [← map_mul]
    rw [hrearr, hmul, vevSeries_centralSeries_mul, vevSeries_C,
      Algebra.smul_def (A := PowerSeries R), ← PowerSeries.C_eq_algebraMap, mul_comm (cAp * cBq)]
  rw [Finset.sum_congr rfl hterm]
  rw [det_sum_mul_sum_powerSeries T1 T2 cA cB
    (fun p q ↦ vev (shiftedDualVacuum R s)
      ((psiStarEnd (R := R) q * psiEnd (R := R) p) (shiftedVacuum s))),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [wick_shifted_dual_end s r q p]

end PowerSeriesWick

/-! ### Algebraic two-point residue evaluation and Theorem `\ref{thm:main}` -/

section ResidueEntry

variable {R : Type*} [CommRing R]

private lemma laurentB_mul_zPow_nonneg (x : ℤ → R) (r : ℕ) (q0 g_j : ℤ) (j : Fin r)
    (mu_j : ℕ) (d : ℕ) {m : ℤ} (hm : m < 0) :
    (PowerSeries.coeff d
        (laurentB x r q0 g_j j * zPow ((mu_j : ℤ) + ((r : ℤ) - 1 - (j : ℤ))))).coeff m = 0 := by
  let B0 : Laurentβ R :=
    dualFactorLaurent x g_j *
      (binomialSeriesZInv ((r : ℤ) - 1 - (j : ℤ)) * zPow ((r : ℤ) - 1 - (j : ℤ))) *
      zSeriesToLaurentβ ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val *
      zPow (mu_j : ℤ)
  have hB0_eq :
      laurentB x r q0 g_j j * zPow ((mu_j : ℤ) + ((r : ℤ) - 1 - (j : ℤ))) = B0 := by
    dsimp [B0]
    rw [laurentB_def, zPow_add]
    ring
  have hnonneg_mul : ∀ {f g : Laurentβ R},
      (∀ c {n : ℤ}, n < 0 → (PowerSeries.coeff c f).coeff n = 0) →
      (∀ c {n : ℤ}, n < 0 → (PowerSeries.coeff c g).coeff n = 0) →
      ∀ c {n : ℤ}, n < 0 → (PowerSeries.coeff c (f * g)).coeff n = 0 := by
    intro f g hf hg c n hn
    rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun ab _ ↦ ?_
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rcases Finset.mem_antidiagonal.mp hpq with ⟨_, _, hsum⟩
    by_cases hp : pq.1 < 0
    · rw [hf ab.1 hp, zero_mul]
    · rw [hg ab.2 (by lia), mul_zero]
  have hdual : ∀ c {n : ℤ}, n < 0 →
      (PowerSeries.coeff c (dualFactorLaurent x g_j)).coeff n = 0 := by
    intro c n hn
    rw [dualFactorLaurent_eq_factor, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun ab _ ↦ ?_
    rw [coeff_zSeriesToLaurentβ]
    split_ifs with hb
    · rw [coeff_betaSeriesToLaurentβ, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, smul_zero]
      rintro ⟨k, hk⟩
      exact (not_le_of_gt hn) (by rw [← hk]; exact Int.natCast_nonneg k)
    · simp
  have hbin : ∀ c {n : ℤ}, n < 0 →
      (PowerSeries.coeff c
        (binomialSeriesZInv (R := R) ((r : ℤ) - 1 - (j : ℤ)) *
          zPow ((r : ℤ) - 1 - (j : ℤ)))).coeff n = 0 := by
    intro c n hn
    let kNat : ℕ := r - 1 - (j : ℕ)
    have hnonneg : ((kNat : ℤ)) = (r : ℤ) - 1 - (j : ℤ) := by dsimp [kNat]; omega
    rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum, Finset.sum_eq_single (c, 0)]
    · rw [coeff_zPow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_binomialSeriesZInv,
        smul_mul_assoc, HahnSeries.coeff_smul, HahnSeries.single_mul_single]
      by_cases hc_gt : kNat < c
      · have hch : Ring.choose ((r : ℤ) - 1 - (j : ℤ)) c = 0 := by
          rw [← hnonneg, Ring.choose_natCast]
          exact_mod_cast Nat.choose_eq_zero_of_lt hc_gt
        rw [hch, zero_zsmul]
      · have hne_idx : n ≠ -(c : ℤ) + ((r : ℤ) - 1 - (j : ℤ)) := by lia
        rw [HahnSeries.coeff_single, mul_one]
        dsimp only
        split_ifs with heq
        · exact absurd heq hne_idx
        · simp
    · intro ab hab hne
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hb0 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      rw [coeff_zPow, ite_eq_right_iff.mpr (fun h ↦ absurd h hb0), mul_zero, HahnSeries.coeff_zero]
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero c))).elim
  have hgrothZ : ∀ c {n : ℤ}, n < 0 →
      (PowerSeries.coeff c
          (zSeriesToLaurentβ ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val)).coeff n =
        0 := by
    intro c n hn
    rw [coeff_zSeriesToLaurentβ]
    split_ifs with hb
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      rintro ⟨k, hk⟩
      exact (not_le_of_gt hn) (by rw [← hk]; exact Int.natCast_nonneg k)
    · simp
  have hzmu : ∀ c {n : ℤ}, n < 0 →
      (PowerSeries.coeff c (zPow (R := R) (mu_j : ℤ))).coeff n = 0 := by
    intro c n hn
    rw [coeff_zPow]
    by_cases hc : c = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), HahnSeries.coeff_single]
      split_ifs with heq
      · omega
      · rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), HahnSeries.coeff_zero]
  rw [hB0_eq]
  exact hnonneg_mul (hnonneg_mul (hnonneg_mul hdual hbin) hgrothZ) hzmu d hm

private lemma matrix_entry_residue_eq (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ)
    (f g : Fin r → ℤ) (q0 : ℤ) (T1 T2 : Finset ℤ)
    (i j : Fin r) (d : ℕ)
    (hsupp : ∀ c1 c2 : ℕ, c1 + c2 = d → ∀ m : ℤ,
      ((PowerSeries.coeff c1 (laurentA x r q0 (f i) i)).coeff ((lam i : ℤ) - ((i : ℤ) + 1) - m) *
          (PowerSeries.coeff c2 (laurentB x r q0 (g j) j)).coeff
            (m - ((mu j : ℤ) - ((j : ℤ) + 1))) ≠ 0 ∧
        -(r : ℤ) ≤ m) →
        m ∈ T1 ∧ m ∈ T2) :
    PowerSeries.coeff d (∑ m ∈ T1, ∑ n ∈ T2,
        vev (shiftedDualVacuum R (-(r : ℤ)))
          ((psiStarEnd (R := R) n * psiEnd (R := R) m) (shiftedVacuum (-(r : ℤ)))) •
          (PowerSeries.mk (fun c ↦ (PowerSeries.coeff c (laurentA x r q0 (f i) i)).coeff
              ((lam i : ℤ) - ((i : ℤ) + 1) - m)) *
            PowerSeries.mk (fun c ↦ (PowerSeries.coeff c (laurentB x r q0 (g j) j)).coeff
              (n - ((mu j : ℤ) - ((j : ℤ) + 1)))))) =
      PowerSeries.coeff d (betaBinomSum ((i : ℤ) - (j : ℤ))
        ((lam i : ℤ) - (mu j : ℤ) - (i : ℤ) + (j : ℤ)) (GDoubleBracket x (f i) (g j))) := by
  classical
  let a : ℤ := (lam i : ℤ) - ((i : ℤ) + 1)
  let b : ℤ := (mu j : ℤ) - ((j : ℤ) + 1)
  let S_A : Laurentβ R := laurentA x r q0 (f i) i * zPow (-(r : ℤ) + 1)
  let S_B : Laurentβ R := laurentB x r q0 (g j) j * zPow ((mu j : ℤ) + ((r : ℤ) - 1 - (j : ℤ)))
  let BPoly : PowerSeries (PowerSeries R) := PowerSeries.mk fun m : ℕ ↦
    PowerSeries.mk fun c : ℕ ↦ (PowerSeries.coeff c S_B).coeff (m : ℤ)
  have hBPoly : powerSeriesBetaToZ BPoly = S_B := by
    ext c n
    rw [coeff_powerSeriesBetaToZ]
    split_ifs with hn
    · lift n to ℕ using hn
      simp [BPoly]
    · exact (laurentB_mul_zPow_nonneg x r q0 (g j) j (mu j) c (lt_of_not_ge hn)).symm
  have hprod :
      S_A * powerSeriesBetaToZ BPoly =
        genSeriesDoubleBracket x (f i) (g j) * binomialSeriesZInv ((i : ℤ) - (j : ℤ)) *
          zPow ((mu j : ℤ) - (j : ℤ)) := by
    rw [hBPoly]
    dsimp [S_A, S_B]
    rw [laurentA_def, laurentB_def]
    have hbin_A : binomialSeriesZInv (R := R) (-((r : ℤ) - 1 - (i : ℤ))) *
        binomialSeriesZInv ((r : ℤ) - 1 - (j : ℤ)) =
        binomialSeriesZInv ((i : ℤ) - (j : ℤ)) := by
      rw [← binomialSeriesZInv_add]
      congr 1; ring
    have hZ_cancel : zSeriesToLaurentβ (grothZUnit x 0 q0 : PowerSeries R) *
        zSeriesToLaurentβ ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val = 1 := by
      rw [← map_mul, show (grothZUnit x 0 q0 : PowerSeries R) *
          ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val = 1 from Units.mul_inv _, map_one]
    have hz_pow : zPow (R := R) (-(r : ℤ) + 1) * zPow ((mu j : ℤ) + ((r : ℤ) - 1 - (j : ℤ))) =
        zPow ((mu j : ℤ) - (j : ℤ)) := by
      rw [← zPow_add]; congr 1; ring
    have hgroth : genSeriesDoubleBracket x (f i) 1 * dualFactorLaurent x (g j) =
        genSeriesDoubleBracket x (f i) (g j) := by
      rw [genSeriesDoubleBracket_def, genSeriesDoubleBracket_def, dualFactorLaurent_def,
        intervalProdUnit_eq_div (fun k ↦ grothFactorUnit (x k)) (g j) (f i), Units.val_mul]
      ring
    calc
      (genSeriesDoubleBracket x (f i) 1 * binomialSeriesZInv (-((r : ℤ) - 1 - (i : ℤ))) *
            zSeriesToLaurentβ (grothZUnit x 0 q0 : PowerSeries R)) * zPow (-(r : ℤ) + 1) *
          (dualFactorLaurent x (g j) * binomialSeriesZInv ((r : ℤ) - 1 - (j : ℤ)) *
            zSeriesToLaurentβ ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val *
            zPow ((mu j : ℤ) + ((r : ℤ) - 1 - (j : ℤ))))
        = (genSeriesDoubleBracket x (f i) 1 * dualFactorLaurent x (g j)) *
            (binomialSeriesZInv (-((r : ℤ) - 1 - (i : ℤ))) *
              binomialSeriesZInv ((r : ℤ) - 1 - (j : ℤ))) *
            (zSeriesToLaurentβ (grothZUnit x 0 q0 : PowerSeries R) *
              zSeriesToLaurentβ ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val) *
            (zPow (-(r : ℤ) + 1) * zPow ((mu j : ℤ) + ((r : ℤ) - 1 - (j : ℤ)))) := by ring
      _ = genSeriesDoubleBracket x (f i) (g j) * binomialSeriesZInv ((i : ℤ) - (j : ℤ)) *
            zPow ((mu j : ℤ) - (j : ℤ)) := by rw [hgroth, hbin_A, hZ_cancel, mul_one, hz_pow]
  have hRHS_extr :
      betaBinomSum ((i : ℤ) - (j : ℤ)) ((lam i : ℤ) - (mu j : ℤ) - (i : ℤ) + (j : ℤ))
          (GDoubleBracket x (f i) (g j)) =
        extractZCoeff ((lam i : ℤ) - (i : ℤ)) (S_A * powerSeriesBetaToZ BPoly) := by
    rw [hprod, extractZCoeff_mul_zPow,
      show ((lam i : ℤ) - (i : ℤ)) - ((mu j : ℤ) - (j : ℤ)) =
        (lam i : ℤ) - (mu j : ℤ) - (i : ℤ) + (j : ℤ) by ring,
      extractZCoeff_mul_binomialSeriesZInv]
    exact betaBinomSum_congr fun s ↦ by rw [GDoubleBracket_def]
  have hres := congrArg (fun S ↦ PowerSeries.coeff d (extractZCoeff ((lam i : ℤ) - (i : ℤ)) S))
    (extractTNegOne_tSeries_mul_invTSubZ S_A BPoly)
  rw [← hRHS_extr] at hres
  rw [← hres, extractTNegOne_tSeries_mul_invTSubZ, coeff_extractZCoeff, hBPoly,
    PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  have hLHS_exp :
      PowerSeries.coeff d (∑ m ∈ T1, ∑ n ∈ T2,
          vev (shiftedDualVacuum R (-(r : ℤ)))
            ((psiStarEnd (R := R) n * psiEnd (R := R) m) (shiftedVacuum (-(r : ℤ)))) •
            (PowerSeries.mk (fun c ↦
                (PowerSeries.coeff c (laurentA x r q0 (f i) i)).coeff (a - m)) *
              PowerSeries.mk (fun c ↦
                (PowerSeries.coeff c (laurentB x r q0 (g j) j)).coeff (n - b)))) =
        ∑ c12 ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ m ∈ T1, ∑ n ∈ T2,
            (if n = m ∧ -(r : ℤ) ≤ m then (1 : R) else 0) *
              ((PowerSeries.coeff c12.1 (laurentA x r q0 (f i) i)).coeff (a - m) *
                (PowerSeries.coeff c12.2 (laurentB x r q0 (g j) j)).coeff (n - b)) := by
    simp only [map_sum, map_smul, PowerSeries.coeff_mul, PowerSeries.coeff_mk, smul_eq_mul,
      Finset.mul_sum]
    simp_rw [vev_shifted_psiStarEnd_psiEnd]
    rw [Finset.sum_comm]
    have hswap1 :
        (∑ y ∈ T2, ∑ x_1 ∈ T1, ∑ x_2 ∈ Finset.HasAntidiagonal.antidiagonal d,
            (if y = x_1 ∧ -(r : ℤ) ≤ x_1 then (1 : R) else 0) *
              ((PowerSeries.coeff x_2.1 (laurentA x r q0 (f i) i)).coeff (a - x_1) *
                (PowerSeries.coeff x_2.2 (laurentB x r q0 (g j) j)).coeff (y - b))) =
          ∑ y ∈ T2, ∑ x_2 ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ x_1 ∈ T1,
            (if y = x_1 ∧ -(r : ℤ) ≤ x_1 then (1 : R) else 0) *
              ((PowerSeries.coeff x_2.1 (laurentA x r q0 (f i) i)).coeff (a - x_1) *
                (PowerSeries.coeff x_2.2 (laurentB x r q0 (g j) j)).coeff (y - b)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c12 _ ↦ Finset.sum_comm
  rw [hLHS_exp]
  refine Finset.sum_congr rfl fun c12 hc12 ↦ ?_
  have hc12' := Finset.HasAntidiagonal.mem_antidiagonal.mp hc12
  rw [HahnSeries.coeff_mul]
  let u := PowerSeries.coeff c12.1 S_A
  let v := PowerSeries.coeff c12.2 S_B
  have hu_coeff : ∀ z : ℤ, u.coeff z =
      (PowerSeries.coeff c12.1 (laurentA x r q0 (f i) i)).coeff (z - (-(r : ℤ) + 1)) := fun z ↦ by
    dsimp [u, S_A]
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (c12.1, 0)]
    · rw [coeff_zPow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), HahnSeries.coeff_mul_single,
        mul_one]
    · intro ab hab hne
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hb0 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      rw [coeff_zPow, ite_eq_right_iff.mpr (fun h ↦ absurd h hb0), mul_zero]
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero c12.1))).elim
  have hv_coeff : ∀ z : ℤ, v.coeff z =
      (PowerSeries.coeff c12.2 (laurentB x r q0 (g j) j)).coeff
        (z - ((mu j : ℤ) + ((r : ℤ) - 1 - (j : ℤ)))) := fun z ↦ by
    dsimp [v, S_B]
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (c12.2, 0)]
    · rw [coeff_zPow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), HahnSeries.coeff_mul_single,
        mul_one]
    · intro ab hab hne
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hb0 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      rw [coeff_zPow, ite_eq_right_iff.mpr (fun h ↦ absurd h hb0), mul_zero]
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero c12.2))).elim
  have hRHS_anti : (∑ ab ∈ Finset.antidiagonal u.isPWO_support v.isPWO_support
        ((lam i : ℤ) - (i : ℤ)), u.coeff ab.1 * v.coeff ab.2) =
      ∑ k ∈ Finset.Icc (0 : ℤ) ((lam i : ℤ) - (i : ℤ) + (r : ℤ) - 1 + (c12.1 : ℤ)),
        u.coeff ((lam i : ℤ) - (i : ℤ) - k) * v.coeff k := by
    rw [Finset.sum_subset (s₁ := Finset.antidiagonal u.isPWO_support v.isPWO_support
        ((lam i : ℤ) - (i : ℤ)))
      (s₂ := (Finset.Icc (0 : ℤ) ((lam i : ℤ) - (i : ℤ) + (r : ℤ) - 1 + (c12.1 : ℤ))).image
        fun k : ℤ ↦ ((lam i : ℤ) - (i : ℤ) - k, k))]
    · rw [Finset.sum_image]
      intro k1 _ k2 _ heq; exact congrArg Prod.snd heq
    · intro ab hab
      rcases Finset.mem_antidiagonal.mp hab with ⟨hu_mem, hv_mem, hsum⟩
      rw [Finset.mem_image]
      have hk_ge : 0 ≤ ab.2 := by
        by_contra hlt
        rw [HahnSeries.mem_support] at hv_mem
        exact hv_mem (laurentB_mul_zPow_nonneg x r q0 (g j) j (mu j) c12.2 (by lia))
      have hk_le : ab.2 ≤ (lam i : ℤ) - (i : ℤ) + (r : ℤ) - 1 + (c12.1 : ℤ) := by
        by_contra hgt
        rw [HahnSeries.mem_support] at hu_mem
        apply hu_mem
        rw [hu_coeff]
        exact coeff_laurentA_eq_zero_of_lt x r q0 (f i) i c12.1 (by lia)
      exact ⟨ab.2, Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, Prod.ext (by lia) rfl⟩
    · intro ab hab hnot
      rcases Finset.mem_image.mp hab with ⟨k, _, rfl⟩
      rw [Finset.mem_antidiagonal] at hnot
      by_cases hu0 : u.coeff ((lam i : ℤ) - (i : ℤ) - k) = 0
      · rw [hu0, zero_mul]
      · by_cases hv0 : v.coeff k = 0
        · rw [hv0, mul_zero]
        · exfalso
          exact hnot ⟨(HahnSeries.mem_support _ _).mpr hu0,
            (HahnSeries.mem_support _ _).mpr hv0, by lia⟩
  rw [hRHS_anti]
  let S_L := (T1 ∩ T2).filter fun m : ℤ ↦
    -(r : ℤ) ≤ m ∧
      (PowerSeries.coeff c12.1 (laurentA x r q0 (f i) i)).coeff (a - m) *
        (PowerSeries.coeff c12.2 (laurentB x r q0 (g j) j)).coeff (m - b) ≠ 0
  have hLHS_simp :
      (∑ m ∈ T1, ∑ n ∈ T2,
          (if n = m ∧ -(r : ℤ) ≤ m then (1 : R) else 0) *
            ((PowerSeries.coeff c12.1 (laurentA x r q0 (f i) i)).coeff (a - m) *
              (PowerSeries.coeff c12.2 (laurentB x r q0 (g j) j)).coeff (n - b))) =
        ∑ m ∈ S_L,
          (PowerSeries.coeff c12.1 (laurentA x r q0 (f i) i)).coeff (a - m) *
            (PowerSeries.coeff c12.2 (laurentB x r q0 (g j) j)).coeff (m - b) := by
    have h1 :
        (∑ m ∈ T1, ∑ n ∈ T2,
            (if n = m ∧ -(r : ℤ) ≤ m then (1 : R) else 0) *
              ((PowerSeries.coeff c12.1 (laurentA x r q0 (f i) i)).coeff (a - m) *
                (PowerSeries.coeff c12.2 (laurentB x r q0 (g j) j)).coeff (n - b))) =
          ∑ m ∈ T1,
            if m ∈ T2 ∧ -(r : ℤ) ≤ m then
              (PowerSeries.coeff c12.1 (laurentA x r q0 (f i) i)).coeff (a - m) *
                (PowerSeries.coeff c12.2 (laurentB x r q0 (g j) j)).coeff (m - b)
            else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m ∈ T2 ∧ -(r : ℤ) ≤ m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Finset.sum_eq_single m]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hm.2⟩ h), one_mul]
        · intro n _ hne
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne), zero_mul]
        · intro hnot; exact (hnot hm.1).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), Finset.sum_eq_zero]
        intro n hn
        by_cases hnm : n = m ∧ -(r : ℤ) ≤ m
        · rcases hnm with ⟨rfl, hmr⟩
          exact (hm ⟨hn, hmr⟩).elim
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm), zero_mul]
    rw [h1, ← Finset.sum_filter (p := fun m ↦ m ∈ T2 ∧ -(r : ℤ) ≤ m) (s := T1)]
    have hfilt_eq : T1.filter (fun m ↦ m ∈ T2 ∧ -(r : ℤ) ≤ m) =
        (T1 ∩ T2).filter (fun m ↦ -(r : ℤ) ≤ m) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
    rw [hfilt_eq, ← Finset.sum_filter_ne_zero]
    refine Finset.sum_congr ?_ fun m _ ↦ rfl
    ext m
    simp only [S_L, Finset.mem_filter, Finset.mem_inter]
    tauto
  let S_R := (Finset.Icc (0 : ℤ) ((lam i : ℤ) - (i : ℤ) + (r : ℤ) - 1 + (c12.1 : ℤ))).filter
    fun k ↦ u.coeff ((lam i : ℤ) - (i : ℤ) - k) * v.coeff k ≠ 0
  have hRHS_filt :
      (∑ k ∈ Finset.Icc (0 : ℤ) ((lam i : ℤ) - (i : ℤ) + (r : ℤ) - 1 + (c12.1 : ℤ)),
          u.coeff ((lam i : ℤ) - (i : ℤ) - k) * v.coeff k) =
        ∑ k ∈ S_R, u.coeff ((lam i : ℤ) - (i : ℤ) - k) * v.coeff k :=
    (Finset.sum_filter_of_ne fun _ _ hne ↦ hne).symm
  rw [hLHS_simp, hRHS_filt]
  refine Finset.sum_bij (fun m _ ↦ m + (r : ℤ)) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [S_L, S_R, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨_, hge⟩, hnz⟩
    refine ⟨⟨by lia, ?_⟩, ?_⟩
    · by_contra hgt
      apply hnz.2
      have hlt : a - m < -(c12.1 : ℤ) := by dsimp [a]; lia
      rw [coeff_laurentA_eq_zero_of_lt x r q0 (f i) i c12.1 hlt, zero_mul]
    · rw [hu_coeff, hv_coeff]
      rw [show (lam i : ℤ) - (i : ℤ) - (m + (r : ℤ)) - (-(r : ℤ) + 1) = a - m by dsimp [a]; lia,
        show m + (r : ℤ) - ((mu j : ℤ) + ((r : ℤ) - 1 - (j : ℤ))) = m - b by dsimp [b]; lia]
      exact hnz.2
  · intro m1 _ m2 _ heq; lia
  · intro k hk
    simp only [S_R, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk0, _⟩, hnz⟩
    rw [hu_coeff, hv_coeff] at hnz
    have harg1 : (lam i : ℤ) - (i : ℤ) - k - (-(r : ℤ) + 1) = a - (k - (r : ℤ)) := by
      dsimp [a]; lia
    have harg2 : k - ((mu j : ℤ) + ((r : ℤ) - 1 - (j : ℤ))) = (k - (r : ℤ)) - b := by
      dsimp [b]; lia
    rw [harg1, harg2] at hnz
    have hmem := hsupp c12.1 c12.2 hc12' (k - (r : ℤ)) ⟨hnz, by lia⟩
    exact ⟨k - (r : ℤ),
      by simp only [S_L, Finset.mem_filter, Finset.mem_inter]; exact ⟨hmem, by lia, hnz⟩,
      by lia⟩
  · intro m _
    rw [hu_coeff, hv_coeff,
      show (lam i : ℤ) - (i : ℤ) - (m + (r : ℤ)) - (-(r : ℤ) + 1) = a - m by dsimp [a]; lia,
      show m + (r : ℤ) - ((mu j : ℤ) + ((r : ℤ) - 1 - (j : ℤ))) = m - b by dsimp [b]; lia]

end ResidueEntry

/-! ### Theorem `\ref{thm:main}` -/

section MainTheorem

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma coeff_prod_eq_of_coeff_le {r : ℕ} (d : ℕ)
    (F G : Fin r → PowerSeries R)
    (hFG : ∀ (i : Fin r) (e : ℕ), e ≤ d → PowerSeries.coeff e (F i) = PowerSeries.coeff e (G i)) :
    ∀ e ≤ d, PowerSeries.coeff e (∏ i : Fin r, F i) = PowerSeries.coeff e (∏ i : Fin r, G i) := by
  induction r with
  | zero => intro e _; simp
  | succ r ih =>
    intro e he
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [hFG 0 ab.1 (by omega),
      ih (fun i ↦ F i.succ) (fun i ↦ G i.succ) (fun i k hk ↦ hFG i.succ k hk) ab.2 (by omega)]

omit [Algebra ℚ R] in
private lemma coeff_det_eq_of_coeff_le {r : ℕ} (d : ℕ)
    (M N : Matrix (Fin r) (Fin r) (PowerSeries R))
    (hMN : ∀ (i j : Fin r) (e : ℕ), e ≤ d →
      PowerSeries.coeff e (M i j) = PowerSeries.coeff e (N i j)) :
    PowerSeries.coeff d M.det = PowerSeries.coeff d N.det := by
  rw [Matrix.det_apply, Matrix.det_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
    show (((Equiv.Perm.sign σ : ℤ) : PowerSeries R) * ∏ i : Fin r, M (σ i) i) =
      (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin r, M (σ i) i) by rw [zsmul_eq_mul],
    show (((Equiv.Perm.sign σ : ℤ) : PowerSeries R) * ∏ i : Fin r, N (σ i) i) =
      (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin r, N (σ i) i) by rw [zsmul_eq_mul],
    map_zsmul, map_zsmul]
  congr 1
  exact coeff_prod_eq_of_coeff_le d (fun i ↦ M (σ i) i) (fun i ↦ N (σ i) i)
    (fun i e he ↦ hMN (σ i) i e he) d (le_refl d)

/-- **Theorem `\ref{thm:main}` (`\eqref{eq:main_expression}` of `arXiv:2306.00304v1`)**:
For every integer `r : ℕ`, partition tuples `lam mu : Fin r → ℕ`, and flag sequences
`f g : Fin r → ℤ`, the extended Matsumura determinant `flaggedSkewGrothendieckDouble` equals the
shifted-vacuum expectation value `mainFermionicVev`. -/
theorem flaggedSkewGrothendieckDouble_eq_mainFermionicVev (x : ℤ → R) (r : ℕ)
    (lam mu : Fin r → ℕ) (f g : Fin r → ℤ) :
    flaggedSkewGrothendieckDouble x r lam mu f g =
      mainFermionicVev x r lam mu f g := by
  classical
  rw [mainFermionicVev_eq_conj, flaggedSkewGrothendieckDouble_def]
  ext d
  let a : Fin r → ℤ := fun i ↦ (lam i : ℤ) - ((i : ℤ) + 1)
  let b : Fin r → ℤ := fun j ↦ (mu j : ℤ) - ((j : ℤ) + 1)
  let SA : Fin r → Laurentβ R := fun i ↦ laurentA x r (gLast g) (f i) i
  let SB : Fin r → Laurentβ R := fun j ↦ laurentB x r (gLast g) (g j) j
  have hvan_A : ∀ w : FockSpace R, ∃ M : ℤ, ∀ m : ℤ, M < (-1 : ℤ) * m → psiEnd m w = 0 :=
    fun w ↦ let ⟨B, hB⟩ := exists_lt_psiEnd_eq_zero w; ⟨-B, fun m hm ↦ hB m (by lia)⟩
  have hvan_B : ∀ w : FockSpace R, ∃ M : ℤ, ∀ m : ℤ, M < (1 : ℤ) * m → psiStarEnd m w = 0 :=
    fun w ↦ let ⟨B, hB⟩ := exists_gt_psiStarEnd_eq_zero w; ⟨B, fun m hm ↦ hB m (by lia)⟩
  have hA_op : ∀ (i : Fin r) (c : ℕ) (w : FockSpace R),
      PowerSeries.coeff c (conjA x r lam f (gLast g) i) w =
        ∑ᶠ m : ℤ, (PowerSeries.coeff c (SA i)).coeff ((-1 : ℤ) * (m - a i)) • psiEnd m w := by
    intro i c w
    rw [coeff_conjA_apply x r lam f (gLast g) i c w]
    have hcomp := (finsum_comp (fun m : ℤ ↦ a i - m) (Equiv.subLeft (a i)).bijective
      (g := fun n : ℤ ↦ (PowerSeries.coeff c (SA i)).coeff n • psiEnd (a i - n) w)).symm
    refine hcomp.trans (finsum_congr fun m ↦ ?_)
    rw [sub_sub_cancel, show (-1 : ℤ) * (m - a i) = a i - m by lia]
  have hB_op : ∀ (j : Fin r) (c : ℕ) (w : FockSpace R),
      PowerSeries.coeff c (conjB x r mu g (gLast g) j) w =
        ∑ᶠ m : ℤ, (PowerSeries.coeff c (SB j)).coeff ((1 : ℤ) * (m - b j)) • psiStarEnd m w := by
    intro j c w
    rw [coeff_conjB_apply x r mu g (gLast g) j c w]
    have hcomp := (finsum_comp (fun m : ℤ ↦ m - b j) (Equiv.subRight (b j)).bijective
      (g := fun n : ℤ ↦ (PowerSeries.coeff c (SB j)).coeff n • psiStarEnd (b j + n) w)).symm
    refine hcomp.trans (finsum_congr fun m ↦ ?_)
    rw [one_mul, add_sub_cancel]
  obtain ⟨TA, hTA⟩ := prodFin_eval_eq_trunc d (conjA x r lam f (gLast g)) SA a psiEnd (-1)
    (by decide) (fun i c {n} hn ↦ coeff_laurentA_eq_zero_of_lt x r (gLast g) (f i) i c hn)
    hvan_A hA_op (shiftedVacuum (-(r : ℤ)))
  let maxLamNat : ℕ := Finset.univ.sup lam
  let T1 : Finset ℤ := TA ∪ Finset.Icc (-(r : ℤ)) ((maxLamNat : ℤ) + (d : ℤ))
  have hT1_sub : TA ⊆ T1 := Finset.subset_union_left
  let A_trunc : Fin r → PowerSeries (Module.End R (FockSpace R)) := fun i ↦
    PowerSeries.mk fun c ↦ ∑ m ∈ T1, (PowerSeries.coeff c (SA i)).coeff (a i - m) • psiEnd m
  have hA_trunc_eq : ∀ e ≤ d,
      PowerSeries.coeff e (prodFin (conjA x r lam f (gLast g))) (shiftedVacuum (-(r : ℤ))) =
        PowerSeries.coeff e (prodFin A_trunc) (shiftedVacuum (-(r : ℤ))) := by
    intro e he
    rw [hTA T1 hT1_sub e he]
    refine congrArg (fun (P : Fin r → PowerSeries (Module.End R (FockSpace R))) ↦
      PowerSeries.coeff e (prodFin P) (shiftedVacuum (-(r : ℤ)))) ?_
    funext i
    refine PowerSeries.ext fun c ↦ ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [show (-1 : ℤ) * (m - a i) = a i - m by lia]
  have hTB_all : ∀ k : ℕ, ∃ TB : Finset ℤ,
      ∀ (T' : Finset ℤ), TB ⊆ T' →
        ∀ e1 e2 : ℕ, e1 ≤ d → e2 ≤ k →
          PowerSeries.coeff e1 (revProdFin (conjB x r mu g (gLast g)))
              (PowerSeries.coeff e2 (prodFin A_trunc) (shiftedVacuum (-(r : ℤ)))) =
            PowerSeries.coeff e1 (revProdFin fun j : Fin r ↦ PowerSeries.mk fun c ↦
              ∑ m ∈ T', (PowerSeries.coeff c (SB j)).coeff (m - b j) • psiStarEnd m)
              (PowerSeries.coeff e2 (prodFin A_trunc) (shiftedVacuum (-(r : ℤ)))) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨TB, hTB⟩ := revProdFin_eval_eq_trunc d (conjB x r mu g (gLast g)) SB b psiStarEnd 1
        (by decide) (fun j c {n} hn ↦ coeff_laurentB_eq_zero_of_lt x r (gLast g) (g j) j c hn)
        hvan_B hB_op (PowerSeries.coeff 0 (prodFin A_trunc) (shiftedVacuum (-(r : ℤ))))
      refine ⟨TB, fun T' hsub e1 e2 he1 he2 ↦ ?_⟩
      obtain rfl : e2 = 0 := Nat.eq_zero_of_le_zero he2
      convert hTB T' hsub e1 he1 using 2
      simp only [one_mul]
    | succ k ihk =>
      obtain ⟨TB1, hTB1⟩ := ihk
      obtain ⟨TB2, hTB2⟩ := revProdFin_eval_eq_trunc d (conjB x r mu g (gLast g)) SB b psiStarEnd 1
        (by decide) (fun j c {n} hn ↦ coeff_laurentB_eq_zero_of_lt x r (gLast g) (g j) j c hn)
        hvan_B hB_op (PowerSeries.coeff (k + 1) (prodFin A_trunc) (shiftedVacuum (-(r : ℤ))))
      refine ⟨TB1 ∪ TB2, fun T' hsub e1 e2 he1 he2 ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le he2 with hlt | rfl
      · exact hTB1 T' (Finset.Subset.trans Finset.subset_union_left hsub) e1 e2 he1
          (Nat.lt_succ_iff.mp hlt)
      · convert hTB2 T' (Finset.Subset.trans Finset.subset_union_right hsub) e1 he1 using 2
        simp only [one_mul]
  obtain ⟨TB, hTB⟩ := hTB_all d
  let T2 : Finset ℤ := TB ∪ Finset.Icc (-(r : ℤ)) ((maxLamNat : ℤ) + (d : ℤ))
  have hT2_sub : TB ⊆ T2 := Finset.subset_union_left
  let B_trunc : Fin r → PowerSeries (Module.End R (FockSpace R)) := fun j ↦
    PowerSeries.mk fun c ↦ ∑ m ∈ T2, (PowerSeries.coeff c (SB j)).coeff (m - b j) • psiStarEnd m
  have hVEV_trunc :
      PowerSeries.coeff d
          (vevSeries (shiftedDualVacuum R (-(r : ℤ)))
            (revProdFin (conjB x r mu g (gLast g)) * prodFin (conjA x r lam f (gLast g)))
            (shiftedVacuum (-(r : ℤ)))) =
        PowerSeries.coeff d
          (vevSeries (shiftedDualVacuum R (-(r : ℤ))) (revProdFin B_trunc * prodFin A_trunc)
            (shiftedVacuum (-(r : ℤ)))) := by
    rw [coeff_vevSeries, coeff_vevSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hA_trunc_eq ab.2 (by omega),
      hTB T2 hT2_sub ab.1 ab.2 (by omega) (by omega)]
  let cA : Fin r → ℤ → PowerSeries R := fun i m ↦
    PowerSeries.mk fun c ↦ (PowerSeries.coeff c (SA i)).coeff (a i - m)
  let cB : Fin r → ℤ → PowerSeries R := fun j m ↦
    PowerSeries.mk fun c ↦ (PowerSeries.coeff c (SB j)).coeff (m - b j)
  have hA_eq : A_trunc = fun i : Fin r ↦ PowerSeries.mk fun c ↦
      ∑ m ∈ T1, PowerSeries.coeff c (cA i m) • psiEnd m := by
    funext i; ext c; simp [A_trunc, cA]
  have hB_eq : B_trunc = fun j : Fin r ↦ PowerSeries.mk fun c ↦
      ∑ m ∈ T2, PowerSeries.coeff c (cB j m) • psiStarEnd m := by
    funext j; ext c; simp [B_trunc, cB]
  rw [hVEV_trunc, hA_eq, hB_eq, vevSeries_trunc_wick (-(r : ℤ)) T1 T2 cA cB]
  refine coeff_det_eq_of_coeff_le d _ _ fun i j e he ↦ ?_
  symm
  refine matrix_entry_residue_eq x r lam mu f g (gLast g) T1 T2 i j e ?_
  intro c1 c2 hc m ⟨hm_nz, hm_ge⟩
  have hlam_le : (lam i : ℤ) ≤ (maxLamNat : ℤ) := by
    exact_mod_cast Finset.le_sup (f := lam) (Finset.mem_univ i)
  have hm_le : m ≤ (maxLamNat : ℤ) + (d : ℤ) := by
    by_contra hgt
    apply hm_nz
    have hlt : (lam i : ℤ) - ((i : ℤ) + 1) - m < -(c1 : ℤ) := by lia
    rw [coeff_laurentA_eq_zero_of_lt x r (gLast g) (f i) i c1 hlt, zero_mul]
  have hmem : m ∈ Finset.Icc (-(r : ℤ)) ((maxLamNat : ℤ) + (d : ℤ)) :=
    Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩
  exact ⟨Finset.mem_union_right TA hmem, Finset.mem_union_right TB hmem⟩

/-- **`YoungDiagram` form of Theorem `\ref{thm:main}` (`\eqref{eq:main_expression}`)**. -/
theorem flaggedSkewGrothendieckDoubleYD_eq_mainFermionicVev (x : ℤ → R) (r : ℕ)
    (lam mu : YoungDiagram) (f g : Fin r → ℤ) :
    flaggedSkewGrothendieckDoubleYD x r lam mu f g =
      mainFermionicVevYD x r lam mu f g := by
  rw [flaggedSkewGrothendieckDoubleYD_def, mainFermionicVevYD_def]
  exact flaggedSkewGrothendieckDouble_eq_mainFermionicVev x r
    (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f g

end MainTheorem

end Papers.arxiv_2306_00304
