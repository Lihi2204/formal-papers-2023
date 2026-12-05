module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.Defs
public import Papers.arxiv_2301_03708.MatrixSemigroup
public import Papers.arxiv_2301_03708.AmbiguityFNFAConstruction
public import Papers.arxiv_2301_03708.AmbiguityFNFAOrbits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Communication.Disjointness
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Separation Between PNFAs and FNFAs (Theorem 3)

Proves Theorem 3 of Salomaa, Salomaa, and Smith (originally Hromkovič and Schnitger 2011):
for every `n : ℕ` there exists a polynomially ambiguous NFA `A_n` over a fixed 4-letter alphabet
with polynomially many states in `n` such that every finitely ambiguous NFA recognizing
`A_n.accepts` has at least `2 ^ n` (and in particular, `2 ^ Ω(n ^ (1 / 3))`) states.

Combines the orbit decomposition from `AmbiguityFNFAOrbits` with Razborov's corruption lemma
(`Cslib.Communication.Disjointness.corrupted_hardDist`) and an entrywise matrix perturbation bound.
-/

public section

namespace Papers.arxiv_2301_03708

/-! ## 1. Signed Disjointness Weights and Entrywise Matrix Perturbation -/

section DisjointnessWeights

open Cslib.Communication.Disjointness

private noncomputable abbrev hsHardDist (m : ℕ) : PMF (SetPair m) :=
  hardDist m (Fintype.card_fin (2 * m + 1))

private noncomputable def disjW0 (m : ℕ) (p : SetPair m) : ℝ :=
  if Disjoint p.1 p.2 then 2 * (hsHardDist m p).toReal else 0

private noncomputable def disjW1 (m : ℕ) (p : SetPair m) : ℝ :=
  if Disjoint p.1 p.2 then 0 else 2 * (hsHardDist m p).toReal

private noncomputable def disjSigma (m : ℕ) (p : SetPair m) : ℝ :=
  disjW1 m p - (1 / 18 : ℝ) * disjW0 m p

private theorem disjW0_nonneg (m : ℕ) (p : SetPair m) : 0 ≤ disjW0 m p := by
  unfold disjW0
  split_ifs
  · exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  · exact le_rfl

private theorem disjW1_nonneg (m : ℕ) (p : SetPair m) : 0 ≤ disjW1 m p := by
  unfold disjW1
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg

private theorem sum_hsHardDist_toReal (m : ℕ) :
    ∑ p : SetPair m, (hsHardDist m p).toReal = 1 := by
  have htsum : ∑' p : SetPair m, hsHardDist m p = 1 := (hsHardDist m).tsum_coe
  rw [tsum_fintype] at htsum
  have hne : ∀ p ∈ (Finset.univ : Finset (SetPair m)), hsHardDist m p ≠ ⊤ := fun p _ =>
    (hsHardDist m).apply_ne_top p
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

private theorem sum_disjW0 (m : ℕ) : ∑ p : SetPair m, disjW0 m p = 1 := by
  have hhalf := hardDist_toOuterMeasure_disjoint (m := m) (Fintype.card_fin (2 * m + 1))
  have hmeas : ((hsHardDist m).toOuterMeasure
        {q : SetPair m | decide (Disjoint q.1 q.2) = true}).toReal =
      ∑ p : SetPair m, if Disjoint p.1 p.2 then (hsHardDist m p).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum fun p _ => by
        by_cases hp : Disjoint p.1 p.2
        · simp [hp, (hsHardDist m).apply_ne_top p]
        · simp [hp]]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : Disjoint p.1 p.2 <;> simp [hp]
  have heq : ∑ p : SetPair m, disjW0 m p =
      2 * ∑ p : SetPair m, if Disjoint p.1 p.2 then (hsHardDist m p).toReal else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold disjW0
    split_ifs <;> ring
  rw [heq, ← hmeas]
  change 2 * ((hardDist m (Fintype.card_fin (2 * m + 1))).toOuterMeasure
    {q | decide (Disjoint q.1 q.2) = true}).toReal = 1
  rw [hhalf]
  norm_num

private theorem sum_disjW1 (m : ℕ) : ∑ p : SetPair m, disjW1 m p = 1 := by
  have htot := sum_hsHardDist_toReal m
  have h0 := sum_disjW0 m
  have hadd : ∑ p : SetPair m, (disjW0 m p + disjW1 m p) = 2 := by
    have hpt : ∀ p : SetPair m, disjW0 m p + disjW1 m p = 2 * (hsHardDist m p).toReal := fun p => by
      unfold disjW0 disjW1
      split_ifs <;> ring
    simp_rw [hpt, ← Finset.mul_sum, htot]
    norm_num
  rw [Finset.sum_add_distrib, h0] at hadd
  linarith

private theorem sum_disjSigma (m : ℕ) : ∑ p : SetPair m, disjSigma m p = 17 / 18 := by
  unfold disjSigma
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_disjW1, sum_disjW0]
  norm_num

private theorem sum_disjSigma_rect_ge {m r : ℕ} (hr : 48 * r ≤ m + 1)
    (A B : Finset (Finset (Fin (2 * m + 1)))) :
    -((27 / 32 : ℝ) ^ r) ≤ ∑ x ∈ A, ∑ y ∈ B, disjSigma m (x, y) := by
  have hcorr := corrupted_hardDist (m := m) (Fintype.card_fin (2 * m + 1)) hr A B
  have hmul := mul_le_mul_of_nonneg_left hcorr (by norm_num : (0 : ℝ) ≤ 2)
  dsimp only at hmul
  have hsum0 : 2 * ((1 / 18 : ℝ) * ∑ x ∈ A, ∑ y ∈ B,
      if decide (Disjoint x y) = true then (hsHardDist m (x, y)).toReal else 0) =
      (1 / 18 : ℝ) * ∑ x ∈ A, ∑ y ∈ B, disjW0 m (x, y) := by
    rw [← mul_assoc, mul_comm (2 : ℝ) (1 / 18 : ℝ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold disjW0
    simp only [decide_eq_true_eq]
    split_ifs <;> ring
  have hsum1 : 2 * (∑ x ∈ A, ∑ y ∈ B,
      if decide (Disjoint x y) = true then 0 else (hsHardDist m (x, y)).toReal) =
      ∑ x ∈ A, ∑ y ∈ B, disjW1 m (x, y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold disjW1
    simp only [decide_eq_true_eq]
    split_ifs <;> ring
  have hsplit : ∑ x ∈ A, ∑ y ∈ B, disjSigma m (x, y) =
      (∑ x ∈ A, ∑ y ∈ B, disjW1 m (x, y)) -
        (1 / 18 : ℝ) * ∑ x ∈ A, ∑ y ∈ B, disjW0 m (x, y) := by
    unfold disjSigma
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit]
  rw [mul_add, hsum0, hsum1] at hmul
  linarith

/-- Entrywise lower bound on `D ^ k` when `|D a b| ≤ 1` and `D a b ≥ -ε`. -/
private theorem matrix_pow_entry_ge_of_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} {s : ℕ} {ε : ℝ}
    (hs : Fintype.card ι ≤ s) (hε : 0 ≤ ε)
    (habs : ∀ a b, |D a b| ≤ 1) (hge : ∀ a b, -ε ≤ D a b) :
    ∀ (k : ℕ) (a b : ι), -((k : ℝ) * (s : ℝ) ^ k * ε) ≤ (D ^ k) a b := by
  let P : Matrix ι ι ℝ := Matrix.of fun a b => max (D a b) 0
  let N : Matrix ι ι ℝ := Matrix.of fun a b => max (-(D a b)) 0
  have hDPN : D = P - N := by
    ext a b
    simp only [Matrix.sub_apply, P, N, Matrix.of_apply]
    rcases le_total 0 (D a b) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hP0 : ∀ a b, 0 ≤ P a b := fun a b => le_max_right _ _
  have hP1 : ∀ a b, P a b ≤ 1 := fun a b =>
    max_le ((le_abs_self _).trans (habs a b)) (by norm_num)
  have hN0 : ∀ a b, 0 ≤ N a b := fun a b => le_max_right _ _
  have hNε : ∀ a b, N a b ≤ ε := fun a b => max_le (by linarith [hge a b]) hε
  have hcard : (Fintype.card ι : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hPpow_nonneg : ∀ (k : ℕ) (a b : ι), 0 ≤ (P ^ k) a b := by
    intro k
    induction k with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro a b; rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (hP0 a c) (ih c b)
  have hPpow_le : ∀ (k : ℕ) (a b : ι), (P ^ k) a b ≤ (s : ℝ) ^ k := by
    intro k
    induction k with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro a b; rw [pow_succ', Matrix.mul_apply]
      calc ∑ c : ι, P a c * (P ^ k) c b
          ≤ ∑ _c : ι, (1 : ℝ) * (s : ℝ) ^ k :=
            Finset.sum_le_sum fun c _ =>
              mul_le_mul (hP1 a c) (ih c b) (hPpow_nonneg k c b) zero_le_one
        _ = (Fintype.card ι : ℝ) * (s : ℝ) ^ k := by simp
        _ ≤ (s : ℝ) * (s : ℝ) ^ k := mul_le_mul_of_nonneg_right hcard (pow_nonneg hs0 k)
        _ = (s : ℝ) ^ (k + 1) := (pow_succ' _ _).symm
  have hdiff : ∀ (k : ℕ) (a b : ι), |(D ^ k - P ^ k) a b| ≤ (k : ℝ) * (s : ℝ) ^ k * ε := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      have hDP : D - P = -N := by rw [hDPN, sub_sub_cancel_left]
      have hdecomp : D ^ (k + 1) - P ^ (k + 1) = D * (D ^ k - P ^ k) - N * P ^ k := by
        calc D ^ (k + 1) - P ^ (k + 1)
            = D * D ^ k - P * P ^ k := by rw [pow_succ', pow_succ']
          _ = D * (D ^ k - P ^ k) + (D - P) * P ^ k := by rw [mul_sub, sub_mul]; abel
          _ = D * (D ^ k - P ^ k) - N * P ^ k := by rw [hDP, neg_mul, ← sub_eq_add_neg]
      rw [hdecomp, Matrix.sub_apply]
      have h1 : |(D * (D ^ k - P ^ k)) a b| ≤ (k : ℝ) * (s : ℝ) ^ (k + 1) * ε := by
        rw [Matrix.mul_apply]
        calc |∑ c : ι, D a c * (D ^ k - P ^ k) c b|
            ≤ ∑ c : ι, |D a c * (D ^ k - P ^ k) c b| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ c : ι, |D a c| * |(D ^ k - P ^ k) c b| :=
              Finset.sum_congr rfl fun c _ => abs_mul _ _
          _ ≤ ∑ _c : ι, 1 * ((k : ℝ) * (s : ℝ) ^ k * ε) :=
              Finset.sum_le_sum fun c _ =>
                mul_le_mul (habs a c) (ih c b) (abs_nonneg _) zero_le_one
          _ = (Fintype.card ι : ℝ) * ((k : ℝ) * (s : ℝ) ^ k * ε) := by simp
          _ ≤ (s : ℝ) * ((k : ℝ) * (s : ℝ) ^ k * ε) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (k : ℝ) * (s : ℝ) ^ (k + 1) * ε := by rw [pow_succ']; ring
      have h2 : |(N * P ^ k) a b| ≤ (s : ℝ) ^ (k + 1) * ε := by
        rw [Matrix.mul_apply]
        have hnn : 0 ≤ ∑ c : ι, N a c * (P ^ k) c b :=
          Finset.sum_nonneg fun c _ => mul_nonneg (hN0 a c) (hPpow_nonneg k c b)
        rw [abs_of_nonneg hnn]
        calc ∑ c : ι, N a c * (P ^ k) c b
            ≤ ∑ _c : ι, ε * (s : ℝ) ^ k :=
              Finset.sum_le_sum fun c _ =>
                mul_le_mul (hNε a c) (hPpow_le k c b) (hPpow_nonneg k c b) hε
          _ = (Fintype.card ι : ℝ) * (ε * (s : ℝ) ^ k) := by simp
          _ ≤ (s : ℝ) * (ε * (s : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (s : ℝ) ^ (k + 1) * ε := by rw [pow_succ']; ring
      have htri := abs_sub ((D * (D ^ k - P ^ k)) a b) ((N * P ^ k) a b)
      calc |(D * (D ^ k - P ^ k)) a b - (N * P ^ k) a b|
          ≤ (k : ℝ) * (s : ℝ) ^ (k + 1) * ε + (s : ℝ) ^ (k + 1) * ε := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * (s : ℝ) ^ (k + 1) * ε := by push_cast; ring
  intro k a b
  have h1 := hPpow_nonneg k a b
  have h2 := (abs_le.mp (hdiff k a b)).1
  have hsub : (D ^ k - P ^ k) a b = (D ^ k) a b - (P ^ k) a b := rfl
  linarith

/-- Averaging `sccMatrix M C (encPairs W)` against the product signed measure yields `D ^ r`. -/
private theorem sum_disjSigma_block_sccMatrix {σ : Type*} [Finite σ]
    (M : NFA (Fin 4) σ) (C : SCC M) [Fintype (sccStates M C)] [DecidableEq (sccStates M C)]
    (m : ℕ) :
    ∀ r : ℕ,
      let D : Matrix (sccStates M C) (sccStates M C) ℝ :=
        Matrix.of fun a b =>
          ∑ p : SetPair m, disjSigma m p * ((sccMatrix M C (encPair p) a b : ℚ) : ℝ)
      ∑ W : Block m r,
        (∏ i : Fin r, disjSigma m (W i)) •
          (Matrix.of fun a b =>
            ((sccMatrix M C ((List.finRange r).flatMap fun i => encPair (W i)) a b : ℚ) : ℝ)) =
      D ^ r := by
  intro r
  classical
  induction r with
  | zero =>
    intro D
    ext a b
    simp only [pow_zero, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      Finset.univ_unique, Finset.sum_singleton, smul_eq_mul, List.finRange_zero, List.flatMap_nil]
    rw [sccMatrix_apply, pathCount_nil]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [hab, hne]
  | succ r ih =>
    intro D
    let F : ℕ → Matrix (sccStates M C) (sccStates M C) ℝ := fun t =>
      ∑ W : Block m t,
        (∏ i : Fin t, disjSigma m (W i)) •
          (Matrix.of fun a b =>
            ((sccMatrix M C ((List.finRange t).flatMap fun i => encPair (W i)) a b : ℚ) : ℝ))
    have hD_eq : D = ∑ p : SetPair m, disjSigma m p •
        (Matrix.of fun a b => ((sccMatrix M C (encPair p) a b : ℚ) : ℝ)) := by
      ext a b
      simp [D, Matrix.sum_apply]
    have hih : F r = D ^ r := ih
    have hsplit : F (r + 1) = D * F r := by
      dsimp only [F]
      rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => SetPair m)).symm _
        (fun pw : SetPair m × Block m r =>
          (disjSigma m pw.1 * ∏ i : Fin r, disjSigma m (pw.2 i)) •
            ((Matrix.of fun a b => ((sccMatrix M C (encPair pw.1) a b : ℚ) : ℝ)) *
              (Matrix.of fun a b =>
                ((sccMatrix M C ((List.finRange r).flatMap fun i => encPair (pw.2 i)) a b : ℚ) :
                  ℝ))))]
      · rw [Fintype.sum_prod_type, hD_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [smul_mul_smul_comm]
      · intro W
        have hprod : ∏ i : Fin (r + 1), disjSigma m (W i) =
            disjSigma m (W 0) * ∏ i : Fin r, disjSigma m (W i.succ) := Fin.prod_univ_succ _
        have hmat :
            (Matrix.of fun a b =>
              ((sccMatrix M C
                ((List.finRange (r + 1)).flatMap fun i => encPair (W i)) a b : ℚ) : ℝ)) =
            (Matrix.of fun a b => ((sccMatrix M C (encPair (W 0)) a b : ℚ) : ℝ)) *
            (Matrix.of fun a b =>
              ((sccMatrix M C
                ((List.finRange r).flatMap fun i => encPair (W i.succ)) a b : ℚ) : ℝ)) := by
          ext a b
          rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, sccMatrix_append]
          simp [Matrix.mul_apply]
        simp [Fin.consEquiv, Fin.tail, hprod, hmat]
    change F (r + 1) = D ^ (r + 1)
    rw [hsplit, hih, pow_succ']

end DisjointnessWeights

/-! ## 2. Signed-Measure Collapse to the FNFA Lower Bound -/

private theorem fnfa_lower_bound_hsLanguage {Q : Type*} [Fintype Q]
    {m k : ℕ} (r : ℕ) (hk : 0 < k) (hr : 48 * r ≤ m + 1)
    (B : NFA (Fin 4) Q) (hFNFA : IsFNFA B) (hacc : B.accepts = hsLanguage m k) :
    let s := Fintype.card Q
    (1 : ℝ) ≤ (s : ℝ) * (17 / 18 : ℝ) ^ k + (k : ℝ) * (s : ℝ) ^ (k + 5) * (27 / 32 : ℝ) ^ r := by
  classical
  let M := trimNFA B
  let σ := {q : Q // IsUsefulState B q}
  have htrim : IsTrimmed M := trimNFA_isTrimmed B
  have hMFNFA : IsFNFA M := trimNFA_isFNFA hFNFA
  have hMPNFA : IsPNFA M := hMFNFA.isPNFA
  have hloop : ∀ s w, pathCount M s s w ≤ 1 := pathCount_self_le_one_of_isPNFA htrim hMPNFA
  have hMacc : M.accepts = hsLanguage m k := (trimNFA_accepts B).trans hacc
  have hcard_le : Fintype.card σ ≤ Fintype.card Q := trimNFA_card_le B
  set s := Fintype.card σ
  obtain ⟨ι, instι, scc, instSCC, card, uVec, vVec, hsum_card, hcard_i, hu_b, hv_b, hprop, hdef⟩ :=
    exists_hs_orbit_family hk M htrim hMFNFA hMacc
  let fVal (i : ι) (W : Block m k) : ℝ :=
    ∑ a : sccStates M (scc i), ∑ b : sccStates M (scc i),
      uVec i a *
        ((sccMatrix M (scc i) ((List.finRange k).flatMap fun j => encPair (W j)) a b : ℚ) : ℝ) *
        vVec i b
  let nu1Block (W : Block m k) : ℝ := ∏ j : Fin k, disjW1 m (W j)
  let sigBlock (W : Block m k) : ℝ := ∏ j : Fin k, disjSigma m (W j)
  have hnu1_nonneg : ∀ W : Block m k, 0 ≤ nu1Block W := fun W =>
    Finset.prod_nonneg fun j _ => disjW1_nonneg m (W j)
  have hnu1_sum : ∑ W : Block m k, nu1Block W = 1 := by
    simpa [nu1Block, sum_disjW1] using (Fintype.prod_sum (fun _ : Fin k => disjW1 m)).symm
  have hsig_sum : ∑ W : Block m k, sigBlock W = (17 / 18 : ℝ) ^ k := by
    have h := (Fintype.prod_sum (fun _ : Fin k => disjSigma m)).symm
    simp only [sum_disjSigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hnu1_eq_sig : ∀ (i : ι) (W : Block m k),
      nu1Block W * ((card i : ℝ) - fVal i W) = sigBlock W * ((card i : ℝ) - fVal i W) := by
    intro i W
    by_cases hgood : IsGoodBlock W
    · have hprod : nu1Block W = sigBlock W := Finset.prod_congr rfl fun j _ => by
        have hnd : ¬ Disjoint (W j).1 (W j).2 := (isGoodBlock_iff.mp hgood) j
        simp [disjSigma, disjW0, hnd]
      rw [hprod]
    · have hbad : IsBadBlock W := isBadBlock_iff_not_isGoodBlock.mpr hgood
      have hfval_eq : fVal i W = (card i : ℝ) := (hprop i W).2 hbad
      rw [hfval_eq, sub_self, mul_zero, mul_zero]
  -- Lower bound LHS ≥ 1.
  have hLHS : (1 : ℝ) ≤ ∑ i : ι, ∑ W : Block m k, sigBlock W * ((card i : ℝ) - fVal i W) := by
    have heq : ∑ i : ι, ∑ W : Block m k, sigBlock W * ((card i : ℝ) - fVal i W) =
        ∑ W : Block m k, nu1Block W * ∑ i : ι, ((card i : ℝ) - fVal i W) := by
      simp_rw [← hnu1_eq_sig]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun W _ => (Finset.mul_sum _ _ _).symm
    rw [heq, ← hnu1_sum]
    refine Finset.sum_le_sum fun W _ => ?_
    by_cases hgood : IsGoodBlock W
    · obtain ⟨i₀, hi₀⟩ := hdef W hgood
      have hnn : ∀ i : ι, 0 ≤ (card i : ℝ) - fVal i W := fun i => by linarith [(hprop i W).1]
      have hge1 : (1 : ℝ) ≤ ∑ i : ι, ((card i : ℝ) - fVal i W) := by
        have h1 : (1 : ℝ) ≤ (card i₀ : ℝ) - fVal i₀ W := by linarith
        exact h1.trans (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀))
      calc nu1Block W = nu1Block W * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hge1 (hnu1_nonneg W)
    · obtain ⟨j, hj⟩ := isBadBlock_iff.mp (isBadBlock_iff_not_isGoodBlock.mpr hgood)
      have h0 : nu1Block W = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [disjW1, hj])
      simp [h0]
  -- Upper bound each `i` term via Razborov corruption + matrix perturbation.
  have hterm_le : ∀ i : ι,
      ∑ W : Block m k, sigBlock W * ((card i : ℝ) - fVal i W) ≤
      (card i : ℝ) * ((17 / 18 : ℝ) ^ k + (k : ℝ) * (s : ℝ) ^ (k + 4) * (27 / 32 : ℝ) ^ r) := by
    intro i
    have hsplit : ∑ W : Block m k, sigBlock W * ((card i : ℝ) - fVal i W) =
        (card i : ℝ) * (17 / 18 : ℝ) ^ k - ∑ W : Block m k, sigBlock W * fVal i W := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsig_sum]; ring
    rw [hsplit]
    let C := scc i
    let D : Matrix (sccStates M C) (sccStates M C) ℝ :=
      Matrix.of fun a b =>
        ∑ p : SetPair m, disjSigma m p * ((sccMatrix M C (encPair p) a b : ℚ) : ℝ)
    have hC_card_le : Fintype.card (sccStates M C) ≤ s := Fintype.card_subtype_le _
    have hD_abs : ∀ a b, |D a b| ≤ 1 := by
      intro a b
      have hDsplit : D a b =
          (∑ p : SetPair m, disjW1 m p * ((sccMatrix M C (encPair p) a b : ℚ) : ℝ)) -
          (1 / 18 : ℝ) *
            ∑ p : SetPair m, disjW0 m p * ((sccMatrix M C (encPair p) a b : ℚ) : ℝ) := by
        simp only [D, Matrix.of_apply, disjSigma, sub_mul, Finset.sum_sub_distrib, mul_assoc,
          ← Finset.mul_sum]
      have h01R : ∀ p : SetPair m,
          0 ≤ ((sccMatrix M C (encPair p) a b : ℚ) : ℝ) ∧
            ((sccMatrix M C (encPair p) a b : ℚ) : ℝ) ≤ 1 := fun p => by
        rcases sccMatrix_zero_or_one hloop C (encPair p) a b with h | h <;> simp [h]
      have h1lo : 0 ≤ ∑ p : SetPair m, disjW1 m p * ((sccMatrix M C (encPair p) a b : ℚ) : ℝ) :=
        Finset.sum_nonneg fun p _ => mul_nonneg (disjW1_nonneg m p) (h01R p).1
      have h1hi : ∑ p : SetPair m, disjW1 m p * ((sccMatrix M C (encPair p) a b : ℚ) : ℝ) ≤ 1 := by
        calc _ ≤ ∑ p : SetPair m, disjW1 m p * 1 :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h01R p).2 (disjW1_nonneg m p)
          _ = 1 := by simp [sum_disjW1]
      have h0lo : 0 ≤ ∑ p : SetPair m, disjW0 m p * ((sccMatrix M C (encPair p) a b : ℚ) : ℝ) :=
        Finset.sum_nonneg fun p _ => mul_nonneg (disjW0_nonneg m p) (h01R p).1
      have h0hi : ∑ p : SetPair m, disjW0 m p * ((sccMatrix M C (encPair p) a b : ℚ) : ℝ) ≤ 1 := by
        calc _ ≤ ∑ p : SetPair m, disjW0 m p * 1 :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h01R p).2 (disjW0_nonneg m p)
          _ = 1 := by simp [sum_disjW0]
      rw [abs_le, hDsplit]
      constructor <;> linarith
    have hD_ge : ∀ a b, -((s : ℝ) * (27 / 32 : ℝ) ^ r) ≤ D a b := by
      intro a b
      have hrect : ∀ p : SetPair m, ((sccMatrix M C (encPair p) a b : ℚ) : ℝ) =
          ∑ c : sccStates M C,
            (if sccMatrix M C (encSet p.1 ++ [2]) a c = 1 then (1 : ℝ) else 0) *
            (if sccMatrix M C (encSet p.2 ++ [2]) c b = 1 then (1 : ℝ) else 0) := by
        intro p
        have heq : encPair p = (encSet p.1 ++ [2]) ++ (encSet p.2 ++ [2]) := by
          simp [encPair_eq, List.append_assoc]
        rw [heq, sccMatrix_append, Matrix.mul_apply]
        push_cast
        refine Finset.sum_congr rfl fun c _ => ?_
        rcases sccMatrix_zero_or_one hloop C (encSet p.1 ++ [2]) a c with h1 | h1 <;>
          rcases sccMatrix_zero_or_one hloop C (encSet p.2 ++ [2]) c b with h2 | h2 <;>
          simp [h1, h2]
      have hD_eq : D a b = ∑ c : sccStates M C,
          ∑ x ∈ Finset.univ.filter (fun x => sccMatrix M C (encSet x ++ [2]) a c = 1),
          ∑ y ∈ Finset.univ.filter (fun y => sccMatrix M C (encSet y ++ [2]) c b = 1),
            disjSigma m (x, y) := by
        simp only [D, Matrix.of_apply, hrect, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
        · simp
      rw [hD_eq]
      calc -((s : ℝ) * (27 / 32 : ℝ) ^ r)
          ≤ -((Fintype.card (sccStates M C) : ℝ) * (27 / 32 : ℝ) ^ r) := by
            have h1 : (Fintype.card (sccStates M C) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hC_card_le
            have h2 : (0 : ℝ) ≤ (27 / 32 : ℝ) ^ r := by positivity
            nlinarith
        _ = ∑ _c : sccStates M C, -((27 / 32 : ℝ) ^ r) := by simp
        _ ≤ _ := Finset.sum_le_sum fun c _ => sum_disjSigma_rect_ge hr _ _
    have hDpow_ge : ∀ a b, -((k : ℝ) * (s : ℝ) ^ (k + 1) * (27 / 32 : ℝ) ^ r) ≤ (D ^ k) a b := by
      intro a b
      have h := matrix_pow_entry_ge_of_lower_bound hC_card_le
        (by positivity : 0 ≤ (s : ℝ) * (27 / 32 : ℝ) ^ r) hD_abs hD_ge k a b
      have hpow : (k : ℝ) * (s : ℝ) ^ k * ((s : ℝ) * (27 / 32 : ℝ) ^ r) =
          (k : ℝ) * (s : ℝ) ^ (k + 1) * (27 / 32 : ℝ) ^ r := by rw [pow_succ]; ring
      linarith
    have hsum_bilinear :
        ∑ W : Block m k, sigBlock W * fVal i W =
        ∑ a : sccStates M C, ∑ b : sccStates M C, uVec i a * (D ^ k) a b * vVec i b := by
      simp only [fVal, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ a : sccStates M C, ∑ b : sccStates M C, ∑ W : Block m k,
          sigBlock W * (uVec i a *
            ((sccMatrix M C ((List.finRange k).flatMap fun j => encPair (W j)) a b : ℚ) : ℝ) *
            vVec i b)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · have hDk := sum_disjSigma_block_sccMatrix M C m k
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hDk_ab := congrFun (congrFun hDk a) b
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at hDk_ab
        rw [← hDk_ab]
        simp only [sigBlock, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun W _ => by ring
    rw [hsum_bilinear]
    have hbilin_ge :
        -((card i : ℝ) * ((k : ℝ) * (s : ℝ) ^ (k + 4) * (27 / 32 : ℝ) ^ r)) ≤
        ∑ a : sccStates M C, ∑ b : sccStates M C, uVec i a * (D ^ k) a b * vVec i b := by
      have hterm : ∀ a b : sccStates M C,
          -(uVec i a * vVec i b * ((k : ℝ) * (s : ℝ) ^ (k + 1) * (27 / 32 : ℝ) ^ r)) ≤
            uVec i a * (D ^ k) a b * vVec i b := fun a b => by
        have hmul := mul_le_mul_of_nonneg_left (hDpow_ge a b)
          (mul_nonneg (hu_b i a).1 (hv_b i b).1)
        linarith
      have h1 : ∑ a : sccStates M C, ∑ b : sccStates M C,
            -(uVec i a * vVec i b * ((k : ℝ) * (s : ℝ) ^ (k + 1) * (27 / 32 : ℝ) ^ r)) ≤
          ∑ a : sccStates M C, ∑ b : sccStates M C, uVec i a * (D ^ k) a b * vVec i b :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
      have hu_sum : ∑ a : sccStates M C, uVec i a ≤ (s : ℝ) * (card i : ℝ) := by
        calc ∑ a : sccStates M C, uVec i a
            ≤ ∑ _a : sccStates M C, (card i : ℝ) := Finset.sum_le_sum fun a _ => (hu_b i a).2
          _ = (Fintype.card (sccStates M C) : ℝ) * (card i : ℝ) := by simp
          _ ≤ (s : ℝ) * (card i : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hC_card_le) (Nat.cast_nonneg _)
      have hv_sum : ∑ b : sccStates M C, vVec i b ≤ (s : ℝ) ^ 2 := by
        calc ∑ b : sccStates M C, vVec i b
            ≤ ∑ _b : sccStates M C, (card i : ℝ) := Finset.sum_le_sum fun b _ => (hv_b i b).2
          _ = (Fintype.card (sccStates M C) : ℝ) * (card i : ℝ) := by simp
          _ ≤ (s : ℝ) * (s : ℝ) := mul_le_mul (by exact_mod_cast hC_card_le)
              (by exact_mod_cast hcard_i i) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = (s : ℝ) ^ 2 := (sq _).symm
      have hsum_uv : ∑ a : sccStates M C, ∑ b : sccStates M C, uVec i a * vVec i b ≤
          (card i : ℝ) * (s : ℝ) ^ 3 := by
        calc ∑ a, ∑ b, uVec i a * vVec i b
            = (∑ a, uVec i a) * (∑ b, vVec i b) := (Finset.sum_mul_sum _ _ _ _).symm
          _ ≤ ((s : ℝ) * (card i : ℝ)) * (s : ℝ) ^ 2 :=
              mul_le_mul hu_sum hv_sum (Finset.sum_nonneg fun b _ => (hv_b i b).1) (by positivity)
          _ = (card i : ℝ) * (s : ℝ) ^ 3 := by ring
      have hconst_nn : 0 ≤ (k : ℝ) * (s : ℝ) ^ (k + 1) * (27 / 32 : ℝ) ^ r := by positivity
      have h2 := mul_le_mul_of_nonneg_right hsum_uv hconst_nn
      have h3 : (card i : ℝ) * (s : ℝ) ^ 3 * ((k : ℝ) * (s : ℝ) ^ (k + 1) * (27 / 32 : ℝ) ^ r) =
          (card i : ℝ) * ((k : ℝ) * (s : ℝ) ^ (k + 4) * (27 / 32 : ℝ) ^ r) := by
        have hpow : (s : ℝ) ^ 3 * (s : ℝ) ^ (k + 1) = (s : ℝ) ^ (k + 4) := by
          rw [← pow_add]; congr 1; omega
        calc _ = (card i : ℝ) * (k : ℝ) *
              ((s : ℝ) ^ 3 * (s : ℝ) ^ (k + 1)) * (27 / 32 : ℝ) ^ r := by ring
          _ = _ := by rw [hpow]; ring
      have hneg : ∑ a : sccStates M C, ∑ b : sccStates M C,
            -(uVec i a * vVec i b * ((k : ℝ) * (s : ℝ) ^ (k + 1) * (27 / 32 : ℝ) ^ r)) =
          -((∑ a, ∑ b, uVec i a * vVec i b) *
            ((k : ℝ) * (s : ℝ) ^ (k + 1) * (27 / 32 : ℝ) ^ r)) := by
        simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]; rfl
      linarith
    linarith
  -- Sum over `i : ι` and relax `s ≤ Fintype.card Q`.
  have h1 := hLHS.trans (Finset.sum_le_sum fun i _ => hterm_le i)
  rw [← Finset.sum_mul] at h1
  have h2 : (∑ i : ι, (card i : ℝ)) *
        ((17 / 18 : ℝ) ^ k + (k : ℝ) * (s : ℝ) ^ (k + 4) * (27 / 32 : ℝ) ^ r) ≤
      (s : ℝ) * ((17 / 18 : ℝ) ^ k + (k : ℝ) * (s : ℝ) ^ (k + 4) * (27 / 32 : ℝ) ^ r) :=
    mul_le_mul_of_nonneg_right hsum_card (by positivity)
  have h3 : (s : ℝ) * ((17 / 18 : ℝ) ^ k + (k : ℝ) * (s : ℝ) ^ (k + 4) * (27 / 32 : ℝ) ^ r) =
      (s : ℝ) * (17 / 18 : ℝ) ^ k + (k : ℝ) * (s : ℝ) ^ (k + 5) * (27 / 32 : ℝ) ^ r := by
    have hpow : (s : ℝ) * (s : ℝ) ^ (k + 4) = (s : ℝ) ^ (k + 5) := by rw [← pow_succ']
    calc _ = (s : ℝ) * (17 / 18 : ℝ) ^ k +
            (k : ℝ) * ((s : ℝ) * (s : ℝ) ^ (k + 4)) * (27 / 32 : ℝ) ^ r := by ring
      _ = _ := by rw [hpow]
  have hsQ : (s : ℝ) ≤ (Fintype.card Q : ℝ) := by exact_mod_cast hcard_le
  have hmono1 : (s : ℝ) * (17 / 18 : ℝ) ^ k ≤ (Fintype.card Q : ℝ) * (17 / 18 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right hsQ (by positivity)
  have hmono2 : (k : ℝ) * (s : ℝ) ^ (k + 5) * (27 / 32 : ℝ) ^ r ≤
      (k : ℝ) * (Fintype.card Q : ℝ) ^ (k + 5) * (27 / 32 : ℝ) ^ r := by gcongr
  linarith

/-! ## 3. Theorem 3 (Hromkovič & Schnitger 2011) and Non-Vacuity Witness -/

/-- Stronger exponential version of Theorem 3: with `k = 20 (n + 1)` and `m = 9600 (n + 1)^2`,
`hsPNFA m k` has polynomially many states in `n` while every equivalent FNFA requires at least
`2 ^ n` states. -/
theorem hromkovic_schnitger_pnfa_vs_fnfa_exp :
    ∃ p : Polynomial ℕ, ∀ n : ℕ,
      ∃ (Q : Type) (_ : Fintype Q) (A : NFA (Fin 4) Q),
        IsPNFA A ∧ Fintype.card Q ≤ p.eval n ∧
        ∀ {Q' : Type*} [Fintype Q'] (B : NFA (Fin 4) Q'),
          IsFNFA B → B.accepts = A.accepts → 2 ^ n ≤ Fintype.card Q' := by
  let kPoly : Polynomial ℕ := Polynomial.C 20 * (Polynomial.X + 1)
  let mPoly : Polynomial ℕ := Polynomial.C 9600 * (Polynomial.X + 1) ^ 2
  let p : Polynomial ℕ :=
    kPoly * (Polynomial.C 2 * mPoly + Polynomial.C 3) *
      (Polynomial.C 4 * mPoly + Polynomial.C 4) + kPoly + Polynomial.C 3
  refine ⟨p, fun n => ?_⟩
  let k := 20 * (n + 1)
  let r := 200 * (n + 1) ^ 2
  let m := 48 * r
  have hk : 0 < k := by dsimp only [k]; omega
  refine ⟨HSState m k, inferInstance, hsPNFA m k hk, hsPNFA_isPNFA m k hk, ?_, ?_⟩
  · rw [card_hsState]
    have hpeval : p.eval n = k * (2 * m + 3) * (4 * m + 4) + k + 3 := by
      simp only [p, kPoly, mPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, k, m, r]
      ring
    rw [hpeval]
  · intro Q' _ B hFNFA hacc
    rw [hsPNFA_accepts] at hacc
    by_contra hlt
    push Not at hlt
    have hle : Fintype.card Q' ≤ 2 ^ n := le_of_lt hlt
    have hleR : (Fintype.card Q' : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hle
    have hbound := fnfa_lower_bound_hsLanguage r hk (by dsimp only [m]; omega) B hFNFA hacc
    have h17 : (17 / 18 : ℝ) ^ 20 ≤ 1 / 3 := by norm_num
    have hterm1 : (Fintype.card Q' : ℝ) * (17 / 18 : ℝ) ^ k ≤ 1 / 3 := by
      have hpow1 : (17 / 18 : ℝ) ^ k ≤ (1 / 3 : ℝ) ^ (n + 1) := by
        rw [show k = 20 * (n + 1) from rfl, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h17 (n + 1)
      have hcomb : (2 : ℝ) ^ n * (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := by
        rw [pow_succ', ← mul_assoc, mul_comm ((2 : ℝ) ^ n), mul_assoc, ← mul_pow]
        norm_num
      calc (Fintype.card Q' : ℝ) * (17 / 18 : ℝ) ^ k
          ≤ (2 : ℝ) ^ n * (1 / 3 : ℝ) ^ (n + 1) :=
            mul_le_mul hleR hpow1 (by positivity) (by positivity)
        _ = (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := hcomb
        _ ≤ (1 / 3 : ℝ) * 1 := by
            gcongr
            exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = 1 / 3 := mul_one _
    have h27 : (27 / 32 : ℝ) ^ 5 ≤ 1 / 2 := by norm_num
    have h20 : ∀ a : ℕ, 1 ≤ a → (20 * a : ℝ) ≤ (2 : ℝ) ^ (5 * a) := by
      intro a ha
      induction a, ha using Nat.le_induction with
      | base => norm_num
      | succ a ha ih =>
        have h1 : (2 : ℝ) ^ (5 * (a + 1)) = (2 : ℝ) ^ (5 * a) * 32 := by
          rw [mul_add, mul_one, pow_add]; norm_num
        rw [h1]
        have h2 : (20 * (a + 1 : ℕ) : ℝ) ≤ 2 * (20 * (a : ℝ)) := by
          have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          push_cast; linarith
        nlinarith
    have hterm2 : (k : ℝ) * (Fintype.card Q' : ℝ) ^ (k + 5) * (27 / 32 : ℝ) ^ r ≤ 1 / 2 := by
      have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (5 * (n + 1)) := by simpa [k] using h20 (n + 1) (by omega)
      have hQ_le : (Fintype.card Q' : ℝ) ^ (k + 5) ≤ (2 : ℝ) ^ ((n + 1) * (k + 5)) := by
        have hQ1 : (Fintype.card Q' : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          calc (Fintype.card Q' : ℝ) ≤ (2 : ℝ) ^ n := hleR
            _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hQ1 (k + 5)
      have h27_le : (27 / 32 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ (40 * (n + 1) ^ 2) := by
        rw [show r = 5 * (40 * (n + 1) ^ 2) by dsimp only [r]; ring, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h27 _
      have hexp : 5 * (n + 1) + (n + 1) * (k + 5) + 1 ≤ 40 * (n + 1) ^ 2 := by
        have h1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
        dsimp only [k]
        nlinarith
      calc (k : ℝ) * (Fintype.card Q' : ℝ) ^ (k + 5) * (27 / 32 : ℝ) ^ r
          ≤ (2 : ℝ) ^ (5 * (n + 1)) * (2 : ℝ) ^ ((n + 1) * (k + 5)) *
              (1 / 2 : ℝ) ^ (40 * (n + 1) ^ 2) := by
            have hprod := mul_le_mul hk_le hQ_le (by positivity) (by positivity)
            exact mul_le_mul hprod h27_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (5 * (n + 1) + (n + 1) * (k + 5)) / (2 : ℝ) ^ (40 * (n + 1) ^ 2) := by
            rw [← pow_add, one_div, inv_pow, div_eq_mul_inv]
        _ ≤ (2 : ℝ) ^ (40 * (n + 1) ^ 2 - 1) / (2 : ℝ) ^ (40 * (n + 1) ^ 2) := by
            gcongr
            · norm_num
            · omega
        _ = 1 / 2 := by
            have hpos : 1 ≤ 40 * (n + 1) ^ 2 := by nlinarith
            have hsplit : (2 : ℝ) ^ (40 * (n + 1) ^ 2) =
                (2 : ℝ) ^ (40 * (n + 1) ^ 2 - 1) * 2 := by
              rw [← pow_succ, Nat.sub_add_cancel hpos]
            rw [hsplit]
            have hne : (2 : ℝ) ^ (40 * (n + 1) ^ 2 - 1) ≠ 0 := by positivity
            field_simp
    linarith

/-- **Theorem 3** (Hromkovič and Schnitger 2011; `main.tex:374-379`): for `n : ℕ` there exists a
polynomially ambiguous NFA `A_n` with polynomially many states in `n` such that every finitely
ambiguous NFA recognizing `A_n.accepts` has at least `2 ^ Ω(n ^ (1 / 3))` states. -/
theorem hromkovic_schnitger_pnfa_vs_fnfa :
    ∃ (p : Polynomial ℕ) (c : ℝ), 0 < c ∧ ∀ n : ℕ,
      ∃ (Q : Type) (_ : Fintype Q) (A : NFA (Fin 4) Q),
        IsPNFA A ∧ Fintype.card Q ≤ p.eval n ∧
        ∀ {Q' : Type*} [Fintype Q'] (B : NFA (Fin 4) Q'),
          IsFNFA B → B.accepts = A.accepts →
          (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ (Fintype.card Q' : ℝ) := by
  obtain ⟨p, hp⟩ := hromkovic_schnitger_pnfa_vs_fnfa_exp
  refine ⟨p, 1, one_pos, fun n => ?_⟩
  obtain ⟨Q, instQ, A, hPNFA, hcard, hlb⟩ := hp n
  refine ⟨Q, instQ, A, hPNFA, hcard, fun {Q'} _ B hFNFA hacc => ?_⟩
  have hexp : (2 : ℝ) ^ n ≤ (Fintype.card Q' : ℝ) := by exact_mod_cast hlb B hFNFA hacc
  have hrpow : (2 : ℝ) ^ ((1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ (2 : ℝ) ^ n := by
    rw [one_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have h13 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      calc (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3))
          ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h13
        _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
  exact hrpow.trans hexp

/-- Joint non-vacuity witness for Theorem 3: for every `n : ℕ`, the PNFA `A` from
`hromkovic_schnitger_pnfa_vs_fnfa` admits a genuine equivalent FNFA `B` (obtained via
determinization `A.toDFA.toNFA`, which is a UFA and hence an FNFA) satisfying the lower bound. -/
theorem hromkovic_schnitger_pnfa_vs_fnfa_nonvacuous :
    ∃ (p : Polynomial ℕ) (c : ℝ), 0 < c ∧ ∀ n : ℕ,
      ∃ (Q : Type) (_ : Fintype Q) (A : NFA (Fin 4) Q)
        (Q' : Type) (_ : Fintype Q') (B : NFA (Fin 4) Q'),
        IsPNFA A ∧ Fintype.card Q ≤ p.eval n ∧
        IsFNFA B ∧ B.accepts = A.accepts ∧
        (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ (Fintype.card Q' : ℝ) := by
  classical
  obtain ⟨p, c, hc, h⟩ := hromkovic_schnitger_pnfa_vs_fnfa
  refine ⟨p, c, hc, fun n => ?_⟩
  obtain ⟨Q, instQ, A, hPNFA, hcard, hlb⟩ := h n
  let D := A.toDFA
  let B := D.toNFA
  have hBacc : B.accepts = A.accepts := by rw [DFA.toNFA_correct, NFA.toDFA_correct]
  have hUFA : IsUFA B := by
    rw [isUFA_iff]
    intro w
    have hpath : ∀ (s t : Set Q) (x : List (Fin 4)),
        pathCount B s t x = if D.evalFrom s x = t then 1 else 0 := by
      intro s t x
      induction x generalizing s with
      | nil => rw [pathCount_nil]; rfl
      | cons a x ih =>
        rw [pathCount_cons]
        have hstep : ∀ u : Set Q, u ∈ B.step s a ↔ u = D.step s a := fun _ => Iff.rfl
        simp_rw [hstep, ih]
        rw [Finset.sum_eq_single (D.step s a)]
        · simp only [↓reduceIte, one_mul]; rfl
        · intro u _ hu; simp [hu]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [acceptingRunCount_eq_sum]
    have hstart : ∀ s : Set Q, s ∈ B.start ↔ s = D.start := fun _ => Iff.rfl
    simp_rw [hstart, hpath]
    rw [Finset.sum_eq_single D.start]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (D.evalFrom D.start w)]
      · split_ifs <;> simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro s _ hs; simp [hs]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hFNFA : IsFNFA B := hUFA.isFNFA
  exact ⟨Q, instQ, A, Set Q, inferInstance, B, hPNFA, hcard, hFNFA, hBacc, hlb B hFNFA hBacc⟩

end Papers.arxiv_2301_03708
