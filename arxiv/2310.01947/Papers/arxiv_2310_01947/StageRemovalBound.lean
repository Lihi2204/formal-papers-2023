module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2310_01947.DelayedPruning

/-!
# Sharp Per-Stage Removal Measure Bound

Sharp Lebesgue measure upper bound on the union of all level-$\ell(n)$ grid cubes intersecting
any $\delta(n)$-thickened level-$n$ hyperplane slice in the delayed-pruning construction on
$[0, 1]^d$, proved under standard Lean axioms.

## Main declarations

- `volume_stageRemoved_exact_le`: exact per-stage measure upper bound
  $\mu(\bigcup_{I \in \mathcal{R}_n} I) \le 3 t^{-d} N^{(n - \ell(n))(d + 1) / d}$.

## Source correspondence

`compiler.tex` (`arXiv:2310.01947v1`), Section `\label{cC(N)}`
(per-stage Lebesgue measure estimate on removed level-$\ell(n)$ subcubes intersecting thickened
hyperplanes from $\mathcal{L}_n$):
- `volume_stageRemoved_exact_le`: sharp uniform bound with explicit constant $3$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_01947

open Finset MeasureTheory Metric Set
open scoped ENNReal

/-! ### 1. Elementary Arithmetic and Power-Sum Helpers -/

private lemma pow_add_mul_le_succ_pow (x d : ℕ) :
    x ^ (d + 1) + (d + 1) * x ^ d ≤ (x + 1) ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmul : (x ^ (d + 1) + (d + 1) * x ^ d) * (x + 1) ≤ (x + 1) ^ (d + 1) * (x + 1) :=
      Nat.mul_le_mul_right (x + 1) ih
    have hexp : x ^ (d + 2) + (d + 2) * x ^ (d + 1) ≤
        (x ^ (d + 1) + (d + 1) * x ^ d) * (x + 1) := by
      calc x ^ (d + 2) + (d + 2) * x ^ (d + 1)
          ≤ x ^ (d + 2) + (d + 2) * x ^ (d + 1) + (d + 1) * x ^ d := Nat.le_add_right _ _
        _ = (x ^ (d + 1) + (d + 1) * x ^ d) * (x + 1) := by ring
    exact hexp.trans (hmul.trans_eq (pow_succ (x + 1) (d + 1)).symm)

private lemma mul_sum_Ico_pow_le (d Q : ℕ) :
    (d + 1) * ∑ q ∈ Finset.Ico 1 Q, q ^ d ≤ Q ^ (d + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · simp
    · rw [Finset.sum_Ico_succ_top hQ, Nat.mul_add]
      exact (Nat.add_le_add_right ih _).trans (pow_add_mul_le_succ_pow Q d)

private lemma two_mul_sum_Ico_sub_one_le {Q : ℕ} (hQ : 2 ≤ Q) :
    2 * (2 + ∑ q ∈ Finset.Ico 2 Q, (q - 1)) ≤ Q ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hQ
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : 2 ≤ 2 + k := by omega
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Finset.sum_Ico_succ_top hle]
    have hsub : 2 + k - 1 = k + 1 := by omega
    have hih := ih (by omega)
    rw [hsub]
    nlinarith

private lemma thirtyTwo_mul_four_pow_le {d K : ℕ} (hd : 2 ≤ d) (hK : 8 ^ (d + 1) ≤ K) :
    32 * 4 ^ d ≤ K ^ (d - 1) := by
  have hexp : 2 * d + 5 ≤ 3 * ((d + 1) * (d - 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have hsub : 2 + k - 1 = k + 1 := by omega
    rw [hsub]
    nlinarith
  calc 32 * 4 ^ d
      = 2 ^ 5 * (2 ^ 2) ^ d := by norm_num
    _ = 2 ^ (2 * d + 5) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ (3 * ((d + 1) * (d - 1))) := Nat.pow_le_pow_right (by omega) hexp
    _ = ((2 ^ 3) ^ (d + 1)) ^ (d - 1) := by rw [← pow_mul, ← pow_mul]
    _ = (8 ^ (d + 1)) ^ (d - 1) := by norm_num
    _ ≤ K ^ (d - 1) := Nat.pow_le_pow_left hK _

private lemma one_add_two_div_pow_le {K : ℕ} (hK : 0 < K) :
    ∀ k : ℕ, 4 * k ≤ K →
      (1 + 2 / (K : ℝ)) ^ k ≤ 1 + 4 * (k : ℝ) / (K : ℝ) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h4
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hprev := ih (by omega)
    have h4R : 4 * (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 4 * k ≤ K by omega)
    have hmul : (1 + 2 / (K : ℝ)) ^ (k + 1) ≤
        (1 + 4 * (k : ℝ) / (K : ℝ)) * (1 + 2 / (K : ℝ)) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right hprev (by positivity)
    have hrem : 8 * (k : ℝ) / ((K : ℝ) * (K : ℝ)) ≤ 2 / (K : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hKpos hKpos) hKpos]; nlinarith
    have hexp : (1 + 4 * (k : ℝ) / (K : ℝ)) * (1 + 2 / (K : ℝ)) =
        1 + (4 * (k : ℝ) + 2) / (K : ℝ) + 8 * (k : ℝ) / ((K : ℝ) * (K : ℝ)) := by
      field_simp [hKpos.ne']; ring
    have hgoal : 1 + (4 * (k : ℝ) + 2) / (K : ℝ) + 2 / (K : ℝ) =
        1 + 4 * ((k + 1 : ℕ) : ℝ) / (K : ℝ) := by
      push_cast; field_simp [hKpos.ne']; ring
    linarith

private lemma fourHundred_mul_le_eight_pow {d : ℕ} (hd : 2 ≤ d) :
    400 * (d - 1) ≤ 8 ^ (d + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hih := ih (by omega)
    have hpow : 8 ^ (2 + (k + 1) + 1) = 8 * 8 ^ (2 + k + 1) := by
      rw [show 2 + (k + 1) + 1 = (2 + k + 1) + 1 by omega, pow_succ, mul_comm]
    omega

private lemma add_two_pow_le_factor {d K : ℕ} (hd : 2 ≤ d) (hK : 8 ^ (d + 1) ≤ K) :
    ((K + 2 : ℕ) : ℝ) ^ (d - 1) ≤ (101 / 100 : ℝ) * (K : ℝ) ^ (d - 1) := by
  have h400 : 400 * (d - 1) ≤ K := (fourHundred_mul_le_eight_pow hd).trans hK
  have hKpos_nat : 0 < K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hKpos_nat
  have hstep := one_add_two_div_pow_le hKpos_nat (d - 1) (by omega)
  have hfrac : 4 * ((d - 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 100)]
    have h400R : (400 : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h400
    linarith
  have hsplit : ((K + 2 : ℕ) : ℝ) = (K : ℝ) * (1 + 2 / (K : ℝ)) := by
    push_cast; field_simp [hKpos.ne']
  rw [hsplit, mul_pow]
  calc (K : ℝ) ^ (d - 1) * (1 + 2 / (K : ℝ)) ^ (d - 1)
      ≤ (K : ℝ) ^ (d - 1) * (1 + 1 / 100) :=
        mul_le_mul_of_nonneg_left (hstep.trans (by linarith)) (pow_nonneg hKpos.le _)
    _ = (101 / 100 : ℝ) * (K : ℝ) ^ (d - 1) := by ring

private lemma linear_four_pow_le_five_mul_factorial {d : ℕ} (hd : 6 ≤ d) :
    (3 * d + 1) * 4 ^ d ≤ 5 * (d + 1) ^ 2 * d.factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    set n : ℕ := 6 + k
    have hn6 : 6 ≤ n := by omega
    have hih : (3 * n + 1) * 4 ^ n ≤ 5 * (n + 1) ^ 2 * n.factorial := ih hn6
    rw [show 6 + (k + 1) = n + 1 by omega]
    calc (3 * (n + 1) + 1) * 4 ^ (n + 1)
        = (4 * (3 * (n + 1) + 1)) * 4 ^ n := by rw [pow_succ]; ring
      _ ≤ (5 * (3 * n + 1)) * 4 ^ n := Nat.mul_le_mul_right _ (by omega)
      _ = 5 * ((3 * n + 1) * 4 ^ n) := by ring
      _ ≤ 5 * (5 * (n + 1) ^ 2 * n.factorial) := Nat.mul_le_mul_left 5 hih
      _ = (25 * (n + 1) ^ 2) * n.factorial := by ring
      _ ≤ (5 * (n + 2) ^ 2 * (n + 1)) * n.factorial := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 5 * (n + 1 + 1) ^ 2 * (n + 1).factorial := by rw [Nat.factorial_succ]; ring

private lemma final_const_bound {d t : ℕ} (hd : 2 ≤ d) (ht_fac : d.factorial < t ^ d) :
    (1 / 32 : ℝ) + (101 / 100 : ℝ) *
      ((3 * (d : ℝ) + 1) * (4 : ℝ) ^ d / (2 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d)) ≤ 3 := by
  have ht2 : 2 ≤ t := two_le_of_factorial_lt_pow ht_fac
  have hnat : (3 * d + 1) * 4 ^ d ≤ 5 * (d + 1) ^ 2 * t ^ d := by
    by_cases h6 : 6 ≤ d
    · exact (linear_four_pow_le_five_mul_factorial h6).trans (Nat.mul_le_mul_left _ ht_fac.le)
    · interval_cases d
      · have : 4 ≤ t ^ 2 := by nlinarith
        nlinarith
      · have : 8 ≤ t ^ 3 := (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_left ht2 3
        nlinarith
      · have ht3 : 3 ≤ t := by
          by_contra hlt
          have h1 : t ^ 4 ≤ 2 ^ 4 := Nat.pow_le_pow_left (by omega) 4
          have h2 : (4 : ℕ).factorial = 24 := by decide
          omega
        have : 81 ≤ t ^ 4 := (by norm_num : 81 = 3 ^ 4) ▸ Nat.pow_le_pow_left ht3 4
        nlinarith
      · have ht3 : 3 ≤ t := by
          by_contra hlt
          have h1 : t ^ 5 ≤ 2 ^ 5 := Nat.pow_le_pow_left (by omega) 5
          have h2 : (5 : ℕ).factorial = 120 := by decide
          omega
        have : 243 ≤ t ^ 5 := (by norm_num : 243 = 3 ^ 5) ▸ Nat.pow_le_pow_left ht3 5
        nlinarith
  have hden : 0 < 2 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d := by positivity
  have hreal : (3 * (d : ℝ) + 1) * (4 : ℝ) ^ d ≤
      5 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d := by exact_mod_cast hnat
  have hfrac : (3 * (d : ℝ) + 1) * (4 : ℝ) ^ d / (2 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d) ≤
      (5 / 2 : ℝ) := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]; linarith
  linarith

/-! ### 2. Ball-Hit Counting and Singleton-Rational Subcube Bound -/

private lemma card_gridCube_inter_closedBall_le {d t M m : ℕ} (ht : 0 < t) (hM : 0 < M)
    (r : Fin d → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ gridSide d t M m) :
    ((by
        classical
        exact Finset.univ.filter fun idx' : Fin d → Fin (gridCount d t M m) ↦
          (gridCube t M m idx' ∩ Metric.closedBall r δ).Nonempty :
          Finset (Fin d → Fin (gridCount d t M m)))).card ≤ 4 ^ d := by
  classical
  set G : ℕ := gridCount d t M m
  have hGR : (0 : ℝ) < G := Nat.cast_pos.2 (gridCount_pos ht hM m)
  let k : Fin d → ℤ := fun i ↦ ⌊r i * (G : ℝ)⌋
  let B : Finset (Fin d → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (k i - 2) (k i + 1)
  let F : Finset (Fin d → Fin G) := Finset.univ.filter fun idx' ↦
    (gridCube t M m idx' ∩ Metric.closedBall r δ).Nonempty
  have hmaps : ∀ idx' ∈ F, (fun i ↦ ((idx' i : ℕ) : ℤ)) ∈ B := by
    intro idx' hidx'
    obtain ⟨x, hx_cube, hx_ball⟩ := (Finset.mem_filter.1 hidx').2
    rw [Fintype.mem_piFinset]
    intro i
    have hxi := mem_gridCube_iff.1 hx_cube i
    have hside : gridSide d t M m = (G : ℝ)⁻¹ := gridSide_def d t M m
    have hlow : ((idx' i : ℕ) : ℝ) ≤ x i * (G : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hxi.1 hGR.le
      rwa [hside, mul_assoc, inv_mul_cancel₀ hGR.ne', mul_one] at h1
    have hhigh : x i * (G : ℝ) ≤ ((idx' i : ℕ) : ℝ) + 1 := by
      have h1 := mul_le_mul_of_nonneg_right hxi.2 hGR.le
      rw [hside, mul_assoc, inv_mul_cancel₀ hGR.ne', mul_one] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hdist_i : |x i - r i| ≤ (G : ℝ)⁻¹ := by
      have hd1 : dist (x i) (r i) ≤ δ := (dist_pi_le_iff hδ0).1 (mem_closedBall.1 hx_ball) i
      rw [Real.dist_eq] at hd1; exact hd1.trans (hδ.trans_eq hside)
    have habs : |x i * (G : ℝ) - r i * (G : ℝ)| ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right hdist_i hGR.le
      rwa [inv_mul_cancel₀ hGR.ne', ← abs_of_pos hGR, ← abs_mul, sub_mul] at hmul
    have hfl1 := Int.floor_le (r i * (G : ℝ))
    have hfl2 := Int.lt_floor_add_one (r i * (G : ℝ))
    have hZ1 : k i - 2 ≤ ((idx' i : ℕ) : ℤ) := Int.cast_le (R := ℝ) |>.1 (by
      push_cast; linarith [(abs_le.1 habs).1])
    have hZ2 : ((idx' i : ℕ) : ℤ) ≤ k i + 1 := by
      have hlt : ((idx' i : ℕ) : ℤ) < k i + 2 := Int.cast_lt (R := ℝ) |>.1 (by
        push_cast; linarith [(abs_le.1 habs).2])
      omega
    exact Finset.mem_Icc.2 ⟨hZ1, hZ2⟩
  have hinj : Set.InjOn (fun (idx' : Fin d → Fin G) (i : Fin d) ↦ ((idx' i : ℕ) : ℤ))
      (F : Set (Fin d → Fin G)) := fun _ _ _ _ hab ↦
    funext fun i ↦ Fin.ext (Int.ofNat.inj (congrFun hab i))
  have hBcard : B.card = 4 ^ d := by
    rw [Fintype.card_piFinset]
    have hcoord : ∀ i : Fin d, (Finset.Icc (k i - 2) (k i + 1)).card = 4 := fun i ↦ by
      rw [Int.card_Icc]; omega
    simp [hcoord]
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq hBcard

private lemma thickenedHyperplane_subset_closedBall_of_subsingleton {d t M n : ℕ}
    {idx₀ : Fin d → Fin (gridCount d t M n)} {δ : ℝ}
    (hsub : (cubeRationals t M n idx₀).Subsingleton)
    {x : Fin d → ℝ} (hx : x ∈ thickenedHyperplane t M n idx₀ δ) :
    ∃ r ∈ cubeRationals t M n idx₀, x ∈ Metric.closedBall r δ := by
  obtain ⟨_, a, ha_hyp, hdist⟩ := mem_thickenedHyperplane_iff.1 hx
  have ha_span : a ∈ cubeAffineSpan t M n idx₀ :=
    cubeHyperplaneSet_subset_cubeAffineSpan t M n idx₀ ha_hyp
  rcases (cubeRationals t M n idx₀).eq_empty_or_nonempty with hEmpty | ⟨r, hr⟩
  · have hle : cubeAffineSpan t M n idx₀ ≤ ⊥ := by
      rw [cubeAffineSpan_def, hEmpty]; exact affineSpan_le.2 (Set.empty_subset _)
    have hbot : a ∈ ((⊥ : AffineSubspace ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)) := hle ha_span
    rw [AffineSubspace.bot_coe] at hbot
    exact hbot.elim
  · have heq : cubeRationals t M n idx₀ = {r} := hsub.eq_singleton_of_mem hr
    rw [cubeAffineSpan_def, heq] at ha_span
    have har : a = r := by simpa [AffineSubspace.mem_affineSpan_singleton] using ha_span
    exact ⟨r, hr, mem_closedBall.2 (har ▸ hdist)⟩

private lemma ratPoint_natCoords_of_mem_cubeRationals {d t M n : ℕ} (ht : 0 < t) (hM : 0 < M)
    {idx₀ : Fin d → Fin (gridCount d t M n)} {r : Fin d → ℝ}
    (hr : r ∈ cubeRationals t M n idx₀) :
    ∃ (p : Fin d → ℕ) (q : ℕ), 1 ≤ q ∧ q < (M ^ d) ^ n ∧ (∀ i, p i ≤ q) ∧
      r = ratPoint (fun i ↦ (p i : ℤ)) q := by
  obtain ⟨hr_cube, p, q, hq1, hq2, rfl⟩ := mem_cubeRationals_iff.1 hr
  have hunit := gridCube_subset_unitCube ht hM idx₀ hr_cube
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq1
  have hp_bounds : ∀ i : Fin d, 0 ≤ p i ∧ p i ≤ (q : ℤ) := fun i ↦ by
    have h0' : (0 : ℝ) ≤ (p i : ℝ) := by
      have := mul_nonneg (hunit.1 i) hqR.le
      rwa [ratPoint_apply, div_mul_cancel₀ _ hqR.ne'] at this
    have h1' : (p i : ℝ) ≤ (q : ℝ) := by
      have := mul_le_mul_of_nonneg_right (hunit.2 i) hqR.le
      rwa [ratPoint_apply, Pi.one_apply, div_mul_cancel₀ _ hqR.ne', one_mul] at this
    exact ⟨by exact_mod_cast h0', by exact_mod_cast h1'⟩
  refine ⟨fun i ↦ (p i).toNat, q, hq1, hq2, fun i ↦ Int.toNat_le.2 (hp_bounds i).2, ?_⟩
  ext i; simp only [ratPoint_apply, Int.toNat_of_nonneg (hp_bounds i).1]

private lemma card_singletonHit_one_le {t M n m : ℕ} (ht : 0 < t) (hM : 2 ≤ M)
    (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ gridSide 1 t M m) :
    ((by
        classical
        exact Finset.univ.filter fun idx' : Fin 1 → Fin (gridCount 1 t M m) ↦
          ∃ idx₀ : Fin 1 → Fin (gridCount 1 t M n),
            (cubeRationals t M n idx₀).Subsingleton ∧
            (gridCube t M m idx' ∩ thickenedHyperplane t M n idx₀ δ).Nonempty :
          Finset (Fin 1 → Fin (gridCount 1 t M m)))).card ≤ 2 * ((M ^ 1) ^ n) ^ 2 := by
  classical
  set Q : ℕ := (M ^ 1) ^ n
  have hM1 : 0 < M := by omega
  have hQ2 : 2 ≤ Q :=
    hM.trans ((pow_one M).symm.le.trans (Nat.le_self_pow (by omega) _))
  let R : Finset (Fin 1 → ℝ) :=
    {(0 : Fin 1 → ℝ), (1 : Fin 1 → ℝ)} ∪
      (Finset.Ico 2 Q).biUnion fun q ↦
        (Finset.Ico 1 q).image fun a : ℕ ↦ ratPoint (fun _ : Fin 1 ↦ (a : ℤ)) q
  let hit : (Fin 1 → ℝ) → Finset (Fin 1 → Fin (gridCount 1 t M m)) := fun r ↦
    Finset.univ.filter fun idx' ↦ (gridCube t M m idx' ∩ Metric.closedBall r δ).Nonempty
  let F₁ : Finset (Fin 1 → Fin (gridCount 1 t M m)) :=
    Finset.univ.filter fun idx' ↦ ∃ idx₀ : Fin 1 → Fin (gridCount 1 t M n),
      (cubeRationals t M n idx₀).Subsingleton ∧
        (gridCube t M m idx' ∩ thickenedHyperplane t M n idx₀ δ).Nonempty
  change F₁.card ≤ 2 * Q ^ 2
  have hsub : F₁ ⊆ R.biUnion hit := by
    intro idx' hidx'
    obtain ⟨idx₀, hss, x, hx_cube, hx_th⟩ := (Finset.mem_filter.1 hidx').2
    obtain ⟨r, hr_rat, hx_ball⟩ := thickenedHyperplane_subset_closedBall_of_subsingleton hss hx_th
    obtain ⟨p, q, hq1, hq2, hp_le, rfl⟩ := ratPoint_natCoords_of_mem_cubeRationals ht hM1 hr_rat
    have hr_mem : ratPoint (fun i : Fin 1 ↦ (p i : ℤ)) q ∈ R := by
      have hp0 : p 0 ≤ q := hp_le 0
      by_cases h0 : p 0 = 0
      · apply Finset.mem_union_left
        rw [show ratPoint (fun i : Fin 1 ↦ (p i : ℤ)) q = 0 by
          ext i; fin_cases i; simp [ratPoint_apply, h0]]; simp
      · by_cases hq : p 0 = q
        · apply Finset.mem_union_left
          have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          rw [show ratPoint (fun i : Fin 1 ↦ (p i : ℤ)) q = 1 by
            ext i; fin_cases i; simp [ratPoint_apply, hq, div_self hqR]]; simp
        · apply Finset.mem_union_right
          refine Finset.mem_biUnion.2 ⟨q, Finset.mem_Ico.2 ⟨by omega, hq2⟩,
            Finset.mem_image.2 ⟨p 0, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩⟩
          ext i; fin_cases i; rfl
    exact Finset.mem_biUnion.2 ⟨_, hr_mem,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx_cube, hx_ball⟩⟩
  have hRcard : R.card ≤ 2 + ∑ q ∈ Finset.Ico 2 Q, (q - 1) := by
    calc R.card
        ≤ ({(0 : Fin 1 → ℝ), (1 : Fin 1 → ℝ)} : Finset (Fin 1 → ℝ)).card +
            ((Finset.Ico 2 Q).biUnion fun q ↦
              (Finset.Ico 1 q).image fun a : ℕ ↦ ratPoint (fun _ : Fin 1 ↦ (a : ℤ)) q).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + ∑ q ∈ Finset.Ico 2 Q,
            ((Finset.Ico 1 q).image fun a : ℕ ↦ ratPoint (fun _ : Fin 1 ↦ (a : ℤ)) q).card := by
          gcongr; exacts [Finset.card_le_two, Finset.card_biUnion_le]
      _ ≤ 2 + ∑ q ∈ Finset.Ico 2 Q, (Finset.Ico 1 q).card := by
          gcongr with q _; exact Finset.card_image_le
      _ = 2 + ∑ q ∈ Finset.Ico 2 Q, (q - 1) := by
          congr 1; exact Finset.sum_congr rfl fun q _ ↦ by rw [Nat.card_Ico]
  have hF₁ : F₁.card ≤ 4 * R.card := by
    calc F₁.card
        ≤ (R.biUnion hit).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ R, (hit r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ R, 4 ^ 1 := Finset.sum_le_sum fun r _ ↦
            card_gridCube_inter_closedBall_le ht hM1 r hδ0 hδ
      _ = 4 * R.card := by simp [mul_comm]
  have h2R : 2 * R.card ≤ Q ^ 2 :=
    (Nat.mul_le_mul_left 2 hRcard).trans (two_mul_sum_Ico_sub_one_le hQ2)
  omega

private lemma card_singletonHit_le {d t M n m : ℕ} (ht : 0 < t) (hM : 0 < M)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ gridSide d t M m) :
    ((by
        classical
        exact Finset.univ.filter fun idx' : Fin d → Fin (gridCount d t M m) ↦
          ∃ idx₀ : Fin d → Fin (gridCount d t M n),
            (cubeRationals t M n idx₀).Subsingleton ∧
            (gridCube t M m idx' ∩ thickenedHyperplane t M n idx₀ δ).Nonempty :
          Finset (Fin d → Fin (gridCount d t M m)))).card ≤ 4 ^ d * ((M ^ d) ^ n) ^ (d + 1) := by
  classical
  set Q : ℕ := (M ^ d) ^ n
  let R : Finset (Fin d → ℝ) :=
    (Finset.Ico 1 Q).biUnion fun q ↦
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (q + 1)).image
        fun p ↦ ratPoint (fun i ↦ (p i : ℤ)) q
  let hit : (Fin d → ℝ) → Finset (Fin d → Fin (gridCount d t M m)) := fun r ↦
    Finset.univ.filter fun idx' ↦ (gridCube t M m idx' ∩ Metric.closedBall r δ).Nonempty
  let F₁ : Finset (Fin d → Fin (gridCount d t M m)) :=
    Finset.univ.filter fun idx' ↦ ∃ idx₀ : Fin d → Fin (gridCount d t M n),
      (cubeRationals t M n idx₀).Subsingleton ∧
        (gridCube t M m idx' ∩ thickenedHyperplane t M n idx₀ δ).Nonempty
  change F₁.card ≤ 4 ^ d * Q ^ (d + 1)
  have hsub : F₁ ⊆ R.biUnion hit := by
    intro idx' hidx'
    obtain ⟨idx₀, hss, x, hx_cube, hx_th⟩ := (Finset.mem_filter.1 hidx').2
    obtain ⟨r, hr_rat, hx_ball⟩ := thickenedHyperplane_subset_closedBall_of_subsingleton hss hx_th
    obtain ⟨p, q, hq1, hq2, hp_le, rfl⟩ := ratPoint_natCoords_of_mem_cubeRationals ht hM hr_rat
    refine Finset.mem_biUnion.2 ⟨_, Finset.mem_biUnion.2 ⟨q, Finset.mem_Ico.2 ⟨hq1, hq2⟩,
      Finset.mem_image.2 ⟨p, Fintype.mem_piFinset.2 fun i ↦
        Finset.mem_range.2 (Nat.lt_succ_of_le (hp_le i)), rfl⟩⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx_cube, hx_ball⟩⟩
  have hRcard : R.card ≤ Q ^ (d + 1) := by
    calc R.card
        ≤ ∑ q ∈ Finset.Ico 1 Q,
            ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (q + 1)).image
              fun p ↦ ratPoint (fun i ↦ (p i : ℤ)) q).card := Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Finset.Ico 1 Q,
            (Fintype.piFinset fun _ : Fin d ↦ Finset.range (q + 1)).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ q ∈ Finset.Ico 1 Q, (q + 1) ^ d :=
          Finset.sum_congr rfl fun q _ ↦ by rw [Fintype.card_piFinset]; simp
      _ ≤ ∑ _q ∈ Finset.Ico 1 Q, Q ^ d :=
          Finset.sum_le_sum fun q hq ↦ Nat.pow_le_pow_left (Finset.mem_Ico.1 hq).2 d
      _ = (Q - 1) * Q ^ d := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      _ ≤ Q * Q ^ d := Nat.mul_le_mul_right _ (Nat.sub_le Q 1)
      _ = Q ^ (d + 1) := by rw [pow_succ, mul_comm]
  calc F₁.card
      ≤ (R.biUnion hit).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ R, (hit r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ R, 4 ^ d := Finset.sum_le_sum fun r _ ↦
          card_gridCube_inter_closedBall_le ht hM r hδ0 hδ
    _ = 4 ^ d * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 4 ^ d * Q ^ (d + 1) := Nat.mul_le_mul_left _ hRcard

/-! ### 3. Collar Hyperplane Subcube Bound (Sub-lemma B1) -/

private lemma abs_coord_sub_target_le_collar {d t M m : ℕ}
    (hs : 0 < gridSide d t M m) {v : Fin d → ℝ} {i₀ : Fin d}
    (hv_pos : 0 < |v i₀|) (hmax : ∀ i : Fin d, |v i| ≤ |v i₀|) {c δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ gridSide d t M m) (idx' : Fin d → Fin (gridCount d t M m))
    {x a : Fin d → ℝ} (hx : x ∈ gridCube t M m idx') (ha : ∑ i, v i * a i = c)
    (hxa : dist x a ≤ δ) :
    |((idx' i₀ : ℕ) : ℝ) -
        ((c - ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i) /
          (v i₀ * gridSide d t M m) - 1 / 2)| ≤ 3 * (d : ℝ) / 2 := by
  let s : ℝ := gridSide d t M m
  have hxc : dist x (gridCenter t M m idx') ≤ s / 2 := by
    rwa [← Metric.mem_closedBall, ← gridCube_eq_closedBall]
  have hy_diff : ∀ i : Fin d, |gridCenter t M m idx' i - a i| ≤ (3 / 2 : ℝ) * s := fun i ↦ by
    have h1 : |gridCenter t M m idx' i - x i| ≤ s / 2 := by
      rw [← Real.dist_eq, dist_comm]
      exact (dist_le_pi_dist x (gridCenter t M m idx') i).trans hxc
    have h2 : |x i - a i| ≤ δ := by
      rw [← Real.dist_eq]; exact (dist_pi_le_iff hδ0).1 hxa i
    calc |gridCenter t M m idx' i - a i|
        = |(gridCenter t M m idx' i - x i) + (x i - a i)| := by ring_nf
      _ ≤ |gridCenter t M m idx' i - x i| + |x i - a i| := abs_add_le _ _
      _ ≤ s / 2 + s := add_le_add h1 (h2.trans hδ)
      _ = (3 / 2 : ℝ) * s := by ring
  have hsum_bound : |∑ i : Fin d, v i * gridCenter t M m idx' i - c| ≤
      (3 * (d : ℝ) / 2) * (|v i₀| * s) := by
    have hdiff : ∑ i : Fin d, v i * gridCenter t M m idx' i - c =
        ∑ i : Fin d, v i * (gridCenter t M m idx' i - a i) := by
      rw [← ha, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    calc |∑ i : Fin d, v i * (gridCenter t M m idx' i - a i)|
        ≤ ∑ i : Fin d, |v i * (gridCenter t M m idx' i - a i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |v i| * |gridCenter t M m idx' i - a i| :=
            Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ _i : Fin d, |v i₀| * ((3 / 2 : ℝ) * s) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul (hmax i) (hy_diff i) (abs_nonneg _) hv_pos.le
      _ = (3 * (d : ℝ) / 2) * (|v i₀| * s) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hmul_eq : (v i₀ * s) * (((idx' i₀ : ℕ) : ℝ) -
      ((c - ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i) /
        (v i₀ * s) - 1 / 2)) =
      ∑ i : Fin d, v i * gridCenter t M m idx' i - c := by
    have hvs : v i₀ * s ≠ 0 := mul_ne_zero (abs_pos.1 hv_pos) hs.ne'
    have hsplit : ∑ i : Fin d, v i * gridCenter t M m idx' i =
        v i₀ * gridCenter t M m idx' i₀ +
          ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ v i * gridCenter t M m idx' i)
        (Finset.mem_univ i₀)).symm
    rw [hsplit, gridCenter_apply, mul_sub, mul_sub, mul_div_cancel₀ _ hvs]
    change v i₀ * s * ((idx' i₀ : ℕ) : ℝ) -
        ((c - ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i) -
          v i₀ * s * (1 / 2)) =
      v i₀ * ((((idx' i₀ : ℕ) : ℝ) + 1 / 2) * s) +
        ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i - c
    ring
  have habs_vs : |v i₀ * s| = |v i₀| * s := by rw [abs_mul, abs_of_pos hs]
  have hprod_bound : |((idx' i₀ : ℕ) : ℝ) -
      ((c - ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i) /
        (v i₀ * s) - 1 / 2)| * (|v i₀| * s) ≤ (3 * (d : ℝ) / 2) * (|v i₀| * s) := by
    rw [mul_comm _ (|v i₀| * s), ← habs_vs, ← abs_mul, hmul_eq, habs_vs]
    exact hsum_bound
  exact le_of_mul_le_mul_right hprod_bound (mul_pos hv_pos hs)

private lemma coord_collar_bounds_of_inter_nonempty {d t M n m : ℕ}
    (ht : 0 < t) (hM : 0 < M) (hnm : n ≤ m)
    {idx₀ : Fin d → Fin (gridCount d t M n)} {idx' : Fin d → Fin (gridCount d t M m)}
    (hne : (gridCube t M m idx' ∩ gridCube t M n idx₀).Nonempty) (r : Fin d) :
    (idx₀ r : ℕ) * M ^ ((m - n) * (d + 1)) ≤ (idx' r : ℕ) + 1 ∧
      (idx' r : ℕ) ≤ ((idx₀ r : ℕ) + 1) * M ^ ((m - n) * (d + 1)) := by
  set K : ℕ := M ^ ((m - n) * (d + 1))
  obtain ⟨x, hx', hx₀⟩ := hne
  have hsm : 0 < gridSide d t M m := gridSide_pos ht hM m
  have hsn : gridSide d t M n = (K : ℝ) * gridSide d t M m := by
    simpa [K] using gridSide_eq_mul_of_le (d := d) (t := t) hM hnm
  have h1 := mem_gridCube_iff.1 hx' r
  have h2 := mem_gridCube_iff.1 hx₀ r
  rw [hsn] at h2
  have hlowR : (((idx₀ r : ℕ) * K : ℕ) : ℝ) * gridSide d t M m ≤
      (((idx' r : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M m :=
    (by push_cast; ring : (((idx₀ r : ℕ) * K : ℕ) : ℝ) * gridSide d t M m =
      ((idx₀ r : ℕ) : ℝ) * ((K : ℝ) * gridSide d t M m)).trans_le (h2.1.trans h1.2)
  have hhighR : ((idx' r : ℕ) : ℝ) * gridSide d t M m ≤
      ((((idx₀ r : ℕ) + 1) * K : ℕ) : ℝ) * gridSide d t M m :=
    (h1.1.trans h2.2).trans_eq (by push_cast; ring)
  exact ⟨Nat.cast_le.1 (le_of_mul_le_mul_right hlowR hsm),
    Nat.cast_le.1 (le_of_mul_le_mul_right hhighR hsm)⟩

private lemma card_collar_inter_thickenedAffine_le {d t M n m : ℕ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 0 < M) (hnm : n ≤ m)
    (idx₀ : Fin d → Fin (gridCount d t M n))
    {H : AffineSubspace ℝ (Fin d → ℝ)} (hH : H ≠ ⊤)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ gridSide d t M m) :
    ((by
        classical
        exact Finset.univ.filter fun idx' : Fin d → Fin (gridCount d t M m) ↦
          (gridCube t M m idx' ∩ gridCube t M n idx₀).Nonempty ∧
            ∃ x ∈ gridCube t M m idx', ∃ a ∈ H, dist x a ≤ δ :
          Finset (Fin d → Fin (gridCount d t M m)))).card ≤
      (3 * d + 1) * (M ^ ((m - n) * (d + 1)) + 2) ^ (d - 1) := by
  classical
  set K : ℕ := M ^ ((m - n) * (d + 1))
  have hs : 0 < gridSide d t M m := gridSide_pos ht hM m
  obtain ⟨v, c, hv, hH_eq⟩ := exists_linear_eq_of_affineSubspace_ne_top hd hH
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin d)) (fun i ↦ |v i|) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hv_i₀_pos : 0 < |v i₀| := by
    obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin d, v i₁ ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    exact lt_of_lt_of_le (abs_pos.2 hi₁) (hi₀_max i₁ (Finset.mem_univ _))
  let F : Finset (Fin d → Fin (gridCount d t M m)) :=
    Finset.univ.filter fun idx' ↦
      (gridCube t M m idx' ∩ gridCube t M n idx₀).Nonempty ∧
        ∃ x ∈ gridCube t M m idx', ∃ a ∈ H, dist x a ≤ δ
  change F.card ≤ (3 * d + 1) * (K + 2) ^ (d - 1)
  let target : (Fin d → Fin (gridCount d t M m)) → ℝ := fun p ↦
    (c - ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m p i) /
      (v i₀ * gridSide d t M m) - 1 / 2
  let proj : (Fin d → Fin (gridCount d t M m)) → (Fin d → Fin (gridCount d t M m)) :=
    fun idx' ↦ Function.update idx' i₀ ⟨0, gridCount_pos ht hM m⟩
  let coordFilt : Fin d → Finset (Fin (gridCount d t M m)) := fun r ↦
    if r = i₀ then {⟨0, gridCount_pos ht hM m⟩}
    else Finset.univ.filter fun a : Fin (gridCount d t M m) ↦
      (idx₀ r : ℕ) * K ≤ (a : ℕ) + 1 ∧ (a : ℕ) ≤ ((idx₀ r : ℕ) + 1) * K
  let P : Finset (Fin d → Fin (gridCount d t M m)) := Fintype.piFinset coordFilt
  have hmaps : (F : Set (Fin d → Fin (gridCount d t M m))).MapsTo proj P := by
    intro idx' hidx'
    have hne := (Finset.mem_filter.1 hidx').2.1
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro r
    by_cases hr : r = i₀
    · subst hr; simp [proj, coordFilt]
    · simp only [proj, coordFilt, hr, ↓reduceIte, Function.update_of_ne hr,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact coord_collar_bounds_of_inter_nonempty ht hM hnm hne r
  have hfiber : ∀ p ∈ P, (F.filter fun idx' ↦ proj idx' = p).card ≤ 3 * d + 1 := by
    intro p _
    let Fp := F.filter fun idx' ↦ proj idx' = p
    let S : Finset ℕ := Fp.image fun idx' ↦ (idx' i₀ : ℕ)
    have hinj : Set.InjOn (fun idx' : Fin d → Fin (gridCount d t M m) ↦ (idx' i₀ : ℕ))
        (Fp : Set (Fin d → Fin (gridCount d t M m))) := by
      intro a ha b hb hab
      funext r
      by_cases hr : r = i₀
      · subst hr; exact Fin.ext hab
      · rw [← Function.update_of_ne hr _ a, ← Function.update_of_ne hr _ b]
        exact congrFun ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm) r
    have hS_bound : ∀ k ∈ S, |(k : ℝ) - target p| ≤ 3 * (d : ℝ) / 2 := by
      intro k hk
      obtain ⟨idx', hidx', rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨_, x, hx, a, ha, hxa⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hidx').1).2
      have hproj : proj idx' = p := (Finset.mem_filter.1 hidx').2
      have ht_eq : target idx' = target p := by
        dsimp only [target]; congr 3
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hip : idx' i = p i := by simpa [proj, hne_i] using congrFun hproj i
        simp only [gridCenter_apply, hip]
      rw [← ht_eq]
      exact abs_coord_sub_target_le_collar hs hv_i₀_pos
        (fun i ↦ hi₀_max i (Finset.mem_univ _)) hδ0 hδ idx' hx (hH_eq a ha) hxa
    have hS_card : S.card ≤ 3 * d + 1 := by
      rcases S.eq_empty_or_nonempty with hEmpty | hS_ne
      · simp [hEmpty]
      · let k₀ := S.min' hS_ne
        have hS_sub : S ⊆ Finset.Icc k₀ (k₀ + 3 * d) := fun k hk ↦ by
          have hreal : (k : ℝ) ≤ ((k₀ + 3 * d : ℕ) : ℝ) := by
            push_cast
            linarith [(abs_le.1 (hS_bound k hk)).2,
              (abs_le.1 (hS_bound k₀ (Finset.min'_mem S hS_ne))).1]
          exact Finset.mem_Icc.2 ⟨Finset.min'_le S k hk, Nat.cast_le.1 hreal⟩
        exact (Finset.card_le_card hS_sub).trans (by rw [Nat.card_Icc]; omega)
    exact (Finset.card_image_of_injOn hinj).symm.trans_le hS_card
  have hcoord_le : ∀ r ≠ i₀, (coordFilt r).card ≤ K + 2 := fun r hr ↦ by
    simp only [coordFilt, hr, ↓reduceIte]
    let Cr : Finset (Fin (gridCount d t M m)) := Finset.univ.filter fun a ↦
      (idx₀ r : ℕ) * K ≤ (a : ℕ) + 1 ∧ (a : ℕ) ≤ ((idx₀ r : ℕ) + 1) * K
    change Cr.card ≤ K + 2
    have hmaps_r : ∀ a ∈ Cr, (a : ℕ) + 1 ∈
        Finset.Icc ((idx₀ r : ℕ) * K) (((idx₀ r : ℕ) + 1) * K + 1) := fun a ha ↦ by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
      exact Finset.mem_Icc.2 ⟨h1, Nat.succ_le_succ h2⟩
    have hinj_r : Set.InjOn (fun a : Fin (gridCount d t M m) ↦ (a : ℕ) + 1)
        (Cr : Set (Fin (gridCount d t M m))) := fun _ _ _ _ hab ↦ Fin.ext (Nat.succ.inj hab)
    refine (Finset.card_le_card_of_injOn _ hmaps_r hinj_r).trans ?_
    rw [Nat.card_Icc, Nat.add_one_mul]
    omega
  have hP_card : P.card ≤ (K + 2) ^ (d - 1) := by
    calc P.card
        = ∏ r : Fin d, (coordFilt r).card := Fintype.card_piFinset coordFilt
      _ = (coordFilt i₀).card * ∏ r ∈ Finset.univ.erase i₀, (coordFilt r).card :=
            (Finset.mul_prod_erase Finset.univ (fun r ↦ (coordFilt r).card)
              (Finset.mem_univ i₀)).symm
      _ ≤ 1 * ∏ _r ∈ Finset.univ.erase i₀, (K + 2) :=
            Nat.mul_le_mul (by simp [coordFilt])
              (Finset.prod_le_prod fun r hr ↦ hcoord_le r (Finset.ne_of_mem_erase hr))
      _ = (K + 2) ^ (d - 1) := by
            rw [one_mul, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_fin]
  calc F.card = ∑ p ∈ P, (F.filter fun idx' ↦ proj idx' = p).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _p ∈ P, (3 * d + 1) := Finset.sum_le_sum hfiber
    _ = (3 * d + 1) * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ (3 * d + 1) * (K + 2) ^ (d - 1) := Nat.mul_le_mul_left _ hP_card

/-! ### 4. Counting Level-`n` Cubes with Multiple Rational Points (Sub-lemma B2) -/

private def coordPairSet (G q₁ q₂ : ℕ) : Finset (Fin G × Fin (q₁ + 1) × Fin (q₂ + 1)) :=
  Finset.univ.filter fun p ↦
    (p.1 : ℕ) * q₁ ≤ (p.2.1 : ℕ) * G ∧ (p.2.1 : ℕ) * G ≤ ((p.1 : ℕ) + 1) * q₁ ∧
    (p.1 : ℕ) * q₂ ≤ (p.2.2 : ℕ) * G ∧ (p.2.2 : ℕ) * G ≤ ((p.1 : ℕ) + 1) * q₂

private lemma abs_cross_mul_le_of_mem_coordPairSet {G q₁ q₂ : ℕ}
    {p : Fin G × Fin (q₁ + 1) × Fin (q₂ + 1)} (hp : p ∈ coordPairSet G q₁ q₂) :
    |(q₂ : ℤ) * (p.2.1 : ℕ) - (q₁ : ℤ) * (p.2.2 : ℕ)| * (G : ℤ) ≤ (q₁ * q₂ : ℤ) := by
  obtain ⟨h1l, h1r, h2l, h2r⟩ := (Finset.mem_filter.1 hp).2
  have h1l' : ((p.1 : ℕ) * q₁ * q₂ : ℤ) ≤ ((p.2.1 : ℕ) * G * q₂ : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right q₂ h1l
  have h1r' : ((p.2.1 : ℕ) * G * q₂ : ℤ) ≤ ((((p.1 : ℕ) + 1) * q₁ * q₂ : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right q₂ h1r
  have h2l' : ((p.1 : ℕ) * q₂ * q₁ : ℤ) ≤ ((p.2.2 : ℕ) * G * q₁ : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right q₁ h2l
  have h2r' : ((p.2.2 : ℕ) * G * q₁ : ℤ) ≤ ((((p.1 : ℕ) + 1) * q₂ * q₁ : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right q₁ h2r
  push_cast at h1l' h1r' h2l' h2r'
  have habs : |((q₂ : ℤ) * (p.2.1 : ℕ) - (q₁ : ℤ) * (p.2.2 : ℕ)) * (G : ℤ)| ≤ (q₁ * q₂ : ℤ) := by
    rw [abs_le]; constructor <;> nlinarith
  have hGabs : |(G : ℤ)| = (G : ℤ) := abs_of_nonneg (Nat.cast_nonneg G)
  rwa [abs_mul, hGabs] at habs

private lemma gcd_mul_le_of_mem_coordPairSet_ne {G q₁ q₂ : ℕ}
    {p : Fin G × Fin (q₁ + 1) × Fin (q₂ + 1)} (hp : p ∈ coordPairSet G q₁ q₂)
    (hne : q₂ * (p.2.1 : ℕ) ≠ q₁ * (p.2.2 : ℕ)) :
    Nat.gcd q₁ q₂ * G ≤ q₁ * q₂ := by
  set g : ℕ := Nat.gcd q₁ q₂
  have hdvd : (g : ℤ) ∣ ((q₂ : ℤ) * (p.2.1 : ℕ) - (q₁ : ℤ) * (p.2.2 : ℕ)) :=
    dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right q₁ q₂)) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left q₁ q₂)) _)
  have hneZ : (q₂ : ℤ) * (p.2.1 : ℕ) - (q₁ : ℤ) * (p.2.2 : ℕ) ≠ 0 := fun h0 ↦
    hne (by exact_mod_cast sub_eq_zero.1 h0)
  have hg_le : (g : ℤ) ≤ |(q₂ : ℤ) * (p.2.1 : ℕ) - (q₁ : ℤ) * (p.2.2 : ℕ)| :=
    Int.le_of_dvd (abs_pos.2 hneZ) ((dvd_abs _ _).2 hdvd)
  have hmul : (g : ℤ) * (G : ℤ) ≤ (q₁ * q₂ : ℤ) :=
    (mul_le_mul_of_nonneg_right hg_le (Nat.cast_nonneg G)).trans
      (abs_cross_mul_le_of_mem_coordPairSet hp)
  exact_mod_cast hmul

private lemma card_coordPairSet_eq_le {G q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) :
    ((coordPairSet G q₁ q₂).filter fun p ↦ q₂ * (p.2.1 : ℕ) = q₁ * (p.2.2 : ℕ)).card ≤
      2 * Nat.gcd q₁ q₂ := by
  set g : ℕ := Nat.gcd q₁ q₂
  set q₁' : ℕ := q₁ / g
  set q₂' : ℕ := q₂ / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₂ hq₁
  have hq₁_eq : q₁ = g * q₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ q₂)).symm
  have hq₂_eq : q₂ = g * q₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ q₂)).symm
  have hq₁'_pos : 0 < q₁' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq₁_eq; omega
  have hcop : Nat.Coprime q₁' q₂' := Nat.coprime_div_gcd_div_gcd hg_pos
  let S := (coordPairSet G q₁ q₂).filter fun p ↦ q₂ * (p.2.1 : ℕ) = q₁ * (p.2.2 : ℕ)
  let φ : Fin G × Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ := fun p ↦
    let m := (p.2.1 : ℕ) / q₁'
    if m = 0 then 0 else if m = g then 1
    else if (p.1 : ℕ) = m * G / g then 2 * m else 2 * m + 1
  have hstruct : ∀ p ∈ S,
      let m := (p.2.1 : ℕ) / q₁'
      (p.2.1 : ℕ) = m * q₁' ∧ (p.2.2 : ℕ) = m * q₂' ∧ m ≤ g ∧
        (m = 0 → (p.1 : ℕ) = 0) ∧ (m = g → (p.1 : ℕ) = G - 1) ∧
        (m ≠ 0 → m ≠ g → (p.1 : ℕ) = m * G / g ∨ (p.1 : ℕ) + 1 = m * G / g) := by
    intro p hp
    have hpC := (Finset.mem_filter.1 hp).1
    have heq := (Finset.mem_filter.1 hp).2
    set u₁ : ℕ := (p.2.1 : ℕ)
    set u₂ : ℕ := (p.2.2 : ℕ)
    set a : ℕ := (p.1 : ℕ)
    have hcross : q₂' * u₁ = q₁' * u₂ := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (q₂' * u₁) = (g * q₂') * u₁ := by ring
        _ = q₂ * u₁ := congrArg (· * u₁) hq₂_eq.symm
        _ = q₁ * u₂ := heq
        _ = (g * q₁') * u₂ := congrArg (· * u₂) hq₁_eq
        _ = g * (q₁' * u₂) := by ring
    have hdvd : q₁' ∣ u₁ := hcop.dvd_of_dvd_mul_left ⟨u₂, hcross⟩
    set m : ℕ := u₁ / q₁'
    have hu₁ : u₁ = m * q₁' := by rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
    have hu₂ : u₂ = m * q₂' :=
      Nat.eq_of_mul_eq_mul_left hq₁'_pos (by rw [← hcross, hu₁]; ring)
    have hm_le : m ≤ g := by
      have hu₁_le : u₁ ≤ q₁ := Nat.lt_succ_iff.1 p.2.1.2
      exact Nat.le_of_mul_le_mul_right (by rw [← hu₁]; exact hu₁_le.trans_eq hq₁_eq) hq₁'_pos
    obtain ⟨h1l, h1r, _, _⟩ := (Finset.mem_filter.1 hpC).2
    have ha1 : a * g ≤ m * G := Nat.le_of_mul_le_mul_right (by
      calc (a * g) * q₁' = a * (g * q₁') := by ring
        _ = a * q₁ := congrArg (a * ·) hq₁_eq.symm
        _ ≤ u₁ * G := h1l
        _ = (m * G) * q₁' := by rw [hu₁]; ring) hq₁'_pos
    have ha2 : m * G ≤ (a + 1) * g := Nat.le_of_mul_le_mul_right (by
      calc (m * G) * q₁' = u₁ * G := by rw [hu₁]; ring
        _ ≤ (a + 1) * q₁ := h1r
        _ = (a + 1) * (g * q₁') := congrArg ((a + 1) * ·) hq₁_eq
        _ = ((a + 1) * g) * q₁' := by ring) hq₁'_pos
    refine ⟨hu₁, hu₂, hm_le, fun hm0 ↦ ?_, fun hmg ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [hm0, zero_mul] at ha1
      exact (Nat.mul_eq_zero.1 (Nat.le_zero.1 ha1)).resolve_right (by omega)
    · rw [hmg] at ha2
      have hGe : G ≤ a + 1 := Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using ha2) hg_pos
      have hlt : a < G := p.1.2
      omega
    · have hdiv1 : a ≤ m * G / g := (Nat.le_div_iff_mul_le hg_pos).2 ha1
      have hdiv2 : m * G / g < a + 2 := (Nat.div_lt_iff_lt_mul hg_pos).2 (by
        calc m * G ≤ (a + 1) * g := ha2
          _ < (a + 1) * g + g := Nat.lt_add_of_pos_right hg_pos
          _ = (a + 2) * g := by ring)
      omega
  have hmaps : ∀ p ∈ S, φ p ∈ Finset.range (2 * g) := fun p hp ↦ by
    obtain ⟨_, _, hm_le, _, _, _⟩ := hstruct p hp
    dsimp only [φ]; rw [Finset.mem_range]; split_ifs <;> omega
  have hinj : Set.InjOn φ (S : Set (Fin G × Fin (q₁ + 1) × Fin (q₂ + 1))) := by
    intro p hp r hr hpr
    obtain ⟨hpu₁, hpu₂, _, hp0, hpg, hpmid⟩ := hstruct p hp
    obtain ⟨hru₁, hru₂, _, hr0, hrg, hrmid⟩ := hstruct r hr
    set mp : ℕ := (p.2.1 : ℕ) / q₁'
    set mr : ℕ := (r.2.1 : ℕ) / q₁'
    have hm_eq : mp = mr ∧ (p.1 : ℕ) = (r.1 : ℕ) := by
      change (if mp = 0 then 0 else if mp = g then 1
          else if (p.1 : ℕ) = mp * G / g then 2 * mp else 2 * mp + 1) =
        (if mr = 0 then 0 else if mr = g then 1
          else if (r.1 : ℕ) = mr * G / g then 2 * mr else 2 * mr + 1) at hpr
      have hgn0 : g ≠ 0 := by omega
      by_cases hmp0 : mp = 0
      · by_cases hmr0 : mr = 0
        · exact ⟨by omega, by rw [hp0 hmp0, hr0 hmr0]⟩
        · by_cases hmrg : mr = g
          · simp only [hmp0, hmrg, hgn0, ↓reduceIte] at hpr; omega
          · split_ifs at hpr; omega
      · by_cases hmpg : mp = g
        · by_cases hmr0 : mr = 0
          · simp only [hmpg, hgn0, hmr0, ↓reduceIte] at hpr; omega
          · by_cases hmrg : mr = g
            · exact ⟨by omega, by rw [hpg hmpg, hrg hmrg]⟩
            · split_ifs at hpr <;> omega
        · by_cases hmr0 : mr = 0
          · split_ifs at hpr; omega
          · by_cases hmrg : mr = g
            · split_ifs at hpr <;> omega
            · simp only [hmp0, hmpg, hmr0, hmrg, ↓reduceIte] at hpr
              split_ifs at hpr with h1 h2 h2
              · have heqm : mp = mr := by omega
                exact ⟨heqm, by rw [h1, h2, heqm]⟩
              · omega
              · omega
              · have heqm : mp = mr := by omega
                have hpa : (p.1 : ℕ) + 1 = mr * G / g := by
                  rw [← heqm]; exact (hpmid hmp0 hmpg).resolve_left h1
                have hra : (r.1 : ℕ) + 1 = mr * G / g := (hrmid hmr0 hmrg).resolve_left h2
                exact ⟨heqm, by omega⟩
    exact Prod.ext (Fin.ext hm_eq.2)
      (Prod.ext (Fin.ext (by rw [hpu₁, hru₁, hm_eq.1])) (Fin.ext (by rw [hpu₂, hru₂, hm_eq.1])))
  exact (Finset.card_le_card_of_injOn φ hmaps hinj).trans_eq (Finset.card_range (2 * g))

private lemma card_coordPairSet_ne_le {G q₁ q₂ : ℕ} (hG : 0 < G) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    ((coordPairSet G q₁ q₂).filter fun p ↦ q₂ * (p.2.1 : ℕ) ≠ q₁ * (p.2.2 : ℕ)).card ≤
      2 * ((q₁ * q₂) / (Nat.gcd q₁ q₂ * G)) * Nat.gcd q₁ q₂ := by
  set g : ℕ := Nat.gcd q₁ q₂
  set q₁' : ℕ := q₁ / g
  set q₂' : ℕ := q₂ / g
  set B : ℕ := (q₁ * q₂) / (g * G)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₂ hq₁
  have hq₁_eq : q₁ = g * q₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ q₂)).symm
  have hq₂_eq : q₂ = g * q₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ q₂)).symm
  have hq₁'_pos : 0 < q₁' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq₁_eq; omega
  have hq₂'_pos : 0 < q₂' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq₂_eq; omega
  have hcop : Nat.Coprime q₁' q₂' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq₁Z : (q₁ : ℤ) = (g : ℤ) * (q₁' : ℤ) := by exact_mod_cast hq₁_eq
  have hq₂Z : (q₂ : ℤ) = (g : ℤ) * (q₂' : ℤ) := by exact_mod_cast hq₂_eq
  let S := (coordPairSet G q₁ q₂).filter fun p ↦ q₂ * (p.2.1 : ℕ) ≠ q₁ * (p.2.2 : ℕ)
  let kval : Fin G × Fin (q₁ + 1) × Fin (q₂ + 1) → ℤ := fun p ↦
    (q₂' : ℤ) * (p.2.1 : ℕ) - (q₁' : ℤ) * (p.2.2 : ℕ)
  let φ : Fin G × Fin (q₁ + 1) × Fin (q₂ + 1) → Bool × ℕ × ℕ := fun p ↦
    let k := kval p
    (decide (0 < k), k.natAbs, if 0 < k then ((p.2.1 : ℕ) - 1) / q₁' else (p.2.1 : ℕ) / q₁')
  let T : Finset (Bool × ℕ × ℕ) :=
    (Finset.univ : Finset Bool) ×ˢ (Finset.Icc 1 B ×ˢ Finset.range g)
  have hk_mul : ∀ p : Fin G × Fin (q₁ + 1) × Fin (q₂ + 1),
      (q₂ : ℤ) * (p.2.1 : ℕ) - (q₁ : ℤ) * (p.2.2 : ℕ) = (g : ℤ) * kval p := fun p ↦ by
    dsimp only [kval]; rw [hq₁Z, hq₂Z]; ring
  have hk_ne : ∀ p ∈ S, kval p ≠ 0 := fun p hp h0 ↦ by
    have hmul := hk_mul p; rw [h0, mul_zero] at hmul
    exact (Finset.mem_filter.1 hp).2 (by exact_mod_cast sub_eq_zero.1 hmul)
  have hpos_u₁ : ∀ p : Fin G × Fin (q₁ + 1) × Fin (q₂ + 1), 0 < kval p → 1 ≤ (p.2.1 : ℕ) := by
    intro p hpos
    by_contra h0
    have hu0 : (p.2.1 : ℕ) = 0 := by omega
    dsimp only [kval] at hpos
    rw [hu0, Nat.cast_zero, mul_zero, zero_sub] at hpos
    have : (0 : ℤ) ≤ (q₁' : ℤ) * (p.2.2 : ℕ) := by positivity
    linarith
  have hmaps : ∀ p ∈ S, φ p ∈ T := by
    intro p hp
    have hbound := abs_cross_mul_le_of_mem_coordPairSet (Finset.mem_filter.1 hp).1
    rw [hk_mul p, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)] at hbound
    have hnat_mul : (kval p).natAbs * (g * G) ≤ q₁ * q₂ := by
      have hZ : ((kval p).natAbs : ℤ) * ((g * G : ℕ) : ℤ) ≤ (q₁ * q₂ : ℤ) := by
        have heq : ((kval p).natAbs : ℤ) * ((g * G : ℕ) : ℤ) = (g : ℤ) * |kval p| * (G : ℤ) := by
          rw [Int.abs_eq_natAbs]; push_cast; ring
        linarith
      exact_mod_cast hZ
    have hk_pos : 1 ≤ (kval p).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (hk_ne p hp))
    have hk_le : (kval p).natAbs ≤ B :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos hg_pos hG)).2 hnat_mul
    have hj_lt : (if 0 < kval p then ((p.2.1 : ℕ) - 1) / q₁' else (p.2.1 : ℕ) / q₁') < g := by
      have hu₁_le : (p.2.1 : ℕ) ≤ g * q₁' := (Nat.lt_succ_iff.1 p.2.1.2).trans_eq hq₁_eq
      by_cases hpos : 0 < kval p
      · simp only [hpos, ↓reduceIte]
        have := hpos_u₁ p hpos
        exact (Nat.div_lt_iff_lt_mul hq₁'_pos).2 (by omega)
      · simp only [hpos, ↓reduceIte]
        have hneg : kval p < 0 := lt_of_le_of_ne (not_lt.1 hpos) (hk_ne p hp)
        have hu₂_le : (p.2.2 : ℕ) ≤ g * q₂' := (Nat.lt_succ_iff.1 p.2.2.2).trans_eq hq₂_eq
        have h1 : (q₂' : ℤ) * (p.2.1 : ℕ) < (q₁' : ℤ) * (p.2.2 : ℕ) := sub_neg.1 hneg
        have h2 : (q₁' : ℤ) * (p.2.2 : ℕ) ≤ (q₂' : ℤ) * ((g * q₁' : ℕ) : ℤ) := by
          have : (q₁' : ℤ) * (p.2.2 : ℕ) ≤ (q₁' : ℤ) * ((g * q₂' : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hu₂_le) (Nat.cast_nonneg _)
          have heq : (q₁' : ℤ) * ((g * q₂' : ℕ) : ℤ) = (q₂' : ℤ) * ((g * q₁' : ℕ) : ℤ) := by
            push_cast; ring
          linarith
        have hu₁_lt : (p.2.1 : ℕ) < g * q₁' := by
          exact_mod_cast lt_of_mul_lt_mul_left (h1.trans_le h2) (Nat.cast_nonneg q₂')
        exact (Nat.div_lt_iff_lt_mul hq₁'_pos).2 (by simpa [mul_comm] using hu₁_lt)
    exact Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hk_pos, hk_le⟩, Finset.mem_range.2 hj_lt⟩⟩
  have ha_unique : ∀ p ∈ S, ∀ r ∈ S, p.2 = r.2 → p.1 = r.1 := by
    intro p hp r hr h2
    have hne := (Finset.mem_filter.1 hp).2
    obtain ⟨hp1l, hp1r, hp2l, hp2r⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
    obtain ⟨hr1l, hr1r, hr2l, hr2r⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).2
    have hu₁ : (r.2.1 : ℕ) = (p.2.1 : ℕ) := congrArg (fun x ↦ (x.1 : ℕ)) h2.symm
    have hu₂ : (r.2.2 : ℕ) = (p.2.2 : ℕ) := congrArg (fun x ↦ (x.2 : ℕ)) h2.symm
    rw [hu₁] at hr1l hr1r; rw [hu₂] at hr2l hr2r
    have hstep : ∀ {a₁ a₂ : ℕ}, a₁ + 1 ≤ a₂ →
        (p.2.1 : ℕ) * G ≤ (a₁ + 1) * q₁ → a₂ * q₁ ≤ (p.2.1 : ℕ) * G →
        (p.2.2 : ℕ) * G ≤ (a₁ + 1) * q₂ → a₂ * q₂ ≤ (p.2.2 : ℕ) * G → False := by
      intro a₁ a₂ hlt h1r h1l h2r h2l
      have e1 : (p.2.1 : ℕ) * G = a₂ * q₁ :=
        le_antisymm (h1r.trans (Nat.mul_le_mul_right _ hlt)) h1l
      have e2 : (p.2.2 : ℕ) * G = a₂ * q₂ :=
        le_antisymm (h2r.trans (Nat.mul_le_mul_right _ hlt)) h2l
      have hmul : (q₂ * (p.2.1 : ℕ)) * G = (q₁ * (p.2.2 : ℕ)) * G := by
        calc (q₂ * (p.2.1 : ℕ)) * G = q₂ * ((p.2.1 : ℕ) * G) := by ring
          _ = q₂ * (a₂ * q₁) := by rw [e1]
          _ = q₁ * (a₂ * q₂) := by ring
          _ = q₁ * ((p.2.2 : ℕ) * G) := by rw [← e2]
          _ = (q₁ * (p.2.2 : ℕ)) * G := by ring
      exact hne (Nat.eq_of_mul_eq_mul_right hG hmul)
    by_contra hne_a
    have hord : (p.1 : ℕ) + 1 ≤ (r.1 : ℕ) ∨ (r.1 : ℕ) + 1 ≤ (p.1 : ℕ) := by
      have : (p.1 : ℕ) ≠ (r.1 : ℕ) := fun h ↦ hne_a (Fin.ext h)
      omega
    rcases hord with hlt | hlt
    · exact hstep hlt hp1r hr1l hp2r hr2l
    · exact hstep hlt hr1r hp1l hr2r hp2l
  have hinj : Set.InjOn φ (S : Set (Fin G × Fin (q₁ + 1) × Fin (q₂ + 1))) := by
    intro p hp r hr hpr
    have hsign : decide (0 < kval p) = decide (0 < kval r) := congrArg Prod.fst hpr
    have habs : (kval p).natAbs = (kval r).natAbs := congrArg (fun x ↦ x.2.1) hpr
    have hdiv : (if 0 < kval p then ((p.2.1 : ℕ) - 1) / q₁' else (p.2.1 : ℕ) / q₁') =
        (if 0 < kval r then ((r.2.1 : ℕ) - 1) / q₁' else (r.2.1 : ℕ) / q₁') :=
      congrArg (fun x ↦ x.2.2) hpr
    have hk_eq : kval p = kval r := by
      have hkp0 := hk_ne p hp; have hkr0 := hk_ne r hr
      by_cases hpos : 0 < kval p
      · have hpos' : 0 < kval r :=
          of_decide_eq_true (by rw [← hsign]; simpa using hpos)
        omega
      · have hneg : kval p < 0 := lt_of_le_of_ne (not_lt.1 hpos) hkp0
        have hnot : ¬ (0 < kval r) :=
          of_decide_eq_false (by rw [← hsign]; simpa using hpos)
        have hneg' : kval r < 0 := lt_of_le_of_ne (not_lt.1 hnot) hkr0
        omega
    have hdvd_diff : q₁' ∣ (((p.2.1 : ℕ) : ℤ) - ((r.2.1 : ℕ) : ℤ)).natAbs := by
      have hZ : (q₂' : ℤ) * (((p.2.1 : ℕ) : ℤ) - ((r.2.1 : ℕ) : ℤ)) =
          (q₁' : ℤ) * (((p.2.2 : ℕ) : ℤ) - ((r.2.2 : ℕ) : ℤ)) := by
        dsimp only [kval] at hk_eq; linarith
      have h1 : (q₁' : ℤ) ∣ (q₂' : ℤ) * (((p.2.1 : ℕ) : ℤ) - ((r.2.1 : ℕ) : ℤ)) :=
        ⟨((p.2.2 : ℕ) : ℤ) - ((r.2.2 : ℕ) : ℤ), hZ⟩
      exact hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.2 h1)
    have hdiff_lt : (((p.2.1 : ℕ) : ℤ) - ((r.2.1 : ℕ) : ℤ)).natAbs < q₁' := by
      rw [hk_eq] at hdiv
      by_cases hpos : 0 < kval r
      · simp only [hpos, ↓reduceIte] at hdiv
        have hp1 := hpos_u₁ p (hk_eq.symm ▸ hpos)
        have hr1 := hpos_u₁ r hpos
        have hmul_div : q₁' * (((p.2.1 : ℕ) - 1) / q₁') = q₁' * (((r.2.1 : ℕ) - 1) / q₁') :=
          congrArg (q₁' * ·) hdiv
        have := Nat.div_add_mod ((p.2.1 : ℕ) - 1) q₁'
        have := Nat.div_add_mod ((r.2.1 : ℕ) - 1) q₁'
        have := Nat.mod_lt ((p.2.1 : ℕ) - 1) hq₁'_pos
        have := Nat.mod_lt ((r.2.1 : ℕ) - 1) hq₁'_pos
        omega
      · simp only [hpos, ↓reduceIte] at hdiv
        have hmul_div : q₁' * ((p.2.1 : ℕ) / q₁') = q₁' * ((r.2.1 : ℕ) / q₁') :=
          congrArg (q₁' * ·) hdiv
        have := Nat.div_add_mod (p.2.1 : ℕ) q₁'
        have := Nat.div_add_mod (r.2.1 : ℕ) q₁'
        have := Nat.mod_lt (p.2.1 : ℕ) hq₁'_pos
        have := Nat.mod_lt (r.2.1 : ℕ) hq₁'_pos
        omega
    have hu₁_eq : (p.2.1 : ℕ) = (r.2.1 : ℕ) := by
      have h0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
      omega
    have hu₂_eq : (p.2.2 : ℕ) = (r.2.2 : ℕ) := by
      dsimp only [kval] at hk_eq; rw [hu₁_eq] at hk_eq
      have hN : q₁' * (p.2.2 : ℕ) = q₁' * (r.2.2 : ℕ) := by exact_mod_cast (by linarith :
        (q₁' : ℤ) * (p.2.2 : ℕ) = (q₁' : ℤ) * (r.2.2 : ℕ))
      exact Nat.eq_of_mul_eq_mul_left hq₁'_pos hN
    have h2_eq : p.2 = r.2 := Prod.ext (Fin.ext hu₁_eq) (Fin.ext hu₂_eq)
    exact Prod.ext (ha_unique p hp r hr h2_eq) h2_eq
  exact (Finset.card_le_card_of_injOn φ hmaps hinj).trans_eq (by simp [T, Nat.card_Icc, mul_assoc])

private lemma card_coordPairSet_le {G q₁ q₂ : ℕ} (hG : 0 < G) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hgG : Nat.gcd q₁ q₂ * G ≤ q₁ * q₂) :
    ((coordPairSet G q₁ q₂).card : ℝ) ≤ 4 * ((q₁ : ℝ) * (q₂ : ℝ)) / (G : ℝ) := by
  set g : ℕ := Nat.gcd q₁ q₂
  set B : ℕ := (q₁ * q₂) / (g * G)
  have hGpos : (0 : ℝ) < G := Nat.cast_pos.2 hG
  have hsplit : (coordPairSet G q₁ q₂).card =
      ((coordPairSet G q₁ q₂).filter fun p ↦ q₂ * (p.2.1 : ℕ) = q₁ * (p.2.2 : ℕ)).card +
      ((coordPairSet G q₁ q₂).filter fun p ↦ q₂ * (p.2.1 : ℕ) ≠ q₁ * (p.2.2 : ℕ)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext p; by_cases h : q₂ * (p.2.1 : ℕ) = q₁ * (p.2.2 : ℕ) <;> simp [h]
  have hcard_nat : (coordPairSet G q₁ q₂).card ≤ 2 * g + 2 * B * g := by
    rw [hsplit]
    exact Nat.add_le_add (card_coordPairSet_eq_le hq₁) (card_coordPairSet_ne_le hG hq₁ hq₂)
  have hgR : (g : ℝ) ≤ ((q₁ : ℝ) * (q₂ : ℝ)) / (G : ℝ) :=
    (le_div_iff₀ hGpos).2 (by exact_mod_cast hgG)
  have hBg_nat : B * g * G ≤ q₁ * q₂ :=
    (by ring : B * g * G = B * (g * G)).trans_le (Nat.div_mul_le_self _ _)
  have hBgR : (B : ℝ) * (g : ℝ) ≤ ((q₁ : ℝ) * (q₂ : ℝ)) / (G : ℝ) :=
    (le_div_iff₀ hGpos).2 (by exact_mod_cast hBg_nat)
  have hcardR : ((coordPairSet G q₁ q₂).card : ℝ) ≤ 2 * (g : ℝ) + 2 * ((B : ℝ) * (g : ℝ)) := by
    have : ((coordPairSet G q₁ q₂).card : ℝ) ≤ ((2 * g + 2 * B * g : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    push_cast at this; linarith
  rw [mul_div_assoc]; linarith

private lemma nat_coord_bounds_of_gridCube {G q a u : ℕ} (hG : 0 < G) (hq : 1 ≤ q)
    (h1 : (a : ℝ) * (G : ℝ)⁻¹ ≤ (u : ℝ) / (q : ℝ))
    (h2 : (u : ℝ) / (q : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * (G : ℝ)⁻¹) :
    a * q ≤ u * G ∧ u * G ≤ (a + 1) * q := by
  have hGpos : (0 : ℝ) < G := Nat.cast_pos.2 hG
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hl : (a : ℝ) * (q : ℝ) ≤ (u : ℝ) * (G : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos hqpos hGpos).le
    have e1 : (a : ℝ) * (G : ℝ)⁻¹ * ((q : ℝ) * (G : ℝ)) = (a : ℝ) * (q : ℝ) := by
      field_simp [hGpos.ne']
    have e2 : (u : ℝ) / (q : ℝ) * ((q : ℝ) * (G : ℝ)) = (u : ℝ) * (G : ℝ) := by
      field_simp [hqpos.ne']
    rwa [e1, e2] at hmul
  have hr : (u : ℝ) * (G : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h2 (mul_pos hqpos hGpos).le
    have e1 : (u : ℝ) / (q : ℝ) * ((q : ℝ) * (G : ℝ)) = (u : ℝ) * (G : ℝ) := by
      field_simp [hqpos.ne']
    have e2 : ((a + 1 : ℕ) : ℝ) * (G : ℝ)⁻¹ * ((q : ℝ) * (G : ℝ)) =
        ((a + 1 : ℕ) : ℝ) * (q : ℝ) := by field_simp [hGpos.ne']
    rwa [e1, e2] at hmul
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

private lemma card_nontrivialCubes_le {d t M n : ℕ} (ht : 0 < t) (hM : 1 ≤ M) :
    (((by
        classical
        exact Finset.univ.filter fun idx₀ : Fin d → Fin (gridCount d t M n) ↦
          (cubeRationals t M n idx₀).Nontrivial :
          Finset (Fin d → Fin (gridCount d t M n)))).card : ℝ) ≤
      (4 : ℝ) ^ d / (2 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d) * (((M ^ d) ^ n : ℕ) : ℝ) ^ (d + 1) := by
  classical
  set Q : ℕ := (M ^ d) ^ n
  set G : ℕ := gridCount d t M n
  have hGpos : 0 < G := gridCount_pos ht hM n
  have hQ_le_G : Q ≤ G := by
    dsimp only [Q, G]
    rw [← pow_mul, mul_comm d n, gridCount_def]
    calc M ^ (n * d) = 1 * M ^ (n * d) := (one_mul _).symm
      _ ≤ t * M ^ (n * (d + 1)) :=
          Nat.mul_le_mul ht (Nat.pow_le_pow_right hM (Nat.mul_le_mul_left n (Nat.le_succ d)))
  let B₂ : Finset (Fin d → Fin G) :=
    Finset.univ.filter fun idx₀ ↦ (cubeRationals t M n idx₀).Nontrivial
  change (B₂.card : ℝ) ≤ (4 : ℝ) ^ d / (2 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d) * (Q : ℝ) ^ (d + 1)
  let P_pair : Finset (ℕ × ℕ) :=
    (Finset.Ico 1 Q ×ˢ Finset.Ico 1 Q).filter fun q ↦
      q.1 < q.2 ∧ Nat.gcd q.1 q.2 * G ≤ q.1 * q.2
  let B_pair : ℕ × ℕ → Finset (Fin d → Fin G) := fun q ↦
    (Fintype.piFinset fun _ : Fin d ↦ coordPairSet G q.1 q.2).image fun f i ↦ (f i).1
  have hsub : B₂ ⊆ P_pair.biUnion B_pair := by
    intro idx₀ hidx₀
    obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := (Finset.mem_filter.1 hidx₀).2
    obtain ⟨p₁, q₁, hq₁1, hq₁2, hp₁_le, rfl⟩ := ratPoint_natCoords_of_mem_cubeRationals ht hM hr₁
    obtain ⟨p₂, q₂, hq₂1, hq₂2, hp₂_le, rfl⟩ := ratPoint_natCoords_of_mem_cubeRationals ht hM hr₂
    have hq_ne : q₁ ≠ q₂ := by
      rintro rfl
      obtain ⟨j, hj⟩ : ∃ j : Fin d, p₁ j ≠ p₂ j := by
        by_contra h; push Not at h; exact hrne (by ext i; simp [ratPoint_apply, h i])
      have hdist := dist_le_gridSide_of_mem_gridCube (mem_cubeRationals_iff.1 hr₁).1
        (mem_cubeRationals_iff.1 hr₂).1
      have hj_dist : |(p₁ j : ℝ) / (q₁ : ℝ) - (p₂ j : ℝ) / (q₁ : ℝ)| ≤ (G : ℝ)⁻¹ := by
        simpa [Real.dist_eq, ratPoint_apply, gridSide_def] using (dist_le_pi_dist _ _ j).trans hdist
      have hq₁R : (0 : ℝ) < q₁ := Nat.cast_pos.2 hq₁1
      have h1_le : (1 : ℝ) ≤ |(p₁ j : ℝ) - (p₂ j : ℝ)| := by
        have hZ : (1 : ℤ) ≤ |(p₁ j : ℤ) - (p₂ j : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hj))
        exact_mod_cast hZ
      have hinv : (q₁ : ℝ)⁻¹ ≤ (G : ℝ)⁻¹ := by
        calc (q₁ : ℝ)⁻¹ = 1 / (q₁ : ℝ) := (one_div _).symm
          _ ≤ |(p₁ j : ℝ) - (p₂ j : ℝ)| / (q₁ : ℝ) :=
              div_le_div_of_nonneg_right h1_le hq₁R.le
          _ = |(p₁ j : ℝ) / (q₁ : ℝ) - (p₂ j : ℝ) / (q₁ : ℝ)| := by
              rw [← sub_div, abs_div, abs_of_pos hq₁R]
          _ ≤ (G : ℝ)⁻¹ := hj_dist
      have hGq : G ≤ q₁ := by
        exact_mod_cast (inv_le_inv₀ hq₁R (Nat.cast_pos.2 hGpos)).1 hinv
      omega
    have hpack : ∀ {a₁ a₂ : ℕ} {v₁ v₂ : Fin d → ℕ},
        1 ≤ a₁ → a₁ < Q → 1 ≤ a₂ → a₂ < Q → a₁ < a₂ →
        (∀ i, v₁ i ≤ a₁) → (∀ i, v₂ i ≤ a₂) →
        ratPoint (fun i ↦ (v₁ i : ℤ)) a₁ ∈ gridCube t M n idx₀ →
        ratPoint (fun i ↦ (v₂ i : ℤ)) a₂ ∈ gridCube t M n idx₀ →
        ratPoint (fun i ↦ (v₁ i : ℤ)) a₁ ≠ ratPoint (fun i ↦ (v₂ i : ℤ)) a₂ →
        idx₀ ∈ P_pair.biUnion B_pair := by
      intro a₁ a₂ v₁ v₂ ha₁1 ha₁2 ha₂1 ha₂2 halt hv₁ hv₂ hr₁' hr₂' hne'
      obtain ⟨j, hj⟩ : ∃ j : Fin d, a₂ * v₁ j ≠ a₁ * v₂ j := by
        by_contra h; push Not at h; refine hne' ?_; ext j
        simp only [ratPoint_apply, Int.cast_natCast]
        rw [div_eq_div_iff (Nat.cast_ne_zero.2 (by omega)) (Nat.cast_ne_zero.2 (by omega))]
        have : (a₂ : ℝ) * (v₁ j : ℝ) = (a₁ : ℝ) * (v₂ j : ℝ) := by exact_mod_cast h j
        linarith
      let f : Fin d → Fin G × Fin (a₁ + 1) × Fin (a₂ + 1) := fun i ↦
        (idx₀ i, ⟨v₁ i, Nat.lt_succ_of_le (hv₁ i)⟩, ⟨v₂ i, Nat.lt_succ_of_le (hv₂ i)⟩)
      have hf_mem : ∀ i, f i ∈ coordPairSet G a₁ a₂ := fun i ↦ by
        have h1 := mem_gridCube_iff.1 hr₁' i; have h2 := mem_gridCube_iff.1 hr₂' i
        simp only [ratPoint_apply, gridSide_def, Int.cast_natCast] at h1 h2
        have b1 := nat_coord_bounds_of_gridCube hGpos ha₁1 h1.1 h1.2
        have b2 := nat_coord_bounds_of_gridCube hGpos ha₂1 h2.1 h2.2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b1.1, b1.2, b2.1, b2.2⟩
      exact Finset.mem_biUnion.2 ⟨(a₁, a₂),
        Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_Ico.2 ⟨ha₁1, ha₁2⟩, Finset.mem_Ico.2 ⟨ha₂1, ha₂2⟩⟩, halt,
          gcd_mul_le_of_mem_coordPairSet_ne (hf_mem j) hj⟩,
        Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 hf_mem, rfl⟩⟩
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · exact hpack hq₁1 hq₁2 hq₂1 hq₂2 hlt hp₁_le hp₂_le
        (mem_cubeRationals_iff.1 hr₁).1 (mem_cubeRationals_iff.1 hr₂).1 hrne
    · exact hpack hq₂1 hq₂2 hq₁1 hq₁2 hgt hp₂_le hp₁_le
        (mem_cubeRationals_iff.1 hr₂).1 (mem_cubeRationals_iff.1 hr₁).1 hrne.symm
  have hBpair_le : ∀ q ∈ P_pair,
      ((B_pair q).card : ℝ) ≤
        (4 : ℝ) ^ d * ((G : ℝ) ^ d)⁻¹ * ((q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d) := by
    intro q hq
    obtain ⟨hmem_prod, _, hgcd⟩ := Finset.mem_filter.1 hq
    obtain ⟨hq1_mem, hq2_mem⟩ := Finset.mem_product.1 hmem_prod
    have hcard_nat : (B_pair q).card ≤ (coordPairSet G q.1 q.2).card ^ d :=
      Finset.card_image_le.trans_eq (by rw [Fintype.card_piFinset]; simp)
    have h1 := card_coordPairSet_le hGpos (Finset.mem_Ico.1 hq1_mem).1
      (Finset.mem_Ico.1 hq2_mem).1 hgcd
    calc ((B_pair q).card : ℝ)
        ≤ ((coordPairSet G q.1 q.2).card : ℝ) ^ d := by exact_mod_cast hcard_nat
      _ ≤ (4 * ((q.1 : ℝ) * (q.2 : ℝ)) / (G : ℝ)) ^ d :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 d
      _ = (4 : ℝ) ^ d * ((G : ℝ) ^ d)⁻¹ * ((q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d) := by
          rw [div_pow, mul_pow, mul_pow, div_eq_mul_inv]; ring
  let I : Finset ℕ := Finset.Ico 1 Q
  let S_lt : Finset (ℕ × ℕ) := (I ×ˢ I).filter fun q ↦ q.1 < q.2
  let S_gt : Finset (ℕ × ℕ) := (I ×ˢ I).filter fun q ↦ q.2 < q.1
  have hP_sub : P_pair ⊆ S_lt := fun q hq ↦
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.1⟩
  have hsum_symm : ∑ q ∈ S_lt, (q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d ≤
      (1 / 2 : ℝ) * (∑ q ∈ I, (q : ℝ) ^ d) ^ 2 := by
    have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ Nat.lt_asymm h1 h2
    have hswap : ∑ q ∈ S_gt, (q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d =
        ∑ q ∈ S_lt, (q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d := by
      refine Finset.sum_bij (fun q _ ↦ (q.2, q.1)) ?_ (fun _ _ _ _ hab ↦
        Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)) ?_ (fun _ _ ↦ mul_comm _ _)
      · intro q hq
        obtain ⟨hm, hlt⟩ := Finset.mem_filter.1 hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.1 hm
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2, h1⟩, hlt⟩
      · intro q hq
        obtain ⟨hm, hlt⟩ := Finset.mem_filter.1 hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.1 hm
        exact ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2, h1⟩, hlt⟩, rfl⟩
    have htot : 2 * ∑ q ∈ S_lt, (q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d ≤ (∑ q ∈ I, (q : ℝ) ^ d) ^ 2 := by
      calc 2 * ∑ q ∈ S_lt, (q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d
          = ∑ q ∈ S_lt ∪ S_gt, (q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d := by
            rw [Finset.sum_union hdisj, hswap]; ring
        _ ≤ ∑ q ∈ I ×ˢ I, (q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
              fun _ _ _ ↦ by positivity
        _ = (∑ q ∈ I, (q : ℝ) ^ d) ^ 2 := by
            rw [Finset.sum_product, sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ by dsimp only; rw [← Finset.mul_sum]
    linarith
  have hpow_sum : ∑ q ∈ I, (q : ℝ) ^ d ≤ (Q : ℝ) ^ (d + 1) / ((d : ℝ) + 1) := by
    have hR : ((d : ℝ) + 1) * ∑ q ∈ I, (q : ℝ) ^ d ≤ (Q : ℝ) ^ (d + 1) := by
      have : (((d + 1) * ∑ q ∈ I, q ^ d : ℕ) : ℝ) ≤ ((Q ^ (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast mul_sum_Ico_pow_le d Q
      simpa [Nat.cast_sum] using this
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)).2 (by linarith)
  have hGd : (G : ℝ) ^ d = (t : ℝ) ^ d * (Q : ℝ) ^ (d + 1) := by
    have hnat : G ^ d = t ^ d * Q ^ (d + 1) := by
      rw [show G = t * M ^ (n * (d + 1)) from gridCount_def d t M n, mul_pow, ← pow_mul]
      dsimp only [Q]; rw [← pow_mul, ← pow_mul]; congr 2; ring
    exact_mod_cast hnat
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 (pow_pos (pow_pos hM d) n)
  have htpos : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have hB₂_card : (B₂.card : ℝ) ≤ ∑ q ∈ P_pair, ((B_pair q).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (B₂.card : ℝ)
      ≤ ∑ q ∈ P_pair, ((B_pair q).card : ℝ) := hB₂_card
    _ ≤ ∑ q ∈ P_pair, (4 : ℝ) ^ d * ((G : ℝ) ^ d)⁻¹ * ((q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d) :=
        Finset.sum_le_sum hBpair_le
    _ ≤ ∑ q ∈ S_lt, (4 : ℝ) ^ d * ((G : ℝ) ^ d)⁻¹ * ((q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d) :=
        Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ by positivity
    _ = (4 : ℝ) ^ d * ((G : ℝ) ^ d)⁻¹ * ∑ q ∈ S_lt, (q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d := by
        rw [Finset.mul_sum]
    _ ≤ (4 : ℝ) ^ d * ((G : ℝ) ^ d)⁻¹ * ((1 / 2 : ℝ) * (∑ q ∈ I, (q : ℝ) ^ d) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_symm (by positivity)
    _ ≤ (4 : ℝ) ^ d * ((G : ℝ) ^ d)⁻¹ *
          ((1 / 2 : ℝ) * ((Q : ℝ) ^ (d + 1) / ((d : ℝ) + 1)) ^ 2) := by
        gcongr
    _ = (4 : ℝ) ^ d / (2 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d) * (Q : ℝ) ^ (d + 1) := by
        rw [hGd, div_pow, mul_inv]
        have hQp : (Q : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero _ hQpos.ne'
        have htp : (t : ℝ) ^ d ≠ 0 := pow_ne_zero _ htpos.ne'
        have hdp : ((d : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        field_simp [hQp, htp, hdp]

/-! ### 5. Main Per-Stage Removal Measure Bound -/

private lemma card_stageRemoved_le {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d) (hM : 2 ≤ M)
    (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) {n : ℕ} (hn : 1 ≤ n) :
    (((by
        classical
        exact Finset.univ.filter fun idx' : Fin d → Fin (gridCount d t M (pruningLayer d u τ n)) ↦
          ∃ idx₀ : Fin d → Fin (gridCount d t M n),
            (gridCube t M (pruningLayer d u τ n) idx' ∩
              thickenedHyperplane t M n idx₀ (pruningDelta t (M ^ d) u τ n)).Nonempty :
          Finset (Fin d → Fin (gridCount d t M (pruningLayer d u τ n))))).card : ℝ) ≤
      3 * (((M ^ d) ^ n : ℕ) : ℝ) ^ (d + 1) *
        ((M ^ ((pruningLayer d u τ n - n) * (d + 1)) : ℕ) : ℝ) ^ (d - 1) := by
  classical
  set m : ℕ := pruningLayer d u τ n
  set δ : ℝ := pruningDelta t (M ^ d) u τ n
  set Q : ℕ := (M ^ d) ^ n
  set K : ℕ := M ^ ((m - n) * (d + 1))
  have hM1 : 1 ≤ M := by omega
  have hM0 : 0 < M := by omega
  have hτ_nn : 0 ≤ 1 + τ := by
    have : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hd)
    linarith
  have hnm3 : n + 3 ≤ m := add_three_le_pruningLayer hd hu hτ hn
  have hnm : n ≤ m := by omega
  have hδ0 : 0 ≤ δ := (pruningDelta_pos ht (pow_pos hM0 d) u τ n).le
  have hδ_le : δ ≤ gridSide d t M m := pruningDelta_le_gridSide hd hM1 hτ_nn hn
  let F : Finset (Fin d → Fin (gridCount d t M m)) :=
    Finset.univ.filter fun idx' ↦ ∃ idx₀ : Fin d → Fin (gridCount d t M n),
      (gridCube t M m idx' ∩ thickenedHyperplane t M n idx₀ δ).Nonempty
  change (F.card : ℝ) ≤ 3 * (Q : ℝ) ^ (d + 1) * (K : ℝ) ^ (d - 1)
  let F₁ : Finset (Fin d → Fin (gridCount d t M m)) :=
    Finset.univ.filter fun idx' ↦ ∃ idx₀ : Fin d → Fin (gridCount d t M n),
      (cubeRationals t M n idx₀).Subsingleton ∧
        (gridCube t M m idx' ∩ thickenedHyperplane t M n idx₀ δ).Nonempty
  let F₂ : Finset (Fin d → Fin (gridCount d t M m)) :=
    Finset.univ.filter fun idx' ↦ ∃ idx₀ : Fin d → Fin (gridCount d t M n),
      (cubeRationals t M n idx₀).Nontrivial ∧
        (gridCube t M m idx' ∩ thickenedHyperplane t M n idx₀ δ).Nonempty
  have hF_sub : F ⊆ F₁ ∪ F₂ := by
    intro idx' hidx'
    obtain ⟨idx₀, hne⟩ := (Finset.mem_filter.1 hidx').2
    rcases Set.subsingleton_or_nontrivial (cubeRationals t M n idx₀) with hss | hnt
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, idx₀, hss, hne⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, idx₀, hnt, hne⟩)
  by_cases hd1 : d = 1
  · subst hd1
    have hF₂_empty : F₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro idx' hidx'
      obtain ⟨idx₀, ⟨x, hx, y, hy, hxy⟩, _⟩ := (Finset.mem_filter.1 hidx').2
      obtain ⟨_, hdim, _⟩ := exists_hyperplane_cubeAffineSpan le_rfl ht ht_fac hM1 n idx₀
      have hdir0 : (cubeAffineSpan t M n idx₀).direction = ⊥ :=
        Submodule.finrank_eq_zero.1 (Nat.lt_one_iff.1 hdim)
      have hvsub : x -ᵥ y ∈ (cubeAffineSpan t M n idx₀).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hy)
      rw [hdir0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hvsub
      exact hxy hvsub
    have hcard_le : F.card ≤ 2 * Q ^ 2 :=
      (Finset.card_le_card (by simpa [hF₂_empty] using hF_sub)).trans
        (card_singletonHit_one_le ht hM hn hδ0 hδ_le)
    have hR : (F.card : ℝ) ≤ 2 * (Q : ℝ) ^ 2 := by exact_mod_cast hcard_le
    simp only [Nat.sub_self, pow_zero, mul_one]
    norm_num
    nlinarith [sq_nonneg (Q : ℝ)]
  · have hd2 : 2 ≤ d := by omega
    have hK8 : 8 ^ (d + 1) ≤ K := by
      calc 8 ^ (d + 1) = (2 ^ 3) ^ (d + 1) := by norm_num
        _ = 2 ^ (3 * (d + 1)) := by rw [← pow_mul]
        _ ≤ M ^ (3 * (d + 1)) := Nat.pow_le_pow_left hM _
        _ ≤ M ^ ((m - n) * (d + 1)) :=
            Nat.pow_le_pow_right hM1 (Nat.mul_le_mul_right (d + 1) (by omega))
    have hF₁_le : (F₁.card : ℝ) ≤ (1 / 32 : ℝ) * (Q : ℝ) ^ (d + 1) * (K : ℝ) ^ (d - 1) := by
      have h1 : (F₁.card : ℝ) ≤ (4 : ℝ) ^ d * (Q : ℝ) ^ (d + 1) := by
        exact_mod_cast card_singletonHit_le ht hM0 hδ0 hδ_le
      have h32 : (32 : ℝ) * (4 : ℝ) ^ d ≤ (K : ℝ) ^ (d - 1) := by
        exact_mod_cast thirtyTwo_mul_four_pow_le hd2 hK8
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) Q) (d + 1)]
    let B₂ : Finset (Fin d → Fin (gridCount d t M n)) :=
      Finset.univ.filter fun idx₀ ↦ (cubeRationals t M n idx₀).Nontrivial
    let S : (Fin d → Fin (gridCount d t M n)) → Finset (Fin d → Fin (gridCount d t M m)) :=
      fun idx₀ ↦ Finset.univ.filter fun idx' ↦
        (gridCube t M m idx' ∩ gridCube t M n idx₀).Nonempty ∧
          ∃ x ∈ gridCube t M m idx', ∃ a ∈ cubeAffineSpan t M n idx₀, dist x a ≤ δ
    have hF₂_sub : F₂ ⊆ B₂.biUnion S := by
      intro idx' hidx'
      obtain ⟨idx₀, hnt, x, hx_cube, hx_th⟩ := (Finset.mem_filter.1 hidx').2
      obtain ⟨hx₀, a, ha_hyp, hdist⟩ := mem_thickenedHyperplane_iff.1 hx_th
      exact Finset.mem_biUnion.2 ⟨idx₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnt⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, hx_cube, hx₀⟩,
          x, hx_cube, a, cubeHyperplaneSet_subset_cubeAffineSpan t M n idx₀ ha_hyp, hdist⟩⟩
    have hF₂_nat : F₂.card ≤ B₂.card * ((3 * d + 1) * (K + 2) ^ (d - 1)) := by
      calc F₂.card ≤ (B₂.biUnion S).card := Finset.card_le_card hF₂_sub
        _ ≤ ∑ idx₀ ∈ B₂, (S idx₀).card := Finset.card_biUnion_le
        _ ≤ ∑ _idx₀ ∈ B₂, ((3 * d + 1) * (K + 2) ^ (d - 1)) :=
            Finset.sum_le_sum fun idx₀ _ ↦ card_collar_inter_thickenedAffine_le hd ht hM0 hnm idx₀
              (exists_hyperplane_cubeAffineSpan hd ht ht_fac hM1 n idx₀).1 hδ0 hδ_le
        _ = B₂.card * ((3 * d + 1) * (K + 2) ^ (d - 1)) := by rw [Finset.sum_const, smul_eq_mul]
    have hF₂_le : (F₂.card : ℝ) ≤
        ((101 / 100 : ℝ) *
          ((3 * (d : ℝ) + 1) * (4 : ℝ) ^ d / (2 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d))) *
          ((Q : ℝ) ^ (d + 1) * (K : ℝ) ^ (d - 1)) := by
      have hF₂R : (F₂.card : ℝ) ≤
          (B₂.card : ℝ) * ((3 * (d : ℝ) + 1) * ((K + 2 : ℕ) : ℝ) ^ (d - 1)) := by
        exact_mod_cast hF₂_nat
      calc (F₂.card : ℝ)
          ≤ (B₂.card : ℝ) * ((3 * (d : ℝ) + 1) * ((K + 2 : ℕ) : ℝ) ^ (d - 1)) := hF₂R
        _ ≤ ((4 : ℝ) ^ d / (2 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d) * (Q : ℝ) ^ (d + 1)) *
              ((3 * (d : ℝ) + 1) * ((101 / 100 : ℝ) * (K : ℝ) ^ (d - 1))) :=
            mul_le_mul (card_nontrivialCubes_le (d := d) (n := n) ht hM1)
              (mul_le_mul_of_nonneg_left (add_two_pow_le_factor hd2 hK8) (by positivity))
              (by positivity) (by positivity)
        _ = ((101 / 100 : ℝ) *
              ((3 * (d : ℝ) + 1) * (4 : ℝ) ^ d / (2 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d))) *
              ((Q : ℝ) ^ (d + 1) * (K : ℝ) ^ (d - 1)) := by ring
    have hF_le : (F.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hF_sub).trans (Finset.card_union_le F₁ F₂)
    calc (F.card : ℝ)
        ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := hF_le
      _ ≤ ((1 / 32 : ℝ) + (101 / 100 : ℝ) *
            ((3 * (d : ℝ) + 1) * (4 : ℝ) ^ d / (2 * ((d : ℝ) + 1) ^ 2 * (t : ℝ) ^ d))) *
            ((Q : ℝ) ^ (d + 1) * (K : ℝ) ^ (d - 1)) := by linarith
      _ ≤ 3 * ((Q : ℝ) ^ (d + 1) * (K : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right (final_const_bound hd2 ht_fac) (by positivity)
      _ = 3 * (Q : ℝ) ^ (d + 1) * (K : ℝ) ^ (d - 1) := by ring

/-- Sharp per-stage Lebesgue measure upper bound on the union of all level-$\ell(n)$ grid cubes
intersecting any $\delta(n)$-thickened level-$n$ hyperplane. -/
theorem volume_stageRemoved_exact_le {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d) (hM : 2 ≤ M)
    (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) {n : ℕ} (hn : 1 ≤ n) :
    volume (⋃ (idx' : Fin d → Fin (gridCount d t M (pruningLayer d u τ n)))
      (_ : ∃ idx₀ : Fin d → Fin (gridCount d t M n),
        (gridCube t M (pruningLayer d u τ n) idx' ∩
          thickenedHyperplane t M n idx₀ (pruningDelta t (M ^ d) u τ n)).Nonempty),
      gridCube t M (pruningLayer d u τ n) idx') ≤
      ENNReal.ofReal (3 * (t : ℝ) ^ (-(d : ℤ)) *
        ((M ^ d : ℕ) : ℝ) ^
          (((n : ℝ) - (pruningLayer d u τ n : ℝ)) * ((d : ℝ) + 1) / (d : ℝ))) := by
  classical
  set m : ℕ := pruningLayer d u τ n
  set δ : ℝ := pruningDelta t (M ^ d) u τ n
  set Q : ℕ := (M ^ d) ^ n
  set K : ℕ := M ^ ((m - n) * (d + 1))
  have hM0 : 0 < M := by omega
  have hnm : n ≤ m := by have := add_three_le_pruningLayer hd hu hτ hn; omega
  let F : Finset (Fin d → Fin (gridCount d t M m)) :=
    Finset.univ.filter fun idx' ↦ ∃ idx₀ : Fin d → Fin (gridCount d t M n),
      (gridCube t M m idx' ∩ thickenedHyperplane t M n idx₀ δ).Nonempty
  have hset : (⋃ (idx' : Fin d → Fin (gridCount d t M m))
      (_ : ∃ idx₀ : Fin d → Fin (gridCount d t M n),
        (gridCube t M m idx' ∩ thickenedHyperplane t M n idx₀ δ).Nonempty),
      gridCube t M m idx') = ⋃ idx' ∈ F, gridCube t M m idx' := by
    ext x; simp [F]
  rw [hset, volume_biUnion_gridCube, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard := card_stageRemoved_le hd ht ht_fac hM hu hτ hn
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 (pow_pos (pow_pos hM0 d) n)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (pow_pos hM0 _)
  have hside_pow : (gridSide d t M m) ^ d =
      (t : ℝ) ^ (-(d : ℤ)) * ((Q : ℝ) ^ (d + 1))⁻¹ * ((K : ℝ) ^ d)⁻¹ := by
    have hcount : (gridCount d t M m : ℕ) ^ d = t ^ d * Q ^ (d + 1) * K ^ d := by
      rw [gridCount_eq_mul_of_le d t M hnm, mul_pow]
      congr 1; rw [gridCount_def, mul_pow, ← pow_mul]
      dsimp only [Q]; rw [← pow_mul, ← pow_mul]; congr 2; ring
    rw [gridSide_def, inv_pow, zpow_neg, zpow_natCast]
    have hcountR : ((gridCount d t M m : ℝ) ^ d) =
        (t : ℝ) ^ d * (Q : ℝ) ^ (d + 1) * (K : ℝ) ^ d := by exact_mod_cast hcount
    rw [hcountR, mul_inv, mul_inv]
  have hrpow : ((M ^ d : ℕ) : ℝ) ^ (((n : ℝ) - (m : ℝ)) * ((d : ℝ) + 1) / (d : ℝ)) =
      (K : ℝ)⁻¹ := by
    have hMR : (0 : ℝ) < M := Nat.cast_pos.2 hM0
    have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
    rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) d, ← Real.rpow_mul hMR.le]
    have hexp : (d : ℝ) * (((n : ℝ) - (m : ℝ)) * ((d : ℝ) + 1) / (d : ℝ)) =
        -(((m - n) * (d + 1) : ℕ) : ℝ) := by
      have hsub : (n : ℝ) - (m : ℝ) = -((m - n : ℕ) : ℝ) := by rw [Nat.cast_sub hnm]; ring
      rw [hsub]; push_cast; field_simp [hdR.ne']
    rw [hexp, Real.rpow_neg hMR.le, Real.rpow_natCast]
    dsimp only [K]; rw [Nat.cast_pow]
  have hKd : (K : ℝ) ^ (d - 1) * ((K : ℝ) ^ d)⁻¹ = (K : ℝ)⁻¹ := by
    have hpow : (K : ℝ) ^ d = (K : ℝ) ^ (d - 1) * (K : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hKpos.ne'), one_mul]
  calc (F.card : ℝ) * (gridSide d t M m) ^ d
      ≤ (3 * (Q : ℝ) ^ (d + 1) * (K : ℝ) ^ (d - 1)) * (gridSide d t M m) ^ d :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg (gridSide_nonneg d t M m) d)
    _ = 3 * (t : ℝ) ^ (-(d : ℤ)) *
          ((Q : ℝ) ^ (d + 1) * ((Q : ℝ) ^ (d + 1))⁻¹) *
          ((K : ℝ) ^ (d - 1) * ((K : ℝ) ^ d)⁻¹) := by
        rw [hside_pow]; ring
    _ = 3 * (t : ℝ) ^ (-(d : ℤ)) * (K : ℝ)⁻¹ := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hQpos.ne'), mul_one, hKd]
    _ = 3 * (t : ℝ) ^ (-(d : ℤ)) *
          ((M ^ d : ℕ) : ℝ) ^ (((n : ℝ) - (m : ℝ)) * ((d : ℝ) + 1) / (d : ℝ)) := by
        rw [hrpow]

end Papers.arxiv_2310_01947
