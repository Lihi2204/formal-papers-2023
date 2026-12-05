module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Espínola, Maria Japón, Daniel Souza,
   "Orbital Lipschitzian mappings and semigroup actions on metric spaces", arXiv:2306.14303,
   https://arxiv.org/abs/2306.14303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14303.LifschitzActions

/-!
# Strong-Orbit Lipschitzian Shift Map on the Unit Ball of `\ell^p`

This module formalizes the final example of Section 4 (L788--804) of Rafael Espínola, Maria Japón,
and Daniel Souza, *"Orbital Lipschitzian mappings and semigroup actions on metric spaces"*
(`arXiv:2306.14303`): the fixed-point-free shift map `T : B_{\ell_p} \to B_{\ell_p}` on the
closed unit ball of `\ell^p(\mathbb{N})` (`1 \le p < \infty`) sending `e_n \mapsto e_{n+1}` and all
non-basis points to `e_0`. We prove that `T` generates a strong-orbit `2^{1/p}`-Lipschitzian
semigroup action without common fixed points, establish the asymptotic orbit-distance limit
`\lim_{n \to \infty} \|x - e_n\|_p = (\|x\|_p^p + 1)^{1/p}`, deduce the optimality upper bound
`\kappa(B_{\ell_p}) \le 2^{1/p}` from Theorem `\ref{main}`, and exhibit the `p = 1` counterexample
`\kappa(B_{\ell_1}) = \kappa(\ell^1) = 1 < 2 = 2^{1/1}` to the reversed inequality
`\kappa(\ell_p) \ge 2^{1/p}` written in L796 of the preprint (see `README.md#formalization-notes`,
Item 1).

## Main declarations

- `Papers.«arxiv-2306.14303».lpBallBasisVec`: standard basis vectors in the closed unit ball
  `Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1`.
- `Papers.«arxiv-2306.14303».lpBallShiftMap`,
  `Papers.«arxiv-2306.14303».lpBallShiftMap_basisVec`,
  `Papers.«arxiv-2306.14303».lpBallShiftMap_of_not_basisVec`: the shift map on the closed unit
  ball of `\ell^p(\mathbb{N})`.
- `Papers.«arxiv-2306.14303».no_fixedPt_lpBallShiftMap`,
  `Papers.«arxiv-2306.14303».no_commonFixedPt_pnatAction_lpBallShiftMap`: absence of fixed points
  and common fixed points.
- `Papers.«arxiv-2306.14303».tendsto_dist_lpBallBasisVec`: convergence
  `\lim_{n \to \infty} \|x - e_n\|_p = (\|x\|_p^p + 1)^{1/p}` for every `x` in the closed unit ball
  of `\ell^p(\mathbb{N})` (`1 \le p < \infty`).
- `Papers.«arxiv-2306.14303».isStrongOrbitLipschitzAction_pnatAction_lpBallShiftMap`,
  `Papers.«arxiv-2306.14303».satisfiesLifschitzOrbitCondition_pnatAction_lpBallShiftMap`:
  strong-orbit `2^{1/p}`-Lipschitzianity and condition `(\ref{star})` for the iteration action of
  `lpBallShiftMap`.
- `Papers.«arxiv-2306.14303».lifschitzChar_closedBall_lp_le_rpow_two_inv`,
  `Papers.«arxiv-2306.14303».erratum_lifschitzChar_lp_one_lt_two`,
  `Papers.«arxiv-2306.14303».lifschitzChar_lp_top_eq_one_and_closedBall_lp_le`: upper bound
  `\kappa(B_{\ell_p}) \le 2^{1/p}` for `1 \le p < \infty` alongside `\kappa(\ell^\infty) = 1`
  and the `p = 1` counterexample `\kappa(\ell^1) = 1 < 2`.

## Source correspondence

- `main.tex`, Section 4, Example (L788--804):
  - Shift map `T : B_{\ell_p} \to B_{\ell_p}`:
    `Papers.«arxiv-2306.14303».lpBallBasisVec`, `Papers.«arxiv-2306.14303».lpBallShiftMap`.
  - Fixed-point freeness: `Papers.«arxiv-2306.14303».no_fixedPt_lpBallShiftMap`,
    `Papers.«arxiv-2306.14303».no_commonFixedPt_pnatAction_lpBallShiftMap`.
  - Asymptotic distance to basis vectors:
    `Papers.«arxiv-2306.14303».tendsto_dist_lpBallBasisVec`.
  - Strong-orbit `2^{1/p}`-Lipschitzianity & condition `(\ref{star})`:
    `Papers.«arxiv-2306.14303».isStrongOrbitLipschitzAction_pnatAction_lpBallShiftMap`,
    `Papers.«arxiv-2306.14303».satisfiesLifschitzOrbitCondition_pnatAction_lpBallShiftMap`.
  - Optimality bound `\kappa(B_{\ell_p}) \le 2^{1/p}`, `\kappa(\ell_\infty) = 1`, and `p = 1`
    counterexample: `Papers.«arxiv-2306.14303».lifschitzChar_closedBall_lp_le_rpow_two_inv`,
    `Papers.«arxiv-2306.14303».erratum_lifschitzChar_lp_one_lt_two`,
    `Papers.«arxiv-2306.14303».lifschitzChar_lp_top_eq_one_and_closedBall_lp_le`.
-/

@[expose] public section

namespace Papers.arxiv_2306_14303

open Filter Set Metric
open scoped ENNReal Topology

section LpBallShiftExample

/-- The `n`-th standard unit vector `e_n` inside the closed unit ball
`Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1`. -/
noncomputable def lpBallBasisVec (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1 :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ), by
    rw [Metric.mem_closedBall, dist_zero_right,
      lp.norm_single (hp := zero_lt_one.trans_le Fact.out)]
    norm_num⟩

/-- Definitional unfolding of `lpBallBasisVec`. -/
theorem lpBallBasisVec_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    (lpBallBasisVec p n : lp (fun _ : ℕ ↦ ℝ) p) = lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ) :=
  rfl

@[simp, grind =]
theorem lpBallBasisVec_apply_same (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    ((lpBallBasisVec p n : lp (fun _ : ℕ ↦ ℝ) p) n) = 1 := by
  simp [lpBallBasisVec_def]

@[simp, grind =]
theorem lpBallBasisVec_apply_of_ne (p : ℝ≥0∞) [Fact (1 ≤ p)] {n i : ℕ} (h : i ≠ n) :
    ((lpBallBasisVec p n : lp (fun _ : ℕ ↦ ℝ) p) i) = 0 := by
  simp [lpBallBasisVec_def, lp.single_apply, h]

theorem lpBallBasisVec_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (lpBallBasisVec p) := by
  intro m n hmn
  by_contra hne
  have h1 := congr_arg (fun x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1 ↦ (x.1 m)) hmn
  rw [lpBallBasisVec_apply_same, lpBallBasisVec_apply_of_ne p hne] at h1
  norm_num at h1

/-- The shift self-map on `Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1` sending each standard
basis vector `e_n` to `e_{n+1}` and every non-basis element to `e_0`. -/
noncomputable def lpBallShiftMap (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) :
    Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1 := by
  classical
  exact if h : ∃ n : ℕ, x = lpBallBasisVec p n then
    lpBallBasisVec p (Classical.choose h + 1)
  else
    lpBallBasisVec p 0

/-- Definitional unfolding of `lpBallShiftMap`. -/
theorem lpBallShiftMap_def (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) :
    lpBallShiftMap p x =
      by classical
         exact if h : ∃ n : ℕ, x = lpBallBasisVec p n then
           lpBallBasisVec p (Classical.choose h + 1)
         else
           lpBallBasisVec p 0 :=
  rfl

@[simp, grind =]
theorem lpBallShiftMap_basisVec (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    lpBallShiftMap p (lpBallBasisVec p n) = lpBallBasisVec p (n + 1) := by
  classical
  dsimp only [lpBallShiftMap]
  split_ifs with h
  · exact congrArg (fun k : ℕ ↦ lpBallBasisVec p (k + 1))
      (lpBallBasisVec_injective p (Classical.choose_spec h)).symm
  · exact absurd ⟨n, rfl⟩ h

/-- On any element not equal to a standard basis vector `lpBallBasisVec p n`, `lpBallShiftMap p`
takes the value `lpBallBasisVec p 0`. -/
theorem lpBallShiftMap_of_not_basisVec {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1}
    (hx : ∀ n : ℕ, x ≠ lpBallBasisVec p n) :
    lpBallShiftMap p x = lpBallBasisVec p 0 := by
  classical
  dsimp only [lpBallShiftMap]
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    exact absurd hn (hx n)
  · rfl

/-- Iterating `lpBallShiftMap p` `m` times on `lpBallBasisVec p n` gives
`lpBallBasisVec p (n + m)`. -/
theorem iterate_lpBallShiftMap_basisVec (p : ℝ≥0∞) [Fact (1 ≤ p)] (m n : ℕ) :
    (lpBallShiftMap p)^[m] (lpBallBasisVec p n) = lpBallBasisVec p (n + m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lpBallShiftMap_basisVec, Nat.add_assoc]

/-- For every `m ≥ 1` and every `x` outside `{lpBallBasisVec p n | n : ℕ}`,
`(lpBallShiftMap p)^[m] x = lpBallBasisVec p (m - 1)`. -/
theorem iterate_lpBallShiftMap_of_not_basisVec {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1}
    (hx : ∀ n : ℕ, x ≠ lpBallBasisVec p n) {m : ℕ} (hm : 1 ≤ m) :
    (lpBallShiftMap p)^[m] x = lpBallBasisVec p (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [Function.iterate_succ_apply, lpBallShiftMap_of_not_basisVec hx,
    iterate_lpBallShiftMap_basisVec]
  simp

/-- Every positive iterate of `lpBallShiftMap p` lands in the set of standard basis vectors. -/
theorem exists_iterate_lpBallShiftMap_eq_basisVec (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ r : ℕ, (lpBallShiftMap p)^[m] x = lpBallBasisVec p r := by
  by_cases hx : ∃ n : ℕ, x = lpBallBasisVec p n
  · obtain ⟨n, rfl⟩ := hx
    exact ⟨n + m, iterate_lpBallShiftMap_basisVec p m n⟩
  · push Not at hx
    exact ⟨m - 1, iterate_lpBallShiftMap_of_not_basisVec hx hm⟩

/-- The shift map `lpBallShiftMap p` has no fixed points on the closed unit ball of
`\ell^p(\mathbb{N})`. -/
theorem no_fixedPt_lpBallShiftMap (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) :
    ¬ Function.IsFixedPt (lpBallShiftMap p) x := by
  intro hfix
  by_cases hx : ∃ n : ℕ, x = lpBallBasisVec p n
  · obtain ⟨n, rfl⟩ := hx
    have heq : lpBallBasisVec p (n + 1) = lpBallBasisVec p n := by
      simpa [Function.IsFixedPt] using hfix
    have hnat : n + 1 = n := lpBallBasisVec_injective p heq
    omega
  · push Not at hx
    have heq : lpBallBasisVec p 0 = x := by
      simpa [Function.IsFixedPt, lpBallShiftMap_of_not_basisVec hx] using hfix
    exact hx 0 heq.symm

/-- The `Multiplicative ℕ+` iteration action of `lpBallShiftMap p` has no common fixed points. -/
theorem no_commonFixedPt_pnatAction_lpBallShiftMap (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) :
    ¬ @IsCommonFixedPt (Multiplicative ℕ+) _ _ (pnatAction (lpBallShiftMap p)) x := by
  intro hfix
  exact no_fixedPt_lpBallShiftMap p x (isCommonFixedPt_pnatAction_iff.mp hfix)

private lemma lp_toReal_pos {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpTop : p ≠ ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos ((zero_lt_one.trans_le hp1).ne') hpTop

private lemma isBounded_closedBall_lp_subset (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Set (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1)) :
    Bornology.IsBounded s := by
  refine (Metric.isBounded_iff_subset_closedBall
    (⟨0, by simp⟩ : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1)).mpr ⟨1, fun x _ ↦ ?_⟩
  rw [Metric.mem_closedBall, Subtype.dist_eq, dist_zero_right]
  have hx := x.2
  rwa [Metric.mem_closedBall, dist_zero_right] at hx

/-- For `1 ≤ p < \infty` and distinct indices `m ≠ n`, the distance between `lpBallBasisVec p m`
and `lpBallBasisVec p n` equals `2 ^ (1 / p.toReal)`. -/
theorem dist_lpBallBasisVec_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤) {m n : ℕ}
    (hmn : m ≠ n) :
    dist (lpBallBasisVec p m) (lpBallBasisVec p n) = (2 : ℝ) ^ (1 / p.toReal) := by
  have hq : 0 < p.toReal := lp_toReal_pos Fact.out hpTop
  change dist (lp.single (E := fun _ : ℕ ↦ ℝ) p m (1 : ℝ))
      (lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ)) =
    (2 : ℝ) ^ (1 / p.toReal)
  rw [dist_eq_norm]
  let f : ℕ → ℝ := fun i ↦ if i = m then 1 else -1
  have hsum_eq : ∑ i ∈ ({m, n} : Finset ℕ), lp.single (E := fun _ : ℕ ↦ ℝ) p i (f i) =
      lp.single (E := fun _ : ℕ ↦ ℝ) p m (1 : ℝ) -
        lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ) := by
    rw [Finset.sum_pair hmn]
    simp [f, hmn.symm, sub_eq_add_neg, lp.single_neg]
  have hnorm := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) hq f ({m, n} : Finset ℕ)
  rw [hsum_eq, Finset.sum_pair hmn] at hnorm
  have hnorm' :
      ‖lp.single (E := fun _ : ℕ ↦ ℝ) p m (1 : ℝ) -
          lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ)‖ ^ p.toReal = 2 := by
    simpa [f, hmn.symm, Real.norm_eq_abs, one_add_one_eq_two] using hnorm
  have hrpow := congrArg (fun t : ℝ ↦ t ^ (1 / p.toReal)) hnorm'
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one] at hrpow

/-- Asymptotic distance identity (L792): for every `x` in the closed unit ball of
`\ell^p(\mathbb{N})` (`1 \le p < \infty`), `dist x (lpBallBasisVec p n)` converges as `n → \infty`
to `(‖x‖ ^ p.toReal + 1) ^ (1 / p.toReal)`. -/
theorem tendsto_dist_lpBallBasisVec {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (x : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) :
    Filter.Tendsto (fun n : ℕ ↦ dist x (lpBallBasisVec p n)) Filter.atTop
      (𝓝 ((‖(x : lp (fun _ : ℕ ↦ ℝ) p)‖ ^ p.toReal + 1) ^ (1 / p.toReal))) := by
  set q : ℝ := p.toReal
  have hq : 0 < q := lp_toReal_pos Fact.out hpTop
  have hsumm : Summable (fun i : ℕ ↦ ‖(x.1 i)‖ ^ q) :=
    (lp.memℓp x.1).summable hq
  have hcoord_zero : Filter.Tendsto (fun n : ℕ ↦ (x.1 n : ℝ)) Filter.atTop (𝓝 0) := by
    have hpow0 : Filter.Tendsto (fun n : ℕ ↦ ‖(x.1 n)‖ ^ q) Filter.atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    have hnorm0 : Filter.Tendsto (fun n : ℕ ↦ ‖(x.1 n)‖) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (‖(x.1 n)‖ ^ q) ^ (1 / q)) Filter.atTop
          (𝓝 ((0 : ℝ) ^ (1 / q))) := hpow0.rpow_const (Or.inr (by positivity))
      rw [Real.zero_rpow (by positivity)] at h1
      refine h1.congr fun n ↦ ?_
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hpow_single : ∀ n : ℕ,
      dist x (lpBallBasisVec p n) ^ q =
        (∑' i : ℕ, ‖(x.1 i)‖ ^ q) - ‖(x.1 n)‖ ^ q + ‖(x.1 n) - 1‖ ^ q := by
    intro n
    change dist x.1 (lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ)) ^ q = _
    rw [dist_eq_norm, lp.norm_rpow_eq_tsum hq]
    have hsumm_diff :
        Summable (fun i : ℕ ↦ ‖((x.1 - lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ)) i)‖ ^ q) :=
      (lp.memℓp (x.1 - lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ))).summable hq
    have hsplit_diff := hsumm_diff.tsum_eq_add_tsum_ite n
    have hsplit_x := hsumm.tsum_eq_add_tsum_ite n
    have htail_eq :
        (∑' i : ℕ, if i = n then (0 : ℝ)
          else ‖((x.1 - lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ)) i)‖ ^ q) =
          ∑' i : ℕ, if i = n then (0 : ℝ) else ‖(x.1 i)‖ ^ q := by
      congr 1
      ext i
      by_cases hi : i = n
      · simp [hi]
      · simp [hi, lp.single_apply]
    have hat_n :
        ‖((x.1 - lp.single (E := fun _ : ℕ ↦ ℝ) p n (1 : ℝ)) n)‖ ^ q = ‖(x.1 n) - 1‖ ^ q := by
      simp
    rw [hsplit_diff, htail_eq, hat_n]
    linarith
  have htsum_eq : (∑' i : ℕ, ‖(x.1 i)‖ ^ q) = ‖x.1‖ ^ q :=
    (lp.norm_rpow_eq_tsum hq x.1).symm
  have htend_pow : Filter.Tendsto (fun n : ℕ ↦ dist x (lpBallBasisVec p n) ^ q) Filter.atTop
      (𝓝 (‖x.1‖ ^ q + 1)) := by
    have hterm1 : Filter.Tendsto (fun n : ℕ ↦ (∑' i : ℕ, ‖(x.1 i)‖ ^ q) - ‖(x.1 n)‖ ^ q)
        Filter.atTop (𝓝 ((∑' i : ℕ, ‖(x.1 i)‖ ^ q) - 0)) :=
      tendsto_const_nhds.sub hsumm.tendsto_atTop_zero
    have hterm2 : Filter.Tendsto (fun n : ℕ ↦ ‖(x.1 n) - 1‖ ^ q) Filter.atTop
        (𝓝 (‖(0 : ℝ) - 1‖ ^ q)) :=
      ((hcoord_zero.sub tendsto_const_nhds).norm).rpow_const (Or.inr hq.le)
    have hlim_val : ((∑' i : ℕ, ‖(x.1 i)‖ ^ q) - 0) + ‖(0 : ℝ) - 1‖ ^ q = ‖x.1‖ ^ q + 1 := by
      rw [htsum_eq]
      simp [Real.one_rpow]
    simpa only [hpow_single, hlim_val] using hterm1.add hterm2
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (dist x (lpBallBasisVec p n) ^ q) ^ (1 / q))
      Filter.atTop (𝓝 ((‖x.1‖ ^ q + 1) ^ (1 / q))) :=
    htend_pow.rpow_const (Or.inr (by positivity))
  refine h1.congr fun n ↦ ?_
  rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Every point `x` in the closed unit ball of `\ell^p(\mathbb{N})` (`1 \le p < \infty`) has
relative radius at least `1` with respect to every forward orbit of `lpBallShiftMap p`. -/
theorem one_le_relRadius_iterOrbit_lpBallShiftMap {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (x y : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) :
    1 ≤ relRadius x (iterOrbit (lpBallShiftMap p) y) := by
  set q : ℝ := p.toReal
  have hq : 0 < q := lp_toReal_pos Fact.out hpTop
  obtain ⟨r, hr⟩ := exists_iterate_lpBallShiftMap_eq_basisVec p y le_rfl
  have hsub : Filter.Tendsto (fun k : ℕ ↦ dist x (lpBallBasisVec p (r + k))) Filter.atTop
      (𝓝 ((‖x.1‖ ^ q + 1) ^ (1 / q))) :=
    (tendsto_dist_lpBallBasisVec hpTop x).comp
      ((tendsto_add_atTop_nat r).congr fun k ↦ Nat.add_comm k r)
  have hbd : Bornology.IsBounded (iterOrbit (lpBallShiftMap p) y) :=
    isBounded_closedBall_lp_subset p _
  have hle_lim : (‖x.1‖ ^ q + 1) ^ (1 / q) ≤ relRadius x (iterOrbit (lpBallShiftMap p) y) := by
    refine le_of_tendsto' hsub fun k ↦ ?_
    have hmem : lpBallBasisVec p (r + k) ∈ iterOrbit (lpBallShiftMap p) y := by
      refine mem_iterOrbit_iff.mpr ⟨k + 1, ?_⟩
      rw [Function.iterate_add_apply, hr, iterate_lpBallShiftMap_basisVec]
    exact dist_le_relRadius_of_isBounded hbd hmem
  have hone_le : (1 : ℝ) ≤ (‖x.1‖ ^ q + 1) ^ (1 / q) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / q) := (Real.one_rpow _).symm
      _ ≤ (‖x.1‖ ^ q + 1) ^ (1 / q) :=
        Real.rpow_le_rpow zero_le_one (by linarith [Real.rpow_nonneg (norm_nonneg x.1) q])
          (by positivity)
  exact hone_le.trans hle_lim

/-- For every `n ≥ 1` and all `x, y` in the closed unit ball of `\ell^p(\mathbb{N})`,
`relRadius (T^[n] x) (iterOrbit T (T^[n] y)) = 2 ^ (1 / p.toReal)`. -/
theorem relRadius_iterate_lpBallShiftMap_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (x y : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) {n : ℕ} (hn : 1 ≤ n) :
    relRadius ((lpBallShiftMap p)^[n] x)
        (iterOrbit (lpBallShiftMap p) ((lpBallShiftMap p)^[n] y)) =
      (2 : ℝ) ^ (1 / p.toReal) := by
  have hq : 0 < p.toReal := lp_toReal_pos Fact.out hpTop
  have hpow_nn : 0 ≤ (2 : ℝ) ^ (1 / p.toReal) := Real.rpow_nonneg zero_le_two _
  obtain ⟨a, ha⟩ := exists_iterate_lpBallShiftMap_eq_basisVec p x hn
  obtain ⟨b, hb⟩ := exists_iterate_lpBallShiftMap_eq_basisVec p y hn
  have hbd : Bornology.IsBounded
      (iterOrbit (lpBallShiftMap p) ((lpBallShiftMap p)^[n] y)) :=
    isBounded_closedBall_lp_subset p _
  refine le_antisymm ?_ ?_
  · refine (relRadius_le_iff_of_isBounded hbd hpow_nn).mpr fun z hz ↦ ?_
    obtain ⟨m, rfl⟩ := mem_iterOrbit_iff.mp hz
    rw [ha, hb, iterate_lpBallShiftMap_basisVec]
    by_cases hab : a = b + m
    · rw [hab, dist_self]
      exact hpow_nn
    · rw [dist_lpBallBasisVec_eq hpTop hab]
  · have hmem : lpBallBasisVec p (b + (a + 1)) ∈
        iterOrbit (lpBallShiftMap p) ((lpBallShiftMap p)^[n] y) := by
      refine mem_iterOrbit_iff.mpr ⟨a + 1, ?_⟩
      rw [hb, iterate_lpBallShiftMap_basisVec]
    have hne : a ≠ b + (a + 1) := by omega
    calc (2 : ℝ) ^ (1 / p.toReal)
        = dist (lpBallBasisVec p a) (lpBallBasisVec p (b + (a + 1))) :=
          (dist_lpBallBasisVec_eq hpTop hne).symm
      _ = dist ((lpBallShiftMap p)^[n] x) (lpBallBasisVec p (b + (a + 1))) := by rw [ha]
      _ ≤ relRadius ((lpBallShiftMap p)^[n] x)
            (iterOrbit (lpBallShiftMap p) ((lpBallShiftMap p)^[n] y)) :=
          dist_le_relRadius_of_isBounded hbd hmem

/-- Example (L788--804): for `1 ≤ p < \infty`, the `Multiplicative ℕ+` iteration semigroup action
of `lpBallShiftMap p` on `Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1` is strong-orbit
`(2 ^ (1 / p.toReal))`-Lipschitzian. -/
theorem isStrongOrbitLipschitzAction_pnatAction_lpBallShiftMap {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpTop : p ≠ ⊤) :
    @IsStrongOrbitLipschitzAction (Multiplicative ℕ+)
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) _ _
      (pnatAction (lpBallShiftMap p)) ((2 : ℝ) ^ (1 / p.toReal)) := by
  let _ : SemigroupAction (Multiplicative ℕ+)
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) := pnatAction (lpBallShiftMap p)
  have hpow_nn : 0 ≤ (2 : ℝ) ^ (1 / p.toReal) := Real.rpow_nonneg zero_le_two _
  refine (isStrongOrbitLipschitzAction_iff_relRadius_of_isBounded hpow_nn
    fun _ ↦ isBounded_closedBall_lp_subset p _).mpr fun s x y ↦ ?_
  rw [← iterOrbit_eq_actionOrbit, ← iterOrbit_eq_actionOrbit]
  set n : ℕ := (s.toAdd : ℕ)
  have hn : 1 ≤ n := s.toAdd.pos
  change relRadius ((lpBallShiftMap p)^[n] x)
      (iterOrbit (lpBallShiftMap p) ((lpBallShiftMap p)^[n] y)) ≤
    (2 : ℝ) ^ (1 / p.toReal) * relRadius x (iterOrbit (lpBallShiftMap p) y)
  rw [relRadius_iterate_lpBallShiftMap_eq hpTop x y hn]
  calc (2 : ℝ) ^ (1 / p.toReal) = (2 : ℝ) ^ (1 / p.toReal) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ (1 / p.toReal) * relRadius x (iterOrbit (lpBallShiftMap p) y) :=
        mul_le_mul_of_nonneg_left (one_le_relRadius_iterOrbit_lpBallShiftMap hpTop x y) hpow_nn

/-- The `Multiplicative ℕ+` iteration action of `lpBallShiftMap p` satisfies condition
`(\ref{star})` (`SatisfiesLifschitzOrbitCondition`) with constant `k = 2 ^ (1 / p.toReal)`. -/
theorem satisfiesLifschitzOrbitCondition_pnatAction_lpBallShiftMap {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpTop : p ≠ ⊤) :
    @SatisfiesLifschitzOrbitCondition (Multiplicative ℕ+)
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) _ _
      (pnatAction (lpBallShiftMap p)) ((2 : ℝ) ^ (1 / p.toReal)) :=
  @IsStrongOrbitLipschitzAction.satisfiesLifschitzOrbitCondition (Multiplicative ℕ+)
    (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) _ _ (pnatAction (lpBallShiftMap p)) _
    (isStrongOrbitLipschitzAction_pnatAction_lpBallShiftMap hpTop)

/-- Sharp optimality bound for Theorem `\ref{main}` on `B_{\ell_p}` (Section 4, L788--796):
for every `1 ≤ p < \infty`, the existence of the fixed-point-free strong-orbit
`2^{1/p}`-Lipschitzian shift map on `Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1` implies
`\kappa(B_{\ell_p}) \le 2^{1/p}`. -/
theorem lifschitzChar_closedBall_lp_le_rpow_two_inv {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤) :
    lifschitzChar (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / p.toReal)) := by
  by_contra hlt
  push Not at hlt
  have : CompleteSpace (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have hbd : ∃ x₀ : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1,
      Bornology.IsBounded (@actionOrbit (Multiplicative ℕ+) _ _
        (pnatAction (lpBallShiftMap p)) x₀) :=
    ⟨lpBallBasisVec p 0, isBounded_closedBall_lp_subset p _⟩
  obtain ⟨z, hz⟩ := @commonFixedPt_of_isStrongOrbitLipschitzAction_lt_lifschitzChar
    (Multiplicative ℕ+) (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) _ _ _
    (pnatAction (lpBallShiftMap p)) ((2 : ℝ) ^ (1 / p.toReal))
    (isStrongOrbitLipschitzAction_pnatAction_lpBallShiftMap hpTop) hlt hbd
  exact no_commonFixedPt_pnatAction_lpBallShiftMap p z hz

/-- Counterexample at `p = 1` to the reversed inequality `\kappa(\ell_p) \ge 2^{1/p}` written
in Section 4 (L796): both `\ell^1(\mathbb{N})` and its closed unit ball have Lifschitz
characteristic `1 < 2 = 2^{1/1}`. -/
theorem erratum_lifschitzChar_lp_one_lt_two :
    lifschitzChar (lp (fun _ : ℕ ↦ ℝ) 1) <
      ENNReal.ofReal ((2 : ℝ) ^ (1 / (1 : ℝ≥0∞).toReal)) ∧
    lifschitzChar (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) <
      ENNReal.ofReal ((2 : ℝ) ^ (1 / (1 : ℝ≥0∞).toReal)) := by
  rw [lifschitzChar_lp_one_eq_one, lifschitzChar_closedBall_lp_one_eq_one]
  norm_num

/-- Summary of L796: `\kappa(\ell^\infty) = 1` while `\kappa(B_{\ell_p}) \le 2^{1/p}` for every
`1 ≤ p < \infty`. -/
theorem lifschitzChar_lp_top_eq_one_and_closedBall_lp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpTop : p ≠ ⊤) :
    lifschitzChar (lp (fun _ : ℕ ↦ ℝ) ⊤) = 1 ∧
      lifschitzChar (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 / p.toReal)) :=
  ⟨lifschitzChar_lp_top_eq_one, lifschitzChar_closedBall_lp_le_rpow_two_inv hpTop⟩

end LpBallShiftExample

end Papers.arxiv_2306_14303
