module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Binghui Peng, "Memory-Query
   Tradeoffs for Randomized Convex Optimization", arXiv:2306.12534v1,
   https://arxiv.org/abs/2306.12534v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_12534.Encoding
public import Papers.arxiv_2306_12534.SuccinctTable

import Papers.arxiv_2306_12534.Concentration
import Papers.arxiv_2306_12534.RLI

/-!
# Encoding Coverage Lower Bound and COVG Contradiction (Section 4.3)

This module proves the second half of Section 4.3 (`main.tex:1455-1580`) of Xi Chen and Binghui
Peng, *Memory-Query Tradeoffs for Randomized Convex Optimization* (`arXiv:2306.12534`):

- `ballOrthSubmatrices` ($\widetilde{\mathcal{I}}_{h+1, \mathbf{x}_1, \dots, \mathbf{x}_L}$,
  `main.tex:1490`) and `card_ballOrthSubmatrices_le` (Lemma \ref{lem:num-row},
  `main.tex:1486-1518`): counting sign matrices approximately orthogonal to balls around an
  $(\alpha_h / 4)$-RLI sequence via Lemma \ref{lem:rli} (`RLI.lean`) and Lemma
  \ref{lem:projection-prob} (`Concentration.lean`).
- `card_validSubmatrices_le` (Lemma \ref{lem:size-s}, `main.tex:1462-1466, 1522-1550`): upper
  bound on $|\mathcal{S}_{\mathbf{M}, P_{h+1}, \mathbf{A}_{h+1,1}}|$ in terms of the
  $\alpha_{h+1}$-cover size $\widehat{N}_{h+1}$.
- `niceMatrices_subset_encodedSet` (Lemma \ref{lem:lower-size}, `main.tex:1318-1321, 1352-1579`):
  induction across levels $h = 0, \dots, H$ showing $\widetilde{\mathcal{A}} \subseteq
  \mathcal{A}$.
- `covg_no_protocol_of_schedule`: non-asymptotic contradiction combining Lemma
  \ref{lem:exist-v}, Lemma \ref{lem:upper-size}, and Lemma \ref{lem:lower-size}.
-/

public section

noncomputable section

open ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2306_12534

/-! ### 1. Lemma 4.16 (`lem:num-row`): Number of Orthogonal Sign Submatrices -/

/-- The perturbed orthogonal submatrix set $\widetilde{\mathcal{I}}_{h+1, \mathbf{x}_1, \dots,
\mathbf{x}_L}$ (`main.tex:1490`): all `s_h × d` sign matrices `B` admitting a perturbation
`x'` with `‖x' i - x i‖ ≤ 2 * α_next` and `‖B x' i‖_∞ ≤ ξ'` for every `i : Fin L`. -/
def ballOrthSubmatrices {d L : ℕ} (s_h : ℕ) (ξ' α_next : ℝ)
    (x : Fin L → EuclideanSpace ℝ (Fin d)) : Finset (SignMatrix s_h d) :=
  let _ : DecidablePred (fun B : SignMatrix s_h d =>
    ∃ x' : Fin L → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin L, ‖x' i - x i‖ ≤ 2 * α_next) ∧
      ∀ i : Fin L, matMulInfNorm B (x' i) ≤ ξ') := Classical.decPred _
  Finset.univ.filter fun B : SignMatrix s_h d =>
    ∃ x' : Fin L → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin L, ‖x' i - x i‖ ≤ 2 * α_next) ∧
      ∀ i : Fin L, matMulInfNorm B (x' i) ≤ ξ'

/-- Membership characterization for `ballOrthSubmatrices`. -/
theorem mem_ballOrthSubmatrices_iff {d L : ℕ} (s_h : ℕ) (ξ' α_next : ℝ)
    (x : Fin L → EuclideanSpace ℝ (Fin d)) {B : SignMatrix s_h d} :
    B ∈ ballOrthSubmatrices s_h ξ' α_next x ↔
      ∃ x' : Fin L → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin L, ‖x' i - x i‖ ≤ 2 * α_next) ∧
        ∀ i : Fin L, matMulInfNorm B (x' i) ≤ ξ' := by
  classical
  simp [ballOrthSubmatrices]

/-- **Lemma \ref{lem:num-row} (`main.tex:1486-1518`)**: for `2 ≤ d`, `2000000 ≤ L ≤ d`,
an `(α_prev / 4)`-RLI sequence `x` (`0 < α_prev ≤ 1`), and parameters satisfying
`(32 * d / α_prev^2) * (ξ' + 2 * α_next * √d) ≤ 1 / 2`, we have
`|(ballOrthSubmatrices s_h ξ' α_next x)| ≤ 2^(s_h * d) * exp (-s_h * L / 1000000)`. -/
theorem card_ballOrthSubmatrices_le {d L : ℕ} (hd : 2 ≤ d) (hL : 2000000 ≤ L) (hLd : L ≤ d)
    (s_h : ℕ) {α_prev α_next ξ' : ℝ} (hα0 : 0 < α_prev) (hα1 : α_prev ≤ 1)
    (x : Fin L → EuclideanSpace ℝ (Fin d)) (hx : IsRLI (α_prev / 4) x)
    (hsmall : (32 * (d : ℝ) / α_prev ^ 2) * (ξ' + 2 * α_next * Real.sqrt d) ≤ 1 / 2) :
    ((ballOrthSubmatrices s_h ξ' α_next x).card : ℝ) ≤
      (2 : ℝ) ^ (s_h * d) * Real.exp (-((s_h : ℝ) * (L : ℝ) / 1000000)) := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hL1 : 1 ≤ L := by omega
  set r := L / 2
  have hr_pos : 1 ≤ r := by omega
  have hr_pos_r : (0 : ℝ) < r := by exact_mod_cast hr_pos
  -- Step 1: Apply Footnote 3 (`rli_to_projection_bound`) and Lemma A.4.
  set δ : ℝ := (α_prev / 4) ^ 2 / 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have : α_prev ^ 2 ≤ 1 := by nlinarith
    dsimp only [δ]; nlinarith
  have hproj : ∀ i : Fin L, ‖(prefixSpan x i).starProjection (x i)‖ ≤ 1 - δ := fun i =>
    rli_to_projection_bound (by positivity) (by linarith) hx i
  obtain ⟨U, hU_orth, hU_bound⟩ :=
    rli_orthonormal_subspace hL1 hLd hδ0 hδ1 x (isRLI_iff.mp hx).1 hproj
  have hd_div_δ : (d : ℝ) / δ = 32 * (d : ℝ) / α_prev ^ 2 := by
    dsimp only [δ]; field_simp [hα0.ne']; ring
  -- Step 2: Every row of `B ∈ ballOrthSubmatrices` has `‖Uᵀ *ᵥ r_sphere‖² ≤ r / (2 d)`.
  let R_or : Finset (Fin d → Bool) := Finset.univ.filter fun v : Fin d → Bool =>
    ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
        (Uᵀ *ᵥ (rademacherSphereVec d v).ofLp)‖ ^ 2 ≤ (r : ℝ) / (2 * (d : ℝ))
  have hrow_mem : ∀ B ∈ ballOrthSubmatrices s_h ξ' α_next x, ∀ idx : Fin s_h, B idx ∈ R_or := by
    intro B hB idx
    obtain ⟨x', hdist, hBx'⟩ := (mem_ballOrthSubmatrices_iff s_h ξ' α_next x).mp hB
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    set rvec : EuclideanSpace ℝ (Fin d) := rademacherEuclideanVec (Fin d) (B idx)
    have hrvec_norm : ‖rvec‖ = Real.sqrt d := by
      have := norm_rowVec B idx
      rwa [rowVec_eq_rademacher] at this
    have hsup_le : Finset.univ.sup'
        (⟨⟨0, hL1⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin L)).Nonempty)
        (fun i : Fin L => |⟪x i, rvec⟫_ℝ|) ≤ ξ' + 2 * α_next * Real.sqrt d := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      have h1 : |⟪x' i, rvec⟫_ℝ| ≤ ξ' := by
        rw [real_inner_comm]
        have hle := abs_inner_rowVec_le_matMulInfNorm B (x' i) idx
        rw [rowVec_eq_rademacher] at hle
        exact hle.trans (hBx' i)
      have h2 : |⟪x i - x' i, rvec⟫_ℝ| ≤ 2 * α_next * Real.sqrt d := by
        calc
          |⟪x i - x' i, rvec⟫_ℝ|
              ≤ ‖x i - x' i‖ * ‖rvec‖ := abs_real_inner_le_norm _ _
          _ = ‖x' i - x i‖ * Real.sqrt d := by rw [norm_sub_rev, hrvec_norm]
          _ ≤ (2 * α_next) * Real.sqrt d := mul_le_mul_of_nonneg_right (hdist i) hsqrt_pos.le
      have hsplit : ⟪x i, rvec⟫_ℝ = ⟪x' i, rvec⟫_ℝ + ⟪x i - x' i, rvec⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel]
      rw [hsplit]
      linarith [abs_add_le ⟪x' i, rvec⟫_ℝ ⟪x i - x' i, rvec⟫_ℝ]
    have hcoord_rvec : ∀ j : Fin r, |(Uᵀ *ᵥ rvec.ofLp) j| ≤ 1 / 2 := fun j => by
      have hb := hU_bound rvec j
      rw [hd_div_δ] at hb
      exact hb.trans ((mul_le_mul_of_nonneg_left hsup_le (by positivity)).trans hsmall)
    have hsphere_mulVec : Uᵀ *ᵥ (rademacherSphereVec d (B idx)).ofLp =
        (Real.sqrt d)⁻¹ • (Uᵀ *ᵥ rvec.ofLp) := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        rademacherSphereVec_def, rvec]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change Uᵀ j a * ((Real.sqrt d)⁻¹ * rademacherEuclideanVec (Fin d) (B idx) a) = _
      ring
    rw [hsphere_mulVec, EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin r, ‖((EuclideanSpace.equiv (Fin r) ℝ).symm
          ((Real.sqrt d)⁻¹ • (Uᵀ *ᵥ rvec.ofLp))) j‖ ^ 2
          = ∑ j : Fin r, ((Real.sqrt d)⁻¹ * |(Uᵀ *ᵥ rvec.ofLp) j|) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            change ‖(Real.sqrt d)⁻¹ * (Uᵀ *ᵥ rvec.ofLp) j‖ ^ 2 = _
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
      _ ≤ ∑ _j : Fin r, ((Real.sqrt d)⁻¹ * (1 / 2)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            exact mul_le_mul_of_nonneg_left (hcoord_rvec j) (inv_nonneg.mpr hsqrt_pos.le)
      _ = (r : ℝ) * ((Real.sqrt d)⁻¹ * (1 / 2)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (r : ℝ) / (4 * (d : ℝ)) := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]; ring
      _ ≤ (r : ℝ) / (2 * (d : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  -- Step 3: Bound `R_or.card` using Lemma A.3 (`rademacher_projection_concentration`).
  have hRor_card : (R_or.card : ℝ) ≤ (2 : ℝ) ^ d * Real.exp (-((L : ℝ) / 1000000)) := by
    have hconc := rademacher_projection_concentration (by omega : 0 < d) hr_pos U hU_orth
      (t := (r : ℝ) / (2 * (d : ℝ))) (by positivity)
    have himp : ∀ v : Fin d → Bool,
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ (rademacherSphereVec d v).ofLp)‖ ^ 2 ≤
          (r : ℝ) / (2 * (d : ℝ)) →
        (r : ℝ) / (2 * (d : ℝ)) ≤
          |‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ (rademacherSphereVec d v).ofLp)‖ ^ 2 -
            (r : ℝ) / (d : ℝ)| := by
      intro v hv
      have h1 : (r : ℝ) / (2 * (d : ℝ)) ≤ (r : ℝ) / (d : ℝ) -
          ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ (rademacherSphereVec d v).ofLp)‖ ^ 2 := by
        have : (r : ℝ) / (d : ℝ) = 2 * ((r : ℝ) / (2 * (d : ℝ))) := by ring
        linarith
      have hneg := neg_le_abs
        (‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ (rademacherSphereVec d v).ofLp)‖ ^ 2 -
          (r : ℝ) / (d : ℝ))
      linarith
    have hprob_le : uniformProb (fun v : Fin d → Bool =>
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ (rademacherSphereVec d v).ofLp)‖ ^ 2 ≤
          (r : ℝ) / (2 * (d : ℝ))) ≤
        Real.exp (-((L : ℝ) / 1000000)) := by
      have hmin_ge : (r : ℝ) / 64 ≤
          min ((d : ℝ) ^ 2 * ((r : ℝ) / (2 * (d : ℝ))) ^ 2 / (16 * (r : ℝ)))
            ((d : ℝ) * ((r : ℝ) / (2 * (d : ℝ))) / 4) := by
        refine le_min ?_ ?_
        · have heq : (d : ℝ) ^ 2 * ((r : ℝ) / (2 * (d : ℝ))) ^ 2 / (16 * (r : ℝ)) =
              (r : ℝ) / 64 := by
            field_simp [hd_pos.ne', hr_pos_r.ne']
            ring
          rw [heq]
        · have heq : (d : ℝ) * ((r : ℝ) / (2 * (d : ℝ))) / 4 = (r : ℝ) / 8 := by
            field_simp [hd_pos.ne']
            ring
          rw [heq]
          linarith
      have hr_lb : (9 : ℝ) * (L : ℝ) ≤ 20 * (r : ℝ) := by
        have hnat : 9 * L ≤ 20 * r := by omega
        exact_mod_cast hnat
      have h2_le_exp : (2 : ℝ) ≤ Real.exp ((L : ℝ) / 1000000) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h1L : (1 : ℝ) ≤ (L : ℝ) / 1000000 := by
          have : (1000000 : ℝ) ≤ L := by exact_mod_cast (by omega : 1000000 ≤ L)
          linarith
        exact h2e.trans (Real.exp_le_exp.mpr h1L)
      have hexp_bound : 2 * Real.exp (-(1 / 3200 : ℝ) * ((r : ℝ) / 64)) ≤
          Real.exp (-((L : ℝ) / 1000000)) := by
        have hexp_cmp : -(1 / 3200 : ℝ) * ((r : ℝ) / 64) ≤ -(2 * ((L : ℝ) / 1000000)) := by
          linarith
        calc
          2 * Real.exp (-(1 / 3200 : ℝ) * ((r : ℝ) / 64))
              ≤ Real.exp ((L : ℝ) / 1000000) * Real.exp (-(2 * ((L : ℝ) / 1000000))) :=
                mul_le_mul h2_le_exp (Real.exp_le_exp.mpr hexp_cmp) (Real.exp_nonneg _)
                  (Real.exp_nonneg _)
          _ = Real.exp (-((L : ℝ) / 1000000)) := by
                rw [← Real.exp_add]; congr 1; ring
      refine ((uniformProb_mono himp).trans hconc).trans ?_
      have hmono : 2 * Real.exp (-(1 / 3200 : ℝ) *
          min ((d : ℝ) ^ 2 * ((r : ℝ) / (2 * (d : ℝ))) ^ 2 / (16 * (r : ℝ)))
            ((d : ℝ) * ((r : ℝ) / (2 * (d : ℝ))) / 4)) ≤
          2 * Real.exp (-(1 / 3200 : ℝ) * ((r : ℝ) / 64)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        linarith
      exact hmono.trans hexp_bound
    rw [uniformProb_eq_div, countPred_eq_card_filter] at hprob_le
    have hcard_fin : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by
      simp [Fintype.card_pi]
    rw [hcard_fin, div_le_iff₀ (by positivity)] at hprob_le
    simpa only [R_or, mul_comm ((2 : ℝ) ^ d)] using hprob_le
  -- Step 4: Every `B ∈ ballOrthSubmatrices` has all `s_h` rows in `R_or`.
  have hsub : ballOrthSubmatrices s_h ξ' α_next x ⊆
      Fintype.piFinset (fun _ : Fin s_h => R_or) := by
    intro B hB
    rw [Fintype.mem_piFinset]
    exact hrow_mem B hB
  have hcard_le : ((ballOrthSubmatrices s_h ξ' α_next x).card : ℝ) ≤ (R_or.card : ℝ) ^ s_h := by
    have hnat : (ballOrthSubmatrices s_h ξ' α_next x).card ≤ R_or.card ^ s_h := by
      calc
        (ballOrthSubmatrices s_h ξ' α_next x).card
            ≤ (Fintype.piFinset (fun _ : Fin s_h => R_or)).card := Finset.card_le_card hsub
        _ = R_or.card ^ s_h := by simp [Fintype.card_piFinset]
    exact_mod_cast hnat
  calc
    ((ballOrthSubmatrices s_h ξ' α_next x).card : ℝ)
        ≤ (R_or.card : ℝ) ^ s_h := hcard_le
    _ ≤ ((2 : ℝ) ^ d * Real.exp (-((L : ℝ) / 1000000))) ^ s_h :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hRor_card s_h
    _ = (2 : ℝ) ^ (s_h * d) * Real.exp (-((s_h : ℝ) * (L : ℝ) / 1000000)) := by
          rw [mul_pow, ← pow_mul, mul_comm d s_h, ← Real.exp_nat_mul]
          congr 2; ring

/-! ### 2. Lemma 4.15 (`lem:size-s`): Upper Bound on `|validSubmatrices|` -/

/-- **Lemma \ref{lem:size-s} (`main.tex:1462-1466, 1522-1550`)**: for `2 ≤ d`, `2000000 ≤ L ≤ d`,
`0 < α_prev ≤ 1`, `0 ≤ α_next`, `0 ≤ ξ'`, and
`(32 * d / α_prev^2) * (ξ' + 2 * α_next * √d) ≤ 1 / 2`, we have
`|validSubmatrices| ≤ N̂^L * 2^(s_h * d) * exp (-s_h * L / 1000000)` where
`N̂ = (alphaCover (orthEntries P ξ' M A₁ V) α_next).card`. -/
theorem card_validSubmatrices_le {d k n m₁ : ℕ} (hd : 2 ≤ d)
    (s_h L : ℕ) (hL : 2000000 ≤ L) (hLd : L ≤ d)
    (P : DetCOVGProtocol d k n) {ξ' α_prev α_next : ℝ}
    (hα0 : 0 < α_prev) (hα1 : α_prev ≤ 1) (hαn : 0 ≤ α_next)
    (V : Finset (Fin d → Bool)) (M : Fin (d * k) → Bool) (A₁ : SignMatrix m₁ d)
    (hsmall : (32 * (d : ℝ) / α_prev ^ 2) * (ξ' + 2 * α_next * Real.sqrt d) ≤ 1 / 2) :
    ((validSubmatrices s_h L P ξ' (α_prev / 4) V M A₁).card : ℝ) ≤
      ((alphaCover (orthEntries P ξ' M A₁ V) α_next).card : ℝ) ^ L *
        ((2 : ℝ) ^ (s_h * d) * Real.exp (-((s_h : ℝ) * (L : ℝ) / 1000000))) := by
  classical
  set N_set : Finset (EuclideanSpace ℝ (Fin d)) := alphaCover (orthEntries P ξ' M A₁ V) α_next
  let HasRep : (Fin L → {z // z ∈ N_set}) → Prop := fun z =>
    ∃ y : Fin L → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin L, y i ∈ orthEntries P ξ' M A₁ V) ∧
      (∀ i : Fin L, ‖y i - (z i).1‖ ≤ α_next) ∧
      IsRLI (α_prev / 4) y
  let Z_good : Finset (Fin L → {z // z ∈ N_set}) := Finset.univ.filter HasRep
  let rep : (z : Fin L → {z // z ∈ N_set}) → EuclideanSpace ℝ (Fin d) →
      (Fin L → EuclideanSpace ℝ (Fin d)) := fun z _ =>
    if h : HasRep z then Classical.choose h else fun _ => 0
  have hsub : validSubmatrices s_h L P ξ' (α_prev / 4) V M A₁ ⊆
      Z_good.biUnion fun z => ballOrthSubmatrices s_h ξ' α_next (rep z 0) := by
    intro B hB
    obtain ⟨x, hx_orth, hx_rli, hBx⟩ :=
      (mem_validSubmatrices_iff s_h L P ξ' (α_prev / 4) V M A₁).mp hB
    -- Approximate each `x i` by a point `z i ∈ N_set` within distance `α_next`.
    have hex_z : ∀ i : Fin L, ∃ w : {w // w ∈ N_set}, ‖x i - w.1‖ ≤ α_next := fun i => by
      obtain ⟨w, hw, hd_w⟩ := exists_mem_alphaCover_dist_le hαn (hx_orth i)
      exact ⟨⟨w, hw⟩, hd_w⟩
    let z : Fin L → {w // w ∈ N_set} := fun i => Classical.choose (hex_z i)
    have hz_dist : ∀ i : Fin L, ‖x i - (z i).1‖ ≤ α_next := fun i =>
      Classical.choose_spec (hex_z i)
    have hz_has : HasRep z := ⟨x, hx_orth, hz_dist, hx_rli⟩
    have hz_mem : z ∈ Z_good := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_has⟩
    refine Finset.mem_biUnion.mpr ⟨z, hz_mem, ?_⟩
    rw [mem_ballOrthSubmatrices_iff]
    refine ⟨x, fun i => ?_, hBx⟩
    have hrep_eq : rep z 0 = Classical.choose hz_has := by simp [rep, hz_has]
    rw [hrep_eq]
    have hspec := Classical.choose_spec hz_has
    have htri : x i - Classical.choose hz_has i =
        (x i - (z i).1) - (Classical.choose hz_has i - (z i).1) := by abel
    rw [htri]
    calc
      ‖(x i - (z i).1) - (Classical.choose hz_has i - (z i).1)‖
          ≤ ‖x i - (z i).1‖ + ‖Classical.choose hz_has i - (z i).1‖ := norm_sub_le _ _
      _ ≤ α_next + α_next := add_le_add (hz_dist i) (hspec.2.1 i)
      _ = 2 * α_next := by ring
  have hcard_Z : (Z_good.card : ℝ) ≤ (N_set.card : ℝ) ^ L := by
    have hnat : Z_good.card ≤ N_set.card ^ L := by
      calc
        Z_good.card ≤ Fintype.card (Fin L → {z // z ∈ N_set}) :=
          (Finset.card_filter_le _ _).trans_eq Finset.card_univ
        _ = N_set.card ^ L := by simp [Fintype.card_pi]
    exact_mod_cast hnat
  have hbi : ((validSubmatrices s_h L P ξ' (α_prev / 4) V M A₁).card : ℝ) ≤
      ∑ z ∈ Z_good, ((ballOrthSubmatrices s_h ξ' α_next (rep z 0)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    ((validSubmatrices s_h L P ξ' (α_prev / 4) V M A₁).card : ℝ)
        ≤ ∑ z ∈ Z_good, ((ballOrthSubmatrices s_h ξ' α_next (rep z 0)).card : ℝ) := hbi
    _ ≤ ∑ _z ∈ Z_good, ((2 : ℝ) ^ (s_h * d) * Real.exp (-((s_h : ℝ) * (L : ℝ) / 1000000))) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hz_has : HasRep z := (Finset.mem_filter.mp hz).2
          have hrep_eq : rep z 0 = Classical.choose hz_has := by simp [rep, hz_has]
          rw [hrep_eq]
          exact card_ballOrthSubmatrices_le hd hL hLd s_h hα0 hα1
            (Classical.choose hz_has) (Classical.choose_spec hz_has).2.2 hsmall
    _ = (Z_good.card : ℝ) *
          ((2 : ℝ) ^ (s_h * d) * Real.exp (-((s_h : ℝ) * (L : ℝ) / 1000000))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N_set.card : ℝ) ^ L *
          ((2 : ℝ) ^ (s_h * d) * Real.exp (-((s_h : ℝ) * (L : ℝ) / 1000000))) :=
          mul_le_mul_of_nonneg_right hcard_Z (by positivity)

/-! ### 3. Lemma 4.12 (`lem:lower-size`): Every Nice Matrix Is Encoded -/

/-- **Lemma \ref{lem:lower-size} (`main.tex:1318-1321, 1352-1579`)**: under the explicit
non-asymptotic level inequalities of Section 4.3, every matrix in `niceMatrices P s ξ' Vstar K`
is contained in `encodedSet H sStep L_rli P ξ' Vstar`. -/
theorem niceMatrices_subset_encodedSet {d k n H L_rli K : ℕ}
    (hd : 2 ≤ d) (hL : 2000000 ≤ L_rli) (hLd : L_rli ≤ d) (hn : 10 * n ≤ d)
    (sStep : ℕ → ℕ) (P : DetCOVGProtocol d k n) (hU : P.IsUnitOutput)
    {s ξ' : ℝ} (hξ' : 0 ≤ ξ') (Vstar : Finset (Fin d → Bool))
    (hsumH : (d : ℝ) / 10 ≤ ((d / 2 - sSum sStep H : ℕ) : ℝ))
    (hsumH_le : sSum sStep H ≤ d / 2)
    (hK_ge : Real.rpow 2 ((sStep 0 : ℝ) / Real.log d) ≤ (K : ℝ))
    (hdel : ∀ h < H,
      Real.rpow 2 ((sStep h : ℝ) / (2 * Real.log d)) ≤
        (1 - 10 * (n : ℝ) / (d : ℝ)) ^ (sStep (h + 1)) *
          Real.rpow 2 ((sStep h : ℝ) / Real.log d))
    (hgrid : ∀ h < H,
      (16 * Real.sqrt d / alphaLevel d h) ^ L_rli <
        Real.rpow 2 ((sStep h : ℝ) / (2 * Real.log d)))
    (hsmall : ∀ h < H,
      (32 * (d : ℝ) / (alphaLevel d h) ^ 2) *
        (ξ' + 2 * alphaLevel d (h + 1) * Real.sqrt d) ≤ 1 / 2)
    (hadv : ∀ h < H,
      Real.rpow 2 ((sStep (h + 1) : ℝ) / Real.log d) ^ L_rli *
        Real.exp (-((sStep (h + 1) : ℝ) * (L_rli : ℝ) / 1000000)) ≤
        ((2 : ℝ) ^ (2 * k * d))⁻¹)
    (hfinal : (Vstar.card : ℝ) * ((d / 2 + 1 : ℕ) : ℝ) ^ n <
      Real.rpow 2 ((sStep H : ℝ) / Real.log d)) :
    niceMatrices P s ξ' Vstar K ⊆ encodedSet H sStep L_rli P ξ' Vstar := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    simpa using Real.sqrt_le_sqrt this
  intro A hAnice
  by_contra hnot_enc
  have hnot_lvl : ∀ h < H, A ∉ encodedLevelSet sStep L_rli P ξ' Vstar h := fun h hh hmem =>
    hnot_enc (mem_encodedSet_of_mem_level hh hmem)
  -- Inductive claim across levels `h ≤ H` (`main.tex:1356`).
  have hind : ∀ h ≤ H,
      ∃ I : Finset (Fin (d / 2)), I.card = d / 2 - sSum sStep h ∧
        Real.rpow 2 ((sStep h : ℝ) / Real.log d) ≤
          ((alphaCover (orthEntries P ξ' (P.msg A) (submatrixOfFinset A I) Vstar)
            (alphaLevel d h)).card : ℝ) := by
    intro h
    induction h with
    | zero =>
        intro _
        refine ⟨Finset.univ, by simp, ?_⟩
        rw [orthEntries_submatrixOfFinset_univ P hξ', alphaLevel_zero]
        have hK_le := ((mem_niceMatrices_iff P s ξ' Vstar K).mp hAnice).2
        exact hK_ge.trans (Nat.cast_le.mpr hK_le)
    | succ h ih =>
        intro hh_le
        have hh : h < H := by omega
        obtain ⟨I, hIcard, hIcov⟩ := ih (by omega)
        -- Step 1 (Lemma 4.13): delete `sStep (h + 1)` row indices from `I`.
        have hsum_le_H : sSum sStep (h + 1) ≤ sSum sStep H := by
          have hmono : ∀ m : ℕ, h + 1 ≤ m → sSum sStep (h + 1) ≤ sSum sStep m := by
            intro m hm
            induction hm with
            | refl => exact le_rfl
            | @step k _ ih =>
                exact ih.trans (by rw [Nat.succ_eq_add_one, sSum_succ]; exact Nat.le_add_right _ _)
          exact hmono H hh_le
        have hrec := sSum_succ sStep h
        have hs_le_I : sStep (h + 1) ≤ I.card := by omega
        have hrem : (d : ℝ) / 10 ≤ ((I.card - sStep (h + 1) : ℕ) : ℝ) := by
          have hsub_ge : d / 2 - sSum sStep H ≤ I.card - sStep (h + 1) := by omega
          exact hsumH.trans (Nat.cast_le.mpr hsub_ge)
        set N_h := alphaCover (orthEntries P ξ' (P.msg A) (submatrixOfFinset A I) Vstar)
          (alphaLevel d h)
        obtain ⟨J, hJI, hJcard, hJbound⟩ := exists_delete_rows_large_cover hd1 hn P hξ' (P.msg A)
          A Vstar N_h I (sStep (h + 1)) hs_le_I hrem
        have hN_inter : orthEntries P ξ' (P.msg A) (submatrixOfFinset A I) Vstar ∩ N_h = N_h :=
          Finset.inter_eq_right.mpr (alphaCover_subset _ _)
        rw [hN_inter] at hJbound
        set X := orthEntries P ξ' (P.msg A) (submatrixOfFinset A J) Vstar ∩ N_h
        have hX_lb : Real.rpow 2 ((sStep h : ℝ) / (2 * Real.log d)) ≤ (X.card : ℝ) := by
          have hfac_nn : 0 ≤ 1 - 10 * (n : ℝ) / (d : ℝ) := by
            have h10n : 10 * (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hn
            rw [sub_nonneg, div_le_one hd_pos]; exact h10n
          calc
            Real.rpow 2 ((sStep h : ℝ) / (2 * Real.log d))
                ≤ (1 - 10 * (n : ℝ) / (d : ℝ)) ^ sStep (h + 1) *
                    Real.rpow 2 ((sStep h : ℝ) / Real.log d) := hdel h hh
            _ ≤ (1 - 10 * (n : ℝ) / (d : ℝ)) ^ sStep (h + 1) * (N_h.card : ℝ) :=
                  mul_le_mul_of_nonneg_left hIcov (pow_nonneg hfac_nn _)
            _ ≤ (X.card : ℝ) := hJbound
        -- Step 2 (Lemma 4.14): extract an `(α_h / 4)`-RLI sequence of length `L_rli` in `X`.
        have hX_unit : ∀ x ∈ X, ‖x‖ = 1 := fun x hx =>
          norm_eq_one_of_mem_answerTable hU _ _ _
            ((mem_orthEntries_iff P ξ' _ _ _).mp (Finset.mem_inter.mp hx).1).1
        have hX_sep : IsAlphaSeparated X (alphaLevel d h) := by
          rw [isAlphaSeparated_iff]
          intro a ha b hb hab
          exact (isAlphaSeparated_iff N_h _).mp (alphaCover_separated _ _) a
            (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab
        set η : ℝ := alphaLevel d h / (4 * Real.sqrt d)
        have hη_pos : 0 < η := div_pos (alphaLevel_pos hd1 h) (by positivity)
        have hη_half : η ≤ 1 / 2 := by
          have hαle := alphaLevel_le_one hd1 h
          dsimp only [η]
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hη_step : Real.sqrt L_rli * η ≤ alphaLevel d h / 2 := by
          have hsqL : Real.sqrt L_rli ≤ Real.sqrt d := Real.sqrt_le_sqrt (by exact_mod_cast hLd)
          dsimp only [η]
          have hrew : Real.sqrt d * (alphaLevel d h / (4 * Real.sqrt d)) = alphaLevel d h / 4 := by
            field_simp [hsqrt_pos.ne']
          have hmul := mul_le_mul_of_nonneg_right hsqL (div_nonneg (alphaLevel_pos hd1 h).le
            (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt d))
          linarith [alphaLevel_pos hd1 h]
        have hη_grid : (4 / η) ^ L_rli < (X.card : ℝ) := by
          have h4η : 4 / η = 16 * Real.sqrt d / alphaLevel d h := by
            dsimp only [η]; field_simp [(alphaLevel_pos hd1 h).ne', hsqrt_pos.ne']; ring
          rw [h4η]
          exact (hgrid h hh).trans_le hX_lb
        obtain ⟨y, hyX, hyRLI⟩ := exists_rli_in_separated_set X
          hX_unit hX_sep hη_pos hη_half hη_step hη_grid
        -- Step 3: Build the 3-way partition `part` on `J`, `I \ J`, and `univ \ I`.
        set R_idx : Finset (Fin (d / 2)) := I \ J
        have hdisj : Disjoint J R_idx := disjoint_sdiff_self_right
        have hJ_m1 : J.card = d / 2 - sSum sStep (h + 1) := by omega
        have hR_sh : R_idx.card = sStep (h + 1) := by
          rw [Finset.card_sdiff_of_subset hJI, hIcard, hJcard]; omega
        have hunion_eq : J ∪ R_idx = I := Finset.union_sdiff_of_subset hJI
        have hRest_m3 : (Finset.univ \ (J ∪ R_idx)).card = sSum sStep h := by
          rw [hunion_eq, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
            Fintype.card_fin, hIcard]
          omega
        let part := RowPartition.ofDisjoint hdisj hJ_m1 hR_sh hRest_m3
        have hA₁_orth : orthEntries P ξ' (P.msg A) (submatrixRows A part.emb₀) Vstar =
            orthEntries P ξ' (P.msg A) (submatrixOfFinset A J) Vstar := by
          rw [RowPartition.emb₀_eq]
          have hb0 : part.block 0 = J := RowPartition.ofDisjoint_block₀ hdisj hJ_m1 hR_sh hRest_m3
          have horder_eq : ∀ {s₁ s₂ : Finset (Fin (d / 2))} (_ : s₁ = s₂)
              {m : ℕ} (h₁ : s₁.card = m) (h₂ : s₂.card = m),
              s₁.orderEmbOfFin h₁ = s₂.orderEmbOfFin h₂ := by
            intro s₁ s₂ heq m h₁ h₂
            subst heq
            rfl
          rw [horder_eq hb0 part.card_block₀ hJ_m1]
          exact orthEntries_submatrixRows_orderEmb P ξ' (P.msg A) A J hJ_m1 Vstar
        have hA₂_mem : submatrixRows A part.emb₁ ∈
            validSubmatrices (sStep (h + 1)) L_rli P ξ' (alphaLevel d h / 4) Vstar (P.msg A)
              (submatrixRows A part.emb₀) := by
          rw [mem_validSubmatrices_iff]
          refine ⟨y, fun i => ?_, hyRLI, fun i => ?_⟩
          · rw [hA₁_orth]
            exact (Finset.mem_inter.mp (hyX i)).1
          · rw [matMulInfNorm_le_iff _ _ hξ']
            intro idx
            have hmem_b1 : part.emb₁ idx ∈ R_idx := by
              rw [RowPartition.emb₁_eq,
                ← RowPartition.ofDisjoint_block₁ hdisj hJ_m1 hR_sh hRest_m3]
              exact Finset.orderEmbOfFin_mem (part.block 1) part.card_block₁ idx
            have hmem_I : part.emb₁ idx ∈ I := Finset.sdiff_subset hmem_b1
            have hy_I : y i ∈ orthEntries P ξ' (P.msg A) (submatrixOfFinset A I) Vstar :=
              alphaCover_subset _ _ (Finset.mem_inter.mp (hyX i)).2
            have hnorm_I := ((mem_orthEntries_iff P ξ' _ _ _).mp hy_I).2
            rw [matMulInfNorm_submatrixOfFinset_le_iff A I (y i) hξ'] at hnorm_I
            have hrow := hnorm_I (part.emb₁ idx) hmem_I
            simpa only [rowVec_eq_rademacher, submatrixRows_apply] using hrow
        have hA_in_block : A ∈ encodedBlock L_rli P ξ' (alphaLevel d h / 4) Vstar (P.msg A) part
            (submatrixRows A part.emb₀) := by
          have hmem := mem_encodedBlock_of_mem (part := part) hA₂_mem (submatrixRows A part.emb₂)
          rwa [part.reassemble_submatrices A] at hmem
        -- Since `A ∉ encodedLevelSet h`, `validSubmatrices` must exceed the threshold `Γ_{h+1}`.
        have hgt_thresh : 2 ^ (sStep (h + 1) * d) <
            (validSubmatrices (sStep (h + 1)) L_rli P ξ' (alphaLevel d h / 4) Vstar (P.msg A)
              (submatrixRows A part.emb₀)).card * 2 ^ (2 * k * d) := by
          by_contra hle
          exact hnot_lvl h hh (mem_encodedLevelSet_of_mem_block (not_lt.mp hle) hA_in_block)
        -- Step 4 (Lemma 4.15): lower-bound `|alphaCover (orthEntries J, α_{h+1})|`.
        refine ⟨J, hJ_m1, ?_⟩
        by_contra hcov_lt
        have hcov_lt' : ((alphaCover (orthEntries P ξ' (P.msg A) (submatrixOfFinset A J) Vstar)
            (alphaLevel d (h + 1))).card : ℝ) <
            Real.rpow 2 ((sStep (h + 1) : ℝ) / Real.log d) := lt_of_not_ge hcov_lt
        have hS_ub := card_validSubmatrices_le hd (sStep (h + 1)) L_rli hL hLd P
          (alphaLevel_pos hd1 h) (alphaLevel_le_one hd1 h) (alphaLevel_pos hd1 (h + 1)).le
          Vstar (P.msg A) (submatrixRows A part.emb₀) (hsmall h hh)
        rw [hA₁_orth] at hS_ub
        have hL_pos : 0 < L_rli := by omega
        have hpow_lt : ((alphaCover (orthEntries P ξ' (P.msg A) (submatrixOfFinset A J) Vstar)
            (alphaLevel d (h + 1))).card : ℝ) ^ L_rli <
            Real.rpow 2 ((sStep (h + 1) : ℝ) / Real.log d) ^ L_rli :=
          pow_lt_pow_left₀ hcov_lt' (Nat.cast_nonneg _) hL_pos.ne'
        have hS_lt : ((validSubmatrices (sStep (h + 1)) L_rli P ξ' (alphaLevel d h / 4) Vstar
            (P.msg A) (submatrixRows A part.emb₀)).card : ℝ) <
            (2 : ℝ) ^ (sStep (h + 1) * d) * ((2 : ℝ) ^ (2 * k * d))⁻¹ := by
          calc
            ((validSubmatrices (sStep (h + 1)) L_rli P ξ' (alphaLevel d h / 4) Vstar (P.msg A)
                (submatrixRows A part.emb₀)).card : ℝ)
                ≤ ((alphaCover (orthEntries P ξ' (P.msg A) (submatrixOfFinset A J) Vstar)
                    (alphaLevel d (h + 1))).card : ℝ) ^ L_rli *
                    ((2 : ℝ) ^ (sStep (h + 1) * d) *
                      Real.exp (-((sStep (h + 1) : ℝ) * (L_rli : ℝ) / 1000000))) := hS_ub
            _ < Real.rpow 2 ((sStep (h + 1) : ℝ) / Real.log d) ^ L_rli *
                  ((2 : ℝ) ^ (sStep (h + 1) * d) *
                    Real.exp (-((sStep (h + 1) : ℝ) * (L_rli : ℝ) / 1000000))) :=
                  mul_lt_mul_of_pos_right hpow_lt (by positivity)
            _ = (2 : ℝ) ^ (sStep (h + 1) * d) *
                  (Real.rpow 2 ((sStep (h + 1) : ℝ) / Real.log d) ^ L_rli *
                    Real.exp (-((sStep (h + 1) : ℝ) * (L_rli : ℝ) / 1000000))) := by ring
            _ ≤ (2 : ℝ) ^ (sStep (h + 1) * d) * ((2 : ℝ) ^ (2 * k * d))⁻¹ :=
                  mul_le_mul_of_nonneg_left (hadv h hh) (by positivity)
        have hgt_r : (2 : ℝ) ^ (sStep (h + 1) * d) <
            ((validSubmatrices (sStep (h + 1)) L_rli P ξ' (alphaLevel d h / 4) Vstar (P.msg A)
              (submatrixRows A part.emb₀)).card : ℝ) * (2 : ℝ) ^ (2 * k * d) := by
          exact_mod_cast hgt_thresh
        have hmul_lt : ((validSubmatrices (sStep (h + 1)) L_rli P ξ' (alphaLevel d h / 4) Vstar
            (P.msg A) (submatrixRows A part.emb₀)).card : ℝ) * (2 : ℝ) ^ (2 * k * d) <
            (2 : ℝ) ^ (sStep (h + 1) * d) := by
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k * d) := by positivity
          have hmul := mul_lt_mul_of_pos_right hS_lt h2pos
          have hcancel : (2 : ℝ) ^ (sStep (h + 1) * d) * ((2 : ℝ) ^ (2 * k * d))⁻¹ *
              (2 : ℝ) ^ (2 * k * d) = (2 : ℝ) ^ (sStep (h + 1) * d) := by
            field_simp [h2pos.ne']
          linarith
        linarith
  -- Step 5: Contradiction at level `H` via `card_answerTable_le`.
  obtain ⟨I_H, hIH_card, hIH_cov⟩ := hind H le_rfl
  have hcov_ub : ((alphaCover (orthEntries P ξ' (P.msg A) (submatrixOfFinset A I_H) Vstar)
      (alphaLevel d H)).card : ℝ) ≤ (Vstar.card : ℝ) * ((d / 2 + 1 : ℕ) : ℝ) ^ n := by
    have hnat : (alphaCover (orthEntries P ξ' (P.msg A) (submatrixOfFinset A I_H) Vstar)
        (alphaLevel d H)).card ≤ Vstar.card * (d / 2 + 1) ^ n := by
      calc
        (alphaCover (orthEntries P ξ' (P.msg A) (submatrixOfFinset A I_H) Vstar)
            (alphaLevel d H)).card
            ≤ (orthEntries P ξ' (P.msg A) (submatrixOfFinset A I_H) Vstar).card :=
              Finset.card_le_card (alphaCover_subset _ _)
        _ ≤ (answerTable P (P.msg A) (submatrixOfFinset A I_H) Vstar).card :=
              Finset.card_le_card fun x hx => ((mem_orthEntries_iff P ξ' _ _ _).mp hx).1
        _ ≤ Vstar.card * (I_H.card + 1) ^ n := card_answerTable_le P _ _ _
        _ ≤ Vstar.card * (d / 2 + 1) ^ n := by
              refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ n)
              omega
    exact_mod_cast hnat
  linarith

/-! ### 4. Combined Non-Asymptotic COVG Impossibility Theorem -/

/-- Combined non-asymptotic contradiction for Section 4: if a valid schedule `(H, sStep, L_rli)`
and succinct-table parameters `(K, m_grp)` satisfy all non-asymptotic bounds of Sections 4.1–4.3,
then NO deterministic `(k, n)`-COVG protocol can solve the `(s, ξ)`-game with probability at
least `1 / 2`. -/
theorem covg_no_protocol_of_schedule {d k n H L_rli K m_grp : ℕ}
    (hd : 9 ≤ d) (hk : 3 ≤ k) (hHd : H ≤ d) (hL : 2000000 ≤ L_rli) (hLd : L_rli ≤ d)
    (hn : 10 * n ≤ d) (sStep : ℕ → ℕ)
    {s ξ : ℝ} (hs : 32 ≤ s) (hξ : 0 ≤ ξ)
    (hK_exp : (K : ℝ) ≤ Real.exp (s / 8))
    (hKm : (K : ℝ) * (7 / 8 : ℝ) ^ m_grp ≤ 1 / 2)
    (hsumH : (d : ℝ) / 10 ≤ ((d / 2 - sSum sStep H : ℕ) : ℝ))
    (hsumH_le : sSum sStep H ≤ d / 2)
    (hK_ge : Real.rpow 2 ((sStep 0 : ℝ) / Real.log d) ≤ (K : ℝ))
    (hdel : ∀ h < H,
      Real.rpow 2 ((sStep h : ℝ) / (2 * Real.log d)) ≤
        (1 - 10 * (n : ℝ) / (d : ℝ)) ^ (sStep (h + 1)) *
          Real.rpow 2 ((sStep h : ℝ) / Real.log d))
    (hgrid : ∀ h < H,
      (16 * Real.sqrt d / alphaLevel d h) ^ L_rli <
        Real.rpow 2 ((sStep h : ℝ) / (2 * Real.log d)))
    (hsmall : ∀ h < H,
      (32 * (d : ℝ) / (alphaLevel d h) ^ 2) *
        (Real.sqrt d * ξ + 2 * alphaLevel d (h + 1) * Real.sqrt d) ≤ 1 / 2)
    (hadv : ∀ h < H,
      Real.rpow 2 ((sStep (h + 1) : ℝ) / Real.log d) ^ L_rli *
        Real.exp (-((sStep (h + 1) : ℝ) * (L_rli : ℝ) / 1000000)) ≤
        ((2 : ℝ) ^ (2 * k * d))⁻¹)
    (hfinal : ((K * m_grp : ℕ) : ℝ) * ((d / 2 + 1 : ℕ) : ℝ) ^ n <
      Real.rpow 2 ((sStep H : ℝ) / Real.log d))
    (P : DetCOVGProtocol d k n) :
    ¬ P.Succeeds s ξ (1 / 2) := by
  intro hP
  set ξ' : ℝ := Real.sqrt d * ξ
  have hξ' : 0 ≤ ξ' := mul_nonneg (Real.sqrt_nonneg _) hξ
  obtain ⟨Q, hQU, hQP⟩ := exists_unit_norm_protocol (by omega) (by linarith) hξ P hP
  obtain ⟨Vstar, hVcard, hnice_lb⟩ :=
    exists_succinct_vector_set (by omega) Q hs hQP hK_exp hKm
  have hfinal_V : (Vstar.card : ℝ) * ((d / 2 + 1 : ℕ) : ℝ) ^ n <
      Real.rpow 2 ((sStep H : ℝ) / Real.log d) := by
    refine lt_of_le_of_lt ?_ hfinal
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hVcard) (by positivity)
  have hsub := niceMatrices_subset_encodedSet (s := s) (by omega) hL hLd hn sStep Q hQU hξ' Vstar
    hsumH hsumH_le hK_ge hdel hgrid hsmall hadv hfinal_V
  have hcard_le : ((niceMatrices Q s ξ' Vstar K).card : ℝ) ≤
      ((encodedSet H sStep L_rli Q ξ' Vstar).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hcard_ub := card_encodedSet_le (by omega) hk H hHd sStep hsumH_le L_rli Q ξ' Vstar
  have hM_pos : (0 : ℝ) < Fintype.card (SignMatrix (d / 2) d) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_gt8 : (8 : ℝ) < d := by exact_mod_cast (by omega : 8 < d)
  have hlt : (Fintype.card (SignMatrix (d / 2) d) : ℝ) / (d : ℝ) <
      (1 / 8 : ℝ) * (Fintype.card (SignMatrix (d / 2) d) : ℝ) := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < d)]
    nlinarith
  linarith

end Papers.arxiv_2306_12534
