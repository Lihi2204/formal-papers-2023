module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Medvedovsky, Eran Treister, Tirza
   Routtenberg, "Efficient Graph Laplacian Estimation by Proximal Newton", arXiv:2302.06434
   (v3), https://arxiv.org/abs/2302.06434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06434.NewtonParameterization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Fixed-Point Optimality and KKT Stationarity (`arXiv:2302.06434v3`)

Variational optimality and fixed-point stationarity for the
proximal quadratic subproblem `\eqref{eq:minimization problem G}` and its vectorized equivalent
`\eqref{Newton Problem 2}` in Medvedovsky–Treister–Routtenberg (`arXiv:2302.06434v3`).

## Main declarations

- `stationaryPoint_iff_kkt_explicit`: exact equivalence between `StationaryPoint` and explicit
  coordinatewise KKT optimality with nonnegative multipliers `\mu_k \ge 0` and complementarity
  `\mu_k L_{i,j} = 0`.
- `lemma2_fixed_point_stationary`: if `L \in \mathcal{F}`, `L + J \succ 0`, `\gamma > 0`,
  `\lambda \ge 0`, and `\Delta = 0` minimizes `proxSubproblemObj p S L M γ lam` over
  `{\Delta : L + \Delta \in \mathcal{F}}`, then `L` satisfies `StationaryPoint p S γ lam L`.
- `lemma2_newton_fixed_point_stationary`: specialization to the proximal Newton subproblem
  `\eqref{Newton Problem}` (`newtonSubproblemObj`).
- `lemma2_param_fixed_point_stationary`: parameterized vector specialization for
  `\eqref{Newton Problem 2}` (`paramNewtonObj`) at `\delta = 0`.

## Source correspondence

Corresponds to Appendix D.3 of
`paper_AISTATS2024_CameraReady_476.tex` (`arXiv:2302.06434v3`,
lines 1035–1053).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2302_06434/README.md` regarding
`\label{lem:fixed_point}` (`paper_AISTATS2024_CameraReady_476.tex:1039-1053`): the informal
statement says "`L^{(t)}` is a minimizer of `F`", whereas the proof establishes KKT
stationarity (`StationaryPoint`) for the nonconvex MCP objective
(cf. `ErrataCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06434

open scoped Matrix BigOperators Kronecker Matrix.Norms.Frobenius

/-! ### Fixed-Point Optimality Implies KKT Stationarity -/

section FixedPoint

private lemma nonneg_of_linear_add_quad_nonneg {a b δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t < δ → 0 ≤ a * t + b * t ^ 2) : 0 ≤ a := by
  by_contra hlt
  push Not at hlt
  have hden_pos : 0 < 2 * (|b| + 1) := by positivity
  set t : ℝ := min (δ / 2) (-a / (2 * (|b| + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos (neg_pos.mpr hlt) hden_pos)
  have ht_lt : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht_le : t ≤ -a / (2 * (|b| + 1)) := min_le_right _ _
  have h1 := h t ht_pos ht_lt
  have hb_le : b * t ^ 2 ≤ |b| * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg t)
  have h2 : |b| * t ≤ -a / 2 := by
    have hmul : t * (2 * (|b| + 1)) ≤ -a := (le_div_iff₀ hden_pos).mp ht_le
    nlinarith [sq_nonneg t]
  have h3 : |b| * t ^ 2 ≤ (-a / 2) * t := by
    calc |b| * t ^ 2 = (|b| * t) * t := by ring
      _ ≤ (-a / 2) * t := mul_le_mul_of_nonneg_right h2 ht_pos.le
  nlinarith

private def weightsOfLaplacian (p : ℕ) (L : Matrix (Fin p) (Fin p) ℝ) :
    Fin (p * (p - 1) / 2) → ℝ :=
  fun k ↦ -L ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2

private lemma laplacianParam_weightsOfLaplacian {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ feasibleLaplacianSet p) :
    laplacianParam p (weightsOfLaplacian p L) = L := by
  obtain ⟨w, _, hw_eq⟩ := laplacianParam_surjective_feasible p hL
  have hw' : weightsOfLaplacian p L = w := by
    ext k
    simp only [weightsOfLaplacian, ← hw_eq, laplacianParam_leftInverse]
  rw [hw', hw_eq]

private lemma weightsOfLaplacian_nonneg {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ feasibleLaplacianSet p) (k : Fin (p * (p - 1) / 2)) :
    0 ≤ weightsOfLaplacian p L k := by
  have hne : ((lowerTriEquiv p).symm k).1.1 ≠ ((lowerTriEquiv p).symm k).1.2 :=
    ((lowerTriEquiv p).symm k).2.ne'
  exact neg_nonneg.mpr (hL.2.1 _ _ hne)

private lemma mcpMatrixPenalty_laplacianParam_single {p : ℕ} (γ lam : ℝ)
    (w : Fin (p * (p - 1) / 2) → ℝ) (k₀ : Fin (p * (p - 1) / 2)) (t : ℝ) :
    mcpMatrixPenalty (n := Fin p) γ lam (laplacianParam p (w + t • Pi.single k₀ 1)) -
      mcpMatrixPenalty (n := Fin p) γ lam (laplacianParam p w) =
      2 * (mcpScalar γ lam (w k₀ + t) - mcpScalar γ lam (w k₀)) := by
  rw [mcpMatrixPenalty_laplacianParam, mcpMatrixPenalty_laplacianParam,
    mcpVecPenalty_eq_sum, mcpVecPenalty_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single k₀]
  · simp [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact (h (Finset.mem_univ k₀)).elim

/-- Exact equivalence between `StationaryPoint` and explicit coordinatewise KKT conditions with
nonnegative Lagrange multipliers `\mu_k \ge 0` and complementarity `\mu_k L_{i,j} = 0`
(cf. `\eqref{eq:sub_zero_F}`, `paper_AISTATS2024_CameraReady_476.tex:975-982`). -/
theorem stationaryPoint_iff_kkt_explicit {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (γ lam : ℝ) (L : Matrix (Fin p) (Fin p) ℝ) :
    StationaryPoint p S γ lam L ↔
      L.IsSymm ∧ (∀ i j, i ≠ j → L i j ≤ 0) ∧
        (∀ i, L i i = ∑ j ∈ Finset.univ.erase i, -L i j) ∧
        (L + Jmat p).PosDef ∧
        ∃ (g mu : Fin (p * (p - 1) / 2) → ℝ),
          (∀ k, g k ∈ mcpSubdiff γ lam
            (-L ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2)) ∧
          (∀ k, 0 ≤ mu k ∧
            laplacianParamAdjoint p (S - (L + Jmat p)⁻¹) k + 2 * g k - mu k = 0 ∧
            mu k * L ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2 = 0) := by
  have hrow_iff :
      L *ᵥ (1 : Fin p → ℝ) = 0 ↔ ∀ i, L i i = ∑ j ∈ Finset.univ.erase i, -L i j := by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ L i j) (Finset.mem_univ i),
      Finset.sum_neg_distrib]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [stationaryPoint_def, mem_feasibleLaplacianSet_iff, hrow_iff]
  constructor
  · rintro ⟨⟨hSymm, hOff, hDiag⟩, hpd, g, hg_sub, hg_kkt⟩
    let mu : Fin (p * (p - 1) / 2) → ℝ :=
      fun k ↦ laplacianParamAdjoint p (S - (L + Jmat p)⁻¹) k + 2 * g k
    refine ⟨hSymm, hOff, hDiag, hpd, g, mu, hg_sub, fun k ↦ ?_⟩
    have h0 : 0 ≤ mu k := (hg_kkt k).1
    have hlt0 : L ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2 < 0 →
        mu k = 0 := (hg_kkt k).2
    have hle0 : L ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2 ≤ 0 :=
      hOff _ _ ((lowerTriEquiv p).symm k).2.ne'
    refine ⟨h0, sub_self _, ?_⟩
    rcases lt_or_eq_of_le hle0 with hlt | heq
    · rw [hlt0 hlt, zero_mul]
    · rw [heq, mul_zero]
  · rintro ⟨hSymm, hOff, hDiag, hpd, g, mu, hg_sub, hg_kkt⟩
    refine ⟨⟨hSymm, hOff, hDiag⟩, hpd, g, hg_sub, fun k ↦ ?_⟩
    obtain ⟨hmu0, hstat, hcomp⟩ := hg_kkt k
    have heq : laplacianParamAdjoint p (S - (L + Jmat p)⁻¹) k + 2 * g k = mu k :=
      sub_eq_zero.mp hstat
    refine ⟨heq ▸ hmu0, fun hlt ↦ ?_⟩
    rcases mul_eq_zero.mp hcomp with hmu_zero | hL_zero
    · exact heq.trans hmu_zero
    · exact (hlt.ne hL_zero).elim

/-- Fixed-point stationarity: if `L \in \mathcal{F}`, `L + J \succ 0`,
`\gamma > 0`, `\lambda \ge 0`, and `\Delta = 0` minimizes the proximal quadratic subproblem
objective `G(\Delta)` over `\{\Delta : L + \Delta \in \mathcal{F}\}`, then `L` is a KKT
stationary point (`StationaryPoint`) of `F`. -/
theorem lemma2_fixed_point_stationary {p : ℕ}
    {S L : Matrix (Fin p) (Fin p) ℝ} {M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    {γ lam : ℝ} (hL : L ∈ feasibleLaplacianSet p) (hpd : (L + Jmat p).PosDef)
    (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hmin : ∀ Δ : Matrix (Fin p) (Fin p) ℝ, L + Δ ∈ feasibleLaplacianSet p →
      proxSubproblemObj p S L M γ lam 0 ≤ proxSubproblemObj p S L M γ lam Δ) :
    StationaryPoint p S γ lam L := by
  refine ⟨hL, hpd, ?_⟩
  set w := weightsOfLaplacian p L
  have hw_eq : laplacianParam p w = L := laplacianParam_weightsOfLaplacian hL
  have hw_nonneg : ∀ k, 0 ≤ w k := weightsOfLaplacian_nonneg hL
  set Q : Matrix (Fin p) (Fin p) ℝ := (L + Jmat p)⁻¹
  have hpert : ∀ (k : Fin (p * (p - 1) / 2)) (t : ℝ), 0 ≤ w k + t →
      0 ≤ t * laplacianParamAdjoint p (S - Q) k +
        ((1 / 2 : ℝ) * ((laplacianParam p (Pi.single k 1)).vec ⬝ᵥ
          M *ᵥ (laplacianParam p (Pi.single k 1)).vec)) * t ^ 2 +
        2 * (mcpScalar γ lam (w k + t) - mcpScalar γ lam (w k)) := by
    intro k t ht
    set E := laplacianParam p (Pi.single k 1)
    have hfeas : L + t • E ∈ feasibleLaplacianSet p := by
      have heq : L + t • E = laplacianParam p (w + t • Pi.single k 1) := by
        rw [← hw_eq, map_add, map_smul]
      rw [heq, laplacianParam_mem_feasible_iff]
      intro j
      by_cases hj : j = k
      · subst hj
        simpa using ht
      · simp [Pi.single_eq_of_ne hj, hw_nonneg j]
    have hle := hmin (t • E) hfeas
    rw [proxSubproblemObj_def, proxSubproblemObj_def] at hle
    have htr : ((t • E) * (S - Q)).trace = t * laplacianParamAdjoint p (S - Q) k := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        trace_laplacianParam_mul_eq_dotProduct]
      simp [dotProduct, Pi.single_apply]
    have hquad : (1 / 2 : ℝ) * ((t • E).vec ⬝ᵥ M *ᵥ (t • E).vec) =
        ((1 / 2 : ℝ) * (E.vec ⬝ᵥ M *ᵥ E.vec)) * t ^ 2 := by
      have hvec : (t • E).vec = t • E.vec := by
        ext x
        simp
      rw [hvec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    have hpen : mcpMatrixPenalty γ lam (L + t • E) - mcpMatrixPenalty γ lam L =
        2 * (mcpScalar γ lam (w k + t) - mcpScalar γ lam (w k)) := by
      have heq : L + t • E = laplacianParam p (w + t • Pi.single k 1) := by
        rw [← hw_eq, map_add, map_smul]
      rw [heq, ← hw_eq]
      exact mcpMatrixPenalty_laplacianParam_single γ lam w k t
    simp only [Matrix.zero_mul, Matrix.trace_zero, Matrix.vec_zero, Matrix.mulVec_zero,
      dotProduct_zero, mul_zero, add_zero] at hle
    linarith
  refine ⟨fun k ↦ if w k = 0 then lam else mcpDeriv γ lam (w k), ?_, ?_⟩
  · intro k
    set ij := (lowerTriEquiv p).symm k
    have hneg_eq : -L ij.1.1 ij.1.2 = w k := rfl
    rw [hneg_eq, mcpSubdiff_def]
    dsimp only
    by_cases hwk0 : w k = 0
    · simp [hwk0, hlam]
    · have hwk_pos : 0 < w k := lt_of_le_of_ne (hw_nonneg k) (Ne.symm hwk0)
      simp only [hwk0, ↓reduceIte]
      by_cases hle_gl : |w k| ≤ γ * lam
      · simp only [hle_gl, ↓reduceIte, mcpDeriv_of_le (abs_of_pos hwk_pos ▸ hle_gl), hwk_pos,
          mul_one, Set.mem_singleton_iff]
      · simp only [hle_gl, ↓reduceIte, mcpDeriv_of_gt (abs_of_pos hwk_pos ▸ not_le.mp hle_gl),
          Set.mem_singleton_iff]
  · intro k
    set ij := (lowerTriEquiv p).symm k
    have hneg_eq : -L ij.1.1 ij.1.2 = w k := rfl
    set cM : ℝ := (1 / 2 : ℝ) * ((laplacianParam p (Pi.single k 1)).vec ⬝ᵥ
      M *ᵥ (laplacianParam p (Pi.single k 1)).vec)
    have hgl_nn : 0 ≤ γ * lam := mul_nonneg hγ.le hlam
    by_cases hwk0 : w k = 0
    · simp only [hwk0, ↓reduceIte]
      have hge0 : 0 ≤ laplacianParamAdjoint p (S - Q) k + 2 * lam := by
        refine nonneg_of_linear_add_quad_nonneg (b := cM) (δ := γ * lam + 1)
          (by positivity) fun t ht_pos _ ↦ ?_
        have h0 := hpert k t (by linarith)
        rw [hwk0, zero_add, mcpScalar_zero γ lam hγ.le hlam, sub_zero] at h0
        have hmcp_le : mcpScalar γ lam t ≤ lam * t := by
          by_cases hle : |t| ≤ γ * lam
          · rw [mcpScalar_of_le hle, abs_of_pos ht_pos]
            have hsq_nonneg : 0 ≤ t ^ 2 / (2 * γ) := by positivity
            linarith
          · rw [mcpScalar_of_gt (not_le.mp hle)]
            have hlt_gl : γ * lam < t := by
              rw [abs_of_pos ht_pos] at hle
              exact not_le.mp hle
            nlinarith [sq_nonneg lam]
        dsimp only [cM]
        nlinarith
      exact ⟨hge0, fun hlt ↦ by exfalso; linarith⟩
    · have hwk_pos : 0 < w k := lt_of_le_of_ne (hw_nonneg k) (Ne.symm hwk0)
      simp only [hwk0, ↓reduceIte]
      set d := mcpDeriv γ lam (w k)
      have hge : 0 ≤ laplacianParamAdjoint p (S - Q) k + 2 * d := by
        by_cases hlt_gl : w k < γ * lam
        · have hd : d = lam - w k / γ := mcpDeriv_of_le hlt_gl.le
          refine nonneg_of_linear_add_quad_nonneg (b := cM - γ⁻¹) (δ := γ * lam - w k)
            (by linarith) fun t ht_pos ht_lt ↦ ?_
          have h0 := hpert k t (by linarith)
          have h1 : |w k + t| ≤ γ * lam := by rw [abs_of_pos (by linarith)]; linarith
          have h2 : |w k| ≤ γ * lam := by rw [abs_of_pos hwk_pos]; linarith
          rw [mcpScalar_of_le h1, mcpScalar_of_le h2, abs_of_pos (by linarith),
            abs_of_pos hwk_pos] at h0
          have hdiff : (lam * (w k + t) - (w k + t) ^ 2 / (2 * γ)) -
              (lam * w k - w k ^ 2 / (2 * γ)) = d * t - t ^ 2 / (2 * γ) := by
            rw [hd]
            field_simp [hγ.ne']
            ring
          rw [hdiff] at h0
          have heq : t * laplacianParamAdjoint p (S - Q) k + cM * t ^ 2 +
              2 * (d * t - t ^ 2 / (2 * γ)) =
              (laplacianParamAdjoint p (S - Q) k + 2 * d) * t + (cM - γ⁻¹) * t ^ 2 := by
            field_simp [hγ.ne']
            ring
          dsimp only [cM] at heq ⊢
          linarith
        · have hge_gl : γ * lam ≤ w k := not_lt.mp hlt_gl
          have hd : d = 0 := by
            rcases eq_or_lt_of_le hge_gl with heq | hgt
            · dsimp only [d]
              rw [mcpDeriv_of_le heq.ge, ← heq]
              field_simp [hγ.ne']
              ring
            · exact mcpDeriv_of_gt hgt
          refine nonneg_of_linear_add_quad_nonneg (b := cM) (δ := 1) zero_lt_one
            fun t ht_pos _ ↦ ?_
          have h0 := hpert k t (by linarith)
          have h1 : γ * lam < |w k + t| := by rw [abs_of_pos (by linarith)]; linarith
          rw [mcpScalar_of_gt h1] at h0
          have h2 : mcpScalar γ lam (w k) = (1 / 2 : ℝ) * γ * lam ^ 2 := by
            rcases eq_or_lt_of_le hge_gl with heq | hgt
            · rw [mcpScalar_of_le (by rw [abs_of_pos hwk_pos]; exact heq.ge), abs_of_pos hwk_pos,
                ← heq]
              field_simp [hγ.ne']
              ring
            · exact mcpScalar_of_gt (by rw [abs_of_pos hwk_pos]; exact hgt)
          rw [h2, sub_self, mul_zero, add_zero] at h0
          rw [hd, mul_zero, add_zero]
          dsimp only [cM]
          linarith
      have hle : laplacianParamAdjoint p (S - Q) k + 2 * d ≤ 0 := by
        have hneg_ge : 0 ≤ -(laplacianParamAdjoint p (S - Q) k + 2 * d) := by
          by_cases hle_gl : w k ≤ γ * lam
          · have hd : d = lam - w k / γ := mcpDeriv_of_le hle_gl
            refine nonneg_of_linear_add_quad_nonneg (b := cM - γ⁻¹) (δ := w k) hwk_pos
              fun s hs_pos hs_lt ↦ ?_
            have h0 := hpert k (-s) (by linarith)
            have h1 : |w k + -s| ≤ γ * lam := by rw [abs_of_pos (by linarith)]; linarith
            have h2 : |w k| ≤ γ * lam := by rw [abs_of_pos hwk_pos]; exact hle_gl
            rw [mcpScalar_of_le h1, mcpScalar_of_le h2, abs_of_pos (by linarith),
              abs_of_pos hwk_pos] at h0
            have hdiff : (lam * (w k + -s) - (w k + -s) ^ 2 / (2 * γ)) -
                (lam * w k - w k ^ 2 / (2 * γ)) = -d * s - s ^ 2 / (2 * γ) := by
              rw [hd]
              field_simp [hγ.ne']
              ring
            rw [hdiff] at h0
            have heq : (-s) * laplacianParamAdjoint p (S - Q) k + cM * (-s) ^ 2 +
                2 * (-d * s - s ^ 2 / (2 * γ)) =
                -(laplacianParamAdjoint p (S - Q) k + 2 * d) * s + (cM - γ⁻¹) * s ^ 2 := by
              field_simp [hγ.ne']
              ring
            dsimp only [cM] at heq ⊢
            linarith
          · have hgt_gl : γ * lam < w k := not_le.mp hle_gl
            have hd : d = 0 := mcpDeriv_of_gt hgt_gl
            refine nonneg_of_linear_add_quad_nonneg (b := cM) (δ := w k - γ * lam) (by linarith)
              fun s hs_pos hs_lt ↦ ?_
            have h0 := hpert k (-s) (by linarith)
            have h1 : γ * lam < |w k + -s| := by rw [abs_of_pos (by linarith)]; linarith
            have h2 : γ * lam < |w k| := by rw [abs_of_pos hwk_pos]; exact hgt_gl
            rw [mcpScalar_of_gt h1, mcpScalar_of_gt h2, sub_self, mul_zero, add_zero] at h0
            rw [hd, mul_zero, add_zero]
            dsimp only [cM]
            linarith
        linarith
      exact ⟨hge, fun _ ↦ le_antisymm hle hge⟩

/-- Specialization of `lemma2_fixed_point_stationary` to the exact proximal Newton subproblem
`\eqref{Newton Problem}` with `Q = (L + J)^{-1}` and Hadamard stabilizer `\varepsilon`. -/
theorem lemma2_newton_fixed_point_stationary {p : ℕ}
    {S L eps : Matrix (Fin p) (Fin p) ℝ} {γ lam : ℝ}
    (hL : L ∈ feasibleLaplacianSet p) (hpd : (L + Jmat p).PosDef)
    (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hmin : ∀ Δ : Matrix (Fin p) (Fin p) ℝ, L + Δ ∈ feasibleLaplacianSet p →
      newtonSubproblemObj p S L (L + Jmat p)⁻¹ eps 0 γ lam ≤
        newtonSubproblemObj p S L (L + Jmat p)⁻¹ eps Δ γ lam) :
    StationaryPoint p S γ lam L := by
  set Q := (L + Jmat p)⁻¹
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hpd.inv.isHermitian
  set M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
    Q ⊗ₖ Q + Matrix.diagonal (fun ij : Fin p × Fin p ↦ (eps.vec ij) ^ 2)
  refine lemma2_fixed_point_stationary (M := M) hL hpd hγ hlam fun Δ hΔ ↦ ?_
  have hquad_eq : ∀ X : Matrix (Fin p) (Fin p) ℝ, X.IsSymm →
      X.vec ⬝ᵥ M *ᵥ X.vec =
        (X * Q * X * Q).trace + ‖Matrix.hadamard eps X‖ ^ 2 := by
    intro X hX
    have hkron : X.vec ⬝ᵥ (Q ⊗ₖ Q) *ᵥ X.vec = (X * Q * X * Q).trace := by
      rw [hQ_symm.vec_dotProduct_kronecker_mulVec_vec X Q X, hX.eq]
    have hdiag : X.vec ⬝ᵥ
        Matrix.diagonal (fun ij : Fin p × Fin p ↦ (eps.vec ij) ^ 2) *ᵥ X.vec =
        ‖Matrix.hadamard eps X‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.vec, Matrix.hadamard_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Matrix.add_mulVec, dotProduct_add, hkron, hdiag]
  have hΔsymm : Δ.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply]
    have h1 := hΔ.1.apply i j
    have h0 := hL.1.apply i j
    simp only [Matrix.add_apply] at h1
    linarith
  have h0 := hquad_eq 0 Matrix.isSymm_zero
  have h1 := hquad_eq Δ hΔsymm
  have hle := hmin Δ hΔ
  rw [proxSubproblemObj_def, proxSubproblemObj_def, h0, h1]
  rw [newtonSubproblemObj_def, newtonSubproblemObj_def] at hle
  linarith

/-- Vector-parameterized fixed-point stationarity for `\eqref{Newton Problem 2}`: if `w \ge 0`,
`L = \mathcal{P}(w)` satisfies `L + J \succ 0`, `eps` is symmetric with zero diagonal, and
`\delta = 0` minimizes `paramNewtonObj` over `{\delta : \delta + w \ge 0}`, then
`StationaryPoint p S γ lam (\mathcal{P}(w))` holds. -/
theorem lemma2_param_fixed_point_stationary {p : ℕ}
    {S eps : Matrix (Fin p) (Fin p) ℝ} {w : Fin (p * (p - 1) / 2) → ℝ} {γ lam : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hpd : (laplacianParam p w + Jmat p).PosDef)
    (hepsSymm : eps.IsSymm) (hepsDiag : ∀ i, eps i i = 0)
    (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hmin : ∀ delta : Fin (p * (p - 1) / 2) → ℝ, (∀ k, -w k ≤ delta k) →
      paramNewtonObj p S (laplacianParam p w + Jmat p)⁻¹ (upperTriVec eps) w γ lam 0 ≤
        paramNewtonObj p S (laplacianParam p w + Jmat p)⁻¹ (upperTriVec eps) w γ lam delta) :
    StationaryPoint p S γ lam (laplacianParam p w) := by
  have hL : laplacianParam p w ∈ feasibleLaplacianSet p :=
    (laplacianParam_mem_feasible_iff p w).mpr hw
  refine lemma2_newton_fixed_point_stationary (eps := eps) hL hpd hγ hlam fun Δ hΔ ↦ ?_
  have hLΔ_feas := hΔ
  obtain ⟨u, hu_nonneg, hu_eq⟩ := laplacianParam_surjective_feasible p hLΔ_feas
  set delta : Fin (p * (p - 1) / 2) → ℝ := u - w
  have hΔ_eq : Δ = laplacianParam p delta := by
    rw [show delta = u - w from rfl, map_sub, hu_eq]
    abel
  have hdelta_box : ∀ k, -w k ≤ delta k := fun k ↦ by
    simp only [delta, Pi.sub_apply]
    linarith [hu_nonneg k]
  have h0_eq : (0 : Matrix (Fin p) (Fin p) ℝ) = laplacianParam p 0 := (map_zero _).symm
  rw [h0_eq, hΔ_eq, newtonSubproblemObj_eq_paramNewtonObj p S _ hepsSymm hepsDiag w 0 γ lam,
    newtonSubproblemObj_eq_paramNewtonObj p S _ hepsSymm hepsDiag w delta γ lam]
  exact add_le_add le_rfl (hmin delta hdelta_box)

end FixedPoint

end Papers.arxiv_2302_06434
