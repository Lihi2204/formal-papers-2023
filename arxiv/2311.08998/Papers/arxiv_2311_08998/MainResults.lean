module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Jakob Nylof, Jing Shuang
   Li, Necmiye Ozay, "A Low Rank Approach to Minimize Sensor-to-Actuator Communication in Finite
   Horizon Output Feedback", arXiv:2311.08998 (v1), https://arxiv.org/abs/2311.08998v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08998.CausalFactorization
public import Papers.arxiv_2311_08998.SystemLevelSynthesis

/-!
# End-to-End Equivalence Between Minimum-Message Control and SLS Rank Minimization

This module combines the causal factorization equivalence (`CausalFactorization`) with the
System Level Synthesis (SLS) and Youla rank equivalence (`SystemLevelSynthesis`) to establish the
complete end-to-end equivalence of Aspeel, Nylof, Li, and Ozay (*A Low Rank Approach to Minimize
Sensor-to-Actuator Communication in Finite Horizon Output Feedback*, `arXiv:2311.08998v1`) under
standard Lean axioms:

1. `safeEncoderDecoderOfSLP`: constructs an explicit safe causal `EncoderDecoder` of message
   count $\mathrm{rank}\mathbf{\Phi}_{uy}$ directly from any feasible SLS response $\mathbf{\Phi}$
   and Hennet certificate $\Lambda$ via $\mathbf{K} = \mathbf{\Phi}_{uy} - \mathbf{\Phi}_{ux}
   \mathbf{\Phi}_{xx}^{-1} \mathbf{\Phi}_{xy}$ and Algorithm 1.
2. `minMessageCount_eq_sInf_slp_rank`: proves that the minimum number of sensor-to-actuator
   messages (`Problem \ref{prob:encoderDecoder}`) equals the minimum of
   $\mathrm{rank}\mathbf{\Phi}_{uy}$ in `\eqref{eq:min_rank_phi}`.

## Main declarations

- `Papers.arxiv_2311_08998.safeEncoderDecoderOfSLP`,
  `Papers.arxiv_2311_08998.minMessageCount_eq_sInf_slp_rank`.

## Source correspondence

Corresponds to `root_arxiv.tex` (`arXiv:2311.08998v1`), combining
`Problem \ref{prob:encoderDecoder}`, `Theorem \ref{thm:causal_factorization}`,
`Algorithm \ref{algo:causalFactorization}`, `Corollary \ref{thm:min_rank_K}`,
`Proposition \ref{thm:slp}`, `Theorem \ref{thm:rank_youla}`, and
`Corollary \ref{thm:min_rank_youla}` (`\eqref{eq:min_rank_phi}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_08998

open Matrix

section EndToEnd

variable {T n_x n_u n_y : ℕ}

/-- Explicit safe causal encoder-decoder controller of message count
`Φ.controllerOfResponse.rank` (`= Φ.uy.rank`) synthesized from any block-lower-triangular SLS
response `Φ` and nonnegative Hennet safety certificate `Λ` (`Corollary \ref{thm:min_rank_youla}`
and `Algorithm \ref{algo:causalFactorization}`). -/
theorem safeEncoderDecoderOfSLP
    (sys : LtvPlant T n_x n_u n_y)
    {X : Fin (T + 1) → Set (Fin n_x → ℝ)} {W : Fin T → Set (Fin n_x → ℝ)}
    {V : Fin T → Set (Fin n_y → ℝ)} {U : Fin T → Set (Fin n_u → ℝ)}
    {m_N m_S : ℕ}
    {H_N : Matrix (Fin m_N) ((Fin (T + 1) × Fin n_x) ⊕ (Fin T × Fin n_y)) ℝ}
    {h_N : Fin m_N → ℝ}
    {H_S : Matrix (Fin m_S) ((Fin T × Fin n_x) ⊕ (Fin T × Fin n_u)) ℝ}
    {h_S : Fin m_S → ℝ}
    (hN_rep : ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ),
      (x₀ ∈ X 0 ∧ (∀ t : Fin T, w t ∈ W t) ∧ (∀ t : Fin T, v t ∈ V t)) ↔
        packDisturbance x₀ w v ∈ Matrix.matrixPolyhedron H_N h_N)
    (hS_rep : ∀ (x : Fin (T + 1) → Fin n_x → ℝ) (u : Fin (T + 1) → Fin n_u → ℝ),
      ((∀ t : Fin T, x t.succ ∈ X t.succ) ∧ (∀ t : Fin T, u t.castSucc ∈ U t)) ↔
        packConstrainedTraj x u ∈ Matrix.matrixPolyhedron H_S h_S)
    (hne : (Matrix.matrixPolyhedron H_N h_N).Nonempty)
    {Φ : SystemResponse T n_x n_u n_y} {Λ : Matrix (Fin m_S) (Fin m_N) ℝ}
    (hΦ : Φ.IsBlockLowerTriangular) (hslp : Φ.SatisfiesSLP sys)
    (hΛ0 : ∀ i j, 0 ≤ Λ i j) (hΛH : Λ * H_N = H_S * Φ.truncatedMap) (hΛh : Λ *ᵥ h_N ≤ h_S) :
    (causalEncoderDecoder Φ.controllerOfResponse).IsSafe sys X W V U ∧
      Φ.controllerOfResponse.rank = Φ.uy.rank := by
  obtain ⟨hadm, _, hrank⟩ :=
    (corollary_min_rank_youla sys hN_rep hS_rep hne).2 Φ Λ hΦ hslp hΛ0 hΛH hΛh
  exact ⟨safeEncoderDecoderOfController sys X W V U hadm, hrank⟩

/-- **End-to-end equivalence (`Problem \ref{prob:encoderDecoder}` and `\eqref{eq:min_rank_phi}`)**:
for any LTV plant with nonempty polyhedral disturbance set `matrixPolyhedron H_N h_N` and
polyhedral state-input safety sets `matrixPolyhedron H_S h_S`, the minimum number of
sensor-to-actuator messages equals the infimum of $\mathrm{rank}\mathbf{\Phi}_{uy}$ over all
block-lower-triangular SLS responses `Φ` and nonnegative certificates `Λ` satisfying
`\eqref{eq:SLP}` and `\eqref{eq:polytope_containment}`. -/
theorem minMessageCount_eq_sInf_slp_rank
    (sys : LtvPlant T n_x n_u n_y)
    {X : Fin (T + 1) → Set (Fin n_x → ℝ)} {W : Fin T → Set (Fin n_x → ℝ)}
    {V : Fin T → Set (Fin n_y → ℝ)} {U : Fin T → Set (Fin n_u → ℝ)}
    {m_N m_S : ℕ}
    {H_N : Matrix (Fin m_N) ((Fin (T + 1) × Fin n_x) ⊕ (Fin T × Fin n_y)) ℝ}
    {h_N : Fin m_N → ℝ}
    {H_S : Matrix (Fin m_S) ((Fin T × Fin n_x) ⊕ (Fin T × Fin n_u)) ℝ}
    {h_S : Fin m_S → ℝ}
    (hN_rep : ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ),
      (x₀ ∈ X 0 ∧ (∀ t : Fin T, w t ∈ W t) ∧ (∀ t : Fin T, v t ∈ V t)) ↔
        packDisturbance x₀ w v ∈ Matrix.matrixPolyhedron H_N h_N)
    (hS_rep : ∀ (x : Fin (T + 1) → Fin n_x → ℝ) (u : Fin (T + 1) → Fin n_u → ℝ),
      ((∀ t : Fin T, x t.succ ∈ X t.succ) ∧ (∀ t : Fin T, u t.castSucc ∈ U t)) ↔
        packConstrainedTraj x u ∈ Matrix.matrixPolyhedron H_S h_S)
    (hne : (Matrix.matrixPolyhedron H_N h_N).Nonempty) :
    minMessageCount sys X W V U =
      sInf {r : ℕ | ∃ (Φ : SystemResponse T n_x n_u n_y) (Λ : Matrix (Fin m_S) (Fin m_N) ℝ),
        Φ.IsBlockLowerTriangular ∧ Φ.SatisfiesSLP sys ∧
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_N = H_S * Φ.truncatedMap ∧ Λ *ᵥ h_N ≤ h_S ∧
        Φ.uy.rank = r} := by
  rw [minMessageCount_eq_sInf_rank]
  congr 1
  ext r
  exact corollary_min_rank_youla_iff sys hN_rep hS_rep hne r

end EndToEnd

end Papers.arxiv_2311_08998
