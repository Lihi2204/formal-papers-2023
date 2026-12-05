module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v1), https://arxiv.org/abs/2307.12028v1, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_12028.HypergeometricTrimming

/-!
# Tripartite Regularity Size Reduction (`0 < α ≤ 1`)

This module proves Claim 18 of Kohayakawa–Rödl–Schacht–Szemerédi (2011) in the unified Type-I /
Type-II `(η, α, p)`-formulation required for Lemma A.3 (`\label{lem:regularity-inheritance}`,
`main.tex`, lines 698–713), using standard Lean axioms together with
`SimpleGraph.gerke_kohayakawa_rodl_steger_twoSided`:

1. `single_vertex_bad_sample_fail_le`: second-moment hypergeometric bound showing that a non-dense
   neighborhood pair `(A_x, B_x)` fails to yield a `(ε'/4, α, p)`-lower-dense intersection sample
   `(P.1 ∩ A_x, P.2 ∩ B_x)` with probability at most `μ / 40` under uniform fixed-size sampling.
2. `exists_badGen_size_reduction`: shrinks any `isBadGen twoSided` tripartite graph with large part
   sizes `M₁, M₂, M₃` to fixed target sizes `m₁, m₂, m₃` with `η = η(α, μ)` independent of
   `twoSided`, `ε'`, `ε_prev`, and the vertex type `V`.
-/

public section

namespace Papers.arxiv_2307_12028

open Finset SimpleGraph

private noncomputable def goodSamplePairs {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (Y Z A_x B_x : Finset V) (m₂ m₃ : ℕ) (ε' α p : ℝ) :
    Finset (Finset V × Finset V) := by
  classical
  exact {P ∈ Y.powersetCard m₂ ×ˢ Z.powersetCard m₃ |
    T.IsLowerDensePair (ε' / 4) α p (P.1 ∩ A_x) (P.2 ∩ B_x)}

private lemma mem_goodSamplePairs_iff {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Y Z A_x B_x : Finset V} {m₂ m₃ : ℕ} {ε' α p : ℝ}
    {P : Finset V × Finset V} :
    P ∈ goodSamplePairs T Y Z A_x B_x m₂ m₃ ε' α p ↔
      P ∈ Y.powersetCard m₂ ×ˢ Z.powersetCard m₃ ∧
        T.IsLowerDensePair (ε' / 4) α p (P.1 ∩ A_x) (P.2 ∩ B_x) := by
  classical simp [goodSamplePairs]

private lemma inv_YZ_bound {α ε' μ c : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hε'₀ : 0 < ε') (hμ₀ : 0 < μ) (hc : 0 < c)
    (hc_lb : 1000000 / (ε' ^ 2 * α * μ) ≤ c) :
    200 * c ≤ μ * ((ε' / 16) * c) ^ 2 ∧ 1000000 ≤ ε' ^ 2 * μ * c := by
  have h2 : 1000000 / α ≤ ε' ^ 2 * μ * c := by
    have hmul := mul_le_mul_of_nonneg_left hc_lb (mul_nonneg (sq_nonneg ε') hμ₀.le)
    have h3 : ε' ^ 2 * μ * (1000000 / (ε' ^ 2 * α * μ)) = 1000000 / α := by field_simp
    linarith only [hmul, h3]
  have h5 : (1000000 : ℝ) ≤ 1000000 / α :=
    (le_div_iff₀ hα₀).mpr ((mul_le_mul_of_nonneg_left hα₁ (by norm_num)).trans_eq (mul_one 1000000))
  have hbig : 1000000 ≤ ε' ^ 2 * μ * c := h5.trans h2
  refine ⟨?_, hbig⟩
  have h3 : μ * ((ε' / 16) * c) ^ 2 = (ε' ^ 2 * μ * c) * c / 256 := by ring
  rw [h3, le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
  have h200 : (200 * 256 : ℝ) ≤ ε' ^ 2 * μ * c := by linarith only [hbig]
  have hmul : (200 * 256 : ℝ) * c ≤ (ε' ^ 2 * μ * c) * c := mul_le_mul_of_nonneg_right h200 hc.le
  linarith only [hmul]

private lemma single_vertex_bad_sample_FW_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {Y Z Y₂ Z₂ : Finset V}
    (hY₂Y : Y₂ ⊆ Y) (hZ₂Z : Z₂ ⊆ Z) {m₂ m₃ : ℕ}
    (hm₂ : 1 ≤ m₂) (hm₂Y : m₂ ≤ #Y) (hm₃ : 1 ≤ m₃) (hm₃Z : m₃ ≤ #Z)
    {α ε' μ p : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε'₀ : 0 < ε') (hε'α : ε' ≤ α / 8)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hp₀ : 0 < p)
    (hE₂_lt : (#(T.interedges Y₂ Z₂) : ℝ) < (α - ε') * p * (#Y₂ : ℝ) * (#Z₂ : ℝ))
    (hDY : ∀ y ∈ Y₂, (#(T.neighborFinset y ∩ Z₂) : ℝ) ≤ 2 * ((α - ε') * p) * (#Z₂ : ℝ))
    (hDZ : ∀ z ∈ Z₂, (#(T.neighborFinset z ∩ Y₂) : ℝ) ≤ 4 * ((α - ε') * p) * (#Y₂ : ℝ))
    (hL₂ : 4000000 / (ε' ^ 3 * α ^ 2 * μ) ≤ p ^ 2 * (m₂ : ℝ))
    (hμ_Y₂_num : 1000000 / (ε' ^ 2 * α * μ) ≤ (#Y₂ : ℝ) * (m₂ : ℝ) / (#Y : ℝ))
    (hμ_Z₂_num : 1000000 / (ε' ^ 2 * α * μ) ≤ (#Z₂ : ℝ) * (m₃ : ℝ) / (#Z : ℝ))
    (hp_μ_Y₂ : (ε' / 4) * α * (p * (m₂ : ℝ)) ≤ (#Y₂ : ℝ) * (m₂ : ℝ) / (#Y : ℝ)) :
    let Ω₂₃ := Y.powersetCard m₂ ×ˢ Z.powersetCard m₃
    let q₂ := (m₂ : ℝ) / (#Y : ℝ)
    let q₃ := (m₃ : ℝ) / (#Z : ℝ)
    let μ_W := (#(T.interedges Y₂ Z₂) : ℝ) * q₂ * q₃
    let M_W := (α - ε') * p * ((#Y₂ : ℝ) * (m₂ : ℝ) / (#Y : ℝ)) * ((#Z₂ : ℝ) * (m₃ : ℝ) / (#Z : ℝ))
    let t_W := (ε' / 16) * M_W
    (#{P ∈ Ω₂₃ | μ_W + t_W ≤ (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) ≤
      (μ / 200) * (#Ω₂₃ : ℝ) := by
  classical
  intro Ω₂₃ q₂ q₃ μ_W M_W t_W
  let μ_Y₂ : ℝ := (#Y₂ : ℝ) * (m₂ : ℝ) / (#Y : ℝ)
  let μ_Z₂ : ℝ := (#Z₂ : ℝ) * (m₃ : ℝ) / (#Z : ℝ)
  have hμY₂_pos : 0 < μ_Y₂ := lt_of_lt_of_le (by positivity) hμ_Y₂_num
  have hμZ₂_pos : 0 < μ_Z₂ := lt_of_lt_of_le (by positivity) hμ_Z₂_num
  have hY_eps : 1000000 ≤ ε' ^ 2 * μ * μ_Y₂ :=
    (inv_YZ_bound hα₀ hα₁ hε'₀ hμ₀ hμY₂_pos hμ_Y₂_num).2
  have hZ_eps : 1000000 ≤ ε' ^ 2 * μ * μ_Z₂ :=
    (inv_YZ_bound hα₀ hα₁ hε'₀ hμ₀ hμZ₂_pos hμ_Z₂_num).2
  have hαε_nn : 0 ≤ α - ε' := by linarith only [hα₀, hε'α]
  have hMW_pos : 0 < M_W := by
    have hαε_pos : 0 < α - ε' := by linarith only [hα₀, hε'α]
    exact mul_pos (mul_pos (mul_pos hαε_pos hp₀) hμY₂_pos) hμZ₂_pos
  have htW_pos : 0 < t_W := mul_pos (div_pos hε'₀ (by norm_num)) hMW_pos
  let D_Y := 2 * ((α - ε') * p) * (#Z₂ : ℝ); let D_Z := 4 * ((α - ε') * p) * (#Y₂ : ℝ)
  have hDY_nn : 0 ≤ D_Y :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hαε_nn hp₀.le)) (Nat.cast_nonneg _)
  have hDZ_nn : 0 ≤ D_Z :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hαε_nn hp₀.le)) (Nat.cast_nonneg _)
  have hq₂_nn : 0 ≤ q₂ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hq₃_nn : 0 ≤ q₃ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hc := bipartite_hypergeom_chebyshev T hY₂Y hZ₂Z hm₂ hm₂Y hm₃ hm₃Z hDY hDZ htW_pos
  have hE_ub : (#(T.interedges Y₂ Z₂) : ℝ) ≤ (α - ε') * p * (#Y₂ : ℝ) * (#Z₂ : ℝ) := hE₂_lt.le
  have hμ_W_ub : μ_W ≤ M_W := by
    have h1 := mul_le_mul_of_nonneg_right hE_ub (mul_nonneg hq₂_nn hq₃_nn)
    have h2 : (α - ε') * p * (#Y₂ : ℝ) * (#Z₂ : ℝ) * (q₂ * q₃) = M_W := by
      dsimp [M_W, q₂, q₃]; ring
    exact (h1.trans_eq h2).trans_eq' (by dsimp [μ_W]; ring)
  have hDY_ub : (#(T.interedges Y₂ Z₂) : ℝ) * D_Y * q₂ * q₃ ^ 2 ≤
      2 * ((α - ε') * p * μ_Z₂) * M_W := by
    have h1 := mul_le_mul_of_nonneg_right hE_ub
      (mul_nonneg (mul_nonneg hDY_nn hq₂_nn) (sq_nonneg q₃))
    refine (h1.trans_eq' (by ring)).trans_eq ?_
    dsimp [D_Y, M_W, μ_Y₂, μ_Z₂, q₂, q₃]; ring
  have hDZ_ub : (#(T.interedges Y₂ Z₂) : ℝ) * D_Z * q₂ ^ 2 * q₃ ≤
      4 * ((α - ε') * p * μ_Y₂) * M_W := by
    have h1 := mul_le_mul_of_nonneg_right hE_ub
      (mul_nonneg (mul_nonneg hDZ_nn (sq_nonneg q₂)) hq₃_nn)
    refine (h1.trans_eq' (by ring)).trans_eq ?_
    dsimp [D_Z, M_W, μ_Y₂, μ_Z₂, q₂, q₃]; ring
  let S := μ_W + (#(T.interedges Y₂ Z₂) : ℝ) * D_Y * q₂ * q₃ ^ 2 +
    (#(T.interedges Y₂ Z₂) : ℝ) * D_Z * q₂ ^ 2 * q₃
  by_cases hS0 : S = 0
  · have hc0 : (#{P ∈ Ω₂₃ | μ_W + t_W ≤
        (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) = 0 := by
      have hle0 : t_W ^ 2 * (#{P ∈ Ω₂₃ | μ_W + t_W ≤
          (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) ≤ 0 := by
        have hc' : t_W ^ 2 * (#{P ∈ Ω₂₃ | μ_W + t_W ≤
            (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) ≤ S * (#Ω₂₃ : ℝ) := by
          dsimp only [Ω₂₃, μ_W, D_Y, D_Z, q₂, q₃, S] at hc ⊢; exact hc
        rw [hS0, zero_mul] at hc'; exact hc'
      have hnn0 : 0 ≤ t_W ^ 2 * (#{P ∈ Ω₂₃ | μ_W + t_W ≤
          (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) :=
        mul_nonneg (sq_nonneg t_W) (Nat.cast_nonneg _)
      have h0 : t_W ^ 2 * (#{P ∈ Ω₂₃ | μ_W + t_W ≤
          (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) = 0 := le_antisymm hle0 hnn0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 htW_pos.ne')
    rw [hc0]; exact mul_nonneg (div_nonneg hμ₀.le (by norm_num)) (Nat.cast_nonneg _)
  · have hS_pos : 0 < S := lt_of_le_of_ne (by
      dsimp only [S, μ_W]
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq₂_nn) hq₃_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hDY_nn) hq₂_nn) (sq_nonneg q₃)))
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hDZ_nn) (sq_nonneg q₂)) hq₃_nn))
      (Ne.symm hS0)
    have hαε_ge : (7 / 8 : ℝ) * α ≤ α - ε' := by linarith only [hε'α]
    have hm₂_prod : 875000 / (ε' ^ 2 * μ) ≤ (α - ε') * p * μ_Y₂ := by
      have h1 : (7 / 8 : ℝ) * α * ((ε' / 4) * α) * (p ^ 2 * (m₂ : ℝ)) ≤ (α - ε') * p * μ_Y₂ := by
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hαε_ge hp₀.le) hp_μ_Y₂
          (mul_nonneg (mul_nonneg (div_nonneg hε'₀.le (by norm_num)) hα₀.le)
            (mul_nonneg hp₀.le (Nat.cast_nonneg m₂)))
          (mul_nonneg hαε_nn hp₀.le)
        calc (7 / 8 : ℝ) * α * ((ε' / 4) * α) * (p ^ 2 * (m₂ : ℝ))
            = (7 / 8 * α * p) * ((ε' / 4) * α * (p * (m₂ : ℝ))) := by ring
          _ ≤ (α - ε') * p * μ_Y₂ := hmul
      have h2 : (7 / 8 : ℝ) * α * ((ε' / 4) * α) * (4000000 / (ε' ^ 3 * α ^ 2 * μ)) =
          875000 / (ε' ^ 2 * μ) := by field_simp; norm_num
      have hcoeff_nn : 0 ≤ (7 / 8 : ℝ) * α * ((ε' / 4) * α) :=
        mul_nonneg (mul_nonneg (by norm_num) hα₀.le)
          (mul_nonneg (div_nonneg hε'₀.le (by norm_num)) hα₀.le)
      exact h2.symm.le.trans ((mul_le_mul_of_nonneg_left hL₂ hcoeff_nn).trans h1)
    have hμ_Y₂_lb : 875000 ≤ ε' ^ 2 * μ * ((α - ε') * p * μ_Y₂) := by
      have hnn := mul_nonneg (sq_nonneg ε') hμ₀.le
      have hmul := mul_le_mul_of_nonneg_left hm₂_prod hnn
      have h2 : ε' ^ 2 * μ * (875000 / (ε' ^ 2 * μ)) = 875000 := by field_simp
      linarith only [hmul, h2]
    have hε'1 : ε' ≤ 1 := hε'α.trans (by linarith only [hα₁])
    have hμ_Z₂_ge1 : 1 ≤ μ_Z₂ := by
      have hle1 : ε' ^ 2 * α * μ ≤ 1 := by
        have h12 : ε' ^ 2 * α ≤ 1 :=
          (mul_le_mul (pow_le_one₀ hε'₀.le hε'1) hα₁ hα₀.le zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_mul h12 hμ₁ hμ₀.le zero_le_one).trans_eq (one_mul 1)
      have h1000 : (1 : ℝ) ≤ 1000000 / (ε' ^ 2 * α * μ) :=
        (le_div_iff₀ (mul_pos (mul_pos (sq_pos_of_pos hε'₀) hα₀) hμ₀)).mpr (by linarith only [hle1])
      exact h1000.trans hμ_Z₂_num
    have hMW_lb : 875000 ≤ ε' ^ 2 * μ * M_W := by
      have h1 : (α - ε') * p * μ_Y₂ ≤ M_W := by
        dsimp [M_W, μ_Y₂, μ_Z₂]
        exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg hαε_nn hp₀.le) hμY₂_pos.le) hμ_Z₂_ge1
      exact hμ_Y₂_lb.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg ε') hμ₀.le))
    have ha' : (200 * 256 : ℝ) ≤ (1 / 3 : ℝ) * (ε' ^ 2 * μ * M_W) := by linarith only [hMW_lb]
    have hb' : 200 * 256 * (2 * ((α - ε') * p * μ_Z₂)) ≤ (1 / 3 : ℝ) * (ε' ^ 2 * μ * M_W) := by
      have hmul := mul_le_mul_of_nonneg_right
        (show (400 * 256 : ℝ) ≤ (1 / 3 : ℝ) * (ε' ^ 2 * μ * μ_Y₂) by linarith only [hY_eps])
        (mul_nonneg (mul_nonneg hαε_nn hp₀.le) hμZ₂_pos.le)
      have heq : (1 / 3 : ℝ) * (ε' ^ 2 * μ * μ_Y₂) * ((α - ε') * p * μ_Z₂) =
          (1 / 3 : ℝ) * (ε' ^ 2 * μ * M_W) := by dsimp [M_W, μ_Y₂, μ_Z₂]; ring
      linarith only [hmul, heq]
    have hc' : 200 * 256 * (4 * ((α - ε') * p * μ_Y₂)) ≤ (1 / 3 : ℝ) * (ε' ^ 2 * μ * M_W) := by
      have hmul := mul_le_mul_of_nonneg_right
        (show (800 * 256 : ℝ) ≤ (1 / 3 : ℝ) * (ε' ^ 2 * μ * μ_Z₂) by linarith only [hZ_eps])
        (mul_nonneg (mul_nonneg hαε_nn hp₀.le) hμY₂_pos.le)
      have heq : (1 / 3 : ℝ) * (ε' ^ 2 * μ * μ_Z₂) * ((α - ε') * p * μ_Y₂) =
          (1 / 3 : ℝ) * (ε' ^ 2 * μ * M_W) := by dsimp [M_W, μ_Y₂, μ_Z₂]; ring
      linarith only [hmul, heq]
    have hinv_W : 200 * S ≤ μ * t_W ^ 2 := by
      have htW_sq : μ * t_W ^ 2 = (ε' ^ 2 * μ * M_W) * M_W / 256 := by dsimp [t_W]; ring
      rw [htW_sq, le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
      calc 200 * S * 256
          = 200 * 256 * (μ_W + (#(T.interedges Y₂ Z₂) : ℝ) * D_Y * q₂ * q₃ ^ 2 +
              (#(T.interedges Y₂ Z₂) : ℝ) * D_Z * q₂ ^ 2 * q₃) := by ring
        _ ≤ 200 * 256 * (M_W + 2 * ((α - ε') * p * μ_Z₂) * M_W +
              4 * ((α - ε') * p * μ_Y₂) * M_W) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hμ_W_ub hDY_ub) hDZ_ub)
              (by norm_num)
        _ = (200 * 256 * (1 + 2 * ((α - ε') * p * μ_Z₂) +
              4 * ((α - ε') * p * μ_Y₂))) * M_W := by ring
        _ ≤ (ε' ^ 2 * μ * M_W) * M_W :=
            mul_le_mul_of_nonneg_right (by linarith only [ha', hb', hc']) hMW_pos.le
    have hfin : 200 * (#{P ∈ Ω₂₃ | μ_W + t_W ≤
        (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) * S ≤ μ * (#Ω₂₃ : ℝ) * S := by
      have hL : 200 * (#{P ∈ Ω₂₃ | μ_W + t_W ≤
            (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) * S ≤
          μ * t_W ^ 2 * (#{P ∈ Ω₂₃ | μ_W + t_W ≤
            (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) := by
        calc 200 * (#{P ∈ Ω₂₃ | μ_W + t_W ≤
                (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) * S
            = (200 * S) * (#{P ∈ Ω₂₃ | μ_W + t_W ≤
                (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) := by ring
          _ ≤ (μ * t_W ^ 2) * (#{P ∈ Ω₂₃ | μ_W + t_W ≤
                (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) :=
              mul_le_mul_of_nonneg_right hinv_W (Nat.cast_nonneg _)
      have hc_m := mul_le_mul_of_nonneg_left hc hμ₀.le
      linarith only [hL, hc_m]
    linarith only [le_of_mul_le_mul_right hfin hS_pos]

private lemma single_vertex_good_implies_bad_event {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {Yh Zh Y₁ Z₁ Y₂ Z₂ A_x B_x : Finset V}
    (hY₁A : Y₁ ⊆ A_x) (hZ₁B : Z₁ ⊆ B_x) (hY₂Y₁ : Y₂ ⊆ Y₁) (hZ₂Z₁ : Z₂ ⊆ Z₁)
    {α ε' p μ_A μ_B μ_Y₂ μ_Z₂ μ_W : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε'₀ : 0 < ε') (hε'α : ε' ≤ α / 8) (hp₀ : 0 < p)
    (hμY₂_pos : 0 < μ_Y₂) (hμZ₂_pos : 0 < μ_Z₂)
    (hμ_Y₂_ge : (ε' / 2) * μ_A ≤ μ_Y₂) (hμ_Z₂_ge : (ε' / 2) * μ_B ≤ μ_Z₂)
    (hμ_W_ub : μ_W ≤ (α - ε') * p * μ_Y₂ * μ_Z₂)
    (hcA_ub : (#(Yh ∩ A_x) : ℝ) < (17 / 16 : ℝ) * μ_A)
    (hcB_ub : (#(Zh ∩ B_x) : ℝ) < (17 / 16 : ℝ) * μ_B)
    (hcY_lb : μ_Y₂ - (ε' / 16) * μ_Y₂ < (#(Yh ∩ Y₂) : ℝ))
    (hcZ_lb : μ_Z₂ - (ε' / 16) * μ_Z₂ < (#(Zh ∩ Z₂) : ℝ))
    (hcW_ub : (#(T.interedges (Yh ∩ Y₂) (Zh ∩ Z₂)) : ℝ) <
      μ_W + (ε' / 16) * ((α - ε') * p * μ_Y₂ * μ_Z₂)) :
    ¬ T.IsLowerDensePair (ε' / 4) α p (Yh ∩ A_x) (Zh ∩ B_x) := by
  intro hdense
  have hsubY : Yh ∩ Y₂ ⊆ Yh ∩ A_x := inter_subset_inter Subset.rfl (hY₂Y₁.trans hY₁A)
  have hsubZ : Zh ∩ Z₂ ⊆ Zh ∩ B_x := inter_subset_inter Subset.rfl (hZ₂Z₁.trans hZ₁B)
  have h1sub_pos : 0 < 1 - ε' / 16 := by linarith only [hε'α, hα₁]
  have hε'1 : ε' ≤ 1 := hε'α.trans (by linarith only [hα₁])
  have hfracY : (ε' / 4) * (#(Yh ∩ A_x) : ℝ) ≤ (#(Yh ∩ Y₂) : ℝ) := by
    have h17 : (ε' / 4) * ((17 / 16 : ℝ) * μ_A) ≤ (17 / 32 : ℝ) * μ_Y₂ :=
      (mul_le_mul_of_nonneg_left hμ_Y₂_ge (by norm_num : (0 : ℝ) ≤ 17 / 32)).trans_eq' (by ring)
    have h32 : (17 / 32 : ℝ) * μ_Y₂ ≤ (1 - ε' / 16) * μ_Y₂ :=
      mul_le_mul_of_nonneg_right (by linarith only [hε'α, hα₁]) hμY₂_pos.le
    have h2 : (ε' / 4) * (#(Yh ∩ A_x) : ℝ) ≤ (ε' / 4) * ((17 / 16 : ℝ) * μ_A) :=
      mul_le_mul_of_nonneg_left hcA_ub.le (by positivity)
    linarith only [h17, h32, h2, hcY_lb,
      show (1 - ε' / 16) * μ_Y₂ = μ_Y₂ - (ε' / 16) * μ_Y₂ by ring]
  have hfracZ : (ε' / 4) * (#(Zh ∩ B_x) : ℝ) ≤ (#(Zh ∩ Z₂) : ℝ) := by
    have h17 : (ε' / 4) * ((17 / 16 : ℝ) * μ_B) ≤ (17 / 32 : ℝ) * μ_Z₂ :=
      (mul_le_mul_of_nonneg_left hμ_Z₂_ge (by norm_num : (0 : ℝ) ≤ 17 / 32)).trans_eq' (by ring)
    have h32 : (17 / 32 : ℝ) * μ_Z₂ ≤ (1 - ε' / 16) * μ_Z₂ :=
      mul_le_mul_of_nonneg_right (by linarith only [hε'α, hα₁]) hμZ₂_pos.le
    have h2 : (ε' / 4) * (#(Zh ∩ B_x) : ℝ) ≤ (ε' / 4) * ((17 / 16 : ℝ) * μ_B) :=
      mul_le_mul_of_nonneg_left hcB_ub.le (by positivity)
    linarith only [h17, h32, h2, hcZ_lb,
      show (1 - ε' / 16) * μ_Z₂ = μ_Z₂ - (ε' / 16) * μ_Z₂ by ring]
  have hY2_pos : (0 : ℝ) < (#(Yh ∩ Y₂) : ℝ) := by
    have : 0 < (1 - ε' / 16) * μ_Y₂ := mul_pos h1sub_pos hμY₂_pos
    linarith only [this, hcY_lb, show (1 - ε' / 16) * μ_Y₂ = μ_Y₂ - (ε' / 16) * μ_Y₂ by ring]
  have hZ2_pos : (0 : ℝ) < (#(Zh ∩ Z₂) : ℝ) := by
    have : 0 < (1 - ε' / 16) * μ_Z₂ := mul_pos h1sub_pos hμZ₂_pos
    linarith only [this, hcZ_lb, show (1 - ε' / 16) * μ_Z₂ = μ_Z₂ - (ε' / 16) * μ_Z₂ by ring]
  have hdens_ge := (SimpleGraph.isLowerDensePair_iff.mp hdense)
    (Yh ∩ Y₂) hsubY (Zh ∩ Z₂) hsubZ hfracY hfracZ
  rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_natCast, le_div_iff₀ (mul_pos hY2_pos hZ2_pos)] at hdens_ge
  have hE_ge : (α - ε' / 4) * p * ((1 - ε' / 16) * μ_Y₂) * ((1 - ε' / 16) * μ_Z₂) ≤
      (#(T.interedges (Yh ∩ Y₂) (Zh ∩ Z₂)) : ℝ) := by
    have hα4_nn : 0 ≤ (α - ε' / 4) * p := mul_nonneg (by linarith only [hα₀, hε'α]) hp₀.le
    have h1 : (α - ε' / 4) * p * ((1 - ε' / 16) * μ_Y₂) ≤
        (α - ε' / 4) * p * (#(Yh ∩ Y₂) : ℝ) :=
      mul_le_mul_of_nonneg_left (by
        linarith only [hcY_lb, show (1 - ε' / 16) * μ_Y₂ = μ_Y₂ - (ε' / 16) * μ_Y₂ by ring])
        hα4_nn
    have h2 : (α - ε' / 4) * p * (#(Yh ∩ Y₂) : ℝ) * ((1 - ε' / 16) * μ_Z₂) ≤
        (α - ε' / 4) * p * (#(Yh ∩ Y₂) : ℝ) * (#(Zh ∩ Z₂) : ℝ) :=
      mul_le_mul_of_nonneg_left (by
        linarith only [hcZ_lb, show (1 - ε' / 16) * μ_Z₂ = μ_Z₂ - (ε' / 16) * μ_Z₂ by ring])
        (mul_nonneg hα4_nn (Nat.cast_nonneg _))
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg h1sub_pos.le hμZ₂_pos.le)
    linarith only [h2, h3, hdens_ge]
  have hcoef : (α - ε') * (1 + ε' / 16) ≤ (α - ε' / 4) * (1 - ε' / 16) ^ 2 := by
    have hαε' : α * ε' ≤ ε' := (mul_le_mul_of_nonneg_right hα₁ hε'₀.le).trans_eq (one_mul ε')
    have hε'3 : ε' ^ 3 ≤ ε' := by
      calc ε' ^ 3 = ε' ^ 2 * ε' := by ring
        _ ≤ 1 * ε' := mul_le_mul_of_nonneg_right (pow_le_one₀ hε'₀.le hε'1) hε'₀.le
        _ = ε' := one_mul ε'
    have hαε'2 : 0 ≤ α * ε' ^ 2 := mul_nonneg hα₀.le (sq_nonneg ε')
    have hdiff : (α - ε' / 4) * (1 - ε' / 16) ^ 2 - (α - ε') * (1 + ε' / 16) =
        (3 / 4) * ε' - (3 / 16) * (α * ε') + (3 / 32) * ε' ^ 2 +
          (α * ε' ^ 2) / 256 - ε' ^ 3 / 1024 := by ring
    linarith only [hdiff, hαε', hε'3, hαε'2, sq_nonneg ε', hε'₀]
  let M_W := (α - ε') * p * μ_Y₂ * μ_Z₂
  have hfinal_ge : μ_W + (ε' / 16) * M_W ≤
      (α - ε' / 4) * p * ((1 - ε' / 16) * μ_Y₂) * ((1 - ε' / 16) * μ_Z₂) := by
    have hM : M_W + (ε' / 16) * M_W = (α - ε') * (1 + ε' / 16) * p * μ_Y₂ * μ_Z₂ := by
      dsimp [M_W]; ring
    have hR : (α - ε' / 4) * p * ((1 - ε' / 16) * μ_Y₂) * ((1 - ε' / 16) * μ_Z₂) =
        (α - ε' / 4) * (1 - ε' / 16) ^ 2 * p * μ_Y₂ * μ_Z₂ := by ring
    have hcmp := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ p * μ_Y₂ * μ_Z₂)
    have hMtW : μ_W + (ε' / 16) * M_W ≤ M_W + (ε' / 16) * M_W := add_le_add hμ_W_ub le_rfl
    linarith only [hR, hM, hcmp, hMtW]
  linarith only [hcW_ub, hE_ge, hfinal_ge]

private lemma single_vertex_bad_sample_fail_le {V : Type*} [Finite V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {Y Z A_x B_x : Finset V}
    (hAY : A_x ⊆ Y) (hBZ : B_x ⊆ Z) {m₂ m₃ : ℕ}
    (hm₂ : 1 ≤ m₂) (hm₂Y : m₂ ≤ #Y) (hm₃ : 1 ≤ m₃) (hm₃Z : m₃ ≤ #Z)
    {α ε' μ p : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε'₀ : 0 < ε') (hε'α : ε' ≤ α / 8)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hAx_ge : (α / 2) * p * (#Y : ℝ) ≤ (#A_x : ℝ))
    (hBx_ge : (α / 2) * p * (#Z : ℝ) ≤ (#B_x : ℝ))
    (hL₂ : 4000000 / (ε' ^ 3 * α ^ 2 * μ) ≤ p ^ 2 * (m₂ : ℝ))
    (hL₃ : 4000000 / (ε' ^ 3 * α ^ 2 * μ) ≤ p * (m₃ : ℝ))
    (hnot : ¬ T.IsLowerDensePair ε' α p A_x B_x) :
    (#(goodSamplePairs T Y Z A_x B_x m₂ m₃ ε' α p) : ℝ) ≤
      (μ / 40) * (#(Y.powersetCard m₂ ×ˢ Z.powersetCard m₃) : ℝ) := by
  classical
  cases nonempty_fintype V
  let Ω₂ := Y.powersetCard m₂; let Ω₃ := Z.powersetCard m₃; let Ω₂₃ := Ω₂ ×ˢ Ω₃
  have hc₂₃ : (#Ω₂₃ : ℝ) = (#Ω₂ : ℝ) * (#Ω₃ : ℝ) := by simp [Ω₂₃, Ω₂, Ω₃]
  have hY_pos : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr (hm₂.trans hm₂Y)
  have hZ_pos : (0 : ℝ) < (#Z : ℝ) := Nat.cast_pos.mpr (hm₃.trans hm₃Z)
  have hp_le_pm₂ : 4000000 / (ε' ^ 3 * α ^ 2 * μ) ≤ p * (m₂ : ℝ) :=
    hL₂.trans (mul_le_mul_of_nonneg_right
      ((sq p).symm ▸ (mul_le_mul_of_nonneg_left hp₁ hp₀.le).trans_eq (mul_one p))
      (Nat.cast_nonneg m₂))
  rw [SimpleGraph.isLowerDensePair_iff] at hnot; push Not at hnot
  rcases hnot with ⟨Y₁, hY₁A, Z₁, hZ₁B, hY₁c, hZ₁c, hdens_lt⟩
  have hY₁_pos : (0 : ℝ) < (#Y₁ : ℝ) := by
    have h0 : 0 < ε' * ((α / 2) * p * (#Y : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hAx_ge hε'₀.le
    linarith only [h0, h1, hY₁c]
  have hZ₁_pos : (0 : ℝ) < (#Z₁ : ℝ) := by
    have h0 : 0 < ε' * ((α / 2) * p * (#Z : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hBx_ge hε'₀.le
    linarith only [h0, h1, hZ₁c]
  rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, div_lt_iff₀ (mul_pos hY₁_pos hZ₁_pos)] at hdens_lt
  have hαε' : 0 < α - ε' := by linarith only [hα₀, hε'α]
  obtain ⟨Y₂, hY₂Y₁, Z₂, hZ₂Z₁, hY₂_half, hZ₂_half, hE₂_lt, hDY, hDZ⟩ :=
    exists_trimmed_sparse_subpair T (card_pos.mp (Nat.cast_pos.mp hY₁_pos))
      (card_pos.mp (Nat.cast_pos.mp hZ₁_pos)) (mul_pos hαε' hp₀)
      (by linarith only [hdens_lt])
  have hY₂Y : Y₂ ⊆ Y := (hY₂Y₁.trans hY₁A).trans hAY
  have hZ₂Z : Z₂ ⊆ Z := (hZ₂Z₁.trans hZ₁B).trans hBZ
  let q₂ : ℝ := (m₂ : ℝ) / (#Y : ℝ); let q₃ : ℝ := (m₃ : ℝ) / (#Z : ℝ)
  let μ_A := (#A_x : ℝ) * m₂ / (#Y : ℝ); let μ_B := (#B_x : ℝ) * m₃ / (#Z : ℝ)
  let μ_Y₂ := (#Y₂ : ℝ) * m₂ / (#Y : ℝ); let μ_Z₂ := (#Z₂ : ℝ) * m₃ / (#Z : ℝ)
  let μ_W := (#(T.interedges Y₂ Z₂) : ℝ) * q₂ * q₃
  have hμ_A_ge : 2000000 / (ε' ^ 3 * α * μ) ≤ μ_A := by
    have h1 : (α / 2) * (p * (m₂ : ℝ)) ≤ μ_A := by
      dsimp [μ_A]; rw [le_div_iff₀ hY_pos]
      exact (mul_le_mul_of_nonneg_right hAx_ge (Nat.cast_nonneg m₂)).trans_eq' (by ring)
    have h2 : (α / 2) * (4000000 / (ε' ^ 3 * α ^ 2 * μ)) = 2000000 / (ε' ^ 3 * α * μ) := by
      field_simp; norm_num
    exact h2.symm.le.trans ((mul_le_mul_of_nonneg_left hp_le_pm₂ (by positivity)).trans h1)
  have hμ_B_ge : 2000000 / (ε' ^ 3 * α * μ) ≤ μ_B := by
    have h1 : (α / 2) * (p * (m₃ : ℝ)) ≤ μ_B := by
      dsimp [μ_B]; rw [le_div_iff₀ hZ_pos]
      exact (mul_le_mul_of_nonneg_right hBx_ge (Nat.cast_nonneg m₃)).trans_eq' (by ring)
    have h2 : (α / 2) * (4000000 / (ε' ^ 3 * α ^ 2 * μ)) = 2000000 / (ε' ^ 3 * α * μ) := by
      field_simp; norm_num
    exact h2.symm.le.trans ((mul_le_mul_of_nonneg_left hL₃ (by positivity)).trans h1)
  have hμ_Y₂_ge : (ε' / 2) * μ_A ≤ μ_Y₂ := by
    have h1 : (ε' / 2) * (#A_x : ℝ) ≤ (#Y₂ : ℝ) := by
      have hdiv : (ε' * (#A_x : ℝ)) / 2 < (#Y₂ : ℝ) :=
        (div_le_div_of_nonneg_right hY₁c two_pos.le).trans_lt hY₂_half
      linarith only [hdiv]
    calc (ε' / 2) * μ_A
        = (ε' / 2 * (#A_x : ℝ)) * ((m₂ : ℝ) / (#Y : ℝ)) := by dsimp [μ_A]; ring
      _ ≤ (#Y₂ : ℝ) * ((m₂ : ℝ) / (#Y : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = μ_Y₂ := by dsimp [μ_Y₂]; ring
  have hμ_Z₂_ge : (ε' / 2) * μ_B ≤ μ_Z₂ := by
    have h1 : (ε' / 2) * (#B_x : ℝ) ≤ (#Z₂ : ℝ) := by
      have hdiv : (ε' * (#B_x : ℝ)) / 2 < (#Z₂ : ℝ) :=
        (div_le_div_of_nonneg_right hZ₁c two_pos.le).trans_lt hZ₂_half
      linarith only [hdiv]
    calc (ε' / 2) * μ_B
        = (ε' / 2 * (#B_x : ℝ)) * ((m₃ : ℝ) / (#Z : ℝ)) := by dsimp [μ_B]; ring
      _ ≤ (#Z₂ : ℝ) * ((m₃ : ℝ) / (#Z : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = μ_Z₂ := by dsimp [μ_Z₂]; ring
  have hμ_Y₂_num : 1000000 / (ε' ^ 2 * α * μ) ≤ μ_Y₂ := by
    have h2 : (ε' / 2) * (2000000 / (ε' ^ 3 * α * μ)) = 1000000 / (ε' ^ 2 * α * μ) := by
      field_simp; norm_num
    exact h2.symm.le.trans ((mul_le_mul_of_nonneg_left hμ_A_ge (by positivity)).trans hμ_Y₂_ge)
  have hμ_Z₂_num : 1000000 / (ε' ^ 2 * α * μ) ≤ μ_Z₂ := by
    have h2 : (ε' / 2) * (2000000 / (ε' ^ 3 * α * μ)) = 1000000 / (ε' ^ 2 * α * μ) := by
      field_simp; norm_num
    exact h2.symm.le.trans ((mul_le_mul_of_nonneg_left hμ_B_ge (by positivity)).trans hμ_Z₂_ge)
  have hμA_pos : 0 < μ_A := lt_of_lt_of_le (by positivity) hμ_A_ge
  have hμB_pos : 0 < μ_B := lt_of_lt_of_le (by positivity) hμ_B_ge
  have hμY₂_pos : 0 < μ_Y₂ := lt_of_lt_of_le (by positivity) hμ_Y₂_num
  have hμZ₂_pos : 0 < μ_Z₂ := lt_of_lt_of_le (by positivity) hμ_Z₂_num
  let t_A := μ_A / 16; let t_B := μ_B / 16
  let t_Y := (ε' / 16) * μ_Y₂; let t_Z := (ε' / 16) * μ_Z₂
  let M_W := (α - ε') * p * μ_Y₂ * μ_Z₂; let t_W := (ε' / 16) * M_W
  have hε'1 : ε' ≤ 1 := hε'α.trans (by linarith only [hα₁])
  have hε3α1 : ε' ^ 3 * α ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ hε'₀.le hε'1) hα₀.le).trans (by linarith only [hα₁])
  have h_inv_AB : ∀ c : ℝ, 0 < c → 2000000 / (ε' ^ 3 * α * μ) ≤ c →
      200 * c ≤ μ * (c / 16) ^ 2 := fun c hc hc_lb ↦ by
    have h1 : 51200 / μ ≤ c := by
      have : 51200 ≤ 2000000 / (ε' ^ 3 * α) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith only [hε3α1])
      exact ((div_le_div_of_nonneg_right this hμ₀.le).trans_eq (by
        rw [div_div, mul_assoc])).trans hc_lb
    have h2 : 51200 ≤ μ * c := by linarith only [(div_le_iff₀ hμ₀).mp h1]
    have h3 : μ * (c / 16) ^ 2 = (μ * c) * c / 256 := by ring
    rw [h3, le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
    exact (mul_le_mul_of_nonneg_right h2 hc.le).trans_eq' (by ring)
  have hF_A : (#{Yh ∈ Ω₂ | t_A ≤ |((#(Yh ∩ A_x) : ℕ) : ℝ) - μ_A|} : ℝ) ≤ (μ / 200) * (#Ω₂ : ℝ) :=
    hypergeom_tail_exact hAY hm₂ hm₂Y (by dsimp [t_A]; positivity) hμ₀ hμA_pos
      (h_inv_AB μ_A hμA_pos hμ_A_ge)
  have hF_B : (#{Zh ∈ Ω₃ | t_B ≤ |((#(Zh ∩ B_x) : ℕ) : ℝ) - μ_B|} : ℝ) ≤ (μ / 200) * (#Ω₃ : ℝ) :=
    hypergeom_tail_exact hBZ hm₃ hm₃Z (by dsimp [t_B]; positivity) hμ₀ hμB_pos
      (h_inv_AB μ_B hμB_pos hμ_B_ge)
  have hinv_Y := (inv_YZ_bound hα₀ hα₁ hε'₀ hμ₀ hμY₂_pos hμ_Y₂_num).1
  have hinv_Z := (inv_YZ_bound hα₀ hα₁ hε'₀ hμ₀ hμZ₂_pos hμ_Z₂_num).1
  have hF_Y : (#{Yh ∈ Ω₂ | t_Y ≤ |((#(Yh ∩ Y₂) : ℕ) : ℝ) - μ_Y₂|} : ℝ) ≤ (μ / 200) * (#Ω₂ : ℝ) :=
    hypergeom_tail_exact hY₂Y hm₂ hm₂Y (by dsimp [t_Y]; positivity) hμ₀ hμY₂_pos hinv_Y
  have hF_Z : (#{Zh ∈ Ω₃ | t_Z ≤ |((#(Zh ∩ Z₂) : ℕ) : ℝ) - μ_Z₂|} : ℝ) ≤ (μ / 200) * (#Ω₃ : ℝ) :=
    hypergeom_tail_exact hZ₂Z hm₃ hm₃Z (by dsimp [t_Z]; positivity) hμ₀ hμZ₂_pos hinv_Z
  have hp_μ_Y₂ : (ε' / 4) * α * (p * (m₂ : ℝ)) ≤ μ_Y₂ := by
    have hA_lb : (α / 2) * (p * (m₂ : ℝ)) ≤ μ_A := by
      dsimp [μ_A]; rw [le_div_iff₀ hY_pos]
      exact (mul_le_mul_of_nonneg_right hAx_ge (Nat.cast_nonneg m₂)).trans_eq' (by ring)
    have hmul : (ε' / 2) * ((α / 2) * (p * (m₂ : ℝ))) ≤ μ_Y₂ :=
      (mul_le_mul_of_nonneg_left hA_lb (div_nonneg hε'₀.le (by norm_num))).trans hμ_Y₂_ge
    exact hmul.trans_eq' (by ring)
  have hF_W :
      (#{P ∈ Ω₂₃ | μ_W + t_W ≤ (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) ≤
        (μ / 200) * (#Ω₂₃ : ℝ) :=
    single_vertex_bad_sample_FW_le T hY₂Y hZ₂Z hm₂ hm₂Y hm₃ hm₃Z hα₀ hα₁ hε'₀ hε'α hμ₀ hμ₁ hp₀
      hE₂_lt hDY hDZ hL₂ hμ_Y₂_num hμ_Z₂_num hp_μ_Y₂
  have hμ_W_ub : μ_W ≤ M_W := by
    have hq₂_nn : 0 ≤ q₂ := by dsimp [q₂]; positivity
    have hq₃_nn : 0 ≤ q₃ := by dsimp [q₃]; positivity
    have h1 := mul_le_mul_of_nonneg_right hE₂_lt.le (mul_nonneg hq₂_nn hq₃_nn)
    have h2 : (α - ε') * p * (#Y₂ : ℝ) * (#Z₂ : ℝ) * (q₂ * q₃) = M_W := by
      dsimp [M_W, μ_Y₂, μ_Z₂, q₂, q₃]; ring
    exact (h1.trans_eq h2).trans_eq' (by dsimp [μ_W]; ring)
  let F_A := {Yh ∈ Ω₂ | t_A ≤ |((#(Yh ∩ A_x) : ℕ) : ℝ) - μ_A|}
  let F_B := {Zh ∈ Ω₃ | t_B ≤ |((#(Zh ∩ B_x) : ℕ) : ℝ) - μ_B|}
  let F_Y := {Yh ∈ Ω₂ | t_Y ≤ |((#(Yh ∩ Y₂) : ℕ) : ℝ) - μ_Y₂|}
  let F_Z := {Zh ∈ Ω₃ | t_Z ≤ |((#(Zh ∩ Z₂) : ℕ) : ℝ) - μ_Z₂|}
  let F_W := {P ∈ Ω₂₃ | μ_W + t_W ≤ (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)}
  let Bad := (F_A ×ˢ Ω₃) ∪ (Ω₂ ×ˢ F_B) ∪ (F_Y ×ˢ Ω₃) ∪ (Ω₂ ×ˢ F_Z) ∪ F_W
  have hsub : goodSamplePairs T Y Z A_x B_x m₂ m₃ ε' α p ⊆ Bad := by
    intro ⟨Yh, Zh⟩ hP
    rcases mem_goodSamplePairs_iff.mp hP with ⟨hPΩ, hdense⟩
    rcases mem_product.mp hPΩ with ⟨hYh, hZh⟩
    by_contra hnB
    have hnA : Yh ∉ F_A := fun h ↦ hnB (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_product.mpr ⟨h, hZh⟩)))))))))
    have hnB' : Zh ∉ F_B := fun h ↦ hnB (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_product.mpr ⟨hYh, h⟩)))))))))
    have hnY : Yh ∉ F_Y := fun h ↦ hnB (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inr (mem_product.mpr ⟨h, hZh⟩)))))))
    have hnZ : Zh ∉ F_Z := fun h ↦ hnB (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inr (mem_product.mpr ⟨hYh, h⟩)))))
    have hnW : (Yh, Zh) ∉ F_W := fun h ↦ hnB (mem_union.mpr (Or.inr h))
    have hcA_ub : (#(Yh ∩ A_x) : ℝ) < (17 / 16 : ℝ) * μ_A := by
      have := lt_of_not_ge fun h ↦ hnA (mem_filter.mpr ⟨hYh, h⟩)
      linarith only [(abs_lt.mp this).2, show t_A = μ_A / 16 by rfl]
    have hcB_ub : (#(Zh ∩ B_x) : ℝ) < (17 / 16 : ℝ) * μ_B := by
      have := lt_of_not_ge fun h ↦ hnB' (mem_filter.mpr ⟨hZh, h⟩)
      linarith only [(abs_lt.mp this).2, show t_B = μ_B / 16 by rfl]
    have hcY_lb : μ_Y₂ - t_Y < (#(Yh ∩ Y₂) : ℝ) := by
      have := lt_of_not_ge fun h ↦ hnY (mem_filter.mpr ⟨hYh, h⟩)
      linarith only [(abs_lt.mp this).1]
    have hcZ_lb : μ_Z₂ - t_Z < (#(Zh ∩ Z₂) : ℝ) := by
      have := lt_of_not_ge fun h ↦ hnZ (mem_filter.mpr ⟨hZh, h⟩)
      linarith only [(abs_lt.mp this).1]
    have hcW_ub : (#(T.interedges (Yh ∩ Y₂) (Zh ∩ Z₂)) : ℝ) < μ_W + t_W :=
      lt_of_not_ge fun h ↦ hnW (mem_filter.mpr ⟨mem_product.mpr ⟨hYh, hZh⟩, h⟩)
    exact single_vertex_good_implies_bad_event T hY₁A hZ₁B hY₂Y₁ hZ₂Z₁ hα₀ hα₁ hε'₀ hε'α hp₀
      hμY₂_pos hμZ₂_pos hμ_Y₂_ge hμ_Z₂_ge hμ_W_ub hcA_ub hcB_ub hcY_lb hcZ_lb hcW_ub hdense
  have h1 : (#(F_A ×ˢ Ω₃) : ℝ) ≤ (μ / 200) * (#Ω₂₃ : ℝ) := by
    rw [card_product, Nat.cast_mul, hc₂₃, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hF_A (Nat.cast_nonneg _)
  have h2 : (#(Ω₂ ×ˢ F_B) : ℝ) ≤ (μ / 200) * (#Ω₂₃ : ℝ) := by
    rw [card_product, Nat.cast_mul, hc₂₃]
    exact (mul_le_mul_of_nonneg_left hF_B (Nat.cast_nonneg _)).trans_eq (mul_left_comm _ _ _)
  have h3 : (#(F_Y ×ˢ Ω₃) : ℝ) ≤ (μ / 200) * (#Ω₂₃ : ℝ) := by
    rw [card_product, Nat.cast_mul, hc₂₃, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hF_Y (Nat.cast_nonneg _)
  have h4 : (#(Ω₂ ×ˢ F_Z) : ℝ) ≤ (μ / 200) * (#Ω₂₃ : ℝ) := by
    rw [card_product, Nat.cast_mul, hc₂₃]
    exact (mul_le_mul_of_nonneg_left hF_Z (Nat.cast_nonneg _)).trans_eq (mul_left_comm _ _ _)
  have hbad_nat : #Bad ≤ #(F_A ×ˢ Ω₃) + #(Ω₂ ×ˢ F_B) + #(F_Y ×ˢ Ω₃) + #(Ω₂ ×ˢ F_Z) + #F_W :=
    (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)
  have hbad_real : (#Bad : ℝ) ≤ (#(F_A ×ˢ Ω₃) : ℝ) + (#(Ω₂ ×ˢ F_B) : ℝ) +
      (#(F_Y ×ˢ Ω₃) : ℝ) + (#(Ω₂ ×ˢ F_Z) : ℝ) + (#F_W : ℝ) := by exact_mod_cast hbad_nat
  have hg_le : (#(goodSamplePairs T Y Z A_x B_x m₂ m₃ ε' α p) : ℝ) ≤ (#Bad : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub)
  have h5 : 5 * ((μ / 200) * (#Ω₂₃ : ℝ)) = (μ / 40) * (#Ω₂₃ : ℝ) := by
    rw [← mul_assoc]; exact congrArg (· * (#Ω₂₃ : ℝ)) (by ring)
  linarith only [hg_le, hbad_real, h1, h2, h3, h4, hF_W, h5]

/-- Unified Type-I / Type-II size reduction (`main.tex:698–713`, Claim 18 of KRSS 2011):
fixes `η = η(α, μ, η_hat)` first, and for any `0 < ε' ≤ α / 8` and `0 < ε_prev` shrinks arbitrary
`M₁ ≥ m₁`, `M₂ ≥ m₂`, `M₃ ≥ m₃` bad tripartite subgraphs down to fixed sizes `(m₁, m₂, m₃)` with
output pair parameter `η_hat`. -/
theorem exists_badGen_size_reduction.{u}
    {α μ η_hat : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hηh₀ : 0 < η_hat) :
    ∃ η : ℝ, 0 < η ∧ η ≤ α / 400 ∧ η ≤ μ / 400 ∧ η ≤ η_hat ∧
      ∀ {ε' : ℝ}, 0 < ε' → ε' ≤ α / 8 →
        ∀ {ε_prev : ℝ}, 0 < ε_prev → ∃ ε C_red : ℝ, 0 < ε ∧ ε ≤ η ∧ 0 < C_red ∧
          ∀ (twoSided : Bool) {V : Type u} [Fintype V] [DecidableEq V]
            (T : SimpleGraph V) [DecidableRel T.Adj] (X Y Z : Finset V)
            (M₁ M₂ M₃ m₁ m₂ m₃ : ℕ) {p : ℝ},
            0 < p → p ≤ 1 →
            m₁ ≤ M₁ → m₂ ≤ M₂ → m₃ ≤ M₃ →
            C_red / p ≤ (m₁ : ℝ) → C_red / p ^ 2 ≤ (m₂ : ℝ) → C_red / p ≤ (m₃ : ℝ) →
            isBadGen twoSided T X Y Z M₁ M₂ M₃ α ε' ε μ η p →
            ∃ (Th : SimpleGraph V) (_ : DecidableRel Th.Adj), Th ≤ T ∧
              ∃ Xh ⊆ X, ∃ Yh ⊆ Y, ∃ Zh ⊆ Z,
                isBadGen twoSided Th Xh Yh Zh m₁ m₂ m₃ α (ε' / 4) ε_prev (μ / 4) η_hat p := by
  obtain ⟨ε_η, C_η, hε_η₀, hC_η₀, hgkrs_η⟩ :=
    SimpleGraph.gerke_kohayakawa_rodl_steger_twoSided.{u}
      hα₀ hα₁ hηh₀ (by norm_num : (0 : ℝ) < 1 / 40)
  let η := min (min (α / 400) (μ / 400)) (min η_hat ε_η)
  have hη₀ : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (lt_min hηh₀ hε_η₀)
  refine ⟨η, hη₀, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), fun {ε'} hε'₀ hε'α {ε_prev} hεp ↦ ?_⟩
  obtain ⟨ε_gk, C_ε, hε_gk₀, hC_ε₀, hgkrs_ε⟩ :=
    SimpleGraph.gerke_kohayakawa_rodl_steger_twoSided.{u}
      hα₀ hα₁ hεp (by norm_num : (0 : ℝ) < 1 / 40)
  let ε := min ε_gk η
  let C_red := max C_η (max C_ε (max (4000000 / (ε' ^ 3 * α ^ 2 * μ)) (20000 / μ ^ 2 + 1)))
  refine ⟨ε, C_red, lt_min hε_gk₀ hη₀, min_le_right _ _,
    lt_of_lt_of_le hC_η₀ (le_max_left _ _), ?_⟩
  intro twoSided V _ _ T _ X Y Z M₁ M₂ M₃ m₁ m₂ m₃ p hp₀ hp₁
    hm₁M hm₂M hm₃M hm₁C hm₂C hm₃C hbad
  classical
  have hC_η : C_η ≤ C_red := le_max_left _ _
  have hC_ε : C_ε ≤ C_red := (le_max_left _ _).trans (le_max_right _ _)
  have hC_L : 4000000 / (ε' ^ 3 * α ^ 2 * μ) ≤ C_red :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC_μ : 20000 / μ ^ 2 + 1 ≤ C_red :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC_η_div : C_η / p ≤ C_red / p := div_le_div_of_nonneg_right hC_η hp₀.le
  have hC_ε_div : C_ε / p ≤ C_red / p := div_le_div_of_nonneg_right hC_ε hp₀.le
  have hp_ge_p2 : 1 / p ≤ 1 / p ^ 2 :=
    (div_le_div_iff₀ hp₀ (sq_pos_of_pos hp₀)).mpr (by
      rw [one_mul, one_mul, sq]; exact (mul_le_mul_of_nonneg_left hp₁ hp₀.le).trans_eq (mul_one p))
  have hm₂_p : C_red / p ≤ (m₂ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hp_ge_p2 (lt_of_lt_of_le hC_η₀ hC_η).le
    rw [mul_one_div, mul_one_div] at hmul
    exact hmul.trans hm₂C
  have hm₁_pos : 1 ≤ m₁ := Nat.cast_pos.mp ((div_pos (lt_of_lt_of_le hC_η₀ hC_η) hp₀).trans_le hm₁C)
  have hm₂_pos : 1 ≤ m₂ :=
    Nat.cast_pos.mp ((div_pos (lt_of_lt_of_le hC_η₀ hC_η) hp₀).trans_le hm₂_p)
  have hm₃_pos : 1 ≤ m₃ := Nat.cast_pos.mp ((div_pos (lt_of_lt_of_le hC_η₀ hC_η) hp₀).trans_le hm₃C)
  have hcore : Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ #X = M₁ ∧ #Y = M₂ ∧ #Z = M₃ ∧
      T.IsLowerDensePair η α p X Y ∧ (twoSided = true → T.IsLowerDensePair η α p X Z) ∧
      T.IsLowerDensePair ε α p Y Z ∧
      ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧ ∀ x ∈ X',
        ¬ T.IsLowerDensePair ε' α p (T.neighborFinset x ∩ Y) (rightNbr twoSided T x Z) := by
    cases twoSided
    · rw [isBadGen_false, isBadTripartiteI_iff] at hbad
      rcases hbad with ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, _, hdXY, hdYZ, X', hX'X, hX'c, hX'b⟩
      exact ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, hdXY, fun h ↦ by contradiction, hdYZ,
        X', hX'X, hX'c, fun x hx ↦ by simpa only [rightNbr_false] using hX'b x hx⟩
    · rw [isBadGen_true, isBadTripartiteII_iff] at hbad
      rcases hbad with ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, _, ⟨hdXY, hdXZ⟩, hdYZ, X', hX'X, hX'c, hX'b⟩
      exact ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, hdXY, fun _ ↦ hdXZ, hdYZ,
        X', hX'X, hX'c, fun x hx ↦ by simpa only [rightNbr_true] using hX'b x hx⟩
  rcases hcore with ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, hdXY, hdXZ, hdYZ, X', hX'X, hX'c, hX'b⟩
  have hm₁X : m₁ ≤ #X := hcX ▸ hm₁M
  have hm₂Y : m₂ ≤ #Y := hcY ▸ hm₂M
  have hm₃Z : m₃ ≤ #Z := hcZ ▸ hm₃M
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr (hm₁_pos.trans hm₁X)
  have hY_pos : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr (hm₂_pos.trans hm₂Y)
  have hZ_pos : (0 : ℝ) < (#Z : ℝ) := Nat.cast_pos.mpr (hm₃_pos.trans hm₃Z)
  have hη_le_mu : η ≤ μ / 400 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_alpha : η ≤ α / 400 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_epsη : η ≤ ε_η := (min_le_right _ _).trans (min_le_right _ _)
  have hη_le_half_alpha : (α / 2 : ℝ) ≤ α - η := by linarith
  let X'' := {x ∈ X' | (α / 2) * p * (#Y : ℝ) ≤ (#(T.neighborFinset x ∩ Y) : ℝ) ∧
    (twoSided = true → (α / 2) * p * (#Z : ℝ) ≤ (#(T.neighborFinset x ∩ Z) : ℝ))}
  have hX''X' : X'' ⊆ X' := filter_subset _ _
  have hX''X : X'' ⊆ X := hX''X'.trans hX'X
  have hX''_card : (μ / 2) * (#X : ℝ) ≤ (#X'' : ℝ) := by
    let lowY := {x ∈ X | (#(T.neighborFinset x ∩ Y) : ℝ) < (α - η) * p * (#Y : ℝ)}
    let lowZ := {x ∈ X | (#(T.neighborFinset x ∩ Z) : ℝ) < (α - η) * p * (#Z : ℝ)}
    have hlowY : (#lowY : ℝ) < η * (#X : ℝ) :=
      hdXY.card_filter_degree_lt hη₀ (card_pos.mp (Nat.cast_pos.mp hX_pos))
    have hsub_sdiff : X' \ X'' ⊆ if twoSided = true then lowY ∪ lowZ else lowY := by
      intro x hx
      rcases mem_sdiff.mp hx with ⟨hxX', hnx⟩
      have hxX := hX'X hxX'
      have hbaddeg : ¬ ((α / 2) * p * (#Y : ℝ) ≤ (#(T.neighborFinset x ∩ Y) : ℝ) ∧
          (twoSided = true → (α / 2) * p * (#Z : ℝ) ≤ (#(T.neighborFinset x ∩ Z) : ℝ))) :=
        fun h ↦ hnx (mem_filter.mpr ⟨hxX', h⟩)
      have hsub_mulY : (α / 2) * p * (#Y : ℝ) ≤ (α - η) * p * (#Y : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_le_half_alpha hp₀.le) hY_pos.le
      have hsub_mulZ : (α / 2) * p * (#Z : ℝ) ≤ (α - η) * p * (#Z : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_le_half_alpha hp₀.le) hZ_pos.le
      cases hts : twoSided
      · simp only [Bool.false_eq_true, ↓reduceIte, lowY, mem_filter]
        refine ⟨hxX, ?_⟩
        by_contra hge; push Not at hge
        exact hbaddeg
          ⟨hsub_mulY.trans hge, fun h ↦ False.elim (Bool.false_ne_true (hts.symm.trans h))⟩
      · simp only [↓reduceIte, mem_union, lowY, lowZ, mem_filter]
        by_cases hYdeg : (α / 2) * p * (#Y : ℝ) ≤ (#(T.neighborFinset x ∩ Y) : ℝ)
        · right; refine ⟨hxX, ?_⟩
          by_contra hZdeg; push Not at hZdeg
          exact hbaddeg ⟨hYdeg, fun _ ↦ hsub_mulZ.trans hZdeg⟩
        · left; refine ⟨hxX, ?_⟩; push Not at hYdeg; exact hYdeg.trans_le hsub_mulY
    have hsdiff_ub : (#(X' \ X'') : ℝ) ≤ 2 * η * (#X : ℝ) := by
      refine (Nat.cast_le.mpr (card_le_card hsub_sdiff)).trans ?_
      cases hts : twoSided
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith only [hlowY, mul_nonneg hη₀.le hX_pos.le]
      · simp only [↓reduceIte]
        have hlowZ : (#lowZ : ℝ) < η * (#X : ℝ) :=
          (hdXZ hts).card_filter_degree_lt hη₀ (card_pos.mp (Nat.cast_pos.mp hX_pos))
        have hu : (#(lowY ∪ lowZ) : ℝ) ≤ (#lowY : ℝ) + (#lowZ : ℝ) := by
          exact_mod_cast card_union_le lowY lowZ
        linarith only [hlowY, hlowZ, hu]
    have hcard_eq : (#X'' : ℝ) + (#(X' \ X'') : ℝ) = (#X' : ℝ) := by
      have hnat : #X'' + #(X' \ X'') = #X' := by
        rw [add_comm]; exact card_sdiff_add_card_eq_card hX''X'
      exact_mod_cast hnat
    have h2eta : 2 * η * (#X : ℝ) ≤ (μ / 2) * (#X : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hη_le_mu, hμ₀]) hX_pos.le
    linarith only [hX'c, hsdiff_ub, hcard_eq, h2eta]
  let Ω₁ := X.powersetCard m₁; let Ω₂ := Y.powersetCard m₂; let Ω₃ := Z.powersetCard m₃
  let Ω₂₃ := Ω₂ ×ˢ Ω₃
  let Ω₁₂₃ := Ω₁ ×ˢ Ω₂₃
  have hΩ₁_pos : (0 : ℝ) < (#Ω₁ : ℝ) :=
    Nat.cast_pos.mpr (by rw [card_powersetCard]; exact Nat.choose_pos hm₁X)
  have hΩ₂_pos : (0 : ℝ) < (#Ω₂ : ℝ) :=
    Nat.cast_pos.mpr (by rw [card_powersetCard]; exact Nat.choose_pos hm₂Y)
  have hΩ₃_pos : (0 : ℝ) < (#Ω₃ : ℝ) :=
    Nat.cast_pos.mpr (by rw [card_powersetCard]; exact Nat.choose_pos hm₃Z)
  have hc₂₃ : (#Ω₂₃ : ℝ) = (#Ω₂ : ℝ) * (#Ω₃ : ℝ) := by simp [Ω₂₃]
  have hc₁₂₃ : (#Ω₁₂₃ : ℝ) = (#Ω₁ : ℝ) * (#Ω₂ : ℝ) * (#Ω₃ : ℝ) := by simp [Ω₁₂₃, Ω₂₃, mul_assoc]
  have hΩ₂₃_pos : (0 : ℝ) < (#Ω₂₃ : ℝ) := by rw [hc₂₃]; positivity
  have hΩ₁₂₃_pos : (0 : ℝ) < (#Ω₁₂₃ : ℝ) := by rw [hc₁₂₃]; positivity
  let μ_X := (#X'' : ℝ) * (m₁ : ℝ) / (#X : ℝ)
  have hμX_ge : (μ / 2) * (m₁ : ℝ) ≤ μ_X := by
    dsimp [μ_X]; rw [le_div_iff₀ hX_pos]
    calc (μ / 2) * (m₁ : ℝ) * (#X : ℝ) = ((μ / 2) * (#X : ℝ)) * (m₁ : ℝ) := by ring
      _ ≤ (#X'' : ℝ) * (m₁ : ℝ) := mul_le_mul_of_nonneg_right hX''_card (Nat.cast_nonneg _)
  have hμX_pos : 0 < μ_X := lt_of_lt_of_le (by positivity) hμX_ge
  let t₁ : ℝ := (μ / 8) * (m₁ : ℝ)
  have ht₁_pos : 0 < t₁ := by positivity
  have hinv₁ : 200 * μ_X ≤ (1 : ℝ) * t₁ ^ 2 := by
    have hμX_le_m₁ : μ_X ≤ (m₁ : ℝ) := by
      dsimp [μ_X]; rw [div_le_iff₀ hX_pos]
      have hc : (#X'' : ℝ) ≤ (#X : ℝ) := Nat.cast_le.mpr (card_le_card hX''X)
      exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m₁)).trans_eq (mul_comm _ _)
    have hm₁_ge_20000 : 20000 / μ ^ 2 ≤ (m₁ : ℝ) := by
      have hC_nn : (0 : ℝ) ≤ C_red := (hC_μ.trans' (by positivity)).trans_eq rfl
      have : 20000 / μ ^ 2 ≤ C_red / p := by
        calc 20000 / μ ^ 2 ≤ C_red := by linarith only [hC_μ]
          _ = C_red / 1 := (div_one C_red).symm
          _ ≤ C_red / p := div_le_div_of_nonneg_left hC_nn hp₀ hp₁
      exact this.trans hm₁C
    have hm₁_sq : 12800 ≤ μ ^ 2 * (m₁ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm₁_ge_20000 (sq_nonneg μ)
      have h2 : μ ^ 2 * (20000 / μ ^ 2) = 20000 := by field_simp
      linarith only [this, h2]
    have ht₁_sq : (1 : ℝ) * t₁ ^ 2 = (μ ^ 2 * (m₁ : ℝ)) * (m₁ : ℝ) / 64 := by dsimp [t₁]; ring
    rw [ht₁_sq, le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    have h200 : (200 * 64 : ℝ) ≤ μ ^ 2 * (m₁ : ℝ) := by linarith only [hm₁_sq]
    have hmul : (200 * 64 : ℝ) * (m₁ : ℝ) ≤ (μ ^ 2 * (m₁ : ℝ)) * (m₁ : ℝ) :=
      mul_le_mul_of_nonneg_right h200 (Nat.cast_nonneg m₁)
    have hmul2 : 200 * μ_X * 64 ≤ (200 * 64 : ℝ) * (m₁ : ℝ) := by linarith only [hμX_le_m₁]
    exact hmul2.trans hmul
  let F₁ := {Xh ∈ Ω₁ | (#(Xh ∩ X'') : ℝ) < (3 / 8) * μ * (m₁ : ℝ)}
  have hF₁_le : (#F₁ : ℝ) ≤ (1 / 200 : ℝ) * (#Ω₁ : ℝ) := by
    let F₁' := {Xh ∈ Ω₁ | t₁ ≤ |((#(Xh ∩ X'') : ℕ) : ℝ) - μ_X|}
    have hsub₁ : F₁ ⊆ F₁' := fun Xh hXh ↦ by
      rcases mem_filter.mp hXh with ⟨h1, h2⟩
      refine mem_filter.mpr ⟨h1, ?_⟩
      have hdiff : t₁ ≤ μ_X - (#(Xh ∩ X'') : ℝ) := by dsimp [t₁]; linarith only [hμX_ge, h2]
      exact hdiff.trans (le_trans (le_abs_self _) (by rw [abs_sub_comm]))
    have ht := hypergeom_tail_exact hX''X hm₁_pos hm₁X ht₁_pos one_pos hμX_pos hinv₁
    exact (Nat.cast_le.mpr (card_le_card hsub₁)).trans (by simpa [F₁', Ω₁] using ht)
  let B_XY := T.badLowerDensePairs η_hat α p X Y m₁ m₂
  let B_XZ := T.badLowerDensePairs η_hat α p X Z m₁ m₃
  let B_YZ := T.badLowerDensePairs ε_prev α p Y Z m₂ m₃
  have hB_XY : (#B_XY : ℝ) ≤ (1 / 20 : ℝ) * ((#Ω₁ : ℝ) * (#Ω₂ : ℝ)) := by
    have hgk := hgkrs_η T X Y m₁ m₂ hXY hp₀ hp₁ (hC_η_div.trans hm₁C) hm₁X
      (hC_η_div.trans hm₂_p) hm₂Y (hdXY.mono_eps hη_le_epsη hp₀.le)
    have hpow1 : (1 / 40 : ℝ) ^ m₁ ≤ 1 / 40 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm₁_pos).trans_eq (pow_one _)
    have hpow2 : (1 / 40 : ℝ) ^ m₂ ≤ 1 / 40 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm₂_pos).trans_eq (pow_one _)
    have hsum_le : (1 / 40 : ℝ) ^ m₁ + (1 / 40 : ℝ) ^ m₂ ≤ 1 / 20 := by linarith only [hpow1, hpow2]
    have hcprod : (#Ω₁ : ℝ) * (#Ω₂ : ℝ) = ((#X).choose m₁ : ℝ) * ((#Y).choose m₂ : ℝ) := by
      simp [Ω₁, Ω₂]
    rw [hcprod]
    exact hgk.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _))
  have hB_XZ : twoSided = true → (#B_XZ : ℝ) ≤ (1 / 20 : ℝ) * ((#Ω₁ : ℝ) * (#Ω₃ : ℝ)) := by
    intro hts
    have hgk := hgkrs_η T X Z m₁ m₃ hXZ hp₀ hp₁ (hC_η_div.trans hm₁C) hm₁X
      (hC_η_div.trans hm₃C) hm₃Z ((hdXZ hts).mono_eps hη_le_epsη hp₀.le)
    have hpow1 : (1 / 40 : ℝ) ^ m₁ ≤ 1 / 40 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm₁_pos).trans_eq (pow_one _)
    have hpow3 : (1 / 40 : ℝ) ^ m₃ ≤ 1 / 40 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm₃_pos).trans_eq (pow_one _)
    have hsum_le : (1 / 40 : ℝ) ^ m₁ + (1 / 40 : ℝ) ^ m₃ ≤ 1 / 20 := by linarith only [hpow1, hpow3]
    have hcprod : (#Ω₁ : ℝ) * (#Ω₃ : ℝ) = ((#X).choose m₁ : ℝ) * ((#Z).choose m₃ : ℝ) := by
      simp [Ω₁, Ω₃]
    rw [hcprod]
    exact hgk.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _))
  have hB_YZ : (#B_YZ : ℝ) ≤ (1 / 20 : ℝ) * ((#Ω₂ : ℝ) * (#Ω₃ : ℝ)) := by
    have hgk := hgkrs_ε T Y Z m₂ m₃ hYZ hp₀ hp₁ (hC_ε_div.trans hm₂_p) hm₂Y
      (hC_ε_div.trans hm₃C) hm₃Z (hdYZ.mono_eps (min_le_left _ _) hp₀.le)
    have hpow2 : (1 / 40 : ℝ) ^ m₂ ≤ 1 / 40 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm₂_pos).trans_eq (pow_one _)
    have hpow3 : (1 / 40 : ℝ) ^ m₃ ≤ 1 / 40 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm₃_pos).trans_eq (pow_one _)
    have hsum_le : (1 / 40 : ℝ) ^ m₂ + (1 / 40 : ℝ) ^ m₃ ≤ 1 / 20 := by linarith only [hpow2, hpow3]
    have hcprod : (#Ω₂ : ℝ) * (#Ω₃ : ℝ) = ((#Y).choose m₂ : ℝ) * ((#Z).choose m₃ : ℝ) := by
      simp [Ω₂, Ω₃]
    rw [hcprod]
    exact hgk.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _))
  let Good3 := {P ∈ Ω₁₂₃ | P.1 ∉ F₁ ∧ (P.1, P.2.1) ∉ B_XY ∧
    (twoSided = true → (P.1, P.2.2) ∉ B_XZ) ∧ P.2 ∉ B_YZ}
  have hGood3_card : (4 / 5 : ℝ) * (#Ω₁₂₃ : ℝ) < (#Good3 : ℝ) := by
    let F_tot := (F₁ ×ˢ Ω₂₃) ∪ {P ∈ Ω₁₂₃ | (P.1, P.2.1) ∈ B_XY} ∪
      {P ∈ Ω₁₂₃ | twoSided = true ∧ (P.1, P.2.2) ∈ B_XZ} ∪ (Ω₁ ×ˢ B_YZ)
    have hsdiff : Ω₁₂₃ \ F_tot ⊆ Good3 := fun ⟨Xh, Yh, Zh⟩ hP ↦ by
      rcases mem_sdiff.mp hP with ⟨hmem, hn⟩
      refine mem_filter.mpr ⟨hmem,
        fun h ↦ hn (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          (mem_product.mpr ⟨h, (mem_product.mp hmem).2⟩))))))),
        fun h ↦ hn (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_filter.mpr ⟨hmem, h⟩))))))),
        fun hts h ↦ hn (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_filter.mpr ⟨hmem, hts, h⟩))))),
        fun h ↦ hn (mem_union.mpr (Or.inr (mem_product.mpr ⟨(mem_product.mp hmem).1, h⟩)))⟩
    have hc_XY : (#{P ∈ Ω₁₂₃ | (P.1, P.2.1) ∈ B_XY} : ℝ) ≤ (#B_XY : ℝ) * (#Ω₃ : ℝ) := by
      let f : Finset V × Finset V × Finset V → (Finset V × Finset V) × Finset V :=
        fun P ↦ ((P.1, P.2.1), P.2.2)
      have hcard : #{P ∈ Ω₁₂₃ | (P.1, P.2.1) ∈ B_XY} ≤ #(B_XY ×ˢ Ω₃) :=
        card_le_card_of_injOn f (fun P hP ↦ by
          rcases mem_filter.mp (mem_coe.mp hP) with ⟨hPmem, hPB⟩
          exact mem_coe.mpr (mem_product.mpr
            ⟨hPB, (mem_product.mp (mem_product.mp hPmem).2).2⟩))
          (fun a _ b _ hab ↦ by
            rcases Prod.ext_iff.mp hab with ⟨h1, h2⟩
            rcases Prod.ext_iff.mp h1 with ⟨ha1, ha2⟩
            exact Prod.ext ha1 (Prod.ext ha2 h2))
      exact (Nat.cast_le.mpr hcard).trans_eq (by simp [card_product])
    have hc_XZ : (#{P ∈ Ω₁₂₃ | twoSided = true ∧ (P.1, P.2.2) ∈ B_XZ} : ℝ) ≤
        (if twoSided then (#B_XZ : ℝ) * (#Ω₂ : ℝ) else 0) := by
      cases hts : twoSided
      · simp
      · simp only [↓reduceIte, true_and]
        let f : Finset V × Finset V × Finset V → (Finset V × Finset V) × Finset V :=
          fun P ↦ ((P.1, P.2.2), P.2.1)
        have hcard : #{P ∈ Ω₁₂₃ | (P.1, P.2.2) ∈ B_XZ} ≤ #(B_XZ ×ˢ Ω₂) :=
          card_le_card_of_injOn f (fun P hP ↦ by
            rcases mem_filter.mp (mem_coe.mp hP) with ⟨hPmem, hPB⟩
            exact mem_coe.mpr (mem_product.mpr
              ⟨hPB, (mem_product.mp (mem_product.mp hPmem).2).1⟩))
            (fun a _ b _ hab ↦ by
              rcases Prod.ext_iff.mp hab with ⟨h1, h2⟩
              rcases Prod.ext_iff.mp h1 with ⟨ha1, ha2⟩
              exact Prod.ext ha1 (Prod.ext h2 ha2))
        exact (Nat.cast_le.mpr hcard).trans_eq (by simp [card_product])
    have hc_XZ_ub : (#{P ∈ Ω₁₂₃ | twoSided = true ∧ (P.1, P.2.2) ∈ B_XZ} : ℝ) ≤
        (1 / 20 : ℝ) * (#Ω₁₂₃ : ℝ) := by
      refine hc_XZ.trans ?_
      cases hts : twoSided
      · simp
      · simp only [↓reduceIte]
        exact (mul_le_mul_of_nonneg_right (hB_XZ hts) (Nat.cast_nonneg #Ω₂)).trans_eq
          (by rw [hc₁₂₃]; ring)
    have hF_tot_ub : (#F_tot : ℝ) ≤ (31 / 200 : ℝ) * (#Ω₁₂₃ : ℝ) := by
      have hcu : (#F_tot : ℝ) ≤ (#(F₁ ×ˢ Ω₂₃) : ℝ) + (#{P ∈ Ω₁₂₃ | (P.1, P.2.1) ∈ B_XY} : ℝ) +
          (#{P ∈ Ω₁₂₃ | twoSided = true ∧ (P.1, P.2.2) ∈ B_XZ} : ℝ) + (#(Ω₁ ×ˢ B_YZ) : ℝ) := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
      have h1 : (#(F₁ ×ˢ Ω₂₃) : ℝ) ≤ (1 / 200 : ℝ) * (#Ω₁₂₃ : ℝ) := by
        rw [card_product, Nat.cast_mul, hc₁₂₃]
        exact (mul_le_mul_of_nonneg_right hF₁_le hΩ₂₃_pos.le).trans_eq (by rw [hc₂₃]; ring)
      have h2 : (#{P ∈ Ω₁₂₃ | (P.1, P.2.1) ∈ B_XY} : ℝ) ≤ (1 / 20 : ℝ) * (#Ω₁₂₃ : ℝ) :=
        hc_XY.trans ((mul_le_mul_of_nonneg_right hB_XY hΩ₃_pos.le).trans_eq (by rw [hc₁₂₃]; ring))
      have h4 : (#(Ω₁ ×ˢ B_YZ) : ℝ) ≤ (1 / 20 : ℝ) * (#Ω₁₂₃ : ℝ) := by
        rw [card_product, Nat.cast_mul, hc₁₂₃]
        exact (mul_le_mul_of_nonneg_left hB_YZ hΩ₁_pos.le).trans_eq (by ring)
      linarith only [hcu, h1, h2, hc_XZ_ub, h4]
    have hsd_lb : (#Ω₁₂₃ : ℝ) - (#F_tot : ℝ) ≤ (#(Ω₁₂₃ \ F_tot) : ℝ) := by
      have hle : #Ω₁₂₃ - #F_tot ≤ #(Ω₁₂₃ \ F_tot) := by
        have := card_le_card_sdiff_add_card (s := Ω₁₂₃) (t := F_tot); omega
      have h1 : (#Ω₁₂₃ : ℝ) - (#F_tot : ℝ) ≤ ((#Ω₁₂₃ - #F_tot : ℕ) : ℝ) := by
        by_cases h : #F_tot ≤ #Ω₁₂₃
        · rw [Nat.cast_sub h]
        · push Not at h
          have : #Ω₁₂₃ - #F_tot = 0 := Nat.sub_eq_zero_of_le h.le
          have hlt : (#Ω₁₂₃ : ℝ) < (#F_tot : ℝ) := Nat.cast_lt.mpr h
          rw [this, Nat.cast_zero]; linarith only [hlt]
      exact h1.trans (Nat.cast_le.mpr hle)
    have hg_le : (#(Ω₁₂₃ \ F_tot) : ℝ) ≤ (#Good3 : ℝ) := Nat.cast_le.mpr (card_le_card hsdiff)
    linarith only [hF_tot_ub, hsd_lb, hg_le, hΩ₁₂₃_pos]
  let goodVerts (x : V) (P₂₃ : Finset V × Finset V) : Prop :=
    P₂₃ ∈ goodSamplePairs T Y Z (T.neighborFinset x ∩ Y) (rightNbr twoSided T x Z) m₂ m₃ ε' α p
  have hex_good : ∃ P ∈ Good3,
      (μ / 4) * (m₁ : ℝ) ≤ (#{x ∈ P.1 ∩ X'' | ¬ goodVerts x P.2} : ℝ) := by
    by_contra hall; push Not at hall
    have hlow_each : ∀ P ∈ Good3,
        (μ / 8) * (m₁ : ℝ) < (#{x ∈ P.1 ∩ X'' | goodVerts x P.2} : ℝ) := fun P hP ↦ by
      have hP1 : P.1 ∉ F₁ := (mem_filter.mp hP).2.1
      have hP_mem : P.1 ∈ Ω₁ := (mem_product.mp (mem_filter.mp hP).1).1
      have hge38 : (3 / 8) * μ * (m₁ : ℝ) ≤ (#(P.1 ∩ X'') : ℝ) :=
        not_lt.mp fun h ↦ hP1 (mem_filter.mpr ⟨hP_mem, h⟩)
      have hsplit : #{x ∈ P.1 ∩ X'' | goodVerts x P.2} + #{x ∈ P.1 ∩ X'' | ¬ goodVerts x P.2} =
          #(P.1 ∩ X'') := by
        rw [card_filter_add_card_filter_not]
      have hlt := hall P hP
      have hcast : (#{x ∈ P.1 ∩ X'' | goodVerts x P.2} : ℝ) +
          (#{x ∈ P.1 ∩ X'' | ¬ goodVerts x P.2} : ℝ) = (#(P.1 ∩ X'') : ℝ) := by
        exact_mod_cast hsplit
      linarith only [hge38, hlt, hcast]
    have hsum_lb : (μ / 10) * (m₁ : ℝ) * (#Ω₁₂₃ : ℝ) <
        ∑ P ∈ Ω₁₂₃, (#{x ∈ P.1 ∩ X'' | goodVerts x P.2} : ℝ) := by
      have hsubG : Good3 ⊆ Ω₁₂₃ := filter_subset _ _
      have hneG : Good3.Nonempty :=
        card_pos.mp (Nat.cast_pos.mp ((mul_pos (by norm_num) hΩ₁₂₃_pos).trans hGood3_card))
      have h1 : ∑ P ∈ Good3, ((μ / 8) * (m₁ : ℝ)) <
          ∑ P ∈ Good3, (#{x ∈ P.1 ∩ X'' | goodVerts x P.2} : ℝ) :=
        sum_lt_sum_of_nonempty hneG hlow_each
      have h2 : ∑ P ∈ Good3, (#{x ∈ P.1 ∩ X'' | goodVerts x P.2} : ℝ) ≤
          ∑ P ∈ Ω₁₂₃, (#{x ∈ P.1 ∩ X'' | goodVerts x P.2} : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsubG fun _ _ _ ↦ Nat.cast_nonneg _
      rw [sum_const, nsmul_eq_mul] at h1
      have hpos : 0 ≤ (μ / 8) * (m₁ : ℝ) := by positivity
      have h3 : (μ / 10) * (m₁ : ℝ) * (#Ω₁₂₃ : ℝ) ≤ (#Good3 : ℝ) * ((μ / 8) * (m₁ : ℝ)) :=
        (mul_le_mul_of_nonneg_right hGood3_card.le hpos).trans_eq' (by ring)
      linarith only [h1, h2, h3]
    have hsum_ub : ∑ P ∈ Ω₁₂₃, (#{x ∈ P.1 ∩ X'' | goodVerts x P.2} : ℝ) ≤
        (μ / 40) * (m₁ : ℝ) * (#Ω₁₂₃ : ℝ) := by
      have hterm : ∀ P ∈ Ω₁₂₃, (#{x ∈ P.1 ∩ X'' | goodVerts x P.2} : ℝ) =
          ∑ x ∈ X'', if x ∈ P.1 ∧ goodVerts x P.2 then (1 : ℝ) else 0 := fun P _ ↦ by
        have : {x ∈ P.1 ∩ X'' | goodVerts x P.2} = {x ∈ X'' | x ∈ P.1 ∧ goodVerts x P.2} := by
          ext x; simp only [mem_filter, mem_inter]; tauto
        rw [this, card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [sum_congr rfl hterm, sum_comm]
      have hx_ub : ∀ x ∈ X'',
          (∑ P ∈ Ω₁₂₃, if x ∈ P.1 ∧ goodVerts x P.2 then (1 : ℝ) else 0) ≤
            ((m₁ : ℝ) / (#X : ℝ)) * (#Ω₁ : ℝ) * ((μ / 40) * (#Ω₂₃ : ℝ)) := fun x hx ↦ by
        have hxX := hX''X hx
        have hsplit : ∑ P ∈ Ω₁₂₃, (if x ∈ P.1 ∧ goodVerts x P.2 then (1 : ℝ) else 0) =
            (#{Xh ∈ Ω₁ | x ∈ Xh} : ℝ) *
              (#{P₂₃ ∈ Ω₂₃ | goodVerts x P₂₃} : ℝ) := by
          have he : ∀ P : Finset V × Finset V × Finset V,
              (if x ∈ P.1 ∧ goodVerts x P.2 then (1 : ℝ) else 0) =
                (if x ∈ P.1 then 1 else 0) * (if goodVerts x P.2 then 1 else 0) := fun P ↦ by
            by_cases h1 : x ∈ P.1 <;> by_cases h2 : goodVerts x P.2 <;> simp [h1, h2]
          simp_rw [he]; dsimp only [Ω₁₂₃]; rw [sum_product]
          change (∑ Xh ∈ Ω₁, ∑ P₂₃ ∈ Ω₂₃,
            (if x ∈ Xh then (1 : ℝ) else 0) * (if goodVerts x P₂₃ then 1 else 0)) = _
          rw [← sum_mul_sum]
          have hfc1 : (∑ Xh ∈ Ω₁, if x ∈ Xh then (1 : ℝ) else 0) = (#{Xh ∈ Ω₁ | x ∈ Xh} : ℝ) := by
            rw [card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          have hfc2 : (∑ P₂₃ ∈ Ω₂₃, if goodVerts x P₂₃ then (1 : ℝ) else 0) =
              (#{P₂₃ ∈ Ω₂₃ | goodVerts x P₂₃} : ℝ) := by
            rw [card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [hfc1, hfc2]
        rw [hsplit, powersetCard_mem1 hm₁_pos hm₁X hxX]
        have hgood_eq : {P₂₃ ∈ Ω₂₃ | goodVerts x P₂₃} =
            goodSamplePairs T Y Z
              (T.neighborFinset x ∩ Y) (rightNbr twoSided T x Z) m₂ m₃ ε' α p := by
          ext P₂₃; simp only [mem_filter, goodVerts]; exact and_iff_right_of_imp fun h ↦
            (mem_goodSamplePairs_iff.mp h).1
        rw [hgood_eq]
        have hdeg_Y : (α / 2) * p * (#Y : ℝ) ≤ (#(T.neighborFinset x ∩ Y) : ℝ) :=
          (mem_filter.mp hx).2.1
        have hdeg_Z : (α / 2) * p * (#Z : ℝ) ≤ (#(rightNbr twoSided T x Z) : ℝ) := by
          cases hts : twoSided
          · rw [rightNbr_false]
            have hle1 : (α / 2) * p ≤ 1 :=
              (mul_le_mul (by linarith only [hα₁] : α / 2 ≤ 1) hp₁ hp₀.le zero_le_one).trans_eq
                (one_mul 1)
            exact (mul_le_mul_of_nonneg_right hle1 hZ_pos.le).trans_eq (one_mul _)
          · rw [rightNbr_true]; exact (mem_filter.mp hx).2.2 hts
        have hL₂ : 4000000 / (ε' ^ 3 * α ^ 2 * μ) ≤ p ^ 2 * (m₂ : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hm₂C (sq_nonneg p)
          have hp2 : p ^ 2 * (C_red / p ^ 2) = C_red :=
            mul_div_cancel₀ C_red (pow_ne_zero 2 hp₀.ne')
          linarith only [hC_L, h1, hp2]
        have hL₃ : 4000000 / (ε' ^ 3 * α ^ 2 * μ) ≤ p * (m₃ : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hm₃C hp₀.le
          have hp1 : p * (C_red / p) = C_red := mul_div_cancel₀ C_red hp₀.ne'
          linarith only [hC_L, h1, hp1]
        have hsv := single_vertex_bad_sample_fail_le T inter_subset_right
          (rightNbr_subset twoSided T x Z) hm₂_pos hm₂Y hm₃_pos hm₃Z hα₀ hα₁ hε'₀ hε'α hμ₀ hμ₁
          hp₀ hp₁ hdeg_Y hdeg_Z hL₂ hL₃ (hX'b x (hX''X' hx))
        exact mul_le_mul_of_nonneg_left hsv
          (mul_nonneg (div_nonneg (Nat.cast_nonneg m₁) hX_pos.le) hΩ₁_pos.le)
      refine (sum_le_sum hx_ub).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hcX_le : (#X'' : ℝ) ≤ (#X : ℝ) := Nat.cast_le.mpr (card_le_card hX''X)
      have hfac_nn : 0 ≤ ((m₁ : ℝ) / (#X : ℝ)) * (#Ω₁ : ℝ) * ((μ / 40) * (#Ω₂₃ : ℝ)) :=
        mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg m₁) hX_pos.le) hΩ₁_pos.le)
          (mul_nonneg (div_nonneg hμ₀.le (by norm_num)) hΩ₂₃_pos.le)
      have hcalc : (#X'' : ℝ) * (((m₁ : ℝ) / (#X : ℝ)) * (#Ω₁ : ℝ) * ((μ / 40) * (#Ω₂₃ : ℝ))) ≤
          (#X : ℝ) * (((m₁ : ℝ) / (#X : ℝ)) * (#Ω₁ : ℝ) * ((μ / 40) * (#Ω₂₃ : ℝ))) :=
        mul_le_mul_of_nonneg_right hcX_le hfac_nn
      refine hcalc.trans_eq ?_
      have hdiv : (#X : ℝ) * ((m₁ : ℝ) / (#X : ℝ)) = (m₁ : ℝ) := mul_div_cancel₀ _ hX_pos.ne'
      calc (#X : ℝ) * (((m₁ : ℝ) / (#X : ℝ)) * (#Ω₁ : ℝ) * ((μ / 40) * (#Ω₂₃ : ℝ)))
          = ((#X : ℝ) * ((m₁ : ℝ) / (#X : ℝ))) * (#Ω₁ : ℝ) * ((μ / 40) * (#Ω₂₃ : ℝ)) := by ring
        _ = (m₁ : ℝ) * (#Ω₁ : ℝ) * ((μ / 40) * (#Ω₂₃ : ℝ)) := by rw [hdiv]
        _ = (μ / 40) * (m₁ : ℝ) * (#Ω₁₂₃ : ℝ) := by rw [hc₁₂₃, hc₂₃]; ring
    have hm1_pos : (0 : ℝ) < μ * (m₁ : ℝ) * (#Ω₁₂₃ : ℝ) :=
      mul_pos (mul_pos hμ₀ (Nat.cast_pos.mpr hm₁_pos)) hΩ₁₂₃_pos
    linarith only [hsum_lb, hsum_ub, hm1_pos]
  rcases hex_good with ⟨⟨Xh, Yh, Zh⟩, hP_good, hX_bad_card⟩
  rcases mem_filter.mp hP_good with ⟨hPΩ, _, hnXY, hnXZ, hnYZ⟩
  rcases mem_product.mp hPΩ with ⟨hXh, hP₂₃⟩
  rcases mem_product.mp hP₂₃ with ⟨hYh, hZh⟩
  rcases mem_powersetCard.mp hXh with ⟨hXhX, hcXh⟩
  rcases mem_powersetCard.mp hYh with ⟨hYhY, hcYh⟩
  rcases mem_powersetCard.mp hZh with ⟨hZhZ, hcZh⟩
  dsimp only at hnXY hnXZ hnYZ hXhX hcXh hYhY hcYh hZhZ hcZh
  have hdXYh : T.IsLowerDensePair η_hat α p Xh Yh := by
    by_contra h
    exact hnXY (T.mem_badLowerDensePairs_iff.mpr ⟨hXhX, hcXh, hYhY, hcYh, h⟩)
  have hdYZh : T.IsLowerDensePair ε_prev α p Yh Zh := by
    by_contra h
    exact hnYZ (T.mem_badLowerDensePairs_iff.mpr ⟨hYhY, hcYh, hZhZ, hcZh, h⟩)
  have hXsub_sub : {x ∈ Xh ∩ X'' | ¬ goodVerts x (Yh, Zh)} ⊆ Xh :=
    (filter_subset _ _).trans inter_subset_left
  have hXsub_card : (μ / 4) * (#Xh : ℝ) ≤ (#{x ∈ Xh ∩ X'' | ¬ goodVerts x (Yh, Zh)} : ℝ) := by
    rwa [hcXh]
  have hbad_x : ∀ x ∈ {x ∈ Xh ∩ X'' | ¬ goodVerts x (Yh, Zh)},
      ¬ T.IsLowerDensePair (ε' / 4) α p (T.neighborFinset x ∩ Yh) (rightNbr twoSided T x Zh) :=
    fun x hx hdense ↦ by
      have hng := (mem_filter.mp hx).2
      apply hng
      refine mem_goodSamplePairs_iff.mpr ⟨mem_product.mpr ⟨hYh, hZh⟩, ?_⟩
      dsimp only
      rw [inter_comm Yh, inter_assoc, inter_eq_right.mpr hYhY,
        inter_rightNbr_eq twoSided T x hZhZ]
      exact hdense
  have hdisjXY : Disjoint Xh Yh := Disjoint.mono hXhX hYhY hXY
  have hdisjXZ : Disjoint Xh Zh := Disjoint.mono hXhX hZhZ hXZ
  have hdisjYZ : Disjoint Yh Zh := Disjoint.mono hYhY hZhZ hYZ
  have hbad_set : ∃ X' ⊆ Xh, (μ / 4) * (#Xh : ℝ) ≤ (#X' : ℝ) ∧
      ∀ x ∈ X', ¬ T.IsLowerDensePair (ε' / 4) α p
        (T.neighborFinset x ∩ Yh) (rightNbr twoSided T x Zh) :=
    ⟨{x ∈ Xh ∩ X'' | ¬ goodVerts x (Yh, Zh)}, hXsub_sub, hXsub_card, hbad_x⟩
  have hbad_res : isBadGen twoSided (tripartiteRestrict T Xh Yh Zh) Xh Yh Zh
      m₁ m₂ m₃ α (ε' / 4) ε_prev (μ / 4) η_hat p := by
    cases hts : twoSided
    · rw [isBadGen_false]
      exact isBadTripartiteI_tripartiteRestrict T hdisjXY hdisjXZ hdisjYZ hcXh hcYh hcZh
        hdXYh hdYZh (by simpa only [hts, rightNbr_false] using hbad_set)
    · have hdXZh : T.IsLowerDensePair η_hat α p Xh Zh := by
        by_contra h
        exact hnXZ hts (T.mem_badLowerDensePairs_iff.mpr ⟨hXhX, hcXh, hZhZ, hcZh, h⟩)
      rw [isBadGen_true]
      exact isBadTripartiteII_tripartiteRestrict T hdisjXY hdisjXZ hdisjYZ hcXh hcYh hcZh
        hdXYh hdXZh hdYZh (by simpa only [hts, rightNbr_true] using hbad_set)
  exact ⟨tripartiteRestrict T Xh Yh Zh, inferInstance, tripartiteRestrict_le T Xh Yh Zh,
    Xh, hXhX, Yh, hYhY, Zh, hZhZ, hbad_res⟩

end Papers.arxiv_2307_12028
