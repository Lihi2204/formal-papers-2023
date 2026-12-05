module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v1),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal
public import PaperLib.Combinatorics.SpectralGraph.QuantumWalkProducts
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2308_13887.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2308_13887.Periodicity

/-!
# Quantum State Transfer on Cartesian Products (Section 11)

This module formalizes Section 11 of Bikash Bhattacharjya, Hermie Monterde, and
Hiranmoy Pal, *Quantum walks on blow-up graphs* (`arXiv:2308.13887v1`), under standard Lean
axioms.

## Main declarations

- **General Cartesian box-product transfer**:
  `Papers.arxiv_2308_13887.quantumWalk_boxProd_entry`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransferAt_boxProd`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransfer_boxProd_of_same_time`.
- **Example 5 — `(blowUp 2 G) □ hypercubeGraph d`**:
  `Papers.arxiv_2308_13887.not_ex5_hypercube_pst_even`,
  `hasPerfectStateTransferAt_blowUp_two_boxProd_hypercubeGraph_of_mod_four_eq_two`,
  `hasPerfectStateTransferAt_blowUp_two_boxProd_hypercubeGraph_of_even_not_dvd_four`,
  `hasPrettyGoodStateTransfer_blowUp_two_boxProd_hypercubeGraph_of_irrational`.
- **Example 6 — `(blowUp 2 K_{1, m}) □ boxPower n (pathGraph 3)`**:
  `Papers.arxiv_2308_13887.dist_boxPower_pathGraph_three`,
  `Papers.arxiv_2308_13887.dist_boxPower_pathGraph_three_le`,
  `Papers.arxiv_2308_13887.not_ex6_distance_two_pow`,
  `Papers.arxiv_2308_13887.not_ex6_distance_two_pow_of_three_le`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransferAt_boxPower_pathGraph_three`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransferAt_blowUp_two_star_apex`,
  `not_hasPerfectStateTransfer_blowUp_two_star_boxProd_boxPower_pathGraph_three`,
  `Papers.arxiv_2308_13887.not_ex6_pst_of_eq_two_mul_sq`,
  `Papers.arxiv_2308_13887.not_ex6_pgst_of_eq_two_mul_sq`,
  `hasPrettyGoodStateTransfer_blowUp_two_star_boxProd_boxPower_pathGraph_three_iff`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v1`),
Section 11 (`\label{cons}`, lines 606–622).

## Formalization Notes

- **Example 5 (`arXiv_Version_2.tex:617`, counterexample & sharp repair)**: The paper claims PST
  in `(blowUp 2 G) □ Q_d` at `π / 2` whenever `τ = π / g` has `g` an even integer. When `4 ∣ g`
  (e.g. `G = K_{1, 4}` with `g = 4`), `π / 2` is an even multiple of `π / g`, so PST fails both
  at `π / 2` and at every time (`not_ex5_hypercube_pst_even`). PST at `π / 2` holds sharply when
  `g % 4 = 2` (i.e., `Even g ∧ ¬ 4 ∣ g`).
- **Example 6 (`arXiv_Version_2.tex:621`, counterexamples & sharp repairs)**:
  1. The graph distance between `(0, ..., 0)` and `(2, ..., 2)` in `X(n) = P_3^{□ n}` is `2 * n`,
     not `2 ^ n` (`dist_boxPower_pathGraph_three`, `not_ex6_distance_two_pow`).
  2. Contrary to the claim that `(blowUp 2 K_{1, m}) □ X(n)` has PST at `π / √2` when
     `m = 2 * n ^ 2`, no choice of `m ≥ 1` and `n ≥ 1` yields PST at any time
     (`not_hasPerfectStateTransfer_blowUp_two_star_boxProd_boxPower_pathGraph_three`,
     `not_ex6_pst_of_eq_two_mul_sq`), because `U_{X(n)}(t)_{x, y} = ((cos(√2 t) - 1) / 2)^n` has
     modulus `1` only when `√2 t ∈ (2ℤ + 1) π`, which forces `2 √m t = (2ℤ + 1) √(2m) π`.
  3. Contrary to the claim "Otherwise, PGST occurs" (when `m ≠ 2 * n ^ 2`), PGST holds iff `2 * m`
     is not a perfect square (`m = 8, n = 1` is a counterexample: `8 ≠ 2 * 1^2`, yet `2 * 8 = 4^2`
     obstructs PGST).
-/

public section

open Filter SimpleGraph
open scoped Matrix Topology

namespace Papers.arxiv_2308_13887

/-! ### 1. General Cartesian Box-Product Transfer -/

section GeneralBoxProd

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **Section 11**: Transition matrix entry factorization
`U_{G □ H}(t) = U_G(t) ⊗ U_H(t)`. -/
theorem quantumWalk_boxProd_entry (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t : ℝ) (u₁ v₁ : V) (u₂ v₂ : W) :
    (G □ H).quantumWalk t (u₁, u₂) (v₁, v₂) =
      G.quantumWalk t u₁ v₁ * H.quantumWalk t u₂ v₂ :=
  SimpleGraph.quantumWalk_boxProd_apply G H t u₁ v₁ u₂ v₂

/-- **Section 11**: Simultaneous PST at time `τ` in `G` and `H` gives PST at time
`τ` in `G □ H`. -/
theorem hasPerfectStateTransferAt_boxProd {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {u₁ v₁ : V} {u₂ v₂ : W} {τ : ℝ}
    (hG : G.HasPerfectStateTransferAt u₁ v₁ τ) (hH : H.HasPerfectStateTransferAt u₂ v₂ τ) :
    (G □ H).HasPerfectStateTransferAt (u₁, u₂) (v₁, v₂) τ :=
  hG.boxProd hH

/-- **Section 11**: Existence of common-time PST on `G` and `H` yields PST on
`G □ H`. -/
theorem hasPerfectStateTransfer_boxProd_of_same_time {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {u₁ v₁ : V} {u₂ v₂ : W} {τ : ℝ}
    (hG : G.HasPerfectStateTransferAt u₁ v₁ τ) (hH : H.HasPerfectStateTransferAt u₂ v₂ τ) :
    (G □ H).HasPerfectStateTransfer (u₁, u₂) (v₁, v₂) :=
  SimpleGraph.HasPerfectStateTransfer.boxProd_of_same_time hG hH

end GeneralBoxProd

/-! ### 2. Helpers for Stars `K_{1, m}`, Time Negation, and Trigonometric Bounds -/

section Helpers

private lemma isRegularOfDegree_bot (m : ℕ) :
    (⊥ : SimpleGraph (Fin m)).IsRegularOfDegree 0 := by
  intro v
  simp [SimpleGraph.degree, SimpleGraph.neighborFinset]

private lemma connected_blowUp {V : Type*} {n : ℕ}
    {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V] :
    (blowUp n G).Connected := by
  have hadj_ex : ∀ u : V, ∃ z : V, G.Adj u z := by
    intro u
    obtain ⟨u', hu'⟩ := exists_ne u
    obtain ⟨w⟩ := hG u u'
    cases w with
    | nil => exact (hu' rfl).elim
    | @cons _ z _ hadj _ => exact ⟨z, hadj⟩
  have hself : ∀ (u : V) (l m : ZMod n), (blowUp n G).Reachable (l, u) (m, u) := by
    intro u l m
    obtain ⟨z, hadj⟩ := hadj_ex u
    exact Reachable.trans (Adj.reachable (blowUp_adj.mpr hadj : (blowUp n G).Adj (l, u) (0, z)))
      (Adj.reachable (blowUp_adj.mpr hadj.symm : (blowUp n G).Adj (0, z) (m, u)))
  have hreach_walk : ∀ {u v : V}, G.Walk u v →
      ∀ l m : ZMod n, (blowUp n G).Reachable (l, u) (m, v) := by
    intro u v w
    induction w with
    | nil => exact hself _
    | @cons _ b _ hadj _ ih =>
      intro l m
      exact Reachable.trans (Adj.reachable (by simp [hadj])) (ih 0 m)
  refine Connected.mk fun ⟨l, u⟩ ⟨m, v⟩ ↦ ?_
  obtain ⟨w⟩ := hG u v
  exact hreach_walk w l m

private lemma norm_quantumWalk_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (u v : V) :
    ‖G.quantumWalk (-t) u v‖ = ‖G.quantumWalk t u v‖ := by
  rw [← G.quantumWalk_conjTranspose, Matrix.conjTranspose_apply, G.quantumWalk_apply_comm t v u,
    norm_star]

private lemma norm_quantumWalk_odd_int_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {τ : ℝ}
    (h : G.HasPerfectStateTransferAt u v τ) (q : ℤ) :
    ‖G.quantumWalk (((2 * q + 1 : ℤ) : ℝ) * τ) u v‖ = 1 := by
  by_cases hq : 0 ≤ q
  · let k : ℕ := q.toNat
    have hqk : (q : ℝ) = (k : ℝ) := by
      have : (q : ℤ) = (k : ℤ) := (Int.toNat_of_nonneg hq).symm
      exact_mod_cast this
    have htime : (((2 * q + 1 : ℤ) : ℝ) * τ) = ((2 * k + 1 : ℕ) : ℝ) * τ := by
      push_cast
      rw [hqk]
    rw [htime]
    exact ((G.hasPerfectStateTransferAt_iff_norm_eq_one u v _).mp (h.odd_mul k)).2.2
  · let k : ℕ := (-q - 1).toNat
    have hk_eq : (k : ℤ) = -q - 1 := Int.toNat_of_nonneg (by omega)
    have htime : (((2 * q + 1 : ℤ) : ℝ) * τ) = -(((2 * k + 1 : ℕ) : ℝ) * τ) := by
      have hz : (2 * q + 1 : ℤ) = -((2 * k + 1 : ℕ) : ℤ) := by omega
      have hr : ((2 * q + 1 : ℤ) : ℝ) = -(((2 * k + 1 : ℕ) : ℝ)) := by exact_mod_cast hz
      rw [hr, neg_mul]
    rw [htime, norm_quantumWalk_neg]
    exact ((G.hasPerfectStateTransferAt_iff_norm_eq_one u v _).mp (h.odd_mul k)).2.2

private lemma quantumWalk_blowUp_two_star_apex {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin m)))).quantumWalk t (0, none) (1, none) =
      (Complex.cos (2 * Real.sqrt m * t) - 1) / 2 := by
  let H : SimpleGraph (Fin m) := ⊥
  let G : SimpleGraph (Option (Fin m)) := coneGraph H
  have hk : H.IsRegularOfDegree 0 := isRegularOfDegree_bot m
  have hcard : 1 ≤ Fintype.card (Fin m) := by simpa using hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt4 : Real.sqrt (4 * (m : ℝ)) = 2 * Real.sqrt m := by
    have h4 : 4 * (m : ℝ) = (2 * Real.sqrt m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
      ring
    rw [h4, Real.sqrt_sq (by positivity)]
  have hsupp : G.eigenvalueSupport none = {Real.sqrt m, -(Real.sqrt m)} := by
    have hs := eigenvalueSupport_coneGraph_apex hk hcard
    dsimp only at hs
    simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_add, Fintype.card_fin, hsqrt4] at hs
    rw [hs]
    have hp : (2 * Real.sqrt m) / 2 = Real.sqrt m := by ring
    have hn : (0 - 2 * Real.sqrt m) / 2 = -(Real.sqrt m) := by ring
    rw [hp, hn]
  have hp_diag : G.spectralProj (Real.sqrt m) none none = 1 / 2 := by
    have hsp := spectralProj_coneGraph_apex_pos hk hcard
    dsimp only at hsp
    simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_add, Fintype.card_fin, hsqrt4] at hsp
    have hp : (2 * Real.sqrt m) / 2 = Real.sqrt m := by ring
    rw [hp] at hsp
    rw [hsp, Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne']
    ring
  have hm_diag : G.spectralProj (-(Real.sqrt m)) none none = 1 / 2 := by
    have hsm := spectralProj_coneGraph_apex_neg hk hcard
    dsimp only at hsm
    simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_add, Fintype.card_fin, hsqrt4] at hsm
    have hn : (0 - 2 * Real.sqrt m) / 2 = -(Real.sqrt m) := by ring
    rw [hn] at hsm
    rw [hsm, neg_sq, Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne']
    ring
  have hne : Real.sqrt m ≠ -(Real.sqrt m) := by
    have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    linarith
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [quantumWalk_blowUp_apply_of_ne (le_rfl : 2 ≤ 2) G t h01 none, hsupp, Finset.sum_pair hne,
    hp_diag, hm_diag]
  have hcos : Complex.cos (2 * Real.sqrt m * t) =
      (Complex.exp (Complex.I * (2 : ℂ) * (Real.sqrt m : ℂ) * (t : ℂ)) +
        Complex.exp (Complex.I * (2 : ℂ) * (-(Real.sqrt m : ℝ) : ℂ) * (t : ℂ))) / 2 := by
    rw [Complex.cos]
    congr 1
    ring_nf
  rw [hcos]
  push_cast
  norm_num
  ring

private lemma abs_sin_add_int_mul_pi (x : ℝ) (p : ℤ) :
    |Real.sin (x + (p : ℝ) * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add, Real.sin_int_mul_pi, mul_zero, add_zero, abs_mul]
  have hcos_sq : Real.cos ((p : ℝ) * Real.pi) ^ 2 = 1 := by
    have h := Real.cos_sq_add_sin_sq ((p : ℝ) * Real.pi)
    rw [Real.sin_int_mul_pi, zero_pow two_ne_zero, add_zero] at h
    exact h
  have habs : |Real.cos ((p : ℝ) * Real.pi)| = 1 := by
    rw [← sq_abs] at hcos_sq
    nlinarith [abs_nonneg (Real.cos ((p : ℝ) * Real.pi))]
  rw [habs, mul_one]

private lemma cos_add_int_mul_two_pi (x : ℝ) (p : ℤ) :
    Real.cos (x + (p : ℝ) * (2 * Real.pi)) = Real.cos x := by
  have h2p : (p : ℝ) * (2 * Real.pi) = ((2 * p : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [Real.cos_add, h2p, Real.sin_int_mul_pi, mul_zero, sub_zero]
  have hsin0 : Real.sin (((2 * p : ℤ) : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi (2 * p)
  have hcos1 : Real.cos (((2 * p : ℤ) : ℝ) * Real.pi) = 1 := by
    have hr : (((2 * p : ℤ) : ℝ) * Real.pi) = 2 * ((p : ℝ) * Real.pi) := by push_cast; ring
    rw [hr, Real.cos_two_mul]
    have hsq : Real.cos ((p : ℝ) * Real.pi) ^ 2 = 1 := by
      have h := Real.cos_sq_add_sin_sq ((p : ℝ) * Real.pi)
      rw [Real.sin_int_mul_pi, zero_pow two_ne_zero, add_zero] at h
      exact h
    rw [hsq]
    norm_num
  rw [hcos1, mul_one]

private lemma one_sub_pow_le_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ d : ℕ, 1 - r ^ d ≤ (d : ℝ) * (1 - r)
  | 0 => by simp
  | d + 1 => by
    have ih := one_sub_pow_le_mul hr0 hr1 d
    have hnonneg : 0 ≤ 1 - r ^ d := by
      have hle : r ^ d ≤ 1 := pow_le_one₀ hr0 hr1
      linarith
    calc 1 - r ^ (d + 1)
        = (1 - r ^ d) * r + (1 - r) := by ring
      _ ≤ (1 - r ^ d) * 1 + (1 - r) := by nlinarith
      _ ≤ (d : ℝ) * (1 - r) + (1 - r) := by linarith
      _ = ((d + 1 : ℕ) : ℝ) * (1 - r) := by push_cast; ring

private lemma abs_sin_nat_mul_le (φ : ℝ) :
    ∀ j : ℕ, |Real.sin ((j : ℝ) * φ)| ≤ (j : ℝ) * |Real.sin φ|
  | 0 => by simp
  | j + 1 => by
    have ih := abs_sin_nat_mul_le φ j
    have hadd : ((j + 1 : ℕ) : ℝ) * φ = (j : ℝ) * φ + φ := by push_cast; ring
    rw [hadd, Real.sin_add]
    have hc1 : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
    have hc2 : |Real.cos ((j : ℝ) * φ)| ≤ 1 := Real.abs_cos_le_one _
    calc |Real.sin ((j : ℝ) * φ) * Real.cos φ + Real.cos ((j : ℝ) * φ) * Real.sin φ|
        ≤ |Real.sin ((j : ℝ) * φ) * Real.cos φ| + |Real.cos ((j : ℝ) * φ) * Real.sin φ| :=
          abs_add_le _ _
      _ = |Real.sin ((j : ℝ) * φ)| * |Real.cos φ| + |Real.cos ((j : ℝ) * φ)| * |Real.sin φ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((j : ℝ) * φ)| * 1 + 1 * |Real.sin φ| := by
          gcongr
      _ ≤ (j : ℝ) * |Real.sin φ| + |Real.sin φ| := by linarith
      _ = ((j + 1 : ℕ) : ℝ) * |Real.sin φ| := by push_cast; ring

private lemma one_sub_cos_nat_mul_le (φ : ℝ) :
    ∀ j : ℕ, 1 - Real.cos ((j : ℝ) * φ) ≤ (j : ℝ) ^ 2 * (1 - Real.cos φ)
  | 0 => by simp
  | j + 1 => by
    have ih := one_sub_cos_nat_mul_le φ j
    have hadd : ((j + 1 : ℕ) : ℝ) * φ = (j : ℝ) * φ + φ := by push_cast; ring
    rw [hadd, Real.cos_add]
    have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
    have hcos_ge : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
    have h1 : 0 ≤ 1 - Real.cos ((j : ℝ) * φ) := sub_nonneg.mpr (Real.cos_le_one _)
    have h2 : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr hcos_le
    have hsin_prod : Real.sin ((j : ℝ) * φ) * Real.sin φ ≤ (j : ℝ) * Real.sin φ ^ 2 := by
      have hs := abs_sin_nat_mul_le φ j
      have hab : |Real.sin ((j : ℝ) * φ) * Real.sin φ| ≤ (j : ℝ) * Real.sin φ ^ 2 := by
        rw [abs_mul, ← sq_abs (Real.sin φ)]
        have hnn : 0 ≤ |Real.sin φ| := abs_nonneg _
        nlinarith
      exact (le_abs_self _).trans hab
    have hsin_sq : Real.sin φ ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
      have h := Real.cos_sq_add_sin_sq φ
      linarith
    have hsin_bound : Real.sin φ ^ 2 ≤ 2 * (1 - Real.cos φ) := by
      rw [hsin_sq]
      nlinarith
    calc 1 - (Real.cos ((j : ℝ) * φ) * Real.cos φ - Real.sin ((j : ℝ) * φ) * Real.sin φ)
        = (1 - Real.cos ((j : ℝ) * φ)) * Real.cos φ + (1 - Real.cos φ) +
            Real.sin ((j : ℝ) * φ) * Real.sin φ := by ring
      _ ≤ (1 - Real.cos ((j : ℝ) * φ)) * 1 + (1 - Real.cos φ) + (j : ℝ) * Real.sin φ ^ 2 := by
          nlinarith
      _ ≤ (j : ℝ) ^ 2 * (1 - Real.cos φ) + (1 - Real.cos φ) +
            (j : ℝ) * (2 * (1 - Real.cos φ)) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
      _ = ((j + 1 : ℕ) : ℝ) ^ 2 * (1 - Real.cos φ) := by push_cast; ring

end Helpers

/-! ### 3. Example 5 — Blow-Up Products with Hypercubes `Q_d` -/

section ExampleFive

/-- **Example 5, counterexample to literal even-`g` PST claim**: Taking
`G = coneGraph (⊥ : SimpleGraph (Fin 4))` (`K_{1, 4}`), `u = (0, none)`, `v = (1, none)`,
`g = 4` (`Even g`), `d = 2`, `x = fun _ ↦ false`, and `y = fun _ ↦ true` (`dist x y = 2`),
`blowUp 2 G` is connected and admits PST between `u` and `v` at time `π / 4`, yet
`(blowUp 2 G) □ hypercubeGraph 2` admits PST between `(u, x)` and `(v, y)` neither at `π / 2`
nor at any other time. -/
theorem not_ex5_hypercube_pst_even :
    let G : SimpleGraph (Option (Fin 4)) := coneGraph (⊥ : SimpleGraph (Fin 4))
    let u : ZMod 2 × Option (Fin 4) := (0, none)
    let v : ZMod 2 × Option (Fin 4) := (1, none)
    let g : ℕ := 4
    let x : Fin 2 → Bool := fun _ ↦ false
    let y : Fin 2 → Bool := fun _ ↦ true
    (blowUp 2 G).Connected ∧
      Even g ∧
      (blowUp 2 G).HasPerfectStateTransferAt u v (Real.pi / (g : ℝ)) ∧
      (hypercubeGraph 2).dist x y = 2 ∧
      ¬ ((blowUp 2 G) □ hypercubeGraph 2).HasPerfectStateTransferAt (u, x) (v, y) (Real.pi / 2) ∧
      ¬ ((blowUp 2 G) □ hypercubeGraph 2).HasPerfectStateTransfer (u, x) (v, y) := by
  intro G u v g x y
  have hconn : (blowUp 2 G).Connected :=
    connected_blowUp (connected_coneGraph _)
  have hev : Even g := ⟨2, rfl⟩
  have hwalk_form : ∀ t : ℝ, (blowUp 2 G).quantumWalk t u v = (Complex.cos (4 * t) - 1) / 2 := by
    intro t
    have hw := quantumWalk_blowUp_two_star_apex (m := 4) (by decide) t
    have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4] at hw
    convert hw using 2
    push_cast
    ring_nf
  have hpst_G : (blowUp 2 G).HasPerfectStateTransferAt u v (Real.pi / (g : ℝ)) := by
    rw [hasPerfectStateTransferAt_iff_norm_eq_one]
    refine ⟨by decide, by positivity, ?_⟩
    rw [hwalk_form, show (4 : ℂ) * (Real.pi / ((g : ℕ) : ℝ) : ℝ) = (Real.pi : ℂ) by
      push_cast [g]; ring, Complex.cos_pi]
    norm_num
  have hdist : (hypercubeGraph 2).dist x y = 2 := by
    rw [dist_hypercubeGraph]
    decide
  have hno_any : ¬ ((blowUp 2 G) □ hypercubeGraph 2).HasPerfectStateTransfer (u, x) (v, y) := by
    rw [hasPerfectStateTransfer_def]
    rintro ⟨τ, hτ⟩
    rw [hasPerfectStateTransferAt_boxProd_iff] at hτ
    rcases hτ with ⟨_, _, hnormG, hnormQ⟩
    have hham : hammingDist x y = 2 := by simpa [dist_hypercubeGraph] using hdist
    rw [quantumWalk_hypercubeGraph_apply, hham, Nat.sub_self, pow_zero, one_mul, pow_two,
      norm_mul, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sin, Complex.norm_real,
      Real.norm_eq_abs] at hnormQ
    have hsin_sq : Real.sin τ ^ 2 = 1 := by
      have hsq : |Real.sin τ| * |Real.sin τ| = 1 := hnormQ
      rw [← sq, sq_abs] at hsq
      exact hsq
    have hcos0 : Real.cos τ = 0 := by
      have h1 := Real.cos_sq_add_sin_sq τ
      nlinarith
    have hcos4 : Real.cos (4 * τ) = 1 := by
      have hcos2 : Real.cos (2 * τ) = -1 := by
        rw [Real.cos_two_mul, hcos0]
        norm_num
      have h4 : 4 * τ = 2 * (2 * τ) := by ring
      rw [h4, Real.cos_two_mul, hcos2]
      norm_num
    rw [hwalk_form, show Complex.cos (4 * (τ : ℂ)) = (Real.cos (4 * τ) : ℂ) by
      push_cast; rfl, hcos4] at hnormG
    norm_num at hnormG
  have hno_half :
      ¬ ((blowUp 2 G) □ hypercubeGraph 2).HasPerfectStateTransferAt (u, x) (v, y) (Real.pi / 2) :=
    fun h ↦ hno_any ((hasPerfectStateTransfer_def _ _ _).mpr ⟨Real.pi / 2, h⟩)
  exact ⟨hconn, hev, hpst_G, hdist, hno_half, hno_any⟩

/-- **Example 5, sharp repair for even `g` (`g % 4 = 2`)**: If `g : ℕ` satisfies
`g % 4 = 2` and `blowUp 2 G` admits PST between `u` and `v` at `π / g`, then for every `d ≥ 1`
(in particular `d ≥ 2`) and antipodal vertices `x, y` in `hypercubeGraph d` (`dist x y = d`),
`(blowUp 2 G) □ hypercubeGraph d` admits PST between `(u, x)` and `(v, y)` at `π / 2`. -/
theorem hasPerfectStateTransferAt_blowUp_two_boxProd_hypercubeGraph_of_mod_four_eq_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : ZMod 2 × V} {g : ℕ} (hg : g % 4 = 2)
    (hG : (blowUp 2 G).HasPerfectStateTransferAt u v (Real.pi / (g : ℝ)))
    {d : ℕ} (hd : 1 ≤ d) {x y : Fin d → Bool} (hxy : (hypercubeGraph d).dist x y = d) :
    ((blowUp 2 G) □ hypercubeGraph d).HasPerfectStateTransferAt (u, x) (v, y) (Real.pi / 2) := by
  let k : ℕ := g / 4
  have hg_eq : g = 2 * (2 * k + 1) := by omega
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_half : (blowUp 2 G).HasPerfectStateTransferAt u v (Real.pi / 2) := by
    have hodd := hG.odd_mul k
    have htime : ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / (g : ℝ)) = Real.pi / 2 := by
      have hgr : (g : ℝ) = 2 * ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hg_eq
      rw [hgr]
      have hk_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk_ne]
    rwa [htime] at hodd
  exact hG_half.boxProd (hasPerfectStateTransferAt_hypercubeGraph hd hxy)

/-- **Example 5, sharp repair (`Even g ∧ ¬ 4 ∣ g` formulation)**: Variant of
`hasPerfectStateTransferAt_blowUp_two_boxProd_hypercubeGraph_of_mod_four_eq_two`. -/
theorem hasPerfectStateTransferAt_blowUp_two_boxProd_hypercubeGraph_of_even_not_dvd_four
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : ZMod 2 × V} {g : ℕ} (hev : Even g) (hdvd : ¬ 4 ∣ g)
    (hG : (blowUp 2 G).HasPerfectStateTransferAt u v (Real.pi / (g : ℝ)))
    {d : ℕ} (hd : 1 ≤ d) {x y : Fin d → Bool} (hxy : (hypercubeGraph d).dist x y = d) :
    ((blowUp 2 G) □ hypercubeGraph d).HasPerfectStateTransferAt (u, x) (v, y) (Real.pi / 2) := by
  have hg_mod : g % 4 = 2 := by
    obtain ⟨m, rfl⟩ := hev
    omega
  exact hasPerfectStateTransferAt_blowUp_two_boxProd_hypercubeGraph_of_mod_four_eq_two hg_mod hG hd
    hxy

/-- **Example 5, irrational `g` PGST**: If `g > 0` is irrational and `blowUp 2 G`
admits PST between `u` and `v` at `π / g`, then for every `d ≥ 1` (in particular `d ≥ 2`) and
antipodal vertices `x, y` in `hypercubeGraph d`, `(blowUp 2 G) □ hypercubeGraph d` admits PGST
between `(u, x)` and `(v, y)`. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_boxProd_hypercubeGraph_of_irrational
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : ZMod 2 × V} {g : ℝ} (hg_pos : 0 < g) (hg_irr : Irrational g)
    (hG : (blowUp 2 G).HasPerfectStateTransferAt u v (Real.pi / g))
    {d : ℕ} (hd : 1 ≤ d) {x y : Fin d → Bool} (hxy : (hypercubeGraph d).dist x y = d) :
    ((blowUp 2 G) □ hypercubeGraph d).HasPrettyGoodStateTransfer (u, x) (v, y) := by
  rw [hasPrettyGoodStateTransfer_iff_forall_lt_norm]
  have huv : u ≠ v := ((blowUp 2 G).hasPerfectStateTransferAt_iff_norm_eq_one u v _).mp hG |>.1
  refine ⟨fun h ↦ huv (congrArg Prod.fst h), fun ε hε ↦ ?_⟩
  have hli : LinearIndependent ℚ
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ 2 / g)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl,
      Sum.elim_inr, Rat.smul_def, mul_one] at hc
    have hc2 : c (Sum.inr ()) = 0 := by
      by_contra hne
      have hc1_ne : c (Sum.inl ()) ≠ 0 := by
        intro h0
        rw [h0, Rat.cast_zero, zero_add, mul_eq_zero] at hc
        rcases hc with h | h
        · exact hne (Rat.cast_eq_zero.mp h)
        · exact (ne_of_gt (by positivity : 0 < 2 / g)) h
      have hc_mul : (c (Sum.inl ()) : ℝ) * g + 2 * (c (Sum.inr ()) : ℝ) = 0 := by
        have h1 := congrArg (· * g) hc
        simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hg_pos.ne', zero_mul] at h1
        linarith
      let q : ℚ := -2 * c (Sum.inr ()) / c (Sum.inl ())
      have hq : (q : ℝ) = g := by
        push_cast [q]
        have hc1r : (c (Sum.inl ()) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc1_ne
        field_simp [hc1r]
        linarith
      exact hg_irr ⟨q, hq⟩
    have hc1 : c (Sum.inl ()) = 0 := by
      rw [hc2, Rat.cast_zero, zero_mul, add_zero] at hc
      exact Rat.cast_eq_zero.mp hc
    rintro (⟨⟩ | ⟨⟩)
    · exact hc1
    · exact hc2
  let η : ℝ := min (1 / Real.pi) (ε / (2 * Real.pi * (d : ℝ)))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hη_pos : 0 < η := by positivity
  obtain ⟨q, p, happrox⟩ := kronecker_approx_of_linearIndependent (fun _ : Unit ↦ 2 / g)
    (fun _ : Unit ↦ 1 / 2 - 1 / g) hli hη_pos
  have happrox' := happrox ()
  let t : ℝ := ((2 * q + 1 : ℤ) : ℝ) * (Real.pi / g)
  let δ : ℝ := Real.pi * ((q : ℝ) * (2 / g) - (p () : ℝ) - (1 / 2 - 1 / g))
  have hδ_lt_one : |δ| ≤ 1 := by
    have h1 : |((q : ℝ) * (2 / g) - (p () : ℝ) - (1 / 2 - 1 / g))| < 1 / Real.pi :=
      lt_of_lt_of_le happrox' (min_le_left _ _)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    calc |δ| = Real.pi * |((q : ℝ) * (2 / g) - (p () : ℝ) - (1 / 2 - 1 / g))| := by
          dsimp [δ]; rw [abs_mul, abs_of_pos hpi_pos]
      _ ≤ Real.pi * (1 / Real.pi) := by nlinarith [h1.le]
      _ = 1 := by field_simp [hpi_pos.ne']
  have hδ_lt_eps : (d : ℝ) * |δ| < ε := by
    have h2 : |((q : ℝ) * (2 / g) - (p () : ℝ) - (1 / 2 - 1 / g))| <
        ε / (2 * Real.pi * (d : ℝ)) :=
      lt_of_lt_of_le happrox' (min_le_right _ _)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hmul : |δ| < ε / (2 * (d : ℝ)) := by
      have hδ_eq : |δ| = Real.pi * |((q : ℝ) * (2 / g) - (p () : ℝ) - (1 / 2 - 1 / g))| := by
        dsimp [δ]; rw [abs_mul, abs_of_pos hpi_pos]
      have hrhs : Real.pi * (ε / (2 * Real.pi * (d : ℝ))) = ε / (2 * (d : ℝ)) := by
        field_simp [hpi_pos.ne', hd_pos.ne']
      rw [hδ_eq, ← hrhs]
      exact mul_lt_mul_of_pos_left h2 hpi_pos
    have h3 : (d : ℝ) * |δ| < (d : ℝ) * (ε / (2 * (d : ℝ))) :=
      mul_lt_mul_of_pos_left hmul hd_pos
    have hrhs2 : (d : ℝ) * (ε / (2 * (d : ℝ))) = ε / 2 := by field_simp [hd_pos.ne']
    linarith
  have ht_eq : t = (Real.pi / 2 + δ) + (p () : ℝ) * Real.pi := by
    dsimp [t, δ]
    push_cast
    field_simp [hg_pos.ne']
    ring
  have hsin_eq : |Real.sin t| = |Real.cos δ| := by
    rw [ht_eq, abs_sin_add_int_mul_pi, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
      one_mul, zero_mul, add_zero]
  have hham : hammingDist x y = d := by simpa [dist_hypercubeGraph] using hxy
  have hnorm_G : ‖(blowUp 2 G).quantumWalk t u v‖ = 1 := norm_quantumWalk_odd_int_mul hG q
  have hnorm_Q : ‖(hypercubeGraph d).quantumWalk t x y‖ = |Real.cos δ| ^ d := by
    rw [quantumWalk_hypercubeGraph_apply, hham, Nat.sub_self, pow_zero, one_mul, norm_pow,
      norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs,
      hsin_eq]
  have hcos_bound : 1 - |Real.cos δ| ^ d ≤ (d : ℝ) * |δ| := by
    have hpow := one_sub_pow_le_mul (abs_nonneg (Real.cos δ)) (Real.abs_cos_le_one δ) d
    have hbase : 1 - |Real.cos δ| ≤ |δ| := by
      have h1 : |Real.cos δ| ≤ 1 := Real.abs_cos_le_one δ
      have h2 : |Real.cos δ| ^ 2 ≤ |Real.cos δ| := by nlinarith [abs_nonneg (Real.cos δ)]
      have hsin_sq : 1 - |Real.cos δ| ^ 2 = Real.sin δ ^ 2 := by
        rw [sq_abs]
        linarith [Real.cos_sq_add_sin_sq δ]
      have hsin_le : |Real.sin δ| ≤ |δ| := Real.abs_sin_le_abs
      have hsin_sq_le : Real.sin δ ^ 2 ≤ |δ| ^ 2 := by
        rw [← sq_abs (Real.sin δ)]
        nlinarith [abs_nonneg (Real.sin δ)]
      have hδ_sq_le : |δ| ^ 2 ≤ |δ| := by nlinarith [abs_nonneg δ]
      linarith
    calc 1 - |Real.cos δ| ^ d ≤ (d : ℝ) * (1 - |Real.cos δ|) := hpow
      _ ≤ (d : ℝ) * |δ| := mul_le_mul_of_nonneg_left hbase hd_pos.le
  refine ⟨t, ?_⟩
  rw [quantumWalk_boxProd_apply, norm_mul, hnorm_G, one_mul, hnorm_Q]
  linarith

end ExampleFive

/-! ### 4. Example 6 — `(blowUp 2 K_{1, m}) □ boxPower n (pathGraph 3)` -/

section ExampleSix

private lemma pathGraph_three_dist_one_le (x : Fin 3) : (pathGraph 3).dist x 1 ≤ 1 := by
  fin_cases x
  · exact dist_le (Walk.cons (by decide : (pathGraph 3).Adj 0 1) Walk.nil)
  · simp
  · exact dist_le (Walk.cons (by decide : (pathGraph 3).Adj 2 1) Walk.nil)

private lemma pathGraph_three_dist_zero_two : (pathGraph 3).dist 0 2 = 2 := by
  have hle : (pathGraph 3).dist 0 2 ≤ 2 :=
    (dist_le (Walk.cons (by decide : (pathGraph 3).Adj 0 1)
      (Walk.cons (by decide : (pathGraph 3).Adj 1 2) Walk.nil))).trans_eq rfl
  have hne0 : (pathGraph 3).dist 0 2 ≠ 0 := by
    intro h0
    have hreach : (pathGraph 3).Reachable 0 2 := connected_pathGraph_add_one 2 0 2
    have heq := (hreach.dist_eq_zero_iff).mp h0
    contradiction
  have hne1 : (pathGraph 3).dist 0 2 ≠ 1 := by
    intro h1
    have hadj : (pathGraph 3).Adj 0 2 := dist_eq_one_iff_adj.mp h1
    revert hadj
    decide
  omega

/-- **Example 6, sharp distance**: In `X(n) = boxPower n (pathGraph 3)`, the
distance between `(0, ..., 0)` and `(2, ..., 2)` is `2 * n` (not `2 ^ n`). -/
theorem dist_boxPower_pathGraph_three (n : ℕ) :
    (boxPower n (pathGraph 3)).dist (fun _ ↦ (0 : Fin 3)) (fun _ ↦ (2 : Fin 3)) = 2 * n := by
  rw [dist_boxPower_const (connected_pathGraph_add_one 2), pathGraph_three_dist_zero_two, mul_comm]

/-- **Example 6, diameter bound**: Every pair of vertices in
`boxPower n (pathGraph 3)` is at distance at most `2 * n`. -/
theorem dist_boxPower_pathGraph_three_le (n : ℕ) (a b : Fin n → Fin 3) :
    (boxPower n (pathGraph 3)).dist a b ≤ 2 * n := by
  rw [dist_boxPower_apply (connected_pathGraph_add_one 2)]
  have hterm : ∀ i : Fin n, (pathGraph 3).dist (a i) (b i) ≤ 2 := by
    intro i
    let hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
    have h1 := (hconn (a i) 1).coe_dist_eq_edist
    have h2 := (hconn 1 (b i)).coe_dist_eq_edist
    have h3 := (hconn (a i) (b i)).coe_dist_eq_edist
    have htri := (pathGraph 3).edist_triangle (u := a i) (v := (1 : Fin 3)) (w := b i)
    rw [← h3, ← h1, ← h2, ← Nat.cast_add, Nat.cast_le] at htri
    have h1_le := pathGraph_three_dist_one_le (a i)
    have h2_le : (pathGraph 3).dist 1 (b i) ≤ 1 := by
      rw [dist_comm]; exact pathGraph_three_dist_one_le (b i)
    omega
  calc ∑ i : Fin n, (pathGraph 3).dist (a i) (b i)
      ≤ ∑ _ : Fin n, 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * n := by simp [mul_comm]

/-- **Example 6, counterexample to `2 ^ n` distance**: No two vertices of
`boxPower 3 (pathGraph 3)` are at distance `2 ^ 3 = 8`. -/
theorem not_ex6_distance_two_pow :
    ¬ ∃ a b : Fin 3 → Fin 3, (boxPower 3 (pathGraph 3)).dist a b = 2 ^ 3 := by
  rintro ⟨a, b, hab⟩
  have hle := dist_boxPower_pathGraph_three_le 3 a b
  omega

/-- **Example 6, general `n ≥ 3` disproof of `2 ^ n` distance**: For all `n ≥ 3`,
no two vertices of `boxPower n (pathGraph 3)` are at distance `2 ^ n`. -/
theorem not_ex6_distance_two_pow_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ a b : Fin n → Fin 3, (boxPower n (pathGraph 3)).dist a b = 2 ^ n := by
  have hlt : ∀ k : ℕ, 3 ≤ k → 2 * k < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      have : 2 ≤ 2 * k := by omega
      rw [pow_succ]
      omega
  rintro ⟨a, b, hab⟩
  have hle := dist_boxPower_pathGraph_three_le n a b
  have hstrict := hlt n hn
  omega

/-- **Example 6, PST in `X(n)`**: For all `n ≥ 1`, `boxPower n (pathGraph 3)`
admits PST between `(0, ..., 0)` and `(2, ..., 2)` at `π / √2`. -/
theorem hasPerfectStateTransferAt_boxPower_pathGraph_three {n : ℕ} (hn : 1 ≤ n) :
    (boxPower n (pathGraph 3)).HasPerfectStateTransferAt
      (fun _ : Fin n ↦ (0 : Fin 3)) (fun _ : Fin n ↦ (2 : Fin 3)) (Real.pi / Real.sqrt 2) :=
  hasPerfectStateTransferAt_pathGraph_three_zero_two.boxPower hn

/-- **Example 4(1)**: For every `m ≥ 1`,
`blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin m)))` admits PST between `(0, none)` and `(1, none)`
at time `π / (2 * √m)`. -/
theorem hasPerfectStateTransferAt_blowUp_two_star_apex {m : ℕ} (hm : 1 ≤ m) :
    (blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin m)))).HasPerfectStateTransferAt
      ((0 : ZMod 2), (none : Option (Fin m))) ((1 : ZMod 2), (none : Option (Fin m)))
      (Real.pi / (2 * Real.sqrt m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  rw [hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨fun h ↦ absurd (congrArg Prod.fst h) (by decide : (0 : ZMod 2) ≠ 1), by positivity, ?_⟩
  rw [quantumWalk_blowUp_two_star_apex hm,
    show 2 * (Real.sqrt m : ℂ) * (Real.pi / (2 * Real.sqrt m) : ℝ) = (Real.pi : ℂ) by
      push_cast; field_simp [hsqrt_pos.ne'],
    Complex.cos_pi]
  norm_num

private lemma quantumWalk_boxPower_pathGraph_three_endpoints (n : ℕ) (t : ℝ) :
    (boxPower n (pathGraph 3)).quantumWalk t
        (fun _ : Fin n ↦ (0 : Fin 3)) (fun _ : Fin n ↦ (2 : Fin 3)) =
      ((Complex.cos (Real.sqrt 2 * t) - 1) / 2) ^ n := by
  rw [quantumWalk_boxPower_apply]
  simp only [quantumWalk_pathGraph_three_zero_two, Finset.prod_const, Finset.card_fin]

private lemma norm_quantumWalk_star_boxProd_path3 {m n : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ‖((blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin m)))) □ boxPower n (pathGraph 3)).quantumWalk t
        (((0 : ZMod 2), (none : Option (Fin m))), fun _ : Fin n ↦ (0 : Fin 3))
        (((1 : ZMod 2), (none : Option (Fin m))), fun _ : Fin n ↦ (2 : Fin 3))‖ =
      |(Real.cos (2 * Real.sqrt m * t) - 1) / 2| *
        |(Real.cos (Real.sqrt 2 * t) - 1) / 2| ^ n := by
  rw [quantumWalk_boxProd_apply, norm_mul, quantumWalk_blowUp_two_star_apex hm,
    quantumWalk_boxPower_pathGraph_three_endpoints, norm_pow]
  have hz1 : ((Complex.cos (2 * (Real.sqrt m : ℂ) * (t : ℂ)) - 1) / 2) =
      (((Real.cos (2 * Real.sqrt m * t) - 1) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have hz2 : ((Complex.cos ((Real.sqrt 2 : ℂ) * (t : ℂ)) - 1) / 2) =
      (((Real.cos (Real.sqrt 2 * t) - 1) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hz1, hz2, Complex.norm_real, Complex.norm_real]
  rfl

/-- **Example 6, universal non-PST**: For all `m ≥ 1` and `n ≥ 1`,
`(blowUp 2 K_{1, m}) □ boxPower n (pathGraph 3)` never admits PST between `((0, none), 0̄)` and
`((1, none), 2̄)` at any time. -/
theorem not_hasPerfectStateTransfer_blowUp_two_star_boxProd_boxPower_pathGraph_three
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ SimpleGraph.HasPerfectStateTransfer
        ((blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin m)))) □ boxPower n (pathGraph 3))
        (((0 : ZMod 2), (none : Option (Fin m))), fun _ : Fin n ↦ (0 : Fin 3))
        (((1 : ZMod 2), (none : Option (Fin m))), fun _ : Fin n ↦ (2 : Fin 3)) := by
  rw [hasPerfectStateTransfer_def]
  rintro ⟨τ, hτ⟩
  rw [hasPerfectStateTransferAt_boxProd_iff] at hτ
  rcases hτ with ⟨_, hτ_pos, hnorm_star, hnorm_X⟩
  rw [quantumWalk_blowUp_two_star_apex hm,
    show ((Complex.cos (2 * (Real.sqrt m : ℂ) * (τ : ℂ)) - 1) / 2) =
      (((Real.cos (2 * Real.sqrt m * τ) - 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs] at hnorm_star
  rw [quantumWalk_boxPower_pathGraph_three_endpoints, norm_pow,
    show ((Complex.cos ((Real.sqrt 2 : ℂ) * (τ : ℂ)) - 1) / 2) =
      (((Real.cos (Real.sqrt 2 * τ) - 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs] at hnorm_X
  have hcos_star_neg1 : Real.cos (2 * Real.sqrt m * τ) = -1 := by
    have hle : Real.cos (2 * Real.sqrt m * τ) ≤ 1 := Real.cos_le_one _
    have hge : -1 ≤ Real.cos (2 * Real.sqrt m * τ) := Real.neg_one_le_cos _
    have hval : (1 - Real.cos (2 * Real.sqrt m * τ)) / 2 = 1 := by
      have habs : |(Real.cos (2 * Real.sqrt m * τ) - 1) / 2| =
          (1 - Real.cos (2 * Real.sqrt m * τ)) / 2 := by
        rw [abs_of_nonpos (by linarith)]
        ring
      linarith
    linarith
  have hX_base_one : |(Real.cos (Real.sqrt 2 * τ) - 1) / 2| = 1 := by
    have h0 : 0 ≤ |(Real.cos (Real.sqrt 2 * τ) - 1) / 2| := abs_nonneg _
    have h1 : |(Real.cos (Real.sqrt 2 * τ) - 1) / 2| ≤ 1 := by
      rw [abs_le]
      have hle := Real.cos_le_one (Real.sqrt 2 * τ)
      have hge := Real.neg_one_le_cos (Real.sqrt 2 * τ)
      constructor <;> linarith
    by_contra hne
    have hlt : |(Real.cos (Real.sqrt 2 * τ) - 1) / 2| < 1 := lt_of_le_of_ne h1 hne
    have hpow_lt : |(Real.cos (Real.sqrt 2 * τ) - 1) / 2| ^ n < 1 :=
      pow_lt_one₀ h0 hlt (by omega)
    linarith
  have hcos_X_neg1 : Real.cos (Real.sqrt 2 * τ) = -1 := by
    have hle : Real.cos (Real.sqrt 2 * τ) ≤ 1 := Real.cos_le_one _
    have hge : -1 ≤ Real.cos (Real.sqrt 2 * τ) := Real.neg_one_le_cos _
    have hval : (1 - Real.cos (Real.sqrt 2 * τ)) / 2 = 1 := by
      have habs : |(Real.cos (Real.sqrt 2 * τ) - 1) / 2| =
          (1 - Real.cos (Real.sqrt 2 * τ)) / 2 := by
        rw [abs_of_nonpos (by linarith)]
        ring
      linarith
    linarith
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp hcos_star_neg1
  obtain ⟨l, hl⟩ := Real.cos_eq_neg_one_iff.mp hcos_X_neg1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hprod : ((2 * k + 1 : ℤ) : ℝ) * (Real.sqrt 2 * τ) =
      ((2 * l + 1 : ℤ) : ℝ) * (2 * Real.sqrt m * τ) := by
    have hk' : 2 * Real.sqrt m * τ = ((2 * k + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith
    have hl' : Real.sqrt 2 * τ = ((2 * l + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith
    rw [hk', hl']
    ring
  have hno_tau : ((2 * k + 1 : ℤ) : ℝ) * Real.sqrt 2 =
      ((2 * l + 1 : ℤ) : ℝ) * (2 * Real.sqrt m) := by
    have hmul : (((2 * k + 1 : ℤ) : ℝ) * Real.sqrt 2) * τ =
        (((2 * l + 1 : ℤ) : ℝ) * (2 * Real.sqrt m)) * τ := by
      linarith
    exact mul_right_cancel₀ hτ_pos.ne' hmul
  have hsq_real : ((2 * k + 1 : ℤ) : ℝ) ^ 2 * 2 =
      ((2 * l + 1 : ℤ) : ℝ) ^ 2 * (4 * (m : ℝ)) := by
    have hsq := congrArg (· ^ 2) hno_tau
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    calc ((2 * k + 1 : ℤ) : ℝ) ^ 2 * 2
        = (((2 * k + 1 : ℤ) : ℝ) * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ = (((2 * l + 1 : ℤ) : ℝ) * (2 * Real.sqrt m)) ^ 2 := hsq
      _ = ((2 * l + 1 : ℤ) : ℝ) ^ 2 * (4 * (m : ℝ)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
  have hz_eq : (2 * k + 1) ^ 2 = 2 * (m : ℤ) * (2 * l + 1) ^ 2 := by
    have hz2 : (2 * k + 1) ^ 2 * 2 = (2 * l + 1) ^ 2 * (4 * (m : ℤ)) := by
      exact_mod_cast hsq_real
    linarith
  have hodd : (2 * k + 1) ^ 2 % 2 = 1 := by ring_nf; omega
  have heven : (2 * (m : ℤ) * (2 * l + 1) ^ 2) % 2 = 0 := by
    rw [mul_assoc, Int.mul_emod_right]
  omega

/-- **Example 6, counterexample to `m = 2 * n ^ 2` PST**: For every `n ≥ 1` and
`m = 2 * n ^ 2` (in particular `n = 1, m = 2`), `(blowUp 2 K_{1, m}) □ boxPower n (pathGraph 3)`
has PST neither at `π / √2` nor at any other time. -/
theorem not_ex6_pst_of_eq_two_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    let m : ℕ := 2 * n ^ 2
    ¬ SimpleGraph.HasPerfectStateTransferAt
          ((blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin m)))) □ boxPower n (pathGraph 3))
          (((0 : ZMod 2), (none : Option (Fin m))), fun _ : Fin n ↦ (0 : Fin 3))
          (((1 : ZMod 2), (none : Option (Fin m))), fun _ : Fin n ↦ (2 : Fin 3))
          (Real.pi / Real.sqrt 2) ∧
      ¬ SimpleGraph.HasPerfectStateTransfer
          ((blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin m)))) □ boxPower n (pathGraph 3))
          (((0 : ZMod 2), (none : Option (Fin m))), fun _ : Fin n ↦ (0 : Fin 3))
          (((1 : ZMod 2), (none : Option (Fin m))), fun _ : Fin n ↦ (2 : Fin 3)) := by
  intro m
  have hm : 1 ≤ m := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    dsimp [m]
    omega
  have hno := not_hasPerfectStateTransfer_blowUp_two_star_boxProd_boxPower_pathGraph_three hm hn
  refine ⟨fun h ↦ hno ((hasPerfectStateTransfer_def _ _ _).mpr ⟨Real.pi / Real.sqrt 2, h⟩), hno⟩

/-- **Example 6, sharp PGST characterization**: For all `m ≥ 1` and `n ≥ 1`,
`(blowUp 2 K_{1, m}) □ boxPower n (pathGraph 3)` admits PGST between `((0, none), 0̄)` and
`((1, none), 2̄)` iff `¬ IsSquare (2 * m)`. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_star_boxProd_boxPower_pathGraph_three_iff
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    SimpleGraph.HasPrettyGoodStateTransfer
        ((blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin m)))) □ boxPower n (pathGraph 3))
        (((0 : ZMod 2), (none : Option (Fin m))), fun _ : Fin n ↦ (0 : Fin 3))
        (((1 : ZMod 2), (none : Option (Fin m))), fun _ : Fin n ↦ (2 : Fin 3)) ↔
      ¬ IsSquare (2 * m) := by
  let u : ZMod 2 × Option (Fin m) := (0, none)
  let v : ZMod 2 × Option (Fin m) := (1, none)
  let x : Fin n → Fin 3 := fun _ ↦ 0
  let y : Fin n → Fin 3 := fun _ ↦ 2
  rw [hasPrettyGoodStateTransfer_iff_forall_lt_norm]
  have hne : (u, x) ≠ (v, y) := fun h ↦ by
    have : (0 : ZMod 2) = 1 := congrArg (fun z ↦ z.1.1) h
    exact absurd this (by decide)
  constructor
  · rintro ⟨_, hpgst⟩ ⟨r, hr⟩
    have hr_even : Even r := by
      by_contra hodd
      have ho : Odd r := Nat.not_even_iff_odd.mp hodd
      obtain ⟨t, rfl⟩ := ho
      have h1 : (2 * t + 1) * (2 * t + 1) = 2 * (2 * t * t + 2 * t) + 1 := by ring
      rw [h1] at hr
      omega
    obtain ⟨k, rfl⟩ := hr_even
    have hm_eq : m = 2 * k ^ 2 := by nlinarith
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    have hsqrt_m : 2 * Real.sqrt m = 2 * (k : ℝ) * Real.sqrt 2 := by
      have hm_r : (m : ℝ) = 2 * (k : ℝ) ^ 2 := by exact_mod_cast hm_eq
      rw [hm_r, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg k)]
      ring
    let ε : ℝ := 1 / (16 * (k : ℝ) ^ 2 + 4)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨t, ht⟩ := hpgst ε hε_pos
    rw [norm_quantumWalk_star_boxProd_path3 hm] at ht
    set a : ℝ := |(Real.cos (2 * Real.sqrt m * t) - 1) / 2|
    set b : ℝ := |(Real.cos (Real.sqrt 2 * t) - 1) / 2|
    have ha_le : a ≤ 1 := by
      dsimp [a]; rw [abs_le]
      have h1 := Real.cos_le_one (2 * Real.sqrt m * t)
      have h2 := Real.neg_one_le_cos (2 * Real.sqrt m * t)
      constructor <;> linarith
    have hb_nn : 0 ≤ b := abs_nonneg _
    have hb_le : b ≤ 1 := by
      dsimp [b]; rw [abs_le]
      have h1 := Real.cos_le_one (Real.sqrt 2 * t)
      have h2 := Real.neg_one_le_cos (Real.sqrt 2 * t)
      constructor <;> linarith
    have hbn_le : b ^ n ≤ b := by
      have := pow_le_pow_of_le_one hb_nn hb_le hn
      simpa using this
    have hbn_lt : 1 - ε < b ^ n := by
      have ha_nn : 0 ≤ a := abs_nonneg _
      have hbn_nn : 0 ≤ b ^ n := pow_nonneg hb_nn n
      nlinarith
    have hb_eq : b = (1 - Real.cos (Real.sqrt 2 * t)) / 2 := by
      dsimp [b]
      rw [abs_of_nonpos (by linarith [Real.cos_le_one (Real.sqrt 2 * t)])]
      ring
    have hb_lt : 1 - ε < (1 - Real.cos (Real.sqrt 2 * t)) / 2 := by linarith
    let φ : ℝ := Real.sqrt 2 * t + Real.pi
    have hcos_φ : Real.cos φ = -Real.cos (Real.sqrt 2 * t) := by
      dsimp [φ]; rw [Real.cos_add, Real.cos_pi, Real.sin_pi, mul_zero, sub_zero, mul_neg_one]
    have h1_sub_cos_φ : 1 - Real.cos φ < 2 * ε := by linarith
    have hcos_2k : Real.cos (2 * Real.sqrt m * t) = Real.cos (((2 * k : ℕ) : ℝ) * φ) := by
      rw [hsqrt_m]
      have hshift : ((2 * k : ℕ) : ℝ) * φ =
          2 * (k : ℝ) * Real.sqrt 2 * t + (k : ℤ) * (2 * Real.pi) := by
        dsimp [φ]; push_cast; ring
      rw [hshift, cos_add_int_mul_two_pi]
    have hbound := one_sub_cos_nat_mul_le φ (2 * k)
    have hcos_star_bound : 1 - Real.cos (2 * Real.sqrt m * t) < 8 * (k : ℝ) ^ 2 * ε := by
      rw [hcos_2k]
      have hsq_k : (((2 * k : ℕ) : ℝ) ^ 2) = 4 * (k : ℝ) ^ 2 := by push_cast; ring
      rw [hsq_k] at hbound
      have hmul := mul_lt_mul_of_pos_left h1_sub_cos_φ (by positivity : 0 < 4 * (k : ℝ) ^ 2)
      have h8 : 4 * (k : ℝ) ^ 2 * (2 * ε) = 8 * (k : ℝ) ^ 2 * ε := by ring
      linarith
    have ha_eq : a = (1 - Real.cos (2 * Real.sqrt m * t)) / 2 := by
      dsimp [a]
      rw [abs_of_nonpos (by linarith [Real.cos_le_one (2 * Real.sqrt m * t)])]
      ring
    have ha_lt_quarter : a < 1 / 4 := by
      rw [ha_eq]
      have h8k : 8 * (k : ℝ) ^ 2 * ε < 1 / 2 := by
        dsimp [ε]
        have hk_nn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hprod_le : a * b ^ n ≤ a := by
      have hbn_le1 : b ^ n ≤ 1 := pow_le_one₀ hb_nn hb_le
      nlinarith [abs_nonneg ((Real.cos (2 * Real.sqrt m * t) - 1) / 2)]
    have hε_le_quarter : ε ≤ 1 / 4 := by
      dsimp [ε]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  · intro hnsq
    refine ⟨hne, fun ε hε ↦ ?_⟩
    let α : ℝ := Real.sqrt ((2 * m : ℕ) : ℝ)
    have hα_irr : Irrational α := irrational_sqrt_natCast_iff.mpr hnsq
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
    have hli : LinearIndependent ℚ
        (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ α)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fintype.sum_sum_type] at hc
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl,
        Sum.elim_inr, Rat.smul_def, mul_one] at hc
      have hc2 : c (Sum.inr ()) = 0 := by
        by_contra hne2
        have hc1_ne : c (Sum.inl ()) ≠ 0 := by
          intro h0
          rw [h0, Rat.cast_zero, zero_add, mul_eq_zero] at hc
          rcases hc with h | h
          · exact hne2 (Rat.cast_eq_zero.mp h)
          · exact hα_pos.ne' h
        let q : ℚ := -c (Sum.inl ()) / c (Sum.inr ())
        have hq : (q : ℝ) = α := by
          push_cast [q]
          have hc2r : (c (Sum.inr ()) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne2
          field_simp [hc2r]
          linarith
        exact hα_irr ⟨q, hq⟩
      have hc1 : c (Sum.inl ()) = 0 := by
        rw [hc2, Rat.cast_zero, zero_mul, add_zero] at hc
        exact Rat.cast_eq_zero.mp hc
      rintro (⟨⟩ | ⟨⟩)
      · exact hc1
      · exact hc2
    let η : ℝ := min 1 (Real.sqrt ε / Real.pi)
    have hη_pos : 0 < η := by positivity
    obtain ⟨q, p, happrox⟩ := kronecker_approx_of_linearIndependent (fun _ : Unit ↦ α)
      (fun _ : Unit ↦ 1 / 2 - α / 2) hli hη_pos
    have happrox' := happrox ()
    let t : ℝ := ((2 * q + 1 : ℤ) : ℝ) * (Real.pi / Real.sqrt 2)
    let δ : ℝ := 2 * Real.pi * ((q : ℝ) * α - (p () : ℝ) - (1 / 2 - α / 2))
    have hδ_lt : (δ / 2) ^ 2 < ε := by
      have h2 : |((q : ℝ) * α - (p () : ℝ) - (1 / 2 - α / 2))| < Real.sqrt ε / Real.pi :=
        lt_of_lt_of_le happrox' (min_le_right _ _)
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hhalf : |δ / 2| < Real.sqrt ε := by
        have h1 : |δ / 2| = Real.pi * |((q : ℝ) * α - (p () : ℝ) - (1 / 2 - α / 2))| := by
          dsimp [δ]
          rw [show 2 * Real.pi * ((q : ℝ) * α - (p () : ℝ) - (1 / 2 - α / 2)) / 2 =
            Real.pi * ((q : ℝ) * α - (p () : ℝ) - (1 / 2 - α / 2)) by ring,
            abs_mul, abs_of_pos hpi_pos]
        have hrhs : Real.pi * (Real.sqrt ε / Real.pi) = Real.sqrt ε := by
          field_simp [hpi_pos.ne']
        rw [h1, ← hrhs]
        exact mul_lt_mul_of_pos_left h2 hpi_pos
      have hsq := sq_lt_sq' (abs_lt.mp hhalf).1 (abs_lt.mp hhalf).2
      rw [Real.sq_sqrt hε.le] at hsq
      exact hsq
    have hstar_arg : 2 * Real.sqrt m * t = (Real.pi + δ) + (p () : ℝ) * (2 * Real.pi) := by
      have hratio : 2 * Real.sqrt m / Real.sqrt 2 = α := by
        have hm2 : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        have h4 : 4 * (m : ℝ) = 2 * ((2 * m : ℕ) : ℝ) := by rw [hm2]; ring
        have hnum : 2 * Real.sqrt m = Real.sqrt (4 * (m : ℝ)) := by
          rw [show 4 * (m : ℝ) = 2 ^ 2 * (m : ℝ) by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
        rw [hnum, h4, Real.sqrt_mul (by norm_num)]
        have hs2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hs2]
        rfl
      dsimp [t, δ]
      have hmul : 2 * Real.sqrt m * (((2 * q + 1 : ℤ) : ℝ) * (Real.pi / Real.sqrt 2)) =
          ((2 * q + 1 : ℤ) : ℝ) * Real.pi * (2 * Real.sqrt m / Real.sqrt 2) := by ring
      rw [hmul, hratio]
      push_cast
      ring
    have hcos_star : Real.cos (2 * Real.sqrt m * t) = -Real.cos δ := by
      rw [hstar_arg, cos_add_int_mul_two_pi, Real.cos_add, Real.cos_pi, Real.sin_pi]
      ring
    have hX_arg : Real.sqrt 2 * t = Real.pi + (q : ℝ) * (2 * Real.pi) := by
      dsimp [t]
      push_cast
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs2]
      ring
    have hcos_X : Real.cos (Real.sqrt 2 * t) = -1 := by
      rw [hX_arg, cos_add_int_mul_two_pi, Real.cos_pi]
    have hwalk_star : |(Real.cos (2 * Real.sqrt m * t) - 1) / 2| = 1 - Real.sin (δ / 2) ^ 2 := by
      rw [hcos_star]
      have hpos : 0 ≤ (1 + Real.cos δ) / 2 := by linarith [Real.neg_one_le_cos δ]
      have habs : |(-Real.cos δ - 1) / 2| = (1 + Real.cos δ) / 2 := by
        rw [show (-Real.cos δ - 1) / 2 = -((1 + Real.cos δ) / 2) by ring, abs_neg,
          abs_of_nonneg hpos]
      rw [habs]
      have h2 := Real.cos_two_mul (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at h2
      have hcs := Real.cos_sq_add_sin_sq (δ / 2)
      linarith
    have hwalk_X : |(Real.cos (Real.sqrt 2 * t) - 1) / 2| = 1 := by
      rw [hcos_X]
      norm_num
    have hsin_sq_lt : Real.sin (δ / 2) ^ 2 < ε := by
      have h1 : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
      have h2 : Real.sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (δ / 2)), ← sq_abs (δ / 2)]
        nlinarith [abs_nonneg (Real.sin (δ / 2)), abs_nonneg (δ / 2)]
      linarith
    refine ⟨t, ?_⟩
    rw [norm_quantumWalk_star_boxProd_path3 hm, hwalk_star, hwalk_X, one_pow, mul_one]
    linarith

/-- **Example 6, counterexample to "Otherwise PGST"**: When `n = 1` and `m = 8`,
`m ≠ 2 * n ^ 2`, yet `2 * m = 4 ^ 2` is a perfect square, so `(blowUp 2 K_{1, 8}) □ pathGraph 3`
does not admit PGST between `((0, none), 0̄)` and `((1, none), 2̄)`. -/
theorem not_ex6_pgst_of_eq_two_mul_sq :
    (8 : ℕ) ≠ 2 * 1 ^ 2 ∧
      ¬ SimpleGraph.HasPrettyGoodStateTransfer
          ((blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin 8)))) □ boxPower 1 (pathGraph 3))
          (((0 : ZMod 2), (none : Option (Fin 8))), fun _ : Fin 1 ↦ (0 : Fin 3))
          (((1 : ZMod 2), (none : Option (Fin 8))), fun _ : Fin 1 ↦ (2 : Fin 3)) := by
  refine ⟨by decide, ?_⟩
  rw [hasPrettyGoodStateTransfer_blowUp_two_star_boxProd_boxPower_pathGraph_three_iff
    (hm := by decide) (hn := by decide)]
  push Not
  exact ⟨4, by norm_num⟩

end ExampleSix

end Papers.arxiv_2308_13887
