module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Matthew D. Kvalheim,
   "Koopman Embedding and Super-Linearization Counterexamples with Isolated Equilibria",
   arXiv:2306.15126, https://arxiv.org/abs/2306.15126. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15126.PolynomialTamingExamples

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Polynomial Taming of `Σ^l` (`l ≥ 2`) and Planar Super-Linearization (Theorem 1, `n ≥ 2`)

Formalizes the core proof of Theorem 1 (`\label{claim}`, `bridge.tex` lines 284–303) of
Arathoon–Kvalheim (`arXiv:2306.15126v2`) for arbitrary finite numbers `l ≥ 2` of isolated
equilibria:

1. **General taming polynomial tuple `polyTameGeneral l M`**: defines `q(x, y, z) = y` and
   $p_l(x, y, z) = (1 + y^2)^{l - 1} M z + x \prod_{m = 0}^{l - 2} (z - m - \frac{1}{2})$ of
   total degree $\le 2l - 1$.
2. **Transversality and global slice diffeomorphism (`exists_polyTameGeneral_slice`)**: shows that
   for $M > \max_{z \in [0, l - 1]} |Q_l'(z)|$, the derivative of
   $t \mapsto p_l(\text{bridgeEmbed } l\, (t, v))$ is strictly negative everywhere and tends to
   $\pm\infty$ as $t \to \mp\infty$, so `evalPolyTuple (polyTameGeneral l M) ∘ bridgeEmbed l` is
   a global $C^\infty$ diffeomorphism of $\mathbb{R}^2$.
3. **Planar super-linearization (`isPolynomiallyTamed_bridgeEmbed`,
   `exists_superLinearizing_planarMultiEquilibriaFlow`)**: concludes that `Σ^l` is polynomially
   tamed in degree $2l - 1$ and constructs a $C^\infty$ flow on $\mathbb{R}^2$ with $l$ isolated
   equilibria admitting a global super-linearizing embedding into $P^{2l - 1}((\mathbb{R}^3)^*)$.
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff BigOperators

namespace Papers.arxiv_2306_15126

open Dynamics.Flow

/-! ### 1. General taming polynomials `polyTameGeneral l M` and their degrees -/

section GeneralTamingPolynomials

/-- Product factor `∏_{m < l - 1} (X 2 - (m + 1/2))` whose zero-locus sheets separate the `l`
turning levels of `Σ^l`. -/
noncomputable def polyBridgeTurn (l : ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∏ m ∈ Finset.range (l - 1), (MvPolynomial.X 2 - MvPolynomial.C ((m : ℝ) + 1 / 2))

/-- Scalar real polynomial `Q_l(z) = ∏_{m < l - 1} (z - (m + 1/2))`. -/
noncomputable def bridgeTurnPoly (l : ℕ) (z : ℝ) : ℝ :=
  ∏ m ∈ Finset.range (l - 1), (z - ((m : ℝ) + 1 / 2))

/-- Degree-`(2l - 1)` polynomial tuple `q(x, y, z) = y`,
`p_l(x, y, z) = (1 + y^2)^(l - 1) * M * z + x * Q_l(z)` taming `Σ^l` (`bridge.tex` eq. (290)). -/
noncomputable def polyTameGeneral (l : ℕ) (M : ℝ) : Fin 2 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.X 1,
    (MvPolynomial.C 1 + MvPolynomial.X 1 ^ 2) ^ (l - 1) * MvPolynomial.C M * MvPolynomial.X 2 +
      MvPolynomial.X 0 * polyBridgeTurn l]

lemma polyBridgeTurn_deg (l : ℕ) : (polyBridgeTurn l).totalDegree ≤ l - 1 := by
  dsimp only [polyBridgeTurn]
  have hprod : ∀ s : Finset ℕ,
      (∏ m ∈ s,
        (MvPolynomial.X (R := ℝ) (2 : Fin 3) - MvPolynomial.C ((m : ℝ) + 1 / 2))).totalDegree ≤
        s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hlin : (MvPolynomial.X (R := ℝ) (2 : Fin 3) -
          MvPolynomial.C ((a : ℝ) + 1 / 2)).totalDegree ≤ 1 := by
        have hc : (-MvPolynomial.C (σ := Fin 3) ((a : ℝ) + 1 / 2)).totalDegree = 0 := by
          rw [← map_neg, MvPolynomial.totalDegree_C]
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
        rw [hc]
        simp [MvPolynomial.totalDegree_X]
      omega
  simpa using hprod (Finset.range (l - 1))

lemma polyTameGeneral_deg {l : ℕ} (hl : 2 ≤ l) (M : ℝ) (j : Fin 2) :
    (polyTameGeneral l M j).totalDegree ≤ 2 * l - 1 := by
  fin_cases j
  · simp [polyTameGeneral, MvPolynomial.totalDegree_X]
    omega
  · change (((MvPolynomial.C 1 + MvPolynomial.X (R := ℝ) (1 : Fin 3) ^ 2) ^ (l - 1) *
        MvPolynomial.C M * MvPolynomial.X 2 + MvPolynomial.X 0 * polyBridgeTurn l)).totalDegree ≤
      2 * l - 1
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      refine le_trans (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _) ?_
      have hquad :
          (MvPolynomial.C 1 + MvPolynomial.X (R := ℝ) (1 : Fin 3) ^ 2).totalDegree ≤ 2 := by
        refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
        refine max_le (by simp) (le_trans (MvPolynomial.totalDegree_pow _ 2) ?_)
        simp [MvPolynomial.totalDegree_X]
      have hpow : ((MvPolynomial.C 1 + MvPolynomial.X (R := ℝ) (1 : Fin 3) ^ 2) ^
          (l - 1)).totalDegree ≤ (l - 1) * 2 :=
        le_trans (MvPolynomial.totalDegree_pow _ (l - 1)) (Nat.mul_le_mul_left _ hquad)
      simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      omega
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hturn := polyBridgeTurn_deg l
      simp only [MvPolynomial.totalDegree_X]
      omega

lemma evalPolyTuple_polyTameGeneral_comp_bridgeEmbed (l : ℕ) (M : ℝ) (u : Fin 2 → ℝ) :
    evalPolyTuple (polyTameGeneral l M) (bridgeEmbed l u) =
      ![u 1, (1 + u 1 ^ 2) ^ (l - 1) * M * bridgeEmbed l u 2 +
        bridgeEmbed l u 0 * bridgeTurnPoly l (bridgeEmbed l u 2)] := by
  ext j
  fin_cases j
  · change MvPolynomial.eval (bridgeEmbed l u) (MvPolynomial.X 1) = u 1
    rw [MvPolynomial.eval_X, bridgeEmbed_apply_one]
  · change MvPolynomial.eval (bridgeEmbed l u)
        ((MvPolynomial.C 1 + MvPolynomial.X 1 ^ 2) ^ (l - 1) * MvPolynomial.C M *
          MvPolynomial.X 2 + MvPolynomial.X 0 * polyBridgeTurn l) =
      (1 + u 1 ^ 2) ^ (l - 1) * M * bridgeEmbed l u 2 +
        bridgeEmbed l u 0 * bridgeTurnPoly l (bridgeEmbed l u 2)
    simp only [map_add, map_mul, map_pow, map_prod, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, bridgeEmbed_apply_one, polyBridgeTurn, bridgeTurnPoly]

end GeneralTamingPolynomials

/-! ### 2. Sign and bound estimates along `Σ^l` -/

section BridgeSignEstimates

private lemma contDiff_bridgeTurnPoly (l : ℕ) : ContDiff ℝ ∞ (bridgeTurnPoly l) := by
  change ContDiff ℝ ∞ fun z ↦ ∏ m ∈ Finset.range (l - 1), (z - ((m : ℝ) + 1 / 2))
  induction Finset.range (l - 1) using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const (c := (1 : ℝ)))
  | @insert a s ha ih =>
    have heq : (fun z : ℝ ↦ ∏ m ∈ insert a s, (z - ((m : ℝ) + 1 / 2))) =
        (fun z : ℝ ↦ (z - ((a : ℝ) + 1 / 2)) * ∏ m ∈ s, (z - ((m : ℝ) + 1 / 2))) := by
      funext z; exact Finset.prod_insert ha
    rw [heq]
    exact (contDiff_id.sub contDiff_const).mul ih

private lemma sum_range_split {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range b, f m = ∑ m ∈ Finset.range a, f m + ∑ m ∈ Finset.Ico a b, f m := by
  rw [Finset.sum_Ico_eq_sub f hab, add_sub_cancel]

private lemma sign_prod_half_shift : ∀ (N j : ℕ), j ≤ N → ∀ z : ℝ,
    (j = N ∨ ((N - j : ℕ) : ℝ) - 1 / 2 < z) →
    (j = 0 ∨ z < ((N - j : ℕ) : ℝ) + 1 / 2) →
    0 < ((-1 : ℝ) ^ j) * ∏ m ∈ Finset.range N, (z - ((m : ℝ) + 1 / 2))
  | 0, j, hj, z, _, _ => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | N + 1, 0, _, z, hlo, _ => by
    have hlo' : ((N + 1 : ℕ) : ℝ) - 1 / 2 < z := by
      rcases hlo with h | h
      · omega
      · exact h
    push_cast at hlo'
    have hlast_pos : 0 < z - ((N : ℝ) + 1 / 2) := by linarith
    have hih := sign_prod_half_shift N 0 (Nat.zero_le N) z
      (Or.inr (by simp; linarith)) (Or.inl rfl)
    rw [Finset.prod_range_succ]
    simp only [pow_zero, one_mul] at hih ⊢
    exact mul_pos hih hlast_pos
  | N + 1, j' + 1, hj, z, hlo, hhi => by
    have hj' : j' ≤ N := by omega
    have hsub_eq : (N + 1) - (j' + 1) = N - j' := by omega
    have hhi' : z < ((N - j' : ℕ) : ℝ) + 1 / 2 := by
      rcases hhi with h | h
      · omega
      · rwa [hsub_eq] at h
    have hle_N : ((N - j' : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N j')
    have hlast_neg : z - ((N : ℝ) + 1 / 2) < 0 := by linarith
    have hlo' : j' = N ∨ ((N - j' : ℕ) : ℝ) - 1 / 2 < z := by
      rcases hlo with h | h
      · exact Or.inl (by omega)
      · rw [hsub_eq] at h
        exact Or.inr h
    have hih := sign_prod_half_shift N j' hj' z hlo' (Or.inr hhi')
    rw [Finset.prod_range_succ, pow_succ]
    calc (((-1 : ℝ) ^ j' * -1) *
            ((∏ m ∈ Finset.range N, (z - ((m : ℝ) + 1 / 2))) * (z - ((N : ℝ) + 1 / 2))))
        = (((-1 : ℝ) ^ j') * ∏ m ∈ Finset.range N, (z - ((m : ℝ) + 1 / 2))) *
            (-(z - ((N : ℝ) + 1 / 2))) := by ring
      _ > 0 := mul_pos hih (neg_pos.mpr hlast_neg)

private lemma bridgeHeight_mem_Icc {l : ℕ} (hl : 1 ≤ l) (r v : ℝ) :
    bridgeHeight l r v ∈ Icc (0 : ℝ) ((l : ℝ) - 1) := by
  rw [bridgeHeight_def]
  have hnonneg : 0 ≤ ∑ m ∈ Finset.range (l - 1), cellDrop m r v :=
    Finset.sum_nonneg fun m _ ↦ (cellDrop_mem_Icc m r v).1
  have hle : ∑ m ∈ Finset.range (l - 1), cellDrop m r v ≤ ((l : ℝ) - 1) := by
    calc ∑ m ∈ Finset.range (l - 1), cellDrop m r v
        ≤ ∑ _m ∈ Finset.range (l - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ (cellDrop_mem_Icc m r v).2
      _ = ((l - 1 : ℕ) : ℝ) := by simp
      _ = (l : ℝ) - 1 := by rw [Nat.cast_sub hl, Nat.cast_one]
  exact ⟨by linarith, by linarith⟩

private lemma abs_bridgeWave_le_one_of_mem_Icc {l : ℕ} (hl : 2 ≤ l) {r : ℝ}
    (hr1 : -1 ≤ r) (hr2 : r ≤ 2 * (l : ℝ) - 3) :
    |bridgeWave l r| ≤ 1 := by
  rw [bridgeWave_eq_neg_cos hl hr1 hr2, abs_neg]
  exact Real.abs_cos_le_one _

private lemma deriv_bridgeHeight_nonpos (l : ℕ) (r v : ℝ) :
    deriv (fun t : ℝ ↦ bridgeHeight l t v) r ≤ 0 := by
  have hfn : (fun t : ℝ ↦ bridgeHeight l t v) =
      fun t : ℝ ↦ ((l : ℝ) - 1) - ∑ m ∈ Finset.range (l - 1), cellDrop m t v := by
    funext t; rw [bridgeHeight_def]
  have hterm : ∀ m ∈ Finset.range (l - 1),
      HasDerivAt (cellDrop m · v) (deriv (cellDrop m · v) r) r := fun m _ ↦
    (((contDiff_cellDrop m).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by decide) r).hasDerivAt
  have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ m ∈ Finset.range (l - 1), cellDrop m t v)
      (∑ m ∈ Finset.range (l - 1), deriv (cellDrop m · v) r) r := by
    convert HasDerivAt.sum hterm using 1
    funext t; simp [Finset.sum_apply]
  have hd : HasDerivAt (fun t : ℝ ↦ bridgeHeight l t v)
      (-∑ m ∈ Finset.range (l - 1), deriv (cellDrop m · v) r) r := by
    rw [hfn]
    convert (hasDerivAt_const r ((l : ℝ) - 1)).sub hsum_d using 1
    ring
  rw [hd.deriv]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun m _ ↦ deriv_cellDrop_nonneg m r v)

private lemma deriv_bridgeHeight_eq_zero_of_outside {l : ℕ} (hl : 2 ≤ l) {r v : ℝ}
    (hout : r ≤ -1 ∨ 2 * (l : ℝ) - 3 ≤ r) :
    deriv (fun t : ℝ ↦ bridgeHeight l t v) r = 0 := by
  have hfn : (fun t : ℝ ↦ bridgeHeight l t v) =
      fun t : ℝ ↦ ((l : ℝ) - 1) - ∑ m ∈ Finset.range (l - 1), cellDrop m t v := by
    funext t; rw [bridgeHeight_def]
  have hterm : ∀ m ∈ Finset.range (l - 1),
      HasDerivAt (cellDrop m · v) (deriv (cellDrop m · v) r) r := fun m _ ↦
    (((contDiff_cellDrop m).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by decide) r).hasDerivAt
  have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ m ∈ Finset.range (l - 1), cellDrop m t v)
      (∑ m ∈ Finset.range (l - 1), deriv (cellDrop m · v) r) r := by
    convert HasDerivAt.sum hterm using 1
    funext t; simp [Finset.sum_apply]
  have hd : HasDerivAt (fun t : ℝ ↦ bridgeHeight l t v)
      (-∑ m ∈ Finset.range (l - 1), deriv (cellDrop m · v) r) r := by
    rw [hfn]
    convert (hasDerivAt_const r ((l : ℝ) - 1)).sub hsum_d using 1
    ring
  rw [hd.deriv, neg_eq_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [deriv_cellDrop_eq]
  split_ifs with hor
  · rfl
  · exfalso
    apply hor
    rcases hout with hle | hge
    · exact Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) m])
    · have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (l - 1 : ℕ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at hm_le
      push_cast at hm_le
      exact Or.inr (by linarith)

private lemma deriv_bridgeHeight_lt_zero_of_even_mid {l m : ℕ} (hm : m < l - 1) (v : ℝ) :
    deriv (fun t : ℝ ↦ bridgeHeight l t v) (2 * (m : ℝ)) < 0 := by
  have hfn : (fun t : ℝ ↦ bridgeHeight l t v) =
      fun t : ℝ ↦ ((l : ℝ) - 1) - ∑ k ∈ Finset.range (l - 1), cellDrop k t v := by
    funext t; rw [bridgeHeight_def]
  have hterm : ∀ k ∈ Finset.range (l - 1),
      HasDerivAt (cellDrop k · v) (deriv (cellDrop k · v) (2 * (m : ℝ))) (2 * (m : ℝ)) :=
    fun k _ ↦ (((contDiff_cellDrop k).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by decide) (2 * (m : ℝ))).hasDerivAt
  have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (l - 1), cellDrop k t v)
      (∑ k ∈ Finset.range (l - 1), deriv (cellDrop k · v) (2 * (m : ℝ))) (2 * (m : ℝ)) := by
    convert HasDerivAt.sum hterm using 1
    funext t; simp [Finset.sum_apply]
  have hd : HasDerivAt (fun t : ℝ ↦ bridgeHeight l t v)
      (-∑ k ∈ Finset.range (l - 1), deriv (cellDrop k · v) (2 * (m : ℝ))) (2 * (m : ℝ)) := by
    rw [hfn]
    convert (hasDerivAt_const (2 * (m : ℝ)) ((l : ℝ) - 1)).sub hsum_d using 1
    ring
  rw [hd.deriv]
  have hpos : 0 < ∑ k ∈ Finset.range (l - 1), deriv (cellDrop k · v) (2 * (m : ℝ)) :=
    Finset.sum_pos' (fun k _ ↦ deriv_cellDrop_nonneg k (2 * (m : ℝ)) v)
      ⟨m, Finset.mem_range.mpr hm, deriv_cellDrop_mid_pos m v⟩
  linarith

private lemma deriv_bridgeWave_zero_of_even_mid {l m : ℕ} (hl : 2 ≤ l) (hm : m < l - 1) :
    deriv (bridgeWave l) (2 * (m : ℝ)) = 0 := by
  have hge : -1 < 2 * (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlt : 2 * (m : ℝ) < 2 * (l : ℝ) - 3 := by
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (l - 1 : ℕ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at hm_le
    push_cast at hm_le
    linarith
  have hev : bridgeWave l =ᶠ[𝓝 (2 * (m : ℝ))] fun t ↦ -Real.cos ((Real.pi / 2) * t) := by
    have hopen : IsOpen (Ioo (-1 : ℝ) (2 * (l : ℝ) - 3)) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨hge, hlt⟩] with t ht
    exact bridgeWave_eq_neg_cos hl ht.1.le ht.2.le
  have hd : HasDerivAt (fun t : ℝ ↦ -Real.cos ((Real.pi / 2) * t))
      ((Real.pi / 2) * Real.sin ((Real.pi / 2) * (2 * (m : ℝ)))) (2 * (m : ℝ)) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) (2 * (m : ℝ)) := by
      simpa using (hasDerivAt_id (2 * (m : ℝ))).const_mul (Real.pi / 2)
    convert ((Real.hasDerivAt_cos ((Real.pi / 2) * (2 * (m : ℝ)))).comp
      (2 * (m : ℝ)) h1).neg using 1
    · rfl
    · ring
  rw [hev.deriv_eq, hd.deriv]
  have harg : (Real.pi / 2) * (2 * (m : ℝ)) = (m : ℝ) * Real.pi := by ring
  rw [harg, Real.sin_nat_mul_pi, mul_zero]

private lemma deriv_bridgeWave_sign_interval {l j : ℕ} (hl : 2 ≤ l) (hj : j + 1 < l - 1)
    {r : ℝ} (hr1 : 2 * (j : ℝ) < r) (hr2 : r < 2 * (j : ℝ) + 2) :
    0 < ((-1 : ℝ) ^ j) * deriv (bridgeWave l) r := by
  have hge_neg1 : -1 < r := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlt_top : r < 2 * (l : ℝ) - 3 := by
    have hj_le : ((j + 2 : ℕ) : ℝ) ≤ (l - 1 : ℕ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at hj_le
    push_cast at hj_le
    linarith
  have hev : bridgeWave l =ᶠ[𝓝 r] fun t ↦ -Real.cos ((Real.pi / 2) * t) := by
    have hopen : IsOpen (Ioo (-1 : ℝ) (2 * (l : ℝ) - 3)) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨hge_neg1, hlt_top⟩] with t ht
    exact bridgeWave_eq_neg_cos hl ht.1.le ht.2.le
  have hd : HasDerivAt (fun t : ℝ ↦ -Real.cos ((Real.pi / 2) * t))
      ((Real.pi / 2) * Real.sin ((Real.pi / 2) * r)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.pi / 2)
    convert ((Real.hasDerivAt_cos ((Real.pi / 2) * r)).comp r h1).neg using 1
    · rfl
    · ring
  rw [hev.deriv_eq, hd.deriv]
  have hsin_eq : Real.sin ((Real.pi / 2) * r) =
      ((-1 : ℝ) ^ j) * Real.sin ((Real.pi / 2) * (r - 2 * (j : ℝ))) := by
    have harg : (Real.pi / 2) * r = (Real.pi / 2) * (r - 2 * (j : ℝ)) + (j : ℝ) * Real.pi := by
      ring
    rw [harg, Real.sin_add_nat_mul_pi, mul_comm]
  have hsin_pos : 0 < Real.sin ((Real.pi / 2) * (r - 2 * (j : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hpow_sq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hsin_eq]
  calc ((-1 : ℝ) ^ j) *
          ((Real.pi / 2) * (((-1 : ℝ) ^ j) * Real.sin ((Real.pi / 2) * (r - 2 * (j : ℝ)))))
      = (((-1 : ℝ) ^ j) ^ 2) * ((Real.pi / 2) * Real.sin ((Real.pi / 2) * (r - 2 * (j : ℝ)))) := by
        ring
    _ = (Real.pi / 2) * Real.sin ((Real.pi / 2) * (r - 2 * (j : ℝ))) := by rw [hpow_sq, one_mul]
    _ > 0 := by positivity

private lemma deriv_bridgeWave_neg_of_gt_top {l : ℕ} (hl : 2 ≤ l) {r : ℝ}
    (hr : 2 * (l : ℝ) - 4 < r) :
    ((-1 : ℝ) ^ (l - 1)) * deriv (bridgeWave l) r < 0 := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ bridgeWave l (2 * (l : ℝ) - 4 - t))
      (-deriv (bridgeWave l) (2 * (l : ℝ) - 4 - r)) r := by
    have hd := ((contDiff_bridgeWave l).differentiable (by decide)
      (2 * (l : ℝ) - 4 - r)).hasDerivAt
    have hsub : HasDerivAt (fun t : ℝ ↦ 2 * (l : ℝ) - 4 - t) (-1) r :=
      (hasDerivAt_id r).const_sub (2 * (l : ℝ) - 4)
    convert hd.comp r hsub using 1
    · funext t; simp [Function.comp_apply]
    · ring
  have hfun : (fun t : ℝ ↦ bridgeWave l (2 * (l : ℝ) - 4 - t)) =
      fun t : ℝ ↦ ((-1 : ℝ) ^ l) * bridgeWave l t := funext (bridgeWave_reflect hl)
  have hlin_d : HasDerivAt (fun t : ℝ ↦ ((-1 : ℝ) ^ l) * bridgeWave l t)
      (((-1 : ℝ) ^ l) * deriv (bridgeWave l) r) r :=
    (((contDiff_bridgeWave l).differentiable (by decide) r).hasDerivAt).const_mul _
  rw [hfun] at hcomp
  have heq := hcomp.unique hlin_d
  have hneg_lt : 2 * (l : ℝ) - 4 - r < 0 := by linarith
  have hd_neg := deriv_bridgeWave_neg_of_lt_zero hl hneg_lt
  have hl1 : l = (l - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ l)).symm
  have hpow_l : (-1 : ℝ) ^ l = (-1 : ℝ) ^ (l - 1) * -1 := by
    conv_lhs => rw [hl1, pow_succ]
  rw [hpow_l] at heq
  linarith

private lemma bridgeHeight_interval_bounds {l j : ℕ} (hl : 2 ≤ l) (hj : j + 1 < l - 1)
    {r : ℝ} (hr1 : 2 * (j : ℝ) < r) (hr2 : r < 2 * (j : ℝ) + 2) (v : ℝ) :
    ((l - 1 - (j + 1) : ℕ) : ℝ) - 1 / 2 < bridgeHeight l r v ∧
      bridgeHeight l r v < ((l - 1 - (j + 1) : ℕ) : ℝ) + 1 / 2 := by
  have hsum_split : ∑ m ∈ Finset.range (l - 1), cellDrop m r v =
      (j : ℝ) + (cellDrop j r v + cellDrop (j + 1) r v) := by
    rw [sum_range_split (by omega : j + 2 ≤ l - 1)]
    have htail : ∑ m ∈ Finset.Ico (j + 2) (l - 1), cellDrop m r v = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hm_cast : ((j + 2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
      push_cast at hm_cast
      exact cellDrop_of_le (by linarith)
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ]
    have hhead : ∑ m ∈ Finset.range j, cellDrop m r v = (j : ℝ) := by
      have hterm : ∀ m ∈ Finset.range j, cellDrop m r v = 1 := by
        intro m hm
        rw [Finset.mem_range] at hm
        have hm_cast : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hm_cast
        exact cellDrop_of_ge (by linarith)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hhead]
    ring
  rw [bridgeHeight_def, hsum_split]
  have hd_j_gt : 1 / 2 < cellDrop j r v := cellDrop_gt_half hr1
  have hd_j_le : cellDrop j r v ≤ 1 := (cellDrop_mem_Icc j r v).2
  have hd_j1_ge : 0 ≤ cellDrop (j + 1) r v := (cellDrop_mem_Icc (j + 1) r v).1
  have hd_j1_lt : cellDrop (j + 1) r v < 1 / 2 :=
    cellDrop_lt_half (by push_cast; linarith)
  have hcast : ((l - 1 - (j + 1) : ℕ) : ℝ) = (l : ℝ) - 1 - (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : j + 1 ≤ l - 1), Nat.cast_sub (by omega : 1 ≤ l),
      Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast]
  exact ⟨by linarith, by linarith⟩

private lemma bridgeTurnPoly_mul_deriv_nonpos {l : ℕ} (hl : 2 ≤ l) (r v : ℝ) :
    bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r ≤ 0 ∧
      ((∀ m : ℕ, m < l - 1 → r ≠ 2 * (m : ℝ)) →
        bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r < 0) := by
  have hpow_sq : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hz_gt : ((l - 1 - 0 : ℕ) : ℝ) - 1 / 2 < bridgeHeight l r v := by
      rw [Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one, bridgeHeight_def]
      have hsplit : Finset.range (l - 1) = insert 0 (Finset.Ico 1 (l - 1)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htail : ∑ m ∈ Finset.Ico 1 (l - 1), cellDrop m r v = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        exact cellDrop_of_le (by linarith)
      rw [htail, add_zero]
      have h0_lt : cellDrop 0 r v < 1 / 2 := cellDrop_lt_half (by simpa using hr_neg)
      linarith
    have hQ_pos : 0 < bridgeTurnPoly l (bridgeHeight l r v) := by
      simpa [bridgeTurnPoly] using
        sign_prod_half_shift (l - 1) 0 (Nat.zero_le _) (bridgeHeight l r v)
          (Or.inr hz_gt) (Or.inl rfl)
    have hdw_neg := deriv_bridgeWave_neg_of_lt_zero hl hr_neg
    have hneg := mul_neg_of_pos_of_neg hQ_pos hdw_neg
    exact ⟨hneg.le, fun _ ↦ hneg⟩
  · have hdw0 : deriv (bridgeWave l) 0 = 0 := by
      simpa using deriv_bridgeWave_zero_of_even_mid (m := 0) hl (by omega)
    rw [hdw0, mul_zero]
    exact ⟨le_rfl, fun hne ↦ absurd (by simp : (0 : ℝ) = 2 * ((0 : ℕ) : ℝ)) (hne 0 (by omega))⟩
  · rcases lt_or_ge (2 * (l : ℝ) - 4) r with hr_top | hr_mid
    · have hz_lt : bridgeHeight l r v < ((l - 1 - (l - 1) : ℕ) : ℝ) + 1 / 2 := by
        rw [Nat.sub_self, Nat.cast_zero, zero_add, bridgeHeight_def,
          sum_range_split (by omega : l - 2 ≤ l - 1)]
        have hico : Finset.Ico (l - 2) (l - 1) = {l - 2} := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hico, Finset.sum_singleton]
        have hhead : ∑ m ∈ Finset.range (l - 2), cellDrop m r v = ((l - 2 : ℕ) : ℝ) := by
          have hterm : ∀ m ∈ Finset.range (l - 2), cellDrop m r v = 1 := by
            intro m hm
            rw [Finset.mem_range] at hm
            have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((l - 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            rw [Nat.cast_sub (by omega : 2 ≤ l), Nat.cast_ofNat] at hm_le
            push_cast at hm_le
            exact cellDrop_of_ge (by linarith)
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
        rw [hhead, Nat.cast_sub (by omega : 2 ≤ l), Nat.cast_ofNat]
        have hlast_gt : 1 / 2 < cellDrop (l - 2) r v := by
          refine cellDrop_gt_half ?_
          rw [Nat.cast_sub (by omega : 2 ≤ l), Nat.cast_ofNat]
          linarith
        linarith
      have hQ_sign : 0 < ((-1 : ℝ) ^ (l - 1)) * bridgeTurnPoly l (bridgeHeight l r v) :=
        sign_prod_half_shift (l - 1) (l - 1) le_rfl (bridgeHeight l r v)
          (Or.inl rfl) (Or.inr hz_lt)
      have hdw_sign := deriv_bridgeWave_neg_of_gt_top hl hr_top
      have hprod_neg : (((-1 : ℝ) ^ (l - 1)) * bridgeTurnPoly l (bridgeHeight l r v)) *
          (((-1 : ℝ) ^ (l - 1)) * deriv (bridgeWave l) r) < 0 :=
        mul_neg_of_pos_of_neg hQ_sign hdw_sign
      have hprod_eq : (((-1 : ℝ) ^ (l - 1)) * bridgeTurnPoly l (bridgeHeight l r v)) *
          (((-1 : ℝ) ^ (l - 1)) * deriv (bridgeWave l) r) =
          bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r := by
        calc (((-1 : ℝ) ^ (l - 1)) * bridgeTurnPoly l (bridgeHeight l r v)) *
                (((-1 : ℝ) ^ (l - 1)) * deriv (bridgeWave l) r)
            = (((-1 : ℝ) ^ (l - 1)) ^ 2) *
                (bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r) := by ring
          _ = bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r := by
              rw [hpow_sq, one_mul]
      rw [hprod_eq] at hprod_neg
      exact ⟨hprod_neg.le, fun _ ↦ hprod_neg⟩
    · let j := Nat.floor (r / 2)
      have hj_le_r : 2 * (j : ℝ) ≤ r := by
        have := Nat.floor_le (by positivity : 0 ≤ r / 2)
        dsimp [j]; linarith
      have hr_lt_j : r < 2 * (j : ℝ) + 2 := by
        have := Nat.lt_floor_add_one (r / 2)
        dsimp [j]; linarith
      have hj_le_l2 : j ≤ l - 2 := by
        have hlt_cast : (j : ℝ) < (l : ℝ) - 1 := by linarith
        have hlt_nat : j < l - 1 := by
          rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
          exact hlt_cast
        omega
      rcases eq_or_lt_of_le hj_le_r with heq | hgt
      · refine ⟨?_, fun hne ↦ absurd heq.symm (hne j (by omega))⟩
        have hdw0 := deriv_bridgeWave_zero_of_even_mid (m := j) hl (by omega)
        rw [← heq, hdw0, mul_zero]
      · have hj_lt_l2 : j < l - 2 := by
          by_contra hge
          have hjeq : j = l - 2 := by omega
          have hcast : (j : ℝ) = (l : ℝ) - 2 := by
            rw [hjeq, Nat.cast_sub (by omega : 2 ≤ l), Nat.cast_ofNat]
          linarith
        obtain ⟨hz_lo, hz_hi⟩ := bridgeHeight_interval_bounds hl (by omega) hgt hr_lt_j v
        have hQ_sign : 0 < ((-1 : ℝ) ^ (j + 1)) * bridgeTurnPoly l (bridgeHeight l r v) :=
          sign_prod_half_shift (l - 1) (j + 1) (by omega) (bridgeHeight l r v)
            (Or.inr hz_lo) (Or.inr hz_hi)
        have hdw_sign := deriv_bridgeWave_sign_interval hl (by omega) hgt hr_lt_j
        have hprod_pos : (((-1 : ℝ) ^ (j + 1)) * bridgeTurnPoly l (bridgeHeight l r v)) *
            (((-1 : ℝ) ^ j) * deriv (bridgeWave l) r) > 0 :=
          mul_pos hQ_sign hdw_sign
        rw [pow_succ] at hprod_pos
        have hprod_eq : (((-1 : ℝ) ^ j * -1) * bridgeTurnPoly l (bridgeHeight l r v)) *
            (((-1 : ℝ) ^ j) * deriv (bridgeWave l) r) =
            -(bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r) := by
          calc (((-1 : ℝ) ^ j * -1) * bridgeTurnPoly l (bridgeHeight l r v)) *
                  (((-1 : ℝ) ^ j) * deriv (bridgeWave l) r)
              = -(((-1 : ℝ) ^ j) ^ 2) *
                  (bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r) := by ring
            _ = -(bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r) := by
                rw [hpow_sq, neg_one_mul]
        rw [hprod_eq] at hprod_pos
        have hneg : bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r < 0 := by
          linarith
        exact ⟨hneg.le, fun _ ↦ hneg⟩

end BridgeSignEstimates

/-! ### 3. General polynomial taming of `Σ^l` (`l ≥ 2`) and Theorem 1 (`n ≥ 2`) -/

section GeneralTamingTheorem

/-- **Proof of Theorem 1 (`\label{claim}`, `bridge.tex` lines 284–302)**: for every `l ≥ 2`, there
exists `M > 0` such that `evalPolyTuple (polyTameGeneral l M) ∘ bridgeEmbed l` is a global `C^∞`
diffeomorphism of `Fin 2 → ℝ`. -/
theorem exists_polyTameGeneral_slice {l : ℕ} (hl : 2 ≤ l) :
    ∃ M : ℝ, 0 < M ∧
      Function.Bijective (evalPolyTuple (polyTameGeneral l M) ∘ bridgeEmbed l) ∧
      IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞
        (evalPolyTuple (polyTameGeneral l M) ∘ bridgeEmbed l) := by
  have hcont_dQ : Continuous (deriv (bridgeTurnPoly l)) :=
    (contDiff_bridgeTurnPoly l).continuous_deriv (by decide : (1 : ℕ∞) ≤ ∞)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) ((l : ℝ) - 1)) hcont_dQ.continuousOn
  let M : ℝ := max B 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [le_max_right B 0]
  have hB_lt_M : ∀ z ∈ Icc (0 : ℝ) ((l : ℝ) - 1), |deriv (bridgeTurnPoly l) z| < M := by
    intro z hz
    have hb := hB z hz
    rw [Real.norm_eq_abs] at hb
    dsimp [M]
    linarith [le_max_left B 0]
  let h : (Fin 2 → ℝ) → ℝ := fun u ↦
    (1 + u 1 ^ 2) ^ (l - 1) * M * bridgeEmbed l u 2 +
      bridgeEmbed l u 0 * bridgeTurnPoly l (bridgeEmbed l u 2)
  have hcd : ContDiff ℝ ∞ h := by
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
      (n := ∞).comp (contDiff_bridgeEmbed l)
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff (n := ∞)
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
      (n := ∞).comp (contDiff_bridgeEmbed l)
    exact (((contDiff_const.add (h1.pow 2)).pow (l - 1)).mul contDiff_const |>.mul h2).add
      (h0.mul ((contDiff_bridgeTurnPoly l).comp h2))
  have hneg : ∀ r v : ℝ, deriv (fun t ↦ h ![t, v]) r < 0 := by
    intro r v
    have hsqrt_pos : 0 < Real.sqrt (v ^ 2 + 1 / 2) := by positivity
    have hsqrt_le : Real.sqrt (v ^ 2 + 1 / 2) ≤ (1 + v ^ 2) ^ (l - 1) := by
      have h1 : Real.sqrt (v ^ 2 + 1 / 2) ≤ 1 + v ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [sq_nonneg v]
      have h2 : 1 + v ^ 2 ≤ (1 + v ^ 2) ^ (l - 1) :=
        le_self_pow₀ (by nlinarith [sq_nonneg v]) (by omega : l - 1 ≠ 0)
      linarith
    have hpow_pos : 0 < (1 + v ^ 2) ^ (l - 1) := by positivity
    have hdz : HasDerivAt (fun t : ℝ ↦ bridgeEmbed l ![t, v] 2)
        (deriv (fun t : ℝ ↦ bridgeHeight l t v) r) r :=
      (((contDiff_bridgeHeight l).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by decide) r).hasDerivAt
    have hdx : HasDerivAt (fun t : ℝ ↦ bridgeEmbed l ![t, v] 0)
        (deriv (bridgeWave l) r * Real.sqrt (v ^ 2 + 1 / 2)) r := by
      have hfn : (fun t : ℝ ↦ bridgeEmbed l ![t, v] 0) =
          fun t : ℝ ↦ bridgeWave l t * Real.sqrt (v ^ 2 + 1 / 2) := rfl
      rw [hfn]
      exact (((contDiff_bridgeWave l).differentiable (by decide) r).hasDerivAt).mul_const _
    have hQd : HasDerivAt (fun t : ℝ ↦ bridgeTurnPoly l (bridgeEmbed l ![t, v] 2))
        (deriv (bridgeTurnPoly l) (bridgeHeight l r v) *
          deriv (fun t : ℝ ↦ bridgeHeight l t v) r) r := by
      have hdQ := ((contDiff_bridgeTurnPoly l).differentiable (by decide)
        (bridgeHeight l r v)).hasDerivAt
      exact hdQ.comp r hdz
    have hterm1_d : HasDerivAt (fun t : ℝ ↦ (1 + v ^ 2) ^ (l - 1) * M * bridgeEmbed l ![t, v] 2)
        ((1 + v ^ 2) ^ (l - 1) * M * deriv (fun t : ℝ ↦ bridgeHeight l t v) r) r :=
      hdz.const_mul ((1 + v ^ 2) ^ (l - 1) * M)
    have hterm2_d : HasDerivAt
        (fun t : ℝ ↦ bridgeEmbed l ![t, v] 0 * bridgeTurnPoly l (bridgeEmbed l ![t, v] 2))
        ((deriv (bridgeWave l) r * Real.sqrt (v ^ 2 + 1 / 2)) *
            bridgeTurnPoly l (bridgeHeight l r v) +
          bridgeEmbed l ![r, v] 0 *
            (deriv (bridgeTurnPoly l) (bridgeHeight l r v) *
              deriv (fun t : ℝ ↦ bridgeHeight l t v) r)) r :=
      hdx.mul hQd
    have hfn_eq : (fun t : ℝ ↦ h ![t, v]) =
        (fun t : ℝ ↦ (1 + v ^ 2) ^ (l - 1) * M * bridgeEmbed l ![t, v] 2) +
          (fun t : ℝ ↦ bridgeEmbed l ![t, v] 0 * bridgeTurnPoly l (bridgeEmbed l ![t, v] 2)) := rfl
    rw [hfn_eq, (hterm1_d.add hterm2_d).deriv]
    have hrearr :
        (1 + v ^ 2) ^ (l - 1) * M * deriv (fun t : ℝ ↦ bridgeHeight l t v) r +
          ((deriv (bridgeWave l) r * Real.sqrt (v ^ 2 + 1 / 2)) *
              bridgeTurnPoly l (bridgeHeight l r v) +
            bridgeEmbed l ![r, v] 0 *
              (deriv (bridgeTurnPoly l) (bridgeHeight l r v) *
                deriv (fun t : ℝ ↦ bridgeHeight l t v) r)) =
        ((1 + v ^ 2) ^ (l - 1) * M +
            bridgeEmbed l ![r, v] 0 * deriv (bridgeTurnPoly l) (bridgeHeight l r v)) *
          deriv (fun t : ℝ ↦ bridgeHeight l t v) r +
        (bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r) *
          Real.sqrt (v ^ 2 + 1 / 2) := by ring
    rw [hrearr]
    have hdz_nonpos := deriv_bridgeHeight_nonpos l r v
    obtain ⟨hQ_nonpos, hQ_strict⟩ := bridgeTurnPoly_mul_deriv_nonpos hl r v
    have hpart2_nonpos : (bridgeTurnPoly l (bridgeHeight l r v) * deriv (bridgeWave l) r) *
        Real.sqrt (v ^ 2 + 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hQ_nonpos hsqrt_pos.le
    by_cases hout : r ≤ -1 ∨ 2 * (l : ℝ) - 3 ≤ r
    · have hdz0 := deriv_bridgeHeight_eq_zero_of_outside hl (v := v) hout
      rw [hdz0, mul_zero, zero_add]
      refine mul_neg_of_neg_of_pos (hQ_strict fun m hm heq ↦ ?_) hsqrt_pos
      rcases hout with hle | hge
      · linarith [Nat.cast_nonneg (α := ℝ) m]
      · have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (l - 1 : ℕ) := Nat.cast_le.mpr (by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at hm_le
        push_cast at hm_le
        linarith
    · push Not at hout
      have hw_le : |bridgeWave l r| ≤ 1 := abs_bridgeWave_le_one_of_mem_Icc hl hout.1.le hout.2.le
      have hx_abs : |bridgeEmbed l ![r, v] 0| ≤ (1 + v ^ 2) ^ (l - 1) := by
        rw [bridgeEmbed_apply_zero]
        change |bridgeWave l r * Real.sqrt (v ^ 2 + 1 / 2)| ≤ (1 + v ^ 2) ^ (l - 1)
        rw [abs_mul, abs_of_pos hsqrt_pos]
        calc |bridgeWave l r| * Real.sqrt (v ^ 2 + 1 / 2)
            ≤ 1 * (1 + v ^ 2) ^ (l - 1) :=
              mul_le_mul hw_le hsqrt_le hsqrt_pos.le zero_le_one
          _ = (1 + v ^ 2) ^ (l - 1) := one_mul _
      have hdQ_lt := hB_lt_M (bridgeHeight l r v) (bridgeHeight_mem_Icc (by omega) r v)
      have hprod_abs :
          |bridgeEmbed l ![r, v] 0 * deriv (bridgeTurnPoly l) (bridgeHeight l r v)| <
            (1 + v ^ 2) ^ (l - 1) * M := by
        rw [abs_mul]
        calc |bridgeEmbed l ![r, v] 0| * |deriv (bridgeTurnPoly l) (bridgeHeight l r v)|
            ≤ (1 + v ^ 2) ^ (l - 1) * |deriv (bridgeTurnPoly l) (bridgeHeight l r v)| :=
              mul_le_mul_of_nonneg_right hx_abs (abs_nonneg _)
          _ < (1 + v ^ 2) ^ (l - 1) * M := mul_lt_mul_of_pos_left hdQ_lt hpow_pos
      have hcoeff_pos : 0 < (1 + v ^ 2) ^ (l - 1) * M +
          bridgeEmbed l ![r, v] 0 * deriv (bridgeTurnPoly l) (bridgeHeight l r v) := by
        linarith [(abs_lt.mp hprod_abs).1]
      have hpart1_nonpos : ((1 + v ^ 2) ^ (l - 1) * M +
          bridgeEmbed l ![r, v] 0 * deriv (bridgeTurnPoly l) (bridgeHeight l r v)) *
          deriv (fun t : ℝ ↦ bridgeHeight l t v) r ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le hdz_nonpos
      by_cases heven : ∃ m : ℕ, m < l - 1 ∧ r = 2 * (m : ℝ)
      · obtain ⟨m, hm, rfl⟩ := heven
        have hdz_neg := deriv_bridgeHeight_lt_zero_of_even_mid hm v
        have hpart1_neg := mul_neg_of_pos_of_neg hcoeff_pos hdz_neg
        linarith
      · push Not at heven
        have hpart2_neg := mul_neg_of_neg_of_pos (hQ_strict heven) hsqrt_pos
        linarith
  have hbot : ∀ v : ℝ, Tendsto (fun t ↦ h ![t, v]) atBot atTop := by
    intro v
    have hQ_pos : 0 < bridgeTurnPoly l ((l : ℝ) - 1) := by
      have hz_gt : ((l - 1 - 0 : ℕ) : ℝ) - 1 / 2 < (l : ℝ) - 1 := by
        rw [Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
        linarith
      simpa [bridgeTurnPoly] using
        sign_prod_half_shift (l - 1) 0 (Nat.zero_le _) ((l : ℝ) - 1)
          (Or.inr hz_gt) (Or.inl rfl)
    have hev : (fun t ↦ h ![t, v]) =ᶠ[atBot]
        fun t ↦ ((Real.pi / 2) * (-t - 1) * Real.sqrt (v ^ 2 + 1 / 2)) *
            bridgeTurnPoly l ((l : ℝ) - 1) +
          (1 + v ^ 2) ^ (l - 1) * M * ((l : ℝ) - 1) := by
      filter_upwards [eventually_le_atBot (-2 : ℝ)] with t ht
      have h0 : (![t, v] : Fin 2 → ℝ) 0 = t := rfl
      have h1 : (![t, v] : Fin 2 → ℝ) 1 = v := rfl
      dsimp only [h]
      rw [bridgeEmbed_apply_two, h0, h1, bridgeHeight_eq_top_of_le_neg_one (by linarith),
        bridgeEmbed_apply_zero]
      change (1 + v ^ 2) ^ (l - 1) * M * ((l : ℝ) - 1) +
        (bridgeWave l t * Real.sqrt (v ^ 2 + 1 / 2)) * bridgeTurnPoly l ((l : ℝ) - 1) = _
      rw [bridgeWave_of_le_neg_two ht]
      ring
    rw [tendsto_congr' hev]
    have hlin : Tendsto (fun t : ℝ ↦ (Real.pi / 2) * (-t - 1)) atBot atTop := by
      have hneg1 : Tendsto (fun t : ℝ ↦ -t - 1) atBot atTop :=
        tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds
      exact hneg1.const_mul_atTop (by positivity)
    have hmul :=
      (hlin.atTop_mul_const (by positivity : 0 < Real.sqrt (v ^ 2 + 1 / 2))).atTop_mul_const
        hQ_pos
    exact hmul.atTop_add tendsto_const_nhds
  have htop : ∀ v : ℝ, Tendsto (fun t ↦ h ![t, v]) atTop atBot := by
    intro v
    have hQ_sign : 0 < ((-1 : ℝ) ^ (l - 1)) * bridgeTurnPoly l 0 := by
      have hz_lt : (0 : ℝ) < ((l - 1 - (l - 1) : ℕ) : ℝ) + 1 / 2 := by
        rw [Nat.sub_self, Nat.cast_zero]; norm_num
      exact sign_prod_half_shift (l - 1) (l - 1) le_rfl 0 (Or.inl rfl) (Or.inr hz_lt)
    have hl1 : l = (l - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ l)).symm
    have hpow_sq : ((-1 : ℝ) ^ (l - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hev : (fun t ↦ h ![t, v]) =ᶠ[atTop]
        fun t ↦ -(((((-1 : ℝ) ^ (l - 1)) * bridgeTurnPoly l 0) * Real.sqrt (v ^ 2 + 1 / 2)) *
          ((Real.pi / 2) * (t - (2 * (l : ℝ) - 3)))) := by
      filter_upwards [eventually_ge_atTop (2 * (l : ℝ) - 2)] with t ht
      have h0 : (![t, v] : Fin 2 → ℝ) 0 = t := rfl
      have h1 : (![t, v] : Fin 2 → ℝ) 1 = v := rfl
      dsimp only [h]
      rw [bridgeEmbed_apply_two, h0, h1, bridgeHeight_eq_zero_of_ge_top hl (by linarith),
        bridgeEmbed_apply_zero]
      change (1 + v ^ 2) ^ (l - 1) * M * 0 +
        (bridgeWave l t * Real.sqrt (v ^ 2 + 1 / 2)) * bridgeTurnPoly l 0 = _
      rw [bridgeWave_of_ge_top hl ht]
      have hpow_l : (-1 : ℝ) ^ l = (-1 : ℝ) ^ (l - 1) * -1 := by
        conv_lhs => rw [hl1, pow_succ]
      rw [hpow_l]
      ring
    rw [tendsto_congr' hev]
    have hlin : Tendsto (fun t : ℝ ↦ (Real.pi / 2) * (t - (2 * (l : ℝ) - 3))) atTop atTop := by
      have hsub : Tendsto (fun t : ℝ ↦ t - (2 * (l : ℝ) - 3)) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      exact hsub.const_mul_atTop (by positivity)
    have hc_pos : 0 < (((-1 : ℝ) ^ (l - 1)) * bridgeTurnPoly l 0) * Real.sqrt (v ^ 2 + 1 / 2) :=
      mul_pos hQ_sign (by positivity)
    exact tendsto_neg_atTop_atBot.comp (hlin.const_mul_atTop hc_pos)
  have hmain := bijective_and_isLocalDiffeomorph_slice h hcd hneg hbot htop
  have heq : evalPolyTuple (polyTameGeneral l M) ∘ bridgeEmbed l = fun u ↦ ![u 1, h u] := by
    funext u
    exact evalPolyTuple_polyTameGeneral_comp_bridgeEmbed l M u
  refine ⟨M, hM_pos, ?_⟩
  rwa [heq]

/-- For every `l ≥ 2`, `bridgeEmbed l` restricted to `⊤ : Opens (Fin 2 → ℝ)` is polynomially
tamed in degree `2 * l - 1`. -/
theorem isPolynomiallyTamed_bridgeEmbed {l : ℕ} (hl : 2 ≤ l) :
    IsPolynomiallyTamed (⊤ : TopologicalSpace.Opens (Fin 2 → ℝ))
      (fun u : (⊤ : TopologicalSpace.Opens (Fin 2 → ℝ)) ↦ bridgeEmbed l u.1) (2 * l - 1) := by
  obtain ⟨M, _, hbij, hld⟩ := exists_polyTameGeneral_slice hl
  refine ⟨polyTameGeneral l M, polyTameGeneral_deg hl M,
    fun u₁ u₂ heq ↦ Subtype.ext (hbij.1 heq), fun u ↦ ?_⟩
  exact (TauCeti.isLocalDiffeomorph_subtype_val u).comp
    (P := Fin 2 → ℝ) (K := 𝓘(ℝ, Fin 2 → ℝ)) (hld u.1)

/-- For every `l ≥ 2`, `planarMultiEquilibriaFlow hl` is smoothly conjugate to a `C^∞` flow on
`Fin 2 → ℝ` admitting a global super-linearizing embedding into `SymPolySpace 3 (2 * l - 1)`. -/
theorem exists_superLinearizing_planarMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) :
    ∃ (Φ' : _root_.Flow ℝ (Fin 2 → ℝ))
      (h : Diffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) (Fin 2 → ℝ) ∞)
      (T : SymPolySpace 3 (2 * l - 1) ≃L[ℝ]
        (Fin (2 + (Fintype.card (MultiIndexDegLE 3 (2 * l - 1)) - 2)) → ℝ)),
      Φ' = h.conjSmoothFlow (planarMultiEquilibriaFlow hl) ∧
      IsGlobalSuperLinearizingEmbedding Φ'
        ((T ∘ veroneseDelta 3 (2 * l - 1) ∘ bridgeEmbed l) ∘ h.symm) := by
  obtain ⟨M, _, hbij, hld⟩ := exists_polyTameGeneral_slice hl
  obtain ⟨h, T, hglob⟩ :=
    exists_globalSmoothConjugacy_globalSuperLinearizing_of_isPolynomiallyTamed
      (by omega : 1 ≤ 2 * l - 1)
      (isLinearizingEmbeddingIn_planarMultiEquilibriaFlow hl)
      (polyTameGeneral_deg hl M)
      hbij
      hld
  exact ⟨h.conjSmoothFlow (planarMultiEquilibriaFlow hl), h, T, rfl, hglob⟩

end GeneralTamingTheorem

end Papers.arxiv_2306_15126
