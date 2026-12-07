module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133v4, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16133.DeterministicSearch
public import Papers.arxiv_2307_16133.SpectralPartition

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Search Framework (Lemma 3, Theorem 1, Remark 1)

Formalizes the recursive state-preparation framework of Wang, Jiang, Feng, and Li
(`arXiv:2307.16133v4`, `main.tex:240-360`):
* exact flattening of Eq. (10) with multiplicative step count `2p' + 1 = (2p'' + 1)(2p + 1)`,
* Lemma 3 (`main.tex:293-301`) for non-singular splits, plus a counterexample showing the fixed-time
  `t = π / gcd(Λ_i)` step fails at any `1/2` split and the unconditional quarter-turn bypass at
  the final level `k = d_L - 1`,
* Theorem 1 (`main.tex:240-243`) in sharp repaired forms (general non-singular splits, uniform
  bounded-away-from-`1/2` splits, separated splits giving `p ≤ (5^{d_L} / 2) √N`, and small
  splits giving the literal bound `p ≤ 2^{d_L - 1} √N`), together with vertex-transitivity transport
  making all parameters independent of the marked vertex `m`,
* Remark 1 (`main.tex:356-360`) on rational eigenvalues via denominator scaling,
* concrete witnesses: fixed-time Eq. (7) counterexample on `C_4`, direct deterministic solutions
  for `K_2` and `C_4`, and joint non-vacuity witnesses on `K_5` and `K_25`.

## Main results

* `Papers.arxiv_2307_16133.altWalkProd_flattenBlock` /
  `Papers.arxiv_2307_16133.exists_flattenIterated`: exact flattening of Eq. (10).
* `Papers.arxiv_2307_16133.lemma3_of_ne_half` /
  `Papers.arxiv_2307_16133.lemma3_fixed_time_impossible_of_half_split` /
  `Papers.arxiv_2307_16133.lemma3_last_level_bypass`: Lemma 3, `1/2`-split impossibility, and
  last-level bypass.
* `Papers.arxiv_2307_16133.theorem1_of_split_ne_half`: Theorem 1 qualitative existence.
* `Papers.arxiv_2307_16133.theorem1_search_of_bounded_away_from_half`: Theorem 1 with explicit
  uniform constant when every interior split satisfies `||Λ_{k+1}| / |Λ_k| - 1/2| ≥ δ > 0`.
* `Papers.arxiv_2307_16133.theorem1_of_separated_splits`: Theorem 1 with quantitative bound
  `p ≤ (5^{d_L} / 2) √N` (used directly for Theorem 2 on Johnson graphs and large Rook graphs).
* `Papers.arxiv_2307_16133.theorem1_literal_bound_of_small_splits`: Theorem 1 with the literal
  constant-1 bound `p ≤ 2^{d_L - 1} √N` when `25 |Λ_{k+1}| ≤ |Λ_k|` at every level.
* `Papers.arxiv_2307_16133.remark1_rational_eigenvalues`: Remark 1 denominator rescaling.
* `Papers.arxiv_2307_16133.completeGraph_two_deterministic_search`: direct `p = 1` solution on
  `K_2`.
* `Papers.arxiv_2307_16133.completeGraph_five_nonvacuity_witness`: non-vacuity witness on `K_5`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum

namespace Papers.arxiv_2307_16133

/-! ### 1. Exact Flattening of Eq. (10) into a Single Alternating Walk Product -/

section Flattening

/-- Flatten one conjugated block `A * phaseOp (ket m) θ'' * Aᴴ * walkOp H t_w` (where `A` has
length `p`) into a single `(2p + 1)`-step alternating parameter pair `(θ_blk, t_blk)` completely
independent of `H` and `m`. -/
def flattenBlock : {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → ℝ → ℝ →
    (Fin (2 * p + 1) → ℝ) × (Fin (2 * p + 1) → ℝ)
  | 0, _, _, θ'', t_w => (fun _ ↦ θ'', fun _ ↦ t_w)
  | p + 1, θ, t, θ'', t_w =>
    let mid := flattenBlock (fun k : Fin p ↦ θ k.succ) (fun k : Fin p ↦ t k.succ) θ'' (-t 0)
    (Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (θ 0) mid.1) (-θ 0),
      Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (t 0) mid.2) t_w)

/-- Exact matrix identity for `flattenBlock`: no adjacent same-type gates arise, so `flattenBlock`
flattens `A * S(θ'') * Aᴴ * W(t_w)` into a single `altWalkProd` of exact length `2p + 1`. -/
theorem altWalkProd_flattenBlock {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (m : V) {p : ℕ} (θ t : Fin p → ℝ) (θ'' t_w : ℝ) :
    altWalkProd H m (flattenBlock θ t θ'' t_w).1 (flattenBlock θ t θ'' t_w).2 =
      altWalkProd H m θ t * phaseOp (ket m) θ'' * (altWalkProd H m θ t)ᴴ * walkOp H t_w := by
  induction p generalizing t_w with
  | zero =>
    simp [flattenBlock]
  | succ p ih =>
    simp only [flattenBlock, altWalkProd_snoc, altWalkProd_cons]
    rw [ih (fun k ↦ θ k.succ) (fun k ↦ t k.succ) (-t 0), altWalkProd_succ]
    have hadj : (phaseOp (ket m) (θ 0) * walkOp H (t 0) *
        altWalkProd H m (fun k ↦ θ k.succ) (fun k ↦ t k.succ))ᴴ =
        (altWalkProd H m (fun k ↦ θ k.succ) (fun k ↦ t k.succ))ᴴ *
          walkOp H (-t 0) * phaseOp (ket m) (-θ 0) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, walkOp_conjTranspose hH,
        phaseOp_conjTranspose, Matrix.mul_assoc]
    rw [hadj]
    simp only [Matrix.mul_assoc]

/-- Helper: index-cast congruence for `altWalkProd`. -/
private lemma altWalkProd_congr {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (m : V) {p q : ℕ} (h : p = q)
    {θ₁ t₁ : Fin p → ℝ} {θ₂ t₂ : Fin q → ℝ}
    (hθ : ∀ k : Fin p, θ₁ k = θ₂ (k.cast h)) (ht : ∀ k : Fin p, t₁ k = t₂ (k.cast h)) :
    altWalkProd H m θ₁ t₁ = altWalkProd H m θ₂ t₂ := by
  subst h
  have h1 : θ₁ = θ₂ := funext hθ
  have h2 : t₁ = t₂ := funext ht
  rw [h1, h2]

/-- Exact flattening of the entire Eq. (10) product
`(∏_{k=1}^{p''} A * S(θ''_k) * Aᴴ * W(t_w)) * A` into a single `altWalkProd` of exact length
`p'' * (2p + 1) + p`, satisfying `2p' + 1 = (2p'' + 1)(2p + 1)`. -/
theorem exists_flattenIterated {p p'' : ℕ} (θ t : Fin p → ℝ) (θ'' : Fin p'' → ℝ) (t_w : ℝ) :
    ∃ θ' t' : Fin (p'' * (2 * p + 1) + p) → ℝ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ} (_ : H.IsHermitian) (m : V),
        altWalkProd H m θ' t' =
          (finProd fun k : Fin p'' ↦
            altWalkProd H m θ t * phaseOp (ket m) (θ'' k) *
              (altWalkProd H m θ t)ᴴ * walkOp H t_w) *
          altWalkProd H m θ t := by
  induction p'' with
  | zero =>
    refine ⟨fun k ↦ θ (k.cast (by omega)), fun k ↦ t (k.cast (by omega)),
      fun {V} _ _ {H} _ m ↦ ?_⟩
    rw [finProd_zero, Matrix.one_mul]
    exact altWalkProd_congr H m (by omega) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | succ p'' ih =>
    obtain ⟨θ_rest, t_rest, hrest⟩ := ih (fun k ↦ θ'' k.succ)
    let blk := flattenBlock θ t (θ'' 0) t_w
    have hlen : (2 * p + 1) + (p'' * (2 * p + 1) + p) = (p'' + 1) * (2 * p + 1) + p := by ring
    refine ⟨fun k ↦ Fin.append blk.1 θ_rest (k.cast hlen.symm),
      fun k ↦ Fin.append blk.2 t_rest (k.cast hlen.symm),
      fun {V} _ _ {H} hH m ↦ ?_⟩
    have hcongr : altWalkProd H m
        (fun k ↦ Fin.append blk.1 θ_rest (k.cast hlen.symm))
        (fun k ↦ Fin.append blk.2 t_rest (k.cast hlen.symm)) =
        altWalkProd H m (Fin.append blk.1 θ_rest) (Fin.append blk.2 t_rest) :=
      altWalkProd_congr H m hlen.symm (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hcongr, altWalkProd_append, altWalkProd_flattenBlock hH m θ t (θ'' 0) t_w,
      hrest hH m, finProd_succ]
    simp only [Matrix.mul_assoc]

end Flattening

/-! ### 2. Lemma 3 (`main.tex:293-301`) and Last-Level Bypass -/

section Lemma3

/-- Helper: extracting `0 ∈ spectrum` and unit total weight `∑ α_i² = 1` on a connected
vertex-transitive graph with integer Laplacian eigenvalues. -/
private lemma vt_spectral_basics {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (m : V) :
    let hL := G.isHermitian_lapMatrix ℝ
    let α : V → ℝ := fun i ↦ (hL.eigenvectorBasis i).ofLp m
    (∃ i : V, lam i = 0) ∧
    subsetWeight α Finset.univ = 1 ∧
    (∀ k, 0 < subsetWeight α (lambdaIdx lam k)) ∧
    (∀ k < spectralDepth lam, 0 < subsetWeight α (lambdaBarIdx lam (k + 1))) := by
  intro hL α
  have : Nonempty V := hconn.nonempty
  have h0 : ∃ i : V, lam i = 0 := by
    have hmem : (0 : ℝ) ∈ G.lapSpectrumFinset := G.zero_mem_lapSpectrumFinset
    rw [G.mem_lapSpectrumFinset_iff_roots, hL.roots_charpoly_eq_eigenvalues,
      Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    exact ⟨i, by exact_mod_cast (hlam i).symm.trans hi⟩
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum1 : subsetWeight α Finset.univ = 1 := by
    have h := vertexTransitive_subsetWeight_lambdaIdx hvt hlam m 0
    rw [lambdaIdx_zero, Finset.card_univ, div_self hN_pos.ne'] at h
    exact h
  refine ⟨h0, hsum1, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [vertexTransitive_subsetWeight_lambdaIdx hvt hlam m k]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
      (lambdaIdx_nonempty_of_exists_zero lam h0 k))) hN_pos
  · rw [vertexTransitive_subsetWeight_lambdaBarIdx hvt hlam m (k + 1)]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
      (lambdaBarIdx_succ_nonempty lam hk))) hN_pos

/-- **Core Lemma 3 flattening step**: given a unitary operator `A = altWalkProd L m θ t` preparing
`|w_i⟩` up to global phase, and any dual alternating sequence
`|w_{i+1}⟩ = e^{-iγ''} (∏_{k=1}^{p''} phaseOp |w_i⟩ (θ''_k) * walkOp L t_w) |w_i⟩`,
we obtain an `altWalkProd` of exact length `p' = p'' * (2p + 1) + p` preparing `|w_{i+1}⟩` from
`|m⟩`. -/
private lemma flatten_level_step {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) {m : V} {w₀ w₁ : EuclideanSpace ℂ V}
    {p p'' : ℕ} {γ γ'' : ℝ} {θ t : Fin p → ℝ} {θ'' : Fin p'' → ℝ} {t_w : ℝ}
    (hA : w₀ = Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m))
    (hstep : w₁ = Complex.exp (-Complex.I * (γ'' : ℂ)) •
      Matrix.toEuclideanLin (finProd fun k : Fin p'' ↦ phaseOp w₀ (θ'' k) * walkOp H t_w) w₀) :
    ∃ (θ' t' : Fin (p'' * (2 * p + 1) + p) → ℝ),
      w₁ = Complex.exp (-Complex.I * ((γ'' + γ : ℝ) : ℂ)) •
        Matrix.toEuclideanLin (altWalkProd H m θ' t') (ket m) := by
  obtain ⟨θ', t', hflat⟩ := exists_flattenIterated θ t θ'' t_w
  refine ⟨θ', t', ?_⟩
  have hunit := altWalkProd_unitary hH m θ t
  have hconj : ∀ α : ℝ,
      altWalkProd H m θ t * phaseOp (ket m) α * (altWalkProd H m θ t)ᴴ = phaseOp w₀ α := by
    intro α
    rw [conj_phaseOp_eq_phaseOp hunit.1 hunit.2, hA, phaseOp_smul_unit]
    rw [show -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-γ)
  have hprod_eq :
      (finProd fun k : Fin p'' ↦
        altWalkProd H m θ t * phaseOp (ket m) (θ'' k) *
          (altWalkProd H m θ t)ᴴ * walkOp H t_w) =
      (finProd fun k : Fin p'' ↦ phaseOp w₀ (θ'' k) * walkOp H t_w) := by
    congr 1; funext k; rw [hconj (θ'' k)]
  rw [hflat hH m, hprod_eq, toEuclideanLin_mul_apply]
  have hA' : Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m) =
      Complex.exp (Complex.I * (γ : ℂ)) • w₀ := by
    rw [hA, smul_smul, ← Complex.exp_add,
      show Complex.I * (γ : ℂ) + -Complex.I * (γ : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
  rw [hA', map_smul, smul_smul, ← Complex.exp_add]
  have harg : -Complex.I * ((γ'' + γ : ℝ) : ℂ) + Complex.I * (γ : ℂ) =
      -Complex.I * (γ'' : ℂ) := by push_cast; ring
  rw [harg]
  exact hstep

/-- **Lemma 3 (`main.tex:293-301`) — Non-singular split**:
If `i < d_L`, `2 * |Λ_{i+1}| ≠ |Λ_i|`, and `(p, γ, θ, t)` prepares `|w_i⟩` from `|m⟩`, then there
exist `(p'', γ', θ', t')` preparing `|w_{i+1}⟩` from `|m⟩` with exact length
`p' = p'' * (2p + 1) + p` (so `2p' + 1 = (2p'' + 1)(2p + 1)`), together with sharp bounds in both
the small-split (`4 |Λ_{i+1}| ≤ |Λ_i|`, `25 |Λ_{i+1}| ≤ |Λ_i|`) and large-split
(`3 |Λ_i| ≤ 4 |Λ_{i+1}|`) regimes. -/
theorem lemma3_of_ne_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (m : V) {i : ℕ} (hi : i < spectralDepth lam)
    (hne_half : 2 * (lambdaIdx lam (i + 1)).card ≠ (lambdaIdx lam i).card)
    {p : ℕ} {γ : ℝ} {θ t : Fin p → ℝ}
    (hAi : wVec lam (fun j ↦ realToComplexVec ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis j))
        (fun j ↦ ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis j).ofLp m) i =
      Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m θ t) (ket m)) :
    let hL := G.isHermitian_lapMatrix ℝ
    let η : V → EuclideanSpace ℂ V := fun j ↦ realToComplexVec (hL.eigenvectorBasis j)
    let α : V → ℝ := fun j ↦ (hL.eigenvectorBasis j).ofLp m
    let r : ℝ := Real.sqrt (((lambdaIdx lam (i + 1)).card : ℝ) / ((lambdaIdx lam i).card : ℝ))
    ∃ (p'' : ℕ) (γ' : ℝ) (θ' t' : Fin (p'' * (2 * p + 1) + p) → ℝ),
      1 ≤ p'' ∧
      (4 * (lambdaIdx lam (i + 1)).card ≤ (lambdaIdx lam i).card →
        ((2 * p'' + 1 : ℕ) : ℝ) ≤ 5 / (2 * r)) ∧
      (25 * (lambdaIdx lam (i + 1)).card ≤ (lambdaIdx lam i).card →
        ((2 * p'' + 1 : ℕ) : ℝ) ≤ 2 / r) ∧
      (3 * (lambdaIdx lam i).card ≤ 4 * (lambdaIdx lam (i + 1)).card → p'' = 2) ∧
      wVec lam η α (i + 1) =
        Complex.exp (-Complex.I * (γ' : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m θ' t') (ket m) := by
  intro hL η α r
  obtain ⟨hnorm, horth, heig_real, _, _⟩ := lemma2_ii_real_eigenbasis G
  have heig : ∀ j, Matrix.toEuclideanLin (G.lapMatrix ℂ) (η j) = (lam j : ℂ) • η j := fun j ↦ by
    simpa [hlam j] using heig_real j
  obtain ⟨h0, hsum1, hw_pos, hwbar_pos⟩ := vt_spectral_basics hconn hvt hlam m
  have hw0_norm : ‖wVec lam η α i‖ = 1 := by
    rw [wVec_eq_subsetState lam η hsum1 i]; exact norm_subsetState hnorm horth (hw_pos i)
  have hw1_norm : ‖wVec lam η α (i + 1)‖ = 1 := by
    rw [wVec_eq_subsetState lam η hsum1 (i + 1)]
    exact norm_subsetState hnorm horth (hw_pos (i + 1))
  have hinner_eq := vertexTransitive_inner_wVec_succ hconn hvt hlam m i
  have hr_pos : 0 < r := by
    have h1 : 0 < (lambdaIdx lam (i + 1)).card :=
      Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 (i + 1))
    have h2 : 0 < (lambdaIdx lam i).card :=
      Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 i)
    exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2))
  have hinner_norm : ‖⟪wVec lam η α i, wVec lam η α (i + 1)⟫_ℂ‖ = r := by
    rw [hinner_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hcard_lt : (lambdaIdx lam (i + 1)).card < (lambdaIdx lam i).card := by
    have hunion := lambdaIdx_union_lambdaBarIdx lam i
    have hdisj := disjoint_lambdaIdx_lambdaBarIdx lam i
    have hsum_c : (lambdaIdx lam i).card =
        (lambdaIdx lam (i + 1)).card + (lambdaBarIdx lam (i + 1)).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hbar_pos : 0 < (lambdaBarIdx lam (i + 1)).card :=
      Finset.card_pos.mpr (lambdaBarIdx_succ_nonempty lam hi)
    omega
  have hr_lt1 : r < 1 := by
    have h2 : (0 : ℝ) < ((lambdaIdx lam i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 i))
    have hdiv_lt : ((lambdaIdx lam (i + 1)).card : ℝ) / ((lambdaIdx lam i).card : ℝ) < 1 :=
      (div_lt_one h2).mpr (Nat.cast_lt.mpr hcard_lt)
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hr_ne : r ≠ (Real.sqrt 2)⁻¹ := by
    intro heq
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
    have hnonneg : 0 ≤ ((lambdaIdx lam (i + 1)).card : ℝ) / ((lambdaIdx lam i).card : ℝ) := by
      positivity
    rw [Real.sq_sqrt hnonneg, inv_pow, Real.sq_sqrt (by norm_num)] at hsq
    have h2pos : ((lambdaIdx lam i).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 i))).ne'
    have hmul : 2 * ((lambdaIdx lam (i + 1)).card : ℝ) = ((lambdaIdx lam i).card : ℝ) := by
      field_simp at hsq; linarith
    exact hne_half (by exact_mod_cast hmul)
  have hL_herm : (G.lapMatrix ℂ).IsHermitian := by
    rw [← lapMatrix_real_map_ofReal G]
    ext u v
    simp [Matrix.conjTranspose_apply, (G.isSymm_lapMatrix ℝ).apply u v]
  let t_w : ℝ := Real.pi / (setGcd ((lambdaIdx lam i).image lam) : ℝ)
  have hR_w1 := (toEuclideanLin_walkOp_wVec_succ heig α i).1
  have hR_w0 := toEuclideanLin_walkOp_wVec_reflect hnorm horth heig hsum1 i (hw_pos (i + 1))
    (hwbar_pos i hi)
  by_cases hsmall : 4 * (lambdaIdx lam (i + 1)).card ≤ (lambdaIdx lam i).card
  · have hr_le_half : r ≤ 1 / 2 := by
      have h2pos : (0 : ℝ) < ((lambdaIdx lam i).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 i))
      have hdiv :
          ((lambdaIdx lam (i + 1)).card : ℝ) / ((lambdaIdx lam i).card : ℝ) ≤ (1 / 2) ^ 2 := by
        rw [div_le_iff₀ h2pos]
        have hnat :
            (4 : ℝ) * ((lambdaIdx lam (i + 1)).card : ℝ) ≤ ((lambdaIdx lam i).card : ℝ) := by
          exact_mod_cast hsmall
        linarith
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, hdiv⟩
    obtain ⟨p'', γ'', θ'', hp1, _, h52, h2, hstep⟩ := lemma1_dual_of_le_half hw0_norm hw1_norm
      (hinner_norm.symm ▸ hr_pos) (hinner_norm.symm ▸ hr_le_half) hR_w1 hR_w0
    obtain ⟨θ', t', hflat⟩ := flatten_level_step hL_herm hAi hstep
    rw [hinner_norm] at h52 h2
    refine ⟨p'', γ'' + γ, θ', t', hp1, fun _ ↦ h52, fun h25 ↦ h2 ?_, fun hbig ↦ by omega, hflat⟩
    have h2pos : (0 : ℝ) < ((lambdaIdx lam i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 i))
    have hdiv :
        ((lambdaIdx lam (i + 1)).card : ℝ) / ((lambdaIdx lam i).card : ℝ) ≤ (1 / 5) ^ 2 := by
      rw [div_le_iff₀ h2pos]
      have hnat :
          (25 : ℝ) * ((lambdaIdx lam (i + 1)).card : ℝ) ≤ ((lambdaIdx lam i).card : ℝ) := by
        exact_mod_cast h25
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hdiv⟩
  · by_cases hbig : 3 * (lambdaIdx lam i).card ≤ 4 * (lambdaIdx lam (i + 1)).card
    · have hr_ge : Real.sqrt 3 / 2 ≤ r := by
        have h2pos : (0 : ℝ) < ((lambdaIdx lam i).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 i))
        have hdiv : (Real.sqrt 3 / 2) ^ 2 ≤
            ((lambdaIdx lam (i + 1)).card : ℝ) / ((lambdaIdx lam i).card : ℝ) := by
          rw [div_pow, Real.sq_sqrt (by norm_num), le_div_iff₀ h2pos]
          have hnat : (3 : ℝ) * ((lambdaIdx lam i).card : ℝ) ≤
              (4 : ℝ) * ((lambdaIdx lam (i + 1)).card : ℝ) := by exact_mod_cast hbig
          linarith
        exact Real.le_sqrt_of_sq_le hdiv
      obtain ⟨γ'', θ'', hstep⟩ := lemma1_dual_of_ge_sqrt_three_div_two hw0_norm hw1_norm
        (hinner_norm.symm ▸ hr_ge) (hinner_norm.symm ▸ hr_lt1) hR_w1 hR_w0
      obtain ⟨θ', t', hflat⟩ := flatten_level_step hL_herm hAi hstep
      exact ⟨2, γ'' + γ, θ', t', by omega, fun h ↦ absurd h hsmall,
        fun h25 ↦ absurd (by omega) hsmall, fun _ ↦ rfl, hflat⟩
    · obtain ⟨p'', γ'', θ'', hp1, hstep⟩ := lemma1_dual_of_ne_inv_sqrt_two hw0_norm hw1_norm
        (hinner_norm.symm ▸ hr_pos) (hinner_norm.symm ▸ hr_ne) hR_w1 hR_w0
      obtain ⟨θ', t', hflat⟩ := flatten_level_step hL_herm hAi hstep
      exact ⟨p'', γ'' + γ, θ', t', hp1, fun h ↦ absurd h hsmall,
        fun h25 ↦ absurd (by omega) hsmall, fun h ↦ absurd h hbig, hflat⟩

/-- On a connected graph with integer Laplacian eigenvalues `lam`, the final spectral partition
level `Λ_{d_L}` has exact cardinality `1` (the simple zero eigenvalue). -/
private lemma card_lambdaIdx_spectralDepth_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ)) :
    (lambdaIdx lam (spectralDepth lam)).card = 1 := by
  let hL := G.isHermitian_lapMatrix ℝ
  obtain ⟨hcount, _, _⟩ := lemma2_i_simple_zero_eigenvalue hconn
  rw [lambdaIdx_spectralDepth_eq_filter_zero]
  rw [hL.roots_charpoly_eq_eigenvalues, Multiset.count_map] at hcount
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hcount
  have heq : (Multiset.filter (fun j : V ↦ (0 : ℝ) = hL.eigenvalues j) Finset.univ.val).card =
      (Finset.univ.filter fun j : V ↦ lam j = 0).card := by
    simp only [Finset.card_def, Finset.filter_val]
    refine congrArg Multiset.card (Multiset.filter_congr fun j _ ↦ ?_)
    simp [hlam j, eq_comm]
  omega

/-- **Unconditional last-level quarter-turn bypass**: when `i + 1 = spectralDepth lam` and
`2 * |Λ_{d_L}| = |Λ_{d_L - 1}|` (where the unnumbered Eq. at `main.tex:312` with
`t = π / gcd(Λ_{d_L - 1})` fails!), on a connected graph `|Λ_{d_L}| = 1`, so `\overline{Λ}_{d_L}`
is a singleton `{j_*}` with a single nonzero eigenvalue `λ_*`, and taking `t_last = π / (2 λ_*)`
and `θ'' = -π / 2` solves the final level in `p'' = 1` (`p' = 3p + 1`, `2p' + 1 = 3(2p + 1)`). -/
theorem lemma3_last_level_bypass {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (m : V) {i : ℕ} (hi_eq : i + 1 = spectralDepth lam)
    (hhalf : 2 * (lambdaIdx lam (i + 1)).card = (lambdaIdx lam i).card)
    {p : ℕ} {γ : ℝ} {θ t : Fin p → ℝ}
    (hAi : wVec lam (fun j ↦ realToComplexVec ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis j))
        (fun j ↦ ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis j).ofLp m) i =
      Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m θ t) (ket m)) :
    let hL := G.isHermitian_lapMatrix ℝ
    let η : V → EuclideanSpace ℂ V := fun j ↦ realToComplexVec (hL.eigenvectorBasis j)
    let α : V → ℝ := fun j ↦ (hL.eigenvectorBasis j).ofLp m
    ∃ (γ' : ℝ) (θ' t' : Fin (1 * (2 * p + 1) + p) → ℝ),
      wVec lam η α (i + 1) =
        Complex.exp (-Complex.I * (γ' : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m θ' t') (ket m) := by
  intro hL η α
  have : Nonempty V := hconn.nonempty
  obtain ⟨hnorm, horth, heig_real, _, _⟩ := lemma2_ii_real_eigenbasis G
  have heig : ∀ j, Matrix.toEuclideanLin (G.lapMatrix ℂ) (η j) = (lam j : ℂ) • η j := fun j ↦ by
    simpa [hlam j] using heig_real j
  obtain ⟨h0, hsum1, hw_pos, hwbar_pos⟩ := vt_spectral_basics hconn hvt hlam m
  have hcard_d : (lambdaIdx lam (i + 1)).card = 1 :=
    hi_eq ▸ card_lambdaIdx_spectralDepth_eq_one hconn hlam
  have hcard_bar : (lambdaBarIdx lam (i + 1)).card = 1 := by
    have hunion := lambdaIdx_union_lambdaBarIdx lam i
    have hdisj := disjoint_lambdaIdx_lambdaBarIdx lam i
    have hsum_c : (lambdaIdx lam i).card =
        (lambdaIdx lam (i + 1)).card + (lambdaBarIdx lam (i + 1)).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    omega
  obtain ⟨j_star, hj_eq⟩ := Finset.card_eq_one.mp hcard_bar
  have hj_ne0 : lam j_star ≠ 0 := by
    intro hzero
    have hmem : j_star ∈ lambdaBarIdx lam (i + 1) := by rw [hj_eq]; simp
    rw [lambdaBarIdx_succ, Finset.mem_filter] at hmem
    exact hmem.2 (hzero ▸ dvd_zero _)
  let t_last : ℝ := Real.pi / (2 * (lam j_star : ℝ))
  have hW_e1 : Matrix.toEuclideanLin (walkOp (G.lapMatrix ℂ) t_last) (wVec lam η α (i + 1)) =
      wVec lam η α (i + 1) := by
    rw [wVec_succ, subsetState_eq, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : lam j = 0 := lambdaIdx_spectralDepth_all_zero lam j (hi_eq ▸ hj)
    rw [map_smul, toEuclideanLin_walkOp_of_eigenvector (heig j), hj0, Int.cast_zero, mul_zero,
      Complex.exp_zero, one_smul]
  have hW_e2 : Matrix.toEuclideanLin (walkOp (G.lapMatrix ℂ) t_last) (wBarVec lam η α (i + 1)) =
      (-Complex.I) • wBarVec lam η α (i + 1) := by
    rw [wBarVec_eq, subsetState_eq, hj_eq, Finset.sum_singleton, map_smul, map_smul]
    rw [toEuclideanLin_walkOp_of_eigenvector (heig j_star)]
    have harg : -Complex.I * (t_last : ℂ) * (lam j_star : ℂ) =
        -((Real.pi : ℂ) / 2 * Complex.I) := by
      have hne : (lam j_star : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj_ne0
      simp only [t_last]; push_cast; field_simp
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    simp only [smul_smul]
    congr 1; ring
  have he1_norm : ‖wVec lam η α (i + 1)‖ = 1 := by
    rw [wVec_eq_subsetState lam η hsum1 (i + 1)]
    exact norm_subsetState hnorm horth (hw_pos (i + 1))
  have he2_norm : ‖wBarVec lam η α (i + 1)‖ = 1 := by
    rw [wBarVec_eq]
    exact norm_subsetState hnorm horth (hwbar_pos i (by omega))
  have horth_12 : ⟪wVec lam η α (i + 1), wBarVec lam η α (i + 1)⟫_ℂ = 0 := by
    rw [wVec_eq_subsetState lam η hsum1 (i + 1), wBarVec_eq]
    exact inner_subsetState_of_disjoint hnorm horth (disjoint_lambdaIdx_lambdaBarIdx lam i)
  have hw0_decomp : wVec lam η α i =
      ((Real.sqrt 2)⁻¹ : ℂ) • wVec lam η α (i + 1) +
      ((Real.sqrt 2)⁻¹ : ℂ) • wBarVec lam η α (i + 1) := by
    have hunion := lambdaIdx_union_lambdaBarIdx lam i
    have hdisj := disjoint_lambdaIdx_lambdaBarIdx lam i
    have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1 : subsetWeight α (lambdaIdx lam (i + 1)) / subsetWeight α (lambdaIdx lam i) = 2⁻¹ := by
      rw [vertexTransitive_subsetWeight_lambdaIdx hvt hlam m (i + 1),
        vertexTransitive_subsetWeight_lambdaIdx hvt hlam m i,
        div_div_div_cancel_right₀ hN_pos.ne', ← hhalf, hcard_d]
      norm_num
    have h2 : subsetWeight α (lambdaBarIdx lam (i + 1)) / subsetWeight α (lambdaIdx lam i) =
        2⁻¹ := by
      rw [vertexTransitive_subsetWeight_lambdaBarIdx hvt hlam m (i + 1),
        vertexTransitive_subsetWeight_lambdaIdx hvt hlam m i,
        div_div_div_cancel_right₀ hN_pos.ne', ← hhalf, hcard_bar, hcard_d]
      norm_num
    rw [wVec_eq_subsetState lam η hsum1 i, wVec_eq_subsetState lam η hsum1 (i + 1), wBarVec_eq]
    have hsub := subsetState_union_decomp η hdisj (hw_pos (i + 1)) (hwbar_pos i (by omega))
    rw [hunion, h1, h2, Real.sqrt_inv] at hsub
    simpa [Complex.ofReal_inv] using hsub
  have hlong := long_one_step_inv_sqrt_two he1_norm he2_norm horth_12 hw0_decomp hW_e1 hW_e2
  have hstep : wVec lam η α (i + 1) =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
        Matrix.toEuclideanLin
          (finProd fun _ : Fin 1 ↦ phaseOp (wVec lam η α i) (-(Real.pi / 2)) *
            walkOp (G.lapMatrix ℂ) t_last) (wVec lam η α i) := by
    rw [finProd_one]; exact hlong
  have hL_herm : (G.lapMatrix ℂ).IsHermitian := by
    rw [← lapMatrix_real_map_ofReal G]
    ext u v
    simp [Matrix.conjTranspose_apply, (G.isSymm_lapMatrix ℝ).apply u v]
  obtain ⟨θ', t', hflat⟩ := flatten_level_step hL_herm hAi hstep
  exact ⟨Real.pi / 4 + γ, θ', t', hflat⟩

/-- **Literal Lemma 3 impossibility at any `1/2` split (`main.tex:293-315`)**:
Whenever `i < d_L` and `2 * |Λ_{i+1}| = |Λ_i|`, no fixed-time dual schedule using the literal walk
time `t_i = π / gcd(Λ_i)` can prepare `|w_{i+1}⟩` from `|w_i⟩` for any `p, γ, θ`. -/
theorem lemma3_fixed_time_impossible_of_half_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (m : V) {i : ℕ} (hi : i < spectralDepth lam)
    (hhalf : 2 * (lambdaIdx lam (i + 1)).card = (lambdaIdx lam i).card) :
    let hL := G.isHermitian_lapMatrix ℝ
    let η : V → EuclideanSpace ℂ V := fun j ↦ realToComplexVec (hL.eigenvectorBasis j)
    let α : V → ℝ := fun j ↦ (hL.eigenvectorBasis j).ofLp m
    let t_i : ℝ := Real.pi / (setGcd ((lambdaIdx lam i).image lam) : ℝ)
    ∀ (p : ℕ) (γ : ℝ) (θ : Fin p → ℝ),
      wVec lam η α (i + 1) ≠
        Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin
            (finProd fun k : Fin p ↦ phaseOp (wVec lam η α i) (θ k) *
              walkOp (G.lapMatrix ℂ) t_i) (wVec lam η α i) := by
  intro hL η α t_i p γ θ heq
  obtain ⟨hnorm, horth, heig_real, _, _⟩ := lemma2_ii_real_eigenbasis G
  have heig : ∀ j, Matrix.toEuclideanLin (G.lapMatrix ℂ) (η j) = (lam j : ℂ) • η j := fun j ↦ by
    simpa [hlam j] using heig_real j
  obtain ⟨h0, hsum1, hw_pos, hwbar_pos⟩ := vt_spectral_basics hconn hvt hlam m
  have : Nonempty V := hconn.nonempty
  set w₀ := wVec lam η α i
  set w₁ := wVec lam η α (i + 1)
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [show w₀ = wVec lam η α i from rfl, wVec_eq_subsetState lam η hsum1 i]
    exact norm_subsetState hnorm horth (hw_pos i)
  have hw₁_norm : ‖w₁‖ = 1 := by
    rw [show w₁ = wVec lam η α (i + 1) from rfl, wVec_eq_subsetState lam η hsum1 (i + 1)]
    exact norm_subsetState hnorm horth (hw_pos (i + 1))
  have hR1 := (toEuclideanLin_walkOp_wVec_succ heig α i).1
  have hRef := toEuclideanLin_walkOp_wVec_reflect hnorm horth heig hsum1 i
    (hw_pos (i + 1)) (hwbar_pos i hi)
  set R := walkOp (G.lapMatrix ℂ) t_i
  have hR_eq_on_span : ∀ a b : ℂ,
      Matrix.toEuclideanLin R (a • w₀ + b • w₁) =
        -(Matrix.toEuclideanLin (phaseOp w₁ Real.pi) (a • w₀ + b • w₁)) := by
    intro a b
    have hw₁₁ : ⟪w₁, w₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw₁_norm]; norm_num
    rw [map_add, map_smul, map_smul, hRef, hR1, phaseOp_pi, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
      toEuclideanLin_rankOneOp, inner_add_right, inner_smul_right, inner_smul_right, hw₁₁,
      mul_one]
    ext v
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hspan_act : ∀ (q : ℕ) (θs : Fin q → ℝ) (a b : ℂ),
      ∃ a' b' : ℂ,
        Matrix.toEuclideanLin (finProd fun k ↦ phaseOp w₀ (θs k) * phaseOp w₁ Real.pi)
            (a • w₀ + b • w₁) = a' • w₀ + b' • w₁ ∧
        Matrix.toEuclideanLin (finProd fun k ↦ phaseOp w₀ (θs k) * R) (a • w₀ + b • w₁) =
          ((-1 : ℂ) ^ q) •
            Matrix.toEuclideanLin (finProd fun k ↦ phaseOp w₀ (θs k) * phaseOp w₁ Real.pi)
              (a • w₀ + b • w₁) := by
    intro q
    induction q with
    | zero =>
      intro θs a b
      exact ⟨a, b, by rw [finProd_zero, toEuclideanLin_one_apply], by simp [finProd_zero]⟩
    | succ q ih =>
      intro θs a b
      obtain ⟨a₁, b₁, hspan₁, hsign₁⟩ := ih (fun k ↦ θs k.succ) a b
      have hphase_span : ∀ c d : ℂ, ∃ c' d' : ℂ,
          Matrix.toEuclideanLin (phaseOp w₀ (θs 0)) (c • w₀ + d • w₁) = c' • w₀ + d' • w₁ := by
        intro c d
        rw [toEuclideanLin_phaseOp]
        refine ⟨c - (1 - Complex.exp (-Complex.I * (θs 0 : ℂ))) * ⟪w₀, c • w₀ + d • w₁⟫_ℂ, d, ?_⟩
        ext v
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hpi_span : ∃ c d : ℂ,
          Matrix.toEuclideanLin (phaseOp w₁ Real.pi) (a₁ • w₀ + b₁ • w₁) = c • w₀ + d • w₁ := by
        rw [toEuclideanLin_phaseOp]
        refine ⟨a₁, b₁ - (1 - Complex.exp (-Complex.I * (Real.pi : ℂ))) *
          ⟪w₁, a₁ • w₀ + b₁ • w₁⟫_ℂ, ?_⟩
        ext v
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      obtain ⟨c, d, hcd⟩ := hpi_span
      obtain ⟨c', d', hc'd'⟩ := hphase_span c d
      refine ⟨c', d', ?_, ?_⟩
      · rw [finProd_succ, toEuclideanLin_mul_apply, hspan₁, toEuclideanLin_mul_apply, hcd, hc'd']
      · rw [finProd_succ, finProd_succ, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
          hsign₁, map_smul, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hspan₁,
          hR_eq_on_span, smul_neg, map_neg, map_smul, pow_succ', mul_smul, neg_one_smul]
  obtain ⟨_, _, _, hsign⟩ := hspan_act p θ 1 0
  simp only [one_smul, zero_smul, add_zero] at hsign
  have hpi_prod : (finProd fun k : Fin p ↦ phaseOp w₀ (θ k) * phaseOp w₁ Real.pi) =
      (groverPhaseProd w₁ w₀ (fun k ↦ -θ k.rev))ᴴ := by
    rw [groverPhaseProd_conjTranspose]
    congr 1; funext k; simp
  rw [hpi_prod] at hsign
  have hw₁_eq : w₁ = Complex.exp (-Complex.I * ((γ + (p : ℝ) * Real.pi : ℝ) : ℂ)) •
      Matrix.toEuclideanLin ((groverPhaseProd w₁ w₀ (fun k ↦ -θ k.rev))ᴴ) w₀ := by
    conv_lhs => rw [heq, hsign]
    rw [smul_smul]
    congr 1
    have hneg1 : Complex.exp (-Complex.I * (((p : ℝ) * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ p := by
      rw [show -Complex.I * (((p : ℝ) * Real.pi : ℝ) : ℂ) =
          (p : ℕ) * (-Complex.I * (Real.pi : ℂ)) by push_cast; ring, Complex.exp_nat_mul]
      congr 1
      rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [show -Complex.I * ((γ + (p : ℝ) * Real.pi : ℝ) : ℂ) =
        -Complex.I * (γ : ℂ) + -Complex.I * (((p : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, hneg1]
  have hU := groverPhaseProd_unitary hw₁_norm hw₀_norm (fun k : Fin p ↦ -θ k.rev)
  have hback : w₀ = Complex.exp (-Complex.I * ((-(γ + (p : ℝ) * Real.pi) : ℝ) : ℂ)) •
      Matrix.toEuclideanLin (groverPhaseProd w₁ w₀ (fun k ↦ -θ k.rev)) w₁ := by
    have hmul := congrArg (Matrix.toEuclideanLin (groverPhaseProd w₁ w₀ (fun k ↦ -θ k.rev))) hw₁_eq
    rw [map_smul, ← toEuclideanLin_mul_apply, hU.1, toEuclideanLin_one_apply] at hmul
    have h1 := congrArg (Complex.exp (-Complex.I * ((-(γ + (p : ℝ) * Real.pi) : ℝ) : ℂ)) • ·) hmul
    rw [smul_smul, ← Complex.exp_add,
      show -Complex.I * ((-(γ + (p : ℝ) * Real.pi) : ℝ) : ℂ) +
        -Complex.I * ((γ + (p : ℝ) * Real.pi : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, one_smul] at h1
    exact h1.symm
  have hinner : ⟪w₀, w₁⟫_ℂ =
      (Real.sqrt (((lambdaIdx lam (i + 1)).card : ℝ) / ((lambdaIdx lam i).card : ℝ)) : ℂ) :=
    vertexTransitive_inner_wVec_succ hconn hvt hlam m i
  have hbad : ‖⟪w₀, w₁⟫_ℂ‖ = (Real.sqrt 2)⁻¹ := by
    have hcpos : (0 : ℝ) < ((lambdaIdx lam (i + 1)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 (i + 1)))
    have hratio : ((lambdaIdx lam (i + 1)).card : ℝ) / ((lambdaIdx lam i).card : ℝ) = 2⁻¹ := by
      rw [← hhalf, Nat.cast_mul, Nat.cast_ofNat, div_eq_iff (mul_ne_zero two_ne_zero hcpos.ne')]
      ring
    rw [hinner, hratio, Real.sqrt_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact lemma1_impossible_of_inner_eq_inv_sqrt_two hw₁_norm hw₀_norm hbad p
    (-(γ + (p : ℝ) * Real.pi)) (fun k ↦ -θ k.rev) hback

end Lemma3

/-! ### 3. Theorem 1 (`main.tex:240-355`) and Remark 1 (`main.tex:356-360`) -/

section Theorem1

/-- Transport a vertex-specific preparation `|s⟩ = e^{-iγ} altWalkProd L m₀ θ t |m₀⟩` to **every**
marked vertex `m : V` using vertex-transitivity, keeping `(p, γ, θ, t)` independent of `m`. -/
theorem transport_altWalkProd_of_vertexTransitive {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hvt : G.IsVertexTransitive)
    {m₀ : V} {p : ℕ} {γ : ℝ} {θ t : Fin p → ℝ}
    (h₀ : uniformState V = Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ t) (ket m₀)) :
    ∀ m : V,
      uniformState V = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m θ t) (ket m) := by
  intro m
  obtain ⟨φ, hφ⟩ := hvt m₀ m
  have hperm := congrArg (permVec φ.toEquiv) h₀
  have hsmul : permVec φ.toEquiv (Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ t) (ket m₀)) =
      Complex.exp (-Complex.I * (γ : ℂ)) • permVec φ.toEquiv
        (Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ t) (ket m₀)) := by
    ext u; simp [permVec_apply]
  have hφ' : φ.toEquiv m₀ = m := hφ
  rw [permVec_uniformState, hsmul, ← altWalkProd_lapMatrix_permVec φ, permVec_ket, hφ', hφ] at hperm
  exact hperm

/-- Adjust global phase when `|w_{d_L}⟩ = ± |s⟩` (`main.tex:342`). -/
private lemma uniformState_of_sgn_eq {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℂ} {m : V} {p : ℕ} {γ : ℝ} {θ t : Fin p → ℝ} {w : EuclideanSpace ℂ V}
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hw : w = (sgn : ℂ) • uniformState V)
    (hA : w = Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd L m θ t) (ket m)) :
    ∃ γ_final : ℝ,
      uniformState V = Complex.exp (-Complex.I * (γ_final : ℂ)) •
        Matrix.toEuclideanLin (altWalkProd L m θ t) (ket m) := by
  rcases hsgn with rfl | rfl
  · refine ⟨γ, ?_⟩
    simpa [hw] using hA
  · refine ⟨γ + Real.pi, ?_⟩
    rw [hw] at hA
    have hpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hsplit : Complex.exp (-Complex.I * ((γ + Real.pi : ℝ) : ℂ)) =
        (-1 : ℂ) * Complex.exp (-Complex.I * (γ : ℂ)) := by
      rw [← hpi, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit, mul_smul, ← hA, smul_smul]
    norm_num

/-- **Theorem 1 (`main.tex:240-243`) — General non-singular splits**:
On any connected vertex-transitive graph `G` with integer Laplacian eigenvalues `lam` whose
interior splits satisfy `2 * |Λ_{k+1}| ≠ |Λ_k|` for all `k < d_L - 1` (the final level `d_L - 1`
is handled unconditionally via the quarter-turn bypass), there exist marked-vertex-independent
parameters `(p, γ, θ, t)` preparing `|s⟩` from `|m⟩` (and via reversal, finding `|m⟩` from `|s⟩`
with probability `1`). -/
theorem theorem1_of_split_ne_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (hne_half : ∀ k, k + 1 < spectralDepth lam →
      2 * (lambdaIdx lam (k + 1)).card ≠ (lambdaIdx lam k).card) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      ∀ m : V,
        uniformState V = Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m θ t) (ket m) := by
  obtain ⟨m₀⟩ := hconn.nonempty
  let hL := G.isHermitian_lapMatrix ℝ
  let η : V → EuclideanSpace ℂ V := fun j ↦ realToComplexVec (hL.eigenvectorBasis j)
  let α : V → ℝ := fun j ↦ (hL.eigenvectorBasis j).ofLp m₀
  have hlevel : ∀ k ≤ spectralDepth lam,
      ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
        wVec lam η α k = Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ t) (ket m₀) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, 0, Fin.elim0, Fin.elim0, ?_⟩
      rw [altWalkProd_zero, toEuclideanLin_one_apply, wVec_zero]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      exact (ket_eq_sum_real_eigenbasis G m₀).symm
    | succ k ih =>
      intro hk
      obtain ⟨p, γ, θ, t, hAk⟩ := ih (Nat.le_of_succ_le hk)
      by_cases hsing : 2 * (lambdaIdx lam (k + 1)).card = (lambdaIdx lam k).card
      · have hlast : k + 1 = spectralDepth lam := by
          by_contra hne
          exact hne_half k (lt_of_le_of_ne hk hne) hsing
        obtain ⟨γ', θ', t', hAk1⟩ := lemma3_last_level_bypass hconn hvt hlam m₀ hlast hsing hAk
        exact ⟨1 * (2 * p + 1) + p, γ', θ', t', hAk1⟩
      · obtain ⟨p'', γ', θ', t', _, _, _, _, hAk1⟩ :=
          lemma3_of_ne_half hconn hvt hlam m₀ (Nat.lt_of_succ_le hk) hsing hAk
        exact ⟨p'' * (2 * p + 1) + p, γ', θ', t', hAk1⟩
  obtain ⟨p, γ, θ, t, hAd⟩ := hlevel (spectralDepth lam) le_rfl
  obtain ⟨sgn, hsgn, hw_eq⟩ := connected_wVec_spectralDepth_eq_uniformState hconn hlam m₀
  obtain ⟨γ_final, h₀⟩ := uniformState_of_sgn_eq hsgn hw_eq hAd
  exact ⟨p, γ_final, θ, t, transport_altWalkProd_of_vertexTransitive hvt h₀⟩

private lemma card_lambdaIdx_ratio_pos {V : Type*} [Fintype V] {lam : V → ℤ}
    (h0 : ∃ i, lam i = 0) (j : ℕ) :
    (0 : ℝ) < ((lambdaIdx lam j).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 j))

private lemma sqrt_lambdaIdx_ratio_le_one {V : Type*} [Fintype V] {lam : V → ℤ}
    (h0 : ∃ i, lam i = 0) (k : ℕ) :
    Real.sqrt (((lambdaIdx lam (k + 1)).card : ℝ) / ((lambdaIdx lam k).card : ℝ)) ≤ 1 := by
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  rw [one_pow]
  exact (div_le_one (card_lambdaIdx_ratio_pos h0 k)).mpr
    (Nat.cast_le.mpr (Finset.card_le_card (lambdaIdx_succ_subset lam k)))

private lemma telescoping_step_mul {N a b C : ℝ} (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (hC : 0 ≤ C) {k p p'' : ℕ}
    (hbound : ((2 * p + 1 : ℕ) : ℝ) ≤ C ^ k * Real.sqrt (N / a))
    (hfac : ((2 * p'' + 1 : ℕ) : ℝ) ≤ C / Real.sqrt (b / a)) :
    ((2 * (p'' * (2 * p + 1) + p) + 1 : ℕ) : ℝ) ≤ C ^ (k + 1) * Real.sqrt (N / b) := by
  have hratio_id :
      Real.sqrt (N / a) * (1 / Real.sqrt (b / a)) = Real.sqrt (N / b) := by
    rw [Real.sqrt_div hN.le, Real.sqrt_div hb.le, Real.sqrt_div hN.le]
    have hs0 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hs1 : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    field_simp
  have hmult : ((2 * (p'' * (2 * p + 1) + p) + 1 : ℕ) : ℝ) =
      ((2 * p'' + 1 : ℕ) : ℝ) * ((2 * p + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hmult]
  calc ((2 * p'' + 1 : ℕ) : ℝ) * ((2 * p + 1 : ℕ) : ℝ)
      ≤ (C / Real.sqrt (b / a)) * (C ^ k * Real.sqrt (N / a)) :=
        mul_le_mul hfac hbound (by positivity) (by positivity)
    _ = C ^ (k + 1) * (Real.sqrt (N / a) * (1 / Real.sqrt (b / a))) := by
        rw [pow_succ]; ring
    _ = C ^ (k + 1) * Real.sqrt (N / b) := by rw [hratio_id]

private lemma theorem1_telescoping_core {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (C : ℝ) (hC : 0 ≤ C) (m₀ : V)
    (hstep : ∀ k < spectralDepth lam, ∀ {p : ℕ} {γ : ℝ} {θ t : Fin p → ℝ},
      let hL := G.isHermitian_lapMatrix ℝ
      wVec lam (fun j ↦ realToComplexVec (hL.eigenvectorBasis j))
        (fun j ↦ (hL.eigenvectorBasis j).ofLp m₀) k =
        Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ t) (ket m₀) →
      ∃ (p'' : ℕ) (γ' : ℝ) (θ' t' : Fin (p'' * (2 * p + 1) + p) → ℝ),
        ((2 * p'' + 1 : ℕ) : ℝ) ≤
          C / Real.sqrt (((lambdaIdx lam (k + 1)).card : ℝ) / ((lambdaIdx lam k).card : ℝ)) ∧
        wVec lam (fun j ↦ realToComplexVec (hL.eigenvectorBasis j))
          (fun j ↦ (hL.eigenvectorBasis j).ofLp m₀) (k + 1) =
          Complex.exp (-Complex.I * (γ' : ℂ)) •
            Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ' t') (ket m₀)) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      ((2 * p + 1 : ℕ) : ℝ) ≤ C ^ (spectralDepth lam) * Real.sqrt (Fintype.card V : ℝ) ∧
      ∀ m : V,
        uniformState V = Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m θ t) (ket m) := by
  have : Nonempty V := hconn.nonempty
  let hL := G.isHermitian_lapMatrix ℝ
  let η : V → EuclideanSpace ℂ V := fun j ↦ realToComplexVec (hL.eigenvectorBasis j)
  let α : V → ℝ := fun j ↦ (hL.eigenvectorBasis j).ofLp m₀
  obtain ⟨h0, _, _, _⟩ := vt_spectral_basics hconn hvt hlam m₀
  have hlevel : ∀ k ≤ spectralDepth lam,
      ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
        ((2 * p + 1 : ℕ) : ℝ) ≤
          C ^ k * Real.sqrt ((Fintype.card V : ℝ) / ((lambdaIdx lam k).card : ℝ)) ∧
        wVec lam η α k = Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ t) (ket m₀) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, 0, Fin.elim0, Fin.elim0, ?_, ?_⟩
      · simp [lambdaIdx_zero]
      · rw [altWalkProd_zero, toEuclideanLin_one_apply, wVec_zero]
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
        exact (ket_eq_sum_real_eigenbasis G m₀).symm
    | succ k ih =>
      intro hk
      obtain ⟨p, γ, θ, t, hbound, hAk⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨p'', γ', θ', t', hfac, hAk1⟩ := hstep k (Nat.lt_of_succ_le hk) hAk
      refine ⟨p'' * (2 * p + 1) + p, γ', θ', t', ?_, hAk1⟩
      exact telescoping_step_mul (Nat.cast_pos.mpr Fintype.card_pos)
        (card_lambdaIdx_ratio_pos h0 k) (card_lambdaIdx_ratio_pos h0 (k + 1)) hC hbound hfac
  obtain ⟨p, γ, θ, t, hbound, hAd⟩ := hlevel (spectralDepth lam) le_rfl
  rw [card_lambdaIdx_spectralDepth_eq_one hconn hlam, Nat.cast_one, div_one] at hbound
  obtain ⟨sgn, hsgn, hw_eq⟩ := connected_wVec_spectralDepth_eq_uniformState hconn hlam m₀
  obtain ⟨γ_final, h₀⟩ := uniformState_of_sgn_eq hsgn hw_eq hAd
  exact ⟨p, γ_final, θ, t, hbound, transport_altWalkProd_of_vertexTransitive hvt h₀⟩

/-- **Theorem 1 (`main.tex:240-243`) — Quantitative bound for separated splits**:
If every interior level `k < d_L - 1` has split ratio outside `(1/4, 3/4)` (i.e.
`4 |Λ_{k+1}| ≤ |Λ_k| ∨ 3 |Λ_k| ≤ 4 |Λ_{k+1}|`), and the final level `d_L - 1` satisfies either the
same condition or the `1/2` quarter-turn bypass, then there exist marked-vertex-independent
parameters `(p, γ, θ, t)` with `(p : ℝ) ≤ (5 ^ d_L / 2) * √N` preparing `|s⟩` from `|m⟩` (and via
time reversal, finding `|m⟩` from `|s⟩` with probability `1`). -/
theorem theorem1_of_separated_splits {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (hsep : ∀ k < spectralDepth lam,
      4 * (lambdaIdx lam (k + 1)).card ≤ (lambdaIdx lam k).card ∨
      3 * (lambdaIdx lam k).card ≤ 4 * (lambdaIdx lam (k + 1)).card ∨
      (k + 1 = spectralDepth lam ∧ 2 * (lambdaIdx lam (k + 1)).card = (lambdaIdx lam k).card)) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ ((5 : ℝ) ^ (spectralDepth lam) / 2) * Real.sqrt (Fintype.card V : ℝ) ∧
      ∀ m : V,
        uniformState V = Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m θ t) (ket m) := by
  obtain ⟨m₀⟩ := hconn.nonempty
  obtain ⟨h0, _, _, _⟩ := vt_spectral_basics hconn hvt hlam m₀
  have hhr_pos : ∀ k, 0 < Real.sqrt (((lambdaIdx lam (k + 1)).card : ℝ) /
      ((lambdaIdx lam k).card : ℝ)) := fun k ↦
    Real.sqrt_pos.mpr
      (div_pos (card_lambdaIdx_ratio_pos h0 (k + 1)) (card_lambdaIdx_ratio_pos h0 k))
  obtain ⟨p, γ, θ, t, hbound, hprep⟩ := theorem1_telescoping_core hconn hvt hlam 5 (by norm_num) m₀
    (fun k hk {p γ θ t} hAk ↦ by
      rcases hsep k hk with h4 | h34 | ⟨hlast, hhalf⟩
      · have hne : 2 * (lambdaIdx lam (k + 1)).card ≠ (lambdaIdx lam k).card := by
          have : 0 < (lambdaIdx lam (k + 1)).card :=
            Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 (k + 1))
          omega
        obtain ⟨p'', γ', θ', t', _, h52, _, _, hAk1⟩ :=
          lemma3_of_ne_half hconn hvt hlam m₀ hk hne hAk
        refine ⟨p'', γ', θ', t', ?_, hAk1⟩
        calc ((2 * p'' + 1 : ℕ) : ℝ)
            ≤ 5 / (2 * Real.sqrt (((lambdaIdx lam (k + 1)).card : ℝ) /
                ((lambdaIdx lam k).card : ℝ))) := h52 h4
          _ ≤ 5 / Real.sqrt (((lambdaIdx lam (k + 1)).card : ℝ) /
                ((lambdaIdx lam k).card : ℝ)) := by
              rw [div_le_div_iff₀ (mul_pos two_pos (hhr_pos k)) (hhr_pos k)]
              linarith [hhr_pos k]
      · have hne : 2 * (lambdaIdx lam (k + 1)).card ≠ (lambdaIdx lam k).card := by
          have : 0 < (lambdaIdx lam (k + 1)).card :=
            Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 (k + 1))
          omega
        obtain ⟨p'', γ', θ', t', _, _, _, hp2, hAk1⟩ :=
          lemma3_of_ne_half hconn hvt hlam m₀ hk hne hAk
        refine ⟨p'', γ', θ', t', ?_, hAk1⟩
        rw [hp2 h34, le_div_iff₀ (hhr_pos k)]
        have hle1 := sqrt_lambdaIdx_ratio_le_one h0 k
        rw [show ((2 * 2 + 1 : ℕ) : ℝ) = 5 by norm_num]
        linarith
      · obtain ⟨γ', θ', t', hAk1⟩ := lemma3_last_level_bypass hconn hvt hlam m₀ hlast hhalf hAk
        refine ⟨1, γ', θ', t', ?_, hAk1⟩
        rw [le_div_iff₀ (hhr_pos k)]
        have hle1 := sqrt_lambdaIdx_ratio_le_one h0 k
        rw [show ((2 * 1 + 1 : ℕ) : ℝ) = 3 by norm_num]
        linarith)
  refine ⟨p, γ, θ, t, ?_, hprep⟩
  have hcast : ((2 * p + 1 : ℕ) : ℝ) = 2 * (p : ℝ) + 1 := by push_cast; ring
  linarith

/-- **Time-reversed search form of Theorem 1 (`main.tex:251, 374`)**: under the separated-split
condition, there exist marked-vertex-independent parameters `(p, γ, θ, t)` with
`p ≤ (5 ^ d_L / 2) * √N` such that `altSearchProd` deterministically finds every marked vertex `m`
from `|s⟩` with measurement probability `1`. -/
theorem theorem1_search_of_separated_splits {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (hsep : ∀ k < spectralDepth lam,
      4 * (lambdaIdx lam (k + 1)).card ≤ (lambdaIdx lam k).card ∨
      3 * (lambdaIdx lam k).card ≤ 4 * (lambdaIdx lam (k + 1)).card ∨
      (k + 1 = spectralDepth lam ∧ 2 * (lambdaIdx lam (k + 1)).card = (lambdaIdx lam k).card)) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ ((5 : ℝ) ^ (spectralDepth lam) / 2) * Real.sqrt (Fintype.card V : ℝ) ∧
      ∀ m : V,
        let ψ := Matrix.toEuclideanLin (altSearchProd (G.lapMatrix ℂ) m θ t) (uniformState V)
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  obtain ⟨p, γ, θ, t, hp, hprep⟩ := theorem1_of_separated_splits hconn hvt hlam hsep
  have hL_herm : (G.lapMatrix ℂ).IsHermitian := by
    rw [← lapMatrix_real_map_ofReal G]
    ext u v
    simp [Matrix.conjTranspose_apply, (G.isSymm_lapMatrix ℝ).apply u v]
  refine ⟨p, -γ, fun k ↦ -θ k.rev, fun k ↦ -t k.rev, hp, fun m ↦ ?_⟩
  have hrev := altSearchProd_of_altWalkProd hL_herm (hprep m)
  exact ⟨hrev, measureProb_singleton_eq_one_of_phase hrev⟩

/-- **Time-reversed search form of Theorem 1 for bounded-away-from-`1/2` splits**:
if `δ > 0` and every level `k < d_L` satisfies either `δ ≤ ||Λ_{k+1}|/|Λ_k| - 1/2|` or the final
quarter-turn bypass (`k + 1 = d_L` and `2 |Λ_{k+1}| = |Λ_k|`), then there exist
marked-vertex-independent parameters `(p, γ, θ, t)` with
`p ≤ ((π / (3 δ) + 5) ^ d_L / 2) * √N` such that `altSearchProd` deterministically finds `m` from
`|s⟩` with probability `1`. -/
theorem theorem1_search_of_bounded_away_from_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    {δ : ℝ} (hδ : 0 < δ)
    (haway : ∀ k < spectralDepth lam,
      δ ≤ |(((lambdaIdx lam (k + 1)).card : ℝ) / ((lambdaIdx lam k).card : ℝ)) - 1 / 2| ∨
      (k + 1 = spectralDepth lam ∧ 2 * (lambdaIdx lam (k + 1)).card = (lambdaIdx lam k).card)) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ (((Real.pi / (3 * δ) + 5) ^ (spectralDepth lam)) / 2) *
        Real.sqrt (Fintype.card V : ℝ) ∧
      ∀ m : V,
        let ψ := Matrix.toEuclideanLin (altSearchProd (G.lapMatrix ℂ) m θ t) (uniformState V)
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  obtain ⟨m₀⟩ := hconn.nonempty
  have : Nonempty V := hconn.nonempty
  let hL := G.isHermitian_lapMatrix ℝ
  let η : V → EuclideanSpace ℂ V := fun j ↦ realToComplexVec (hL.eigenvectorBasis j)
  let α : V → ℝ := fun j ↦ (hL.eigenvectorBasis j).ofLp m₀
  obtain ⟨h0, hsum1, hw_pos, hwbar_pos⟩ := vt_spectral_basics hconn hvt hlam m₀
  obtain ⟨hnorm, horth, heig_real, _, _⟩ := lemma2_ii_real_eigenbasis G
  have heig : ∀ j, Matrix.toEuclideanLin (G.lapMatrix ℂ) (η j) = (lam j : ℂ) • η j := fun j ↦ by
    simpa [hlam j] using heig_real j
  have hL_herm : (G.lapMatrix ℂ).IsHermitian := by
    rw [← lapMatrix_real_map_ofReal G]
    ext u v
    simp [Matrix.conjTranspose_apply, (G.isSymm_lapMatrix ℝ).apply u v]
  let C : ℝ := Real.pi / (3 * δ) + 5
  have hC_ge : 5 < C := by
    have : 0 < Real.pi / (3 * δ) := by positivity
    linarith
  obtain ⟨p, γ, θ, t, hbound, hprep⟩ :=
    theorem1_telescoping_core hconn hvt hlam C (by positivity) m₀
    (fun k hk {p γ θ t} hAk ↦ by
      rcases haway k hk with hdelta | ⟨hlast, hhalf⟩
      · have he1_norm : ‖wVec lam η α (k + 1)‖ = 1 := by
          rw [wVec_eq_subsetState lam η hsum1 (k + 1)]
          exact norm_subsetState hnorm horth (hw_pos (k + 1))
        have he0_norm : ‖wVec lam η α k‖ = 1 := by
          rw [wVec_eq_subsetState lam η hsum1 k]
          exact norm_subsetState hnorm horth (hw_pos k)
        set r : ℝ := Real.sqrt (((lambdaIdx lam (k + 1)).card : ℝ) / ((lambdaIdx lam k).card : ℝ))
        have hr_pos : 0 < r :=
          Real.sqrt_pos.mpr
            (div_pos (card_lambdaIdx_ratio_pos h0 (k + 1)) (card_lambdaIdx_ratio_pos h0 k))
        have hinner : ⟪wVec lam η α k, wVec lam η α (k + 1)⟫_ℂ = (r : ℂ) :=
          vertexTransitive_inner_wVec_succ hconn hvt hlam m₀ k
        have hnorm_inner : ‖⟪wVec lam η α k, wVec lam η α (k + 1)⟫_ℂ‖ = r := by
          rw [hinner, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        have haway' : δ ≤ |‖⟪wVec lam η α k, wVec lam η α (k + 1)⟫_ℂ‖ ^ 2 - 1 / 2| := by
          rw [hnorm_inner, Real.sq_sqrt (div_nonneg (card_lambdaIdx_ratio_pos h0 (k + 1)).le
            (card_lambdaIdx_ratio_pos h0 k).le)]
          exact hdelta
        have hR := toEuclideanLin_walkOp_wVec_succ heig α k
        have hRef := toEuclideanLin_walkOp_wVec_reflect hnorm horth heig hsum1 k
          (hw_pos (k + 1)) (hwbar_pos k hk)
        obtain ⟨p'', γ'', θ'', _, hbd, hstep⟩ := lemma1_dual_of_bounded_away_from_inv_sqrt_two
          he0_norm he1_norm (hnorm_inner ▸ hr_pos) hδ haway' hR.1 hRef
        obtain ⟨θ', t', hflat⟩ := flatten_level_step hL_herm hAk hstep
        refine ⟨p'', γ'' + γ, θ', t', ?_, hflat⟩
        simpa [hnorm_inner, C] using hbd
      · obtain ⟨γ', θ', t', hAk1⟩ := lemma3_last_level_bypass hconn hvt hlam m₀ hlast hhalf hAk
        refine ⟨1, γ', θ', t', ?_, hAk1⟩
        have hr_pos : 0 < Real.sqrt (((lambdaIdx lam (k + 1)).card : ℝ) /
            ((lambdaIdx lam k).card : ℝ)) :=
          Real.sqrt_pos.mpr
            (div_pos (card_lambdaIdx_ratio_pos h0 (k + 1)) (card_lambdaIdx_ratio_pos h0 k))
        have hle1 := sqrt_lambdaIdx_ratio_le_one h0 k
        rw [le_div_iff₀ hr_pos]
        have h3 : ((2 * 1 + 1 : ℕ) : ℝ) = 3 := by norm_num
        rw [h3]
        nlinarith)
  have hp_bd : (p : ℝ) ≤ (C ^ (spectralDepth lam) / 2) * Real.sqrt (Fintype.card V : ℝ) := by
    have hcast : ((2 * p + 1 : ℕ) : ℝ) = 2 * (p : ℝ) + 1 := by push_cast; ring
    linarith
  refine ⟨p, -γ, fun k ↦ -θ k.rev, fun k ↦ -t k.rev, hp_bd, fun m ↦ ?_⟩
  have hrev := altSearchProd_of_altWalkProd hL_herm (hprep m)
  exact ⟨hrev, measureProb_singleton_eq_one_of_phase hrev⟩

/-- **Theorem 1 (`main.tex:240-243, 345-353`) — Literal constant-1 bound
`p ≤ 2^{d_L - 1} √N`**: whenever every split satisfies `25 * |Λ_{k+1}| ≤ |Λ_k|`, the paper's exact
unnumbered telescoping bound (`main.tex:345-353`) `2p + 1 ≤ 2^{d_L} √N` (hence
`p ≤ 2^{d_L - 1} √N` for `d_L ≥ 1`) holds with constant `1`. -/
theorem theorem1_literal_bound_of_small_splits {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (hd : 1 ≤ spectralDepth lam)
    (hsmall : ∀ k < spectralDepth lam,
      25 * (lambdaIdx lam (k + 1)).card ≤ (lambdaIdx lam k).card) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ (2 : ℝ) ^ (spectralDepth lam - 1) * Real.sqrt (Fintype.card V : ℝ) ∧
      ∀ m : V,
        uniformState V = Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m θ t) (ket m) := by
  obtain ⟨m₀⟩ := hconn.nonempty
  obtain ⟨h0, _, _, _⟩ := vt_spectral_basics hconn hvt hlam m₀
  obtain ⟨p, γ, θ, t, hbound, hprep⟩ := theorem1_telescoping_core hconn hvt hlam 2 (by norm_num) m₀
    (fun k hk {p γ θ t} hAk ↦ by
      have h25 := hsmall k hk
      have hne : 2 * (lambdaIdx lam (k + 1)).card ≠ (lambdaIdx lam k).card := by
        have : 0 < (lambdaIdx lam (k + 1)).card :=
          Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0 (k + 1))
        omega
      obtain ⟨p'', γ', θ', t', _, _, h2, _, hAk1⟩ :=
        lemma3_of_ne_half hconn hvt hlam m₀ hk hne hAk
      exact ⟨p'', γ', θ', t', h2 h25, hAk1⟩)
  refine ⟨p, γ, θ, t, ?_, hprep⟩
  have hpow : (2 : ℝ) ^ (spectralDepth lam) = 2 * (2 : ℝ) ^ (spectralDepth lam - 1) := by
    have hsplit : spectralDepth lam = (spectralDepth lam - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ]
    ring
  have hcast : ((2 * p + 1 : ℕ) : ℝ) = 2 * (p : ℝ) + 1 := by push_cast; ring
  rw [hpow, hcast] at hbound
  linarith

/-- **Remark 1 (`main.tex:356-360`)**: For any finite family of rational eigenvalues
`lam_q : ι → ℚ`, there exists a positive integer `q : ℕ` (`0 < q`) clearing all denominators
(`∀ i, ∃ z : ℤ, (q : ℚ) * lam_q i = z`), and rescaling any Hamiltonian `H` by `q` corresponds
exactly to rescaling walk times `t_k ↦ q * t_k` inside `altWalkProd`. -/
theorem remark1_rational_eigenvalues {ι V : Type*} [Finite ι] [Fintype V] [DecidableEq V]
    (lam_q : ι → ℚ) :
    ∃ (q : ℕ) (lam : ι → ℤ),
      0 < q ∧
      (∀ i, ((q : ℚ) * lam_q i) = (lam i : ℚ)) ∧
      ∀ (H : Matrix V V ℂ) (m : V) {p : ℕ} (θ t : Fin p → ℝ),
        altWalkProd ((q : ℂ) • H) m θ t = altWalkProd H m θ (fun k ↦ (q : ℝ) * t k) := by
  have : Fintype ι := Fintype.ofFinite ι
  let q : ℕ := Finset.univ.lcm (fun i : ι ↦ (lam_q i).den)
  have hq_pos : 0 < q := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have h1 : ∀ i ∈ (Finset.univ : Finset ι), (lam_q i).den ≠ 0 := fun i _ ↦ (lam_q i).den_nz
    have hne := Finset.lcm_ne_zero_iff.mpr h1
    exact hne h0
  have hdvd : ∀ i : ι, (lam_q i).den ∣ q := fun i ↦ Finset.dvd_lcm (Finset.mem_univ i)
  let lam : ι → ℤ := fun i ↦ (lam_q i).num * ((q / (lam_q i).den : ℕ) : ℤ)
  refine ⟨q, lam, hq_pos, fun i ↦ ?_, fun H m p θ t ↦ ?_⟩
  · have hq_eq : (q : ℚ) = ((lam_q i).den : ℚ) * ((q / (lam_q i).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hdvd i)).symm
    have hden_ne : ((lam_q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lam_q i).den_nz
    simp only [lam, Int.cast_mul, Int.cast_natCast]
    conv_lhs => rw [hq_eq]; arg 2; rw [← Rat.num_div_den (lam_q i)]
    field_simp
  · induction p with
    | zero => rw [altWalkProd_zero, altWalkProd_zero]
    | succ p ih =>
      rw [altWalkProd_succ, altWalkProd_succ, ih]
      have hq_cast : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
      rw [hq_cast, walkOp_smul_real]

end Theorem1

/-! ### 4. Direct Solutions (`K_2`) and Joint Non-Vacuity Witnesses (`K_5`, `K_25`) -/

section ConcreteWitnesses

/-- The complete graph `⊤ : SimpleGraph (Fin n)` is connected for every `n ≥ 1`. -/
theorem connected_completeGraph {n : ℕ} (hn : 0 < n) : (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable huv

/-- The complete graph `⊤ : SimpleGraph (Fin n)` is vertex-transitive. -/
theorem isVertexTransitive_completeGraph (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  exact ⟨{ toEquiv := Equiv.swap u v, map_rel_iff' := by intro a b; simp }, by simp⟩

/-- Laplacian matrix of `⊤ : SimpleGraph (Fin n)` equals `n • I - J`, so its eigenvalues are `0`
(multiplicity `1`) and `n` (multiplicity `n - 1`). -/
theorem lapMatrix_completeGraph_eigenvalues {n : ℕ} (hn : 0 < n) :
    ∃ lam : Fin n → ℤ,
      (∀ i, ((⊤ : SimpleGraph (Fin n)).isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ)) ∧
      (∀ i, lam i = 0 ∨ lam i = (n : ℤ)) ∧
      (Finset.univ.filter fun i : Fin n ↦ lam i = 0).card = 1 ∧
      (Finset.univ.filter fun i : Fin n ↦ lam i = (n : ℤ)).card = n - 1 := by
  let G : SimpleGraph (Fin n) := ⊤
  let hL := G.isHermitian_lapMatrix ℝ
  have hchar : ∀ i : Fin n, hL.eigenvalues i = 0 ∨ hL.eigenvalues i = (n : ℝ) := by
    intro i
    let v := hL.eigenvectorBasis i
    have hv := hL.mulVec_eigenvectorBasis i
    have hmul : ∀ u : Fin n, (G.lapMatrix ℝ *ᵥ v.ofLp) u =
        (n : ℝ) * v.ofLp u - ∑ w : Fin n, v.ofLp w := by
      intro u
      change ((SimpleGraph.lapMatrix ℝ (⊤ : SimpleGraph (Fin n))) *ᵥ v.ofLp) u = _
      rw [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_mulVec, Pi.sub_apply,
        Matrix.mulVec_diagonal]
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj]
      have hdeg : (⊤ : SimpleGraph (Fin n)).degree u = n - 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hne : (⊤ : SimpleGraph (Fin n)).neighborFinset u = Finset.univ.erase u := by
          ext w; simp [ne_comm]
        rw [hne, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      have hsum_adj : ∑ w : Fin n, (if u ≠ w then (1 : ℝ) else 0) * v.ofLp w =
          (∑ w : Fin n, v.ofLp w) - v.ofLp u := by
        have hite : ∀ w : Fin n, (if u ≠ w then (1 : ℝ) else 0) * v.ofLp w =
            v.ofLp w - if w = u then v.ofLp w else 0 := fun w ↦ by
          by_cases hw : w = u
          · subst hw; simp
          · simp [hw, Ne.symm hw]
        simp_rw [hite]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      rw [hdeg, Nat.cast_sub hn, Nat.cast_one, hsum_adj]
      ring
    set S : ℝ := ∑ w : Fin n, v.ofLp w
    by_cases hS : S = 0
    · right
      have hv_ne : ∃ u : Fin n, v.ofLp u ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : v = 0 := by ext u; exact hall u
        have h1 : ‖v‖ = 1 := hL.eigenvectorBasis.orthonormal.1 i
        rw [h0, norm_zero] at h1; norm_num at h1
      obtain ⟨u, hu⟩ := hv_ne
      have hu_eq := congrFun hv u
      rw [hmul u, hS, sub_zero] at hu_eq
      simp only [Pi.smul_apply, smul_eq_mul] at hu_eq
      exact mul_right_cancel₀ hu hu_eq.symm
    · left
      have hsum_eq : (∑ u : Fin n, (G.lapMatrix ℝ *ᵥ v.ofLp) u) =
          hL.eigenvalues i * S := by
        calc ∑ u : Fin n, (G.lapMatrix ℝ *ᵥ v.ofLp) u
            = ∑ u : Fin n, hL.eigenvalues i * v.ofLp u :=
              Finset.sum_congr rfl fun u _ ↦ congrFun hv u
          _ = hL.eigenvalues i * S := (Finset.mul_sum Finset.univ _ _).symm
      have hzero : ∑ u : Fin n, (G.lapMatrix ℝ *ᵥ v.ofLp) u = 0 := by
        simp_rw [hmul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hzero] at hsum_eq
      exact (mul_eq_zero.mp hsum_eq.symm).resolve_right hS
  classical
  let lam : Fin n → ℤ := fun i ↦ if hL.eigenvalues i = 0 then 0 else (n : ℤ)
  have hlam_eq : ∀ i, hL.eigenvalues i = (lam i : ℝ) := fun i ↦ by
    rcases hchar i with h0 | hn'
    · simp [lam, h0]
    · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp [lam, hn', hne]
  have hlam_mem : ∀ i, lam i = 0 ∨ lam i = (n : ℤ) := fun i ↦ by
    by_cases h : hL.eigenvalues i = 0 <;> simp [lam, h]
  obtain ⟨hcount, _, _⟩ := lemma2_i_simple_zero_eigenvalue (connected_completeGraph hn)
  have hcard0 : (Finset.univ.filter fun i : Fin n ↦ lam i = 0).card = 1 := by
    rw [hL.roots_charpoly_eq_eigenvalues, Multiset.count_map] at hcount
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hcount
    have heq : (Multiset.filter (fun j : Fin n ↦ (0 : ℝ) = hL.eigenvalues j) Finset.univ.val).card =
        (Finset.univ.filter fun j : Fin n ↦ lam j = 0).card := by
      simp only [Finset.card_def, Finset.filter_val]
      refine congrArg Multiset.card (Multiset.filter_congr fun j _ ↦ ?_)
      rw [hlam_eq j, eq_comm, Int.cast_eq_zero]
    omega
  have hcardn : (Finset.univ.filter fun i : Fin n ↦ lam i = (n : ℤ)).card = n - 1 := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ lam i = 0)
        (Finset.univ.filter fun i : Fin n ↦ lam i = (n : ℤ)) :=
      Finset.disjoint_filter.mpr fun i _ h0 hn' ↦ by
        have : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
        exact this (hn'.symm.trans h0)
    have hunion : (Finset.univ.filter fun i : Fin n ↦ lam i = 0) ∪
        (Finset.univ.filter fun i : Fin n ↦ lam i = (n : ℤ)) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hlam_mem i
    have hsum := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hcard0] at hsum
    omega
  exact ⟨lam, hlam_eq, hlam_mem, hcard0, hcardn⟩

/-- **Direct deterministic solution on `K_2`** (`p = 1`): although `K_2` has `|Λ_1| / |Λ_0| = 1/2`
so the paper's fixed `t = π / gcd(Λ_0) = π / 2` step fails, `theorem1_of_split_ne_half` (via the
quarter-turn bypass at `t = π / 4, θ = -π / 2`) deterministically solves `K_2` for every marked
vertex `m : Fin 2`. -/
theorem completeGraph_two_deterministic_search :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ (5 / 2 : ℝ) * Real.sqrt 2 ∧
      ∀ m : Fin 2,
        uniformState (Fin 2) = Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℂ) m θ t)
            (ket m) := by
  obtain ⟨lam, hlam, hmem, hcard0, hcard2⟩ :=
    lapMatrix_completeGraph_eigenvalues (n := 2) (by omega)
  simp only [Nat.cast_ofNat] at hcard2
  have hd : spectralDepth lam = 1 := by
    rw [spectralDepth_eq_iff]
    refine ⟨fun i hi ↦ ?_, fun k hk ↦ ?_⟩
    · rw [lambdaIdx_succ, lambdaIdx_zero, Finset.mem_filter] at hi
      have hg : setGcd (Finset.univ.image lam) = 2 := by
        have himg : Finset.univ.image lam = {0, 2} := by
          ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨j, rfl⟩; exact hmem j
          · rintro (rfl | rfl)
            · obtain ⟨j, hj⟩ := Finset.card_pos.mp
                (by omega : 0 < (Finset.univ.filter fun i ↦ lam i = 0).card)
              exact ⟨j, (Finset.mem_filter.mp hj).2⟩
            · obtain ⟨j, hj⟩ := Finset.card_pos.mp
                (by omega : 0 < (Finset.univ.filter fun i ↦ lam i = 2).card)
              exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        rw [himg, setGcd_eq]; decide
      rw [hg] at hi
      rcases hmem i with h0 | h2
      · exact h0
      · rw [h2] at hi; norm_num at hi
    · have hk0 : k = 0 := by omega
      subst hk0
      obtain ⟨j, hj⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter fun i ↦ lam i = 2).card)
      exact ⟨j, by rw [lambdaIdx_zero]; exact Finset.mem_univ j, by
        have h2 := (Finset.mem_filter.mp hj).2; omega⟩
  obtain ⟨p, γ, θ, t, hp, hprep⟩ := theorem1_of_separated_splits
    (connected_completeGraph (n := 2) (by omega)) (isVertexTransitive_completeGraph 2) hlam
    (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      right; right
      refine ⟨hd.symm, ?_⟩
      rw [Nat.zero_add, ← hd, lambdaIdx_spectralDepth_eq_filter_zero, hcard0, lambdaIdx_zero,
        Finset.card_univ, Fintype.card_fin])
  rw [hd, pow_one, Fintype.card_fin] at hp
  exact ⟨p, γ, θ, t, by simpa using hp, hprep⟩

/-- **Non-vacuity witness for `theorem1_of_separated_splits` on `K_5`**:
`K_5` is connected, vertex-transitive, has integer Laplacian eigenvalues `{0, 5, 5, 5, 5}`, depth
`d_L = 1`, and split `|Λ_1| / |Λ_0| = 1 / 5 ≤ 1 / 4`, satisfying all hypotheses of
`theorem1_of_separated_splits` unconditionally. -/
theorem completeGraph_five_nonvacuity_witness :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ (5 / 2 : ℝ) * Real.sqrt 5 ∧
      ∀ m : Fin 5,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((⊤ : SimpleGraph (Fin 5)).lapMatrix ℂ) m θ t) (uniformState (Fin 5))
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  obtain ⟨lam, hlam, hmem, hcard0, hcard5⟩ :=
    lapMatrix_completeGraph_eigenvalues (n := 5) (by omega)
  simp only [Nat.cast_ofNat] at hcard5
  have hd : spectralDepth lam = 1 := by
    rw [spectralDepth_eq_iff]
    refine ⟨fun i hi ↦ ?_, fun k hk ↦ ?_⟩
    · rw [lambdaIdx_succ, lambdaIdx_zero, Finset.mem_filter] at hi
      have hg : setGcd (Finset.univ.image lam) = 5 := by
        have himg : Finset.univ.image lam = {0, 5} := by
          ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨j, rfl⟩; exact hmem j
          · rintro (rfl | rfl)
            · obtain ⟨j, hj⟩ := Finset.card_pos.mp
                (by omega : 0 < (Finset.univ.filter fun i ↦ lam i = 0).card)
              exact ⟨j, (Finset.mem_filter.mp hj).2⟩
            · obtain ⟨j, hj⟩ := Finset.card_pos.mp
                (by omega : 0 < (Finset.univ.filter fun i ↦ lam i = 5).card)
              exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        rw [himg, setGcd_eq]; decide
      rw [hg] at hi
      rcases hmem i with h0 | h5
      · exact h0
      · rw [h5] at hi; norm_num at hi
    · have hk0 : k = 0 := by omega
      subst hk0
      obtain ⟨j, hj⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter fun i ↦ lam i = 5).card)
      exact ⟨j, by rw [lambdaIdx_zero]; exact Finset.mem_univ j, by
        have h5 := (Finset.mem_filter.mp hj).2; omega⟩
  obtain ⟨p, γ, θ, t, hp, hsearch⟩ := theorem1_search_of_separated_splits
    (connected_completeGraph (n := 5) (by omega)) (isVertexTransitive_completeGraph 5) hlam
    (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      left
      rw [Nat.zero_add, ← hd, lambdaIdx_spectralDepth_eq_filter_zero, hcard0, lambdaIdx_zero,
        Finset.card_univ, Fintype.card_fin]
      omega)
  rw [hd, pow_one, Fintype.card_fin] at hp
  exact ⟨p, γ, θ, t, by simpa using hp, hsearch⟩

/-- **Non-vacuity witness for `theorem1_literal_bound_of_small_splits` on `K_25`**:
`K_25` has `d_L = 1` and `25 * |Λ_1| = 25 ≤ 25 = |Λ_0|`, giving `p ≤ 2^0 * √25 = 5`. -/
theorem completeGraph_twentyfive_literal_bound_witness :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 5 ∧
      ∀ m : Fin 25,
        uniformState (Fin 25) = Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd ((⊤ : SimpleGraph (Fin 25)).lapMatrix ℂ) m θ t)
            (ket m) := by
  obtain ⟨lam, hlam, hmem, hcard0, hcard25⟩ :=
    lapMatrix_completeGraph_eigenvalues (n := 25) (by omega)
  simp only [Nat.cast_ofNat] at hcard25
  have hd : spectralDepth lam = 1 := by
    rw [spectralDepth_eq_iff]
    refine ⟨fun i hi ↦ ?_, fun k hk ↦ ?_⟩
    · rw [lambdaIdx_succ, lambdaIdx_zero, Finset.mem_filter] at hi
      have hg : setGcd (Finset.univ.image lam) = 25 := by
        have himg : Finset.univ.image lam = {0, 25} := by
          ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨j, rfl⟩; exact hmem j
          · rintro (rfl | rfl)
            · obtain ⟨j, hj⟩ := Finset.card_pos.mp
                (by omega : 0 < (Finset.univ.filter fun i ↦ lam i = 0).card)
              exact ⟨j, (Finset.mem_filter.mp hj).2⟩
            · obtain ⟨j, hj⟩ := Finset.card_pos.mp
                (by omega : 0 < (Finset.univ.filter fun i ↦ lam i = 25).card)
              exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        rw [himg, setGcd_eq]; decide
      rw [hg] at hi
      rcases hmem i with h0 | h25
      · exact h0
      · rw [h25] at hi; norm_num at hi
    · have hk0 : k = 0 := by omega
      subst hk0
      obtain ⟨j, hj⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter fun i ↦ lam i = 25).card)
      exact ⟨j, by rw [lambdaIdx_zero]; exact Finset.mem_univ j, by
        have h25 := (Finset.mem_filter.mp hj).2; omega⟩
  obtain ⟨p, γ, θ, t, hp, hprep⟩ := theorem1_literal_bound_of_small_splits
    (connected_completeGraph (n := 25) (by omega)) (isVertexTransitive_completeGraph 25) hlam
    (by omega)
    (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      rw [Nat.zero_add, ← hd, lambdaIdx_spectralDepth_eq_filter_zero, hcard0, lambdaIdx_zero,
        Finset.card_univ, Fintype.card_fin])
  rw [hd, Nat.sub_self, pow_zero, one_mul, Fintype.card_fin] at hp
  have hsq25 : Real.sqrt (25 : ℕ) = 5 := by
    rw [show ((25 : ℕ) : ℝ) = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq25] at hp
  exact ⟨p, γ, θ, t, hp, hprep⟩

end ConcreteWitnesses

end Papers.arxiv_2307_16133
