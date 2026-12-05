module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, Tom Gur,
   "Provable Advantage in Quantum PAC Learning", arXiv:2309.10887,
   https://arxiv.org/abs/2309.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10887.Defs
import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Grover Subroutine for Quantum PAC Learning (Section 3)

This module formalizes Section 3 (`sec:grover_sub`) of *Provable Advantage in Quantum PAC Learning*
(`arXiv:2309.10887`):

## Main definitions

* `Papers.arxiv_2309_10887.goodProb`, `Papers.arxiv_2309_10887.groverTheta`: weight
  `p_G = P_{X∼D}[(X, c X) ∈ G]` and Grover angle `θ = arcsin √p_G ∈ [0, π/2]`.
* `Papers.arxiv_2309_10887.groverRange`, `Papers.arxiv_2309_10887.groverQueryCount`:
  iteration range `M = max 1 ⌈2 / √ε⌉₊` and worst-case query budget `1 + 2 * (M - 1)`.
* `Papers.arxiv_2309_10887.groverCircuit`: coherent `QuantumOracleCircuit` implementing
  Algorithm 1 (`alg:Grover_Search`) with `groverQueryCount ε` calls to `Q_c` and `Q_c†`.

## Main results

* `Papers.arxiv_2309_10887.groverOp_eq_oracle_factorization`: **Lemma 3.1** (`lem:query_Grover`),
  implementing the Grover iterate `D` with one call to `Q_c` and one call to `Q_c†`.
* `Papers.arxiv_2309_10887.groverOp_pow_decomp`: equation `(12)` (`eqn:angle_change`),
  `D^n |ψ⟩ = sin((2n+1)θ) |g⟩ + cos((2n+1)θ) |b⟩`.
* `Papers.arxiv_2309_10887.groverCircuit_outputPMF_apply`: exact output probabilities of
  Algorithm 1.
* `Papers.arxiv_2309_10887.groverQueryCount_le`: **Theorem 3.2(i)** (`thm:Grover_promises`),
  worst-case `O(1 / √ε)` calls to `Q_c` / `Q_c†`.
* `Papers.arxiv_2309_10887.groverCircuit_success_prob_ge`: **Theorem 3.2(ii)**, success
  probability at least `1/4 ≥ 0.09` whenever `P[(X, c X) ∈ G] ≥ ε`.
* `Papers.arxiv_2309_10887.groverCircuit_cond_prob`: **Theorem 3.2(iii)**, conditional on
  succeeding, the output `(X, c X)` follows `D(x) / P[(X, c X) ∈ G]`.

## References

* W. Salmon, S. Strelchuk, T. Gur, *Provable Advantage in Quantum PAC Learning*,
  arXiv:2309.10887 (2023), Section 3.
* M. Boyer, G. Brassard, P. Høyer, A. Tapp, *Tight Bounds on Quantum Searching*,
  Fortsch. Phys. 46 (1998), 493–505.
-/

public section

namespace Papers.arxiv_2309_10887

open Finset Real Cslib.Quantum
open scoped BigOperators ENNReal ComplexConjugate

/-! ### Lemma 3.1: Implementing the Grover operator with `Q_c` and `Q_c†` -/

section Lemma31

variable {X Anc : Type*} [Fintype X] [Fintype Anc]

/-- **Lemma 3.1** (`lem:query_Grover`): for any valid state-preparation oracle `Q` with
`Q |IN⟩ = |ψ_c⟩ ⊗ |anc₀⟩`, the reflection `I_{|ψ_c⟩ ⊗ |anc₀⟩}` factors as `Q I_{|IN⟩} Q†`, and the
Grover operator `D = -I_{|ψ_c⟩ ⊗ |anc₀⟩} I_G` factors as `-Q I_{|IN⟩} Q† I_G`, using one call to
`Q` and one call to `Q†`. -/
theorem groverOp_eq_oracle_factorization [DecidableEq X] [DecidableEq Anc]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q) (G : Finset (X × Bool)) :
    groverOp (tensorState (quantumSample D c) anc0)
        (by rw [norm_tensorState, norm_quantumSample, hanc, mul_one])
        (G ×ˢ (univ : Finset Anc)) =
      (liftLeft (coordRefl G)).trans
        (Q.symm.trans ((stateRefl inState hin).trans (Q.trans negUnit))) := by
  have hcoord : coordRefl (G ×ˢ (univ : Finset Anc)) = liftLeft (coordRefl G) := by
    ext ψ ⟨⟨x, b⟩, a⟩
    simp only [coordRefl_apply, mem_product, mem_univ, and_true, liftLeft_apply]
  have hQeq : Q inState = tensorState (quantumSample D c) anc0 :=
    (isStatePrepOracle_iff D c inState anc0 Q).mp hQ
  have hrefl : stateRefl (tensorState (quantumSample D c) anc0)
        (by rw [norm_tensorState, norm_quantumSample, hanc, mul_one]) =
      Q.symm.trans ((stateRefl inState hin).trans Q) := by
    have hmap := stateRefl_map_eq Q inState hin
    simpa only [hQeq] using hmap
  ext ψ p
  simp only [groverOp_apply, hcoord, hrefl, LinearIsometryEquiv.trans_apply, negUnit_apply]

end Lemma31

/-! ### Grover rotation dynamics (equation `(12)`) -/

section GroverRotation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Abstract two-dimensional rotation law of the Grover iterate `D = -I_v I_S`: if `g, b` are
orthonormal with `I_S g = -g`, `I_S b = b`, and `v = sin θ • g + cos θ • b`, then
`D^n v = sin((2n+1)θ) • g + cos((2n+1)θ) • b`. -/
theorem groverOp_pow_decomp {v g b : EuclideanSpace ℂ ι} {S : Finset ι} {θ : ℝ}
    (hv : ‖v‖ = 1) (hg : ‖g‖ = 1) (hb : ‖b‖ = 1) (hgb : inner ℂ g b = 0)
    (hSg : coordRefl S g = -g) (hSb : coordRefl S b = b)
    (hvg : v = (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b) (n : ℕ) :
    (groverOp v hv S ^ n) v =
      (Real.sin ((2 * n + 1) * θ) : ℂ) • g + (Real.cos ((2 * n + 1) * θ) : ℂ) • b := by
  have hgg : inner ℂ g g = 1 := by rw [inner_self_eq_norm_sq_to_K, hg]; simp
  have hbb : inner ℂ b b = 1 := by rw [inner_self_eq_norm_sq_to_K, hb]; simp
  have hbg : inner ℂ b g = 0 := by rw [← inner_conj_symm, hgb, map_zero]
  have hstep : ∀ α : ℝ, groverOp v hv S ((Real.sin α : ℂ) • g + (Real.cos α : ℂ) • b) =
      (Real.sin (α + 2 * θ) : ℂ) • g + (Real.cos (α + 2 * θ) : ℂ) • b := by
    intro α
    rw [groverOp_apply, map_add, map_smul, map_smul, hSg, hSb, stateRefl_apply]
    have hinner : inner ℂ v ((Real.sin α : ℂ) • (-g) + (Real.cos α : ℂ) • b) =
        (-(Real.sin θ * Real.sin α) + Real.cos θ * Real.cos α : ℝ) := by
      rw [hvg, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_neg_right, inner_neg_right, hgg, hbb, hgb, hbg]
      simp only [Complex.conj_ofReal]
      push_cast
      ring
    rw [hinner, hvg]
    ext i
    simp only [WithLp.ofLp_neg, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.neg_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsin : Real.sin (α + 2 * θ) =
        Real.sin α * (1 - 2 * Real.sin θ ^ 2) + 2 * Real.sin θ * Real.cos θ * Real.cos α := by
      rw [Real.sin_add, Real.cos_two_mul', Real.sin_two_mul]
      linear_combination Real.sin α * Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos (α + 2 * θ) =
        Real.cos α * (2 * Real.cos θ ^ 2 - 1) - 2 * Real.sin θ * Real.cos θ * Real.sin α := by
      rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      ring
    have hsinC : (Real.sin (α + 2 * θ) : ℂ) =
        (Real.sin α : ℂ) * (1 - 2 * (Real.sin θ : ℂ) ^ 2) +
          2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (Real.cos α : ℂ) := by
      exact_mod_cast hsin
    have hcosC : (Real.cos (α + 2 * θ) : ℂ) =
        (Real.cos α : ℂ) * (2 * (Real.cos θ : ℂ) ^ 2 - 1) -
          2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (Real.sin α : ℂ) := by
      exact_mod_cast hcos
    rw [hsinC, hcosC]
    push_cast
    ring
  induction n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
      exact hvg
  | succ n ih =>
      have hpow : (groverOp v hv S ^ (n + 1)) v = groverOp v hv S ((groverOp v hv S ^ n) v) := by
        rw [pow_succ']
        rfl
      rw [hpow, ih, hstep]
      have harg : (2 * (n : ℝ) + 1) * θ + 2 * θ = (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ := by
        push_cast; ring
      rw [harg]

/-- Special case `p_G = 0`: when `v` lies in `Sᶜ` (`I_S v = v`), `D^n v = v`. -/
theorem groverOp_pow_of_good_eq_zero {v : EuclideanSpace ℂ ι} {S : Finset ι}
    (hv : ‖v‖ = 1) (hSv : coordRefl S v = v) (n : ℕ) :
    (groverOp v hv S ^ n) v = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hpow : (groverOp v hv S ^ (n + 1)) v = groverOp v hv S ((groverOp v hv S ^ n) v) := by
        rw [pow_succ']; rfl
      rw [hpow, ih, groverOp_apply, hSv, stateRefl_self, neg_neg]

/-- Special case `p_G = 1`: when `v` lies in `S` (`I_S v = -v`), `D^n v = (-1)^n • v`. -/
theorem groverOp_pow_of_good_eq_one {v : EuclideanSpace ℂ ι} {S : Finset ι}
    (hv : ‖v‖ = 1) (hSv : coordRefl S v = -v) (n : ℕ) :
    (groverOp v hv S ^ n) v = ((-1 : ℂ) ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hpow : (groverOp v hv S ^ (n + 1)) v = groverOp v hv S ((groverOp v hv S ^ n) v) := by
        rw [pow_succ']; rfl
      rw [hpow, ih, map_smul, groverOp_apply, hSv, map_neg, stateRefl_self, neg_neg,
        pow_succ', neg_one_mul, neg_smul, smul_neg]

end GroverRotation

/-! ### Good probability, Grover angle, and action on `quantumSample` -/

section SampleGrover

variable {X : Type*}

/-- Probability `p_G = P_{X ∼ D}[(X, c X) ∈ G]` of landing in the good set `G`. -/
noncomputable def goodProb (D : PMF X) (c : X → Bool) (G : Finset (X × Bool)) : ℝ :=
  (D.toOuterMeasure {x | (x, c x) ∈ G}).toReal

theorem goodProb_eq_measureProb [Finite X] (D : PMF X) (c : X → Bool) (G : Finset (X × Bool)) :
    goodProb D c G = measureProb (quantumSample D c) G :=
  (measureProb_quantumSample D c G).symm

theorem goodProb_nonneg (D : PMF X) (c : X → Bool) (G : Finset (X × Bool)) :
    0 ≤ goodProb D c G :=
  ENNReal.toReal_nonneg

theorem goodProb_le_one (D : PMF X) (c : X → Bool) (G : Finset (X × Bool)) :
    goodProb D c G ≤ 1 := by
  unfold goodProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using Cslib.Probability.PMF.toOuterMeasure_le_one D {x | (x, c x) ∈ G})

/-- Grover angle `θ = arcsin √(goodProb D c G) ∈ [0, π/2]`. -/
noncomputable def groverTheta (D : PMF X) (c : X → Bool) (G : Finset (X × Bool)) : ℝ :=
  Real.arcsin (Real.sqrt (goodProb D c G))

theorem groverTheta_nonneg (D : PMF X) (c : X → Bool) (G : Finset (X × Bool)) :
    0 ≤ groverTheta D c G :=
  Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)

theorem groverTheta_le_pi_div_two (D : PMF X) (c : X → Bool) (G : Finset (X × Bool)) :
    groverTheta D c G ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

theorem sin_groverTheta (D : PMF X) (c : X → Bool) (G : Finset (X × Bool)) :
    Real.sin (groverTheta D c G) = Real.sqrt (goodProb D c G) := by
  rw [groverTheta, Real.sin_arcsin]
  · linarith [Real.sqrt_nonneg (goodProb D c G)]
  · exact Real.sqrt_le_one.mpr (goodProb_le_one D c G)

theorem cos_groverTheta (D : PMF X) (c : X → Bool) (G : Finset (X × Bool)) :
    Real.cos (groverTheta D c G) = Real.sqrt (1 - goodProb D c G) := by
  rw [groverTheta, Real.cos_arcsin, Real.sq_sqrt (goodProb_nonneg D c G)]

variable [Fintype X]

private noncomputable def goodPart [DecidableEq X] (D : PMF X) (c : X → Bool)
    (G : Finset (X × Bool)) : EuclideanSpace ℂ (X × Bool) :=
  WithLp.toLp 2 fun p => if p ∈ G then (quantumSample D c).ofLp p else 0

private noncomputable def badPart [DecidableEq X] (D : PMF X) (c : X → Bool)
    (G : Finset (X × Bool)) : EuclideanSpace ℂ (X × Bool) :=
  WithLp.toLp 2 fun p => if p ∉ G then (quantumSample D c).ofLp p else 0

private theorem norm_sq_goodPart [DecidableEq X] (D : PMF X) (c : X → Bool)
    (G : Finset (X × Bool)) :
    ‖goodPart D c G‖ ^ 2 = goodProb D c G := by
  rw [goodProb_eq_measureProb, EuclideanSpace.norm_sq_eq, measureProb]
  have hG : G = univ.filter (fun p => p ∈ G) := by ext p; simp
  rw [hG, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ G <;> simp [goodPart, hp]

private theorem norm_sq_badPart [DecidableEq X] (D : PMF X) (c : X → Bool)
    (G : Finset (X × Bool)) :
    ‖badPart D c G‖ ^ 2 = 1 - goodProb D c G := by
  rw [goodProb_eq_measureProb, EuclideanSpace.norm_sq_eq]
  have hc := measureProb_compl (quantumSample D c) G
  rw [norm_quantumSample, one_pow] at hc
  rw [← hc, measureProb]
  have hGc : Gᶜ = univ.filter (fun p => p ∉ G) := by ext p; simp
  rw [hGc, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ G <;> simp [badPart, hp]

private theorem inner_goodPart_badPart [DecidableEq X] (D : PMF X) (c : X → Bool)
    (G : Finset (X × Bool)) :
    inner ℂ (goodPart D c G) (badPart D c G) = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun p _ => ?_
  by_cases hp : p ∈ G <;> simp [goodPart, badPart, hp]

/-- Exact coordinate formula for the squared amplitude of `D^n |ψ_c⟩` at `(x, b)`. -/
theorem norm_sq_groverOp_pow_quantumSample [DecidableEq X] (D : PMF X) (c : X → Bool)
    (G : Finset (X × Bool)) (n : ℕ) (x : X) (b : Bool) :
    ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ n)
        (quantumSample D c)).ofLp (x, b)‖ ^ 2 =
      if b ≠ c x then 0
      else if (x, b) ∈ G then
        if goodProb D c G = 0 then 0
        else Real.sin ((2 * n + 1) * groverTheta D c G) ^ 2 * ((D x).toReal / goodProb D c G)
      else
        if goodProb D c G = 1 then 0
        else Real.cos ((2 * n + 1) * groverTheta D c G) ^ 2 *
          ((D x).toReal / (1 - goodProb D c G)) := by
  set p := goodProb D c G with hp_def
  set θ := groverTheta D c G with hθ_def
  have hp0 : 0 ≤ p := goodProb_nonneg D c G
  have hp1 : p ≤ 1 := goodProb_le_one D c G
  rcases eq_or_lt_of_le hp0 with hp_eq0 | hp_pos
  · have hzero : ∀ q ∈ G, (quantumSample D c).ofLp q = 0 := fun q hq =>
      ofLp_eq_zero_of_measureProb_eq_zero
        (by rw [← goodProb_eq_measureProb, ← hp_def, ← hp_eq0]) hq
    have hS : coordRefl G (quantumSample D c) = quantumSample D c := by
      ext q
      by_cases hq : q ∈ G
      · simp [coordRefl_apply, hq, hzero q hq]
      · simp [coordRefl_apply, hq]
    rw [groverOp_pow_of_good_eq_zero _ hS n]
    have hθ0 : θ = 0 := by simp [hθ_def, groverTheta, ← hp_def, ← hp_eq0]
    by_cases hbc : b ≠ c x
    · simp [hbc, quantumSample_apply]
    · push Not at hbc
      subst hbc
      by_cases hmem : (x, c x) ∈ G
      · simp [hmem, ← hp_eq0, hzero (x, c x) hmem]
      · simp [hmem, ← hp_eq0, hθ0, quantumSample_apply, Real.sq_sqrt ENNReal.toReal_nonneg]
  · rcases eq_or_lt_of_le hp1 with hp_eq1 | hp_lt1
    · have hzero : ∀ q, q ∉ G → (quantumSample D c).ofLp q = 0 := fun q hq =>
        ofLp_eq_zero_of_measureProb_eq_one (norm_quantumSample D c)
          (by rw [← goodProb_eq_measureProb, ← hp_def, hp_eq1]) hq
      have hS : coordRefl G (quantumSample D c) = -quantumSample D c := by
        ext q
        by_cases hq : q ∈ G
        · simp [coordRefl_apply, hq]
        · simp [coordRefl_apply, hq, hzero q hq]
      rw [groverOp_pow_of_good_eq_one _ hS n]
      have hθ1 : θ = Real.pi / 2 := by simp [hθ_def, groverTheta, ← hp_def, hp_eq1]
      have hsin1 : Real.sin ((2 * (n : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
        rw [Real.sin_sq, show (2 * (n : ℝ) + 1) * (Real.pi / 2) = n * Real.pi + Real.pi / 2 by
          ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
        ring
      by_cases hbc : b ≠ c x
      · simp [hbc, quantumSample_apply]
      · push Not at hbc
        subst hbc
        by_cases hmem : (x, c x) ∈ G
        · simp [hmem, hp_eq1, hθ1, hsin1, quantumSample_apply,
            Real.sq_sqrt ENNReal.toReal_nonneg]
        · simp [hmem, hp_eq1, hzero (x, c x) hmem]
    · let g : EuclideanSpace ℂ (X × Bool) := (((Real.sqrt p)⁻¹ : ℝ) : ℂ) • goodPart D c G
      let bv : EuclideanSpace ℂ (X × Bool) :=
        (((Real.sqrt (1 - p))⁻¹ : ℝ) : ℂ) • badPart D c G
      have hng : ‖g‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h1 : ‖goodPart D c G‖ = Real.sqrt p := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_goodPart]
        rw [h1, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hp_pos)]
      have hnb : ‖bv‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h1 : ‖badPart D c G‖ = Real.sqrt (1 - p) := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_badPart]
        rw [h1, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by linarith))]
      have hgb : inner ℂ g bv = 0 := by
        change inner ℂ ((((Real.sqrt p)⁻¹ : ℝ) : ℂ) • goodPart D c G)
          ((((Real.sqrt (1 - p))⁻¹ : ℝ) : ℂ) • badPart D c G) = 0
        rw [inner_smul_left, inner_smul_right, inner_goodPart_badPart, mul_zero, mul_zero]
      have hSg : coordRefl G g = -g := by
        ext q
        by_cases hq : q ∈ G <;> simp [g, goodPart, coordRefl_apply, hq]
      have hSb : coordRefl G bv = bv := by
        ext q
        by_cases hq : q ∈ G <;> simp [bv, badPart, coordRefl_apply, hq]
      have hdecomp : quantumSample D c = (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • bv := by
        rw [sin_groverTheta, cos_groverTheta, ← hp_def]
        ext q
        have hsp : (Real.sqrt p : ℂ) * ((Real.sqrt p)⁻¹ : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hp_pos)
        have hcp : (Real.sqrt (1 - p) : ℂ) * ((Real.sqrt (1 - p))⁻¹ : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by linarith))
        by_cases hq : q ∈ G
        · simp only [g, bv, goodPart, badPart, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, hq, ↓reduceIte, not_true_eq_false, mul_zero, add_zero]
          rw [← mul_assoc, Complex.ofReal_inv, hsp, one_mul]
        · simp only [g, bv, goodPart, badPart, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, hq, ↓reduceIte, not_false_eq_true, mul_zero, zero_add]
          rw [← mul_assoc, Complex.ofReal_inv, hcp, one_mul]
      rw [groverOp_pow_decomp _ hng hnb hgb hSg hSb hdecomp n]
      by_cases hbc : b ≠ c x
      · simp [g, bv, goodPart, badPart, hbc, quantumSample_apply]
      · push Not at hbc
        subst hbc
        by_cases hmem : (x, c x) ∈ G
        · simp only [ne_eq, not_true_eq_false, ↓reduceIte, hmem, hp_pos.ne', g, bv, goodPart,
            badPart, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            mul_zero, add_zero, quantumSample_apply]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
            sq_abs, sq_abs, inv_pow, Real.sq_sqrt hp0, Real.sq_sqrt ENNReal.toReal_nonneg]
          ring
        · simp only [ne_eq, not_true_eq_false, ↓reduceIte, hmem, hp_lt1.ne, g, bv, goodPart,
            badPart, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            not_false_eq_true, mul_zero, zero_add, quantumSample_apply]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
            sq_abs, sq_abs, inv_pow, Real.sq_sqrt (by linarith),
            Real.sq_sqrt ENNReal.toReal_nonneg]
          ring

/-- Success probability after `n` Grover iterations equals `sin²((2n + 1) θ)`. -/
theorem measureProb_groverOp_pow_good [DecidableEq X] (D : PMF X) (c : X → Bool)
    (G : Finset (X × Bool)) (n : ℕ) :
    measureProb ((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ n)
        (quantumSample D c)) G =
      Real.sin ((2 * n + 1) * groverTheta D c G) ^ 2 := by
  unfold measureProb
  have hsumG : ∑ p ∈ G,
      ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ n)
        (quantumSample D c)).ofLp p‖ ^ 2 =
      ∑ p : X × Bool, if p ∈ G then
        ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ n)
          (quantumSample D c)).ofLp p‖ ^ 2 else 0 := by
    rw [← sum_filter]
    congr 1
    ext p; simp
  rw [hsumG, Fintype.sum_prod_type]
  have hterm : ∀ x : X, ∑ b : Bool,
      (if (x, b) ∈ G then ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ n)
          (quantumSample D c)).ofLp (x, b)‖ ^ 2 else 0) =
      if (x, c x) ∈ G then
        if goodProb D c G = 0 then 0
        else Real.sin ((2 * n + 1) * groverTheta D c G) ^ 2 *
          ((D x).toReal / goodProb D c G)
      else 0 := by
    intro x
    rw [Fintype.sum_bool]
    cases hc : c x <;> by_cases hm : (x, c x) ∈ G <;>
      simp [norm_sq_groverOp_pow_quantumSample, hc] at hm ⊢ <;> simp [hm]
  rw [sum_congr rfl fun x _ => hterm x]
  by_cases hp0 : goodProb D c G = 0
  · have hθ0 : groverTheta D c G = 0 := by simp [groverTheta, hp0]
    simp [hp0, hθ0]
  · simp only [hp0, ↓reduceIte]
    have hsum : ∑ x : X, (if (x, c x) ∈ G then
          Real.sin ((2 * n + 1) * groverTheta D c G) ^ 2 * ((D x).toReal / goodProb D c G)
        else 0) =
        Real.sin ((2 * n + 1) * groverTheta D c G) ^ 2 *
          ((∑ x : X, if (x, c x) ∈ G then (D x).toReal else 0) / goodProb D c G) := by
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hsum]
    have hgp : (∑ x : X, if (x, c x) ∈ G then (D x).toReal else 0) = goodProb D c G := by
      classical
      rw [goodProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : (x, c x) ∈ G <;> simp [h]
    rw [hgp, div_self hp0, mul_one]

/-- Lifting the Grover operator across an ancilla state `|anc₀⟩`. -/
theorem groverOp_pow_tensorState [DecidableEq X] {Anc : Type*} [Fintype Anc] [DecidableEq Anc]
    (D : PMF X) (c : X → Bool) (G : Finset (X × Bool))
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1) (n : ℕ) :
    (groverOp (tensorState (quantumSample D c) anc0)
        (by rw [norm_tensorState, norm_quantumSample, hanc, mul_one])
        (G ×ˢ (univ : Finset Anc)) ^ n)
      (tensorState (quantumSample D c) anc0) =
      tensorState
        ((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ n) (quantumSample D c))
        anc0 := by
  have hstep : ∀ ψ : EuclideanSpace ℂ (X × Bool),
      groverOp (tensorState (quantumSample D c) anc0)
        (by rw [norm_tensorState, norm_quantumSample, hanc, mul_one])
        (G ×ˢ (univ : Finset Anc)) (tensorState ψ anc0) =
      tensorState (groverOp (quantumSample D c) (norm_quantumSample D c) G ψ) anc0 := by
    intro ψ
    have hcoord : coordRefl (G ×ˢ (univ : Finset Anc)) (tensorState ψ anc0) =
        tensorState (coordRefl G ψ) anc0 := by
      ext ⟨⟨x, b⟩, a⟩
      simp only [coordRefl_apply, mem_product, mem_univ, and_true, tensorState_apply]
      ring
    have haa : inner ℂ anc0 anc0 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hanc]
      simp
    rw [groverOp_apply, hcoord, stateRefl_apply, inner_tensorState, haa, mul_one]
    ext ⟨⟨x, b⟩, a⟩
    simp only [groverOp_apply, stateRefl_apply, WithLp.ofLp_neg, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      tensorState_apply]
    ring
  induction n with
  | zero => rfl
  | succ n ih =>
      have h1 : (groverOp (tensorState (quantumSample D c) anc0)
          (by rw [norm_tensorState, norm_quantumSample, hanc, mul_one])
          (G ×ˢ (univ : Finset Anc)) ^ (n + 1)) (tensorState (quantumSample D c) anc0) =
          groverOp (tensorState (quantumSample D c) anc0)
            (by rw [norm_tensorState, norm_quantumSample, hanc, mul_one])
            (G ×ˢ (univ : Finset Anc))
            ((groverOp (tensorState (quantumSample D c) anc0)
              (by rw [norm_tensorState, norm_quantumSample, hanc, mul_one])
              (G ×ˢ (univ : Finset Anc)) ^ n) (tensorState (quantumSample D c) anc0)) := by
        rw [pow_succ']; rfl
      have h2 : (groverOp (quantumSample D c) (norm_quantumSample D c) G ^ (n + 1))
          (quantumSample D c) =
          groverOp (quantumSample D c) (norm_quantumSample D c) G
            ((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ n)
              (quantumSample D c)) := by
        rw [pow_succ']; rfl
      rw [h1, ih, hstep, h2]

end SampleGrover

/-! ### Algorithm 1: Coherent quantum circuit implementation -/

section Algorithm1

/-- Iteration count upper bound `M = max 1 ⌈2 / √ε⌉₊` in Algorithm 1 (`alg:Grover_Search`). -/
noncomputable def groverRange (ε : ℝ) : ℕ :=
  max 1 ⌈2 / Real.sqrt ε⌉₊

theorem groverRange_pos (ε : ℝ) : 0 < groverRange ε :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem two_div_sqrt_le_groverRange (ε : ℝ) : 2 / Real.sqrt ε ≤ groverRange ε :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 / Real.sqrt ε⌉₊)

/-- Worst-case oracle call count `1 + 2 * (M - 1)` of Algorithm 1. -/
noncomputable def groverQueryCount (ε : ℝ) : ℕ :=
  1 + 2 * (groverRange ε - 1)

/-- **Theorem 3.2(i)** (`thm:Grover_promises`): Algorithm 1 makes at most `4 / √ε + 1` calls to
`Q_c` or `Q_c†` (so `O(1 / √ε)` in the worst case). -/
theorem groverQueryCount_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (groverQueryCount ε : ℝ) ≤ 4 / Real.sqrt ε + 1 := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsqrt_le : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have htwo : (2 : ℝ) ≤ 2 / Real.sqrt ε := by
    rw [le_div_iff₀ hsqrt_pos]; linarith
  have hceil_ge : 1 ≤ ⌈2 / Real.sqrt ε⌉₊ := by
    have : (1 : ℝ) ≤ ⌈2 / Real.sqrt ε⌉₊ := by linarith [Nat.le_ceil (2 / Real.sqrt ε)]
    exact_mod_cast this
  have hM : groverRange ε = ⌈2 / Real.sqrt ε⌉₊ := max_eq_right hceil_ge
  have hceil_lt : (⌈2 / Real.sqrt ε⌉₊ : ℝ) < 2 / Real.sqrt ε + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hM1 : 1 ≤ groverRange ε := groverRange_pos ε
  have h4 : 4 / Real.sqrt ε = 2 * (2 / Real.sqrt ε) := by ring
  unfold groverQueryCount
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hM1, Nat.cast_one,
    hM, h4]
  linarith

variable {X Anc : Type*} [Fintype X] [Fintype Anc]

private noncomputable def uniformFin (M : ℕ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun _ => (((Real.sqrt M)⁻¹ : ℝ) : ℂ)

private theorem norm_uniformFin {M : ℕ} (hM : 0 < M) : ‖uniformFin M‖ = 1 := by
  have hsq : ‖uniformFin M‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simp only [uniformFin, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg M), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Workspace for Algorithm 1: holds the iteration-count register `Fin M` and a parked copy of the
oracle register `(X × Bool) × Anc`. -/
abbrev GroverWork (X Anc : Type*) (M : ℕ) := Fin M × ((X × Bool) × Anc)

private noncomputable def swapActiveParked (A : Type*) [Fintype A] (M : ℕ) (k : ℕ) :
    EuclideanSpace ℂ (A × (Fin M × A)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × (Fin M × A)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    { toFun := fun ⟨a, j, p⟩ => if j.1 = k then (p, j, a) else (a, j, p)
      invFun := fun ⟨a, j, p⟩ => if j.1 = k then (p, j, a) else (a, j, p)
      left_inv := fun ⟨a, j, p⟩ => by by_cases hj : j.1 = k <;> simp [hj]
      right_inv := fun ⟨a, j, p⟩ => by by_cases hj : j.1 = k <;> simp [hj] }

@[simp]
private theorem swapActiveParked_apply {A : Type*} [Fintype A] (M k : ℕ)
    (ψ : EuclideanSpace ℂ (A × (Fin M × A))) (a : A) (j : Fin M) (p : A) :
    (swapActiveParked A M k ψ).ofLp (a, j, p) =
      if j.1 = k then ψ.ofLp (p, j, a) else ψ.ofLp (a, j, p) := by
  change ψ.ofLp (if j.1 = k then (p, j, a) else (a, j, p)) = _
  split_ifs with h <;> simp [h]

private noncomputable def ctrlActiveLt {A : Type*} [Fintype A] (M k : ℕ)
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
    EuclideanSpace ℂ (A × (Fin M × A)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × (Fin M × A)) where
  toFun ψ := WithLp.toLp 2 fun ⟨a, j, p⟩ =>
    if k < j.1 then (U (WithLp.toLp 2 fun a' => ψ.ofLp (a', j, p))).ofLp a
    else ψ.ofLp (a, j, p)
  invFun ψ := WithLp.toLp 2 fun ⟨a, j, p⟩ =>
    if k < j.1 then (U.symm (WithLp.toLp 2 fun a' => ψ.ofLp (a', j, p))).ofLp a
    else ψ.ofLp (a, j, p)
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, j, p⟩
    change (if k < j.1 then (U (WithLp.toLp 2 fun a' => (ψ₁ + ψ₂).ofLp (a', j, p))).ofLp a
        else (ψ₁ + ψ₂).ofLp (a, j, p)) =
      (if k < j.1 then (U (WithLp.toLp 2 fun a' => ψ₁.ofLp (a', j, p))).ofLp a
        else ψ₁.ofLp (a, j, p)) +
      (if k < j.1 then (U (WithLp.toLp 2 fun a' => ψ₂.ofLp (a', j, p))).ofLp a
        else ψ₂.ofLp (a, j, p))
    by_cases hj : k < j.1
    · have hadd : (WithLp.toLp 2 fun a' => (ψ₁ + ψ₂).ofLp (a', j, p)) =
          (WithLp.toLp 2 fun a' => ψ₁.ofLp (a', j, p)) +
            (WithLp.toLp 2 fun a' => ψ₂.ofLp (a', j, p)) := by ext a'; rfl
      simp only [hj, ↓reduceIte, hadd, map_add]; rfl
    · simp only [hj, ↓reduceIte]; rfl
  map_smul' r ψ := by
    ext ⟨a, j, p⟩
    change (if k < j.1 then (U (WithLp.toLp 2 fun a' => (r • ψ).ofLp (a', j, p))).ofLp a
        else (r • ψ).ofLp (a, j, p)) =
      r * (if k < j.1 then (U (WithLp.toLp 2 fun a' => ψ.ofLp (a', j, p))).ofLp a
        else ψ.ofLp (a, j, p))
    by_cases hj : k < j.1
    · have hsmul : (WithLp.toLp 2 fun a' => (r • ψ).ofLp (a', j, p)) =
          r • (WithLp.toLp 2 fun a' => ψ.ofLp (a', j, p)) := by ext a'; rfl
      simp only [hj, ↓reduceIte, hsmul, map_smul]; rfl
    · simp only [hj, ↓reduceIte]; rfl
  left_inv ψ := by
    ext ⟨a, j, p⟩
    change (if k < j.1 then (U.symm (WithLp.toLp 2 fun a' =>
        if k < j.1 then (U (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', j, p))).ofLp a'
        else ψ.ofLp (a', j, p))).ofLp a
      else (if k < j.1 then (U (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', j, p))).ofLp a
        else ψ.ofLp (a, j, p))) = ψ.ofLp (a, j, p)
    by_cases hj : k < j.1
    · simp only [hj, ↓reduceIte]
      have heq : (WithLp.toLp 2 fun a' =>
          (U (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', j, p))).ofLp a') =
          U (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', j, p)) := by ext a'; rfl
      rw [heq, U.symm_apply_apply]
    · simp only [hj, ↓reduceIte]
  right_inv ψ := by
    ext ⟨a, j, p⟩
    change (if k < j.1 then (U (WithLp.toLp 2 fun a' =>
        if k < j.1 then (U.symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', j, p))).ofLp a'
        else ψ.ofLp (a', j, p))).ofLp a
      else (if k < j.1 then (U.symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', j, p))).ofLp a
        else ψ.ofLp (a, j, p))) = ψ.ofLp (a, j, p)
    by_cases hj : k < j.1
    · simp only [hj, ↓reduceIte]
      have heq : (WithLp.toLp 2 fun a' =>
          (U.symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', j, p))).ofLp a') =
          U.symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', j, p)) := by ext a'; rfl
      rw [heq, U.apply_symm_apply]
    · simp only [hj, ↓reduceIte]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun q : A × (Fin M × A) =>
        if k < q.2.1.1 then (U (WithLp.toLp 2 fun a' => ψ.ofLp (a', q.2.1, q.2.2))).ofLp q.1
        else ψ.ofLp q : EuclideanSpace ℂ (A × (Fin M × A)))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm,
        sum_comm (s := univ) (t := univ) (f := fun a jp => ‖ψ.ofLp (a, jp)‖ ^ 2)]
      refine sum_congr rfl fun ⟨j, p⟩ _ => ?_
      by_cases hj : k < j.1
      · simp only [hj, ↓reduceIte]
        change ∑ a : A, ‖(U (WithLp.toLp 2 fun a' => ψ.ofLp (a', j, p))).ofLp a‖ ^ 2 =
          ∑ a : A, ‖ψ.ofLp (a, j, p)‖ ^ 2
        rw [← EuclideanSpace.norm_sq_eq, U.norm_map, EuclideanSpace.norm_sq_eq]
      · simp only [hj, ↓reduceIte]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
private theorem ctrlActiveLt_apply {A : Type*} [Fintype A] (M k : ℕ)
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (ψ : EuclideanSpace ℂ (A × (Fin M × A))) (a : A) (j : Fin M) (p : A) :
    (ctrlActiveLt M k U ψ).ofLp (a, j, p) =
      if k < j.1 then (U (WithLp.toLp 2 fun a' => ψ.ofLp (a', j, p))).ofLp a
      else ψ.ofLp (a, j, p) := by
  rfl

/-- Coherent `QuantumOracleCircuit` implementing **Algorithm 1** (`alg:Grover_Search`) for good
subset `G : Finset (X × Bool)` and tolerance `ε : ℝ`, using `groverQueryCount ε` calls to `Q_c`
and `Q_c†`. -/
noncomputable def groverCircuit [DecidableEq X]
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (G : Finset (X × Bool)) (ε : ℝ) :
    QuantumOracleCircuit X Anc (GroverWork X Anc (groverRange ε)) (X × Bool)
      (groverQueryCount ε) where
  init := tensorState inState (tensorState (uniformFin (groverRange ε)) inState)
  norm_init := by
    rw [norm_tensorState, norm_tensorState, hin, norm_uniformFin (groverRange_pos ε)]
    ring
  isInv t := if t.1 = 0 then false else decide (t.1 % 2 = 1)
  step s :=
    let M := groverRange ε
    let A := (X × Bool) × Anc
    if s.1 = 0 then LinearIsometryEquiv.refl ℂ _
    else if s.1 = 1 + 2 * (M - 1) then
      swapActiveParked A M (M - 1)
    else if s.1 % 2 = 1 then
      let k := (s.1 - 1) / 2
      (ctrlActiveLt M k (liftLeft (coordRefl G))).trans (swapActiveParked A M k)
    else
      let k := (s.1 - 2) / 2
      ctrlActiveLt M k ((stateRefl inState hin).trans negUnit)
  out q := q.2.2.1

/-- Inductive invariant describing `groverCircuit` after `1 + 2 * r` queries (`r ≤ M - 1`):
on slices `j ≤ r`, `active = |IN⟩` and `parked = D^j |ψ_full⟩`; on slices `r < j`,
`active = I_G (D^r |ψ_full⟩)` and `parked = |IN⟩`. -/
private theorem groverCircuit_runPrefix_odd [DecidableEq X] [DecidableEq Anc]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q)
    (G : Finset (X × Bool)) (ε : ℝ) :
    let M := groverRange ε
    let ψ_full := tensorState (quantumSample D c) anc0
    let hψ : ‖ψ_full‖ = 1 := by rw [norm_tensorState, norm_quantumSample, hanc, mul_one]
    let D_op := groverOp ψ_full hψ (G ×ˢ (univ : Finset Anc))
    ∀ (r : ℕ) (hr : r ≤ M - 1) (a : (X × Bool) × Anc) (j : Fin M) (p : (X × Bool) × Anc),
      ((groverCircuit inState hin G ε).runPrefix Q (1 + 2 * r) (by
          change 1 + 2 * r ≤ 1 + 2 * (M - 1); omega)).ofLp (a, j, p) =
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
          if j.1 ≤ r then
            inState.ofLp a * ((D_op ^ j.1) ψ_full).ofLp p
          else
            (liftLeft (coordRefl G) ((D_op ^ r) ψ_full)).ofLp a * inState.ofLp p := by
  intro M ψ_full hψ D_op r hr
  have hMpos : 0 < M := groverRange_pos ε
  have hQeq : Q inState = ψ_full := (isStatePrepOracle_iff D c inState anc0 Q).mp hQ
  have hDfact : D_op = (liftLeft (coordRefl G)).trans
      (Q.symm.trans ((stateRefl inState hin).trans (Q.trans negUnit))) :=
    groverOp_eq_oracle_factorization hin hanc hQ G
  have hlinSlice : ∀ (U : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((X × Bool) × Anc))
      (v : EuclideanSpace ℂ ((X × Bool) × Anc)) (s : ℂ) (a : (X × Bool) × Anc),
      (U (WithLp.toLp 2 fun a' => s * v.ofLp a')).ofLp a = s * (U v).ofLp a := by
    intro U v s a
    have hsm : (WithLp.toLp 2 fun a' => s * v.ofLp a') = s • v := by ext a'; rfl
    rw [hsm, map_smul]
    rfl
  induction r with
  | zero =>
      intro a j p
      have hrun1 : (groverCircuit inState hin G ε).runPrefix Q (1 + 2 * 0) (by
          change 1 + 2 * 0 ≤ 1 + 2 * (M - 1); omega) =
          (groverCircuit inState hin G ε).step ⟨1, by
            change 1 < 1 + 2 * (M - 1) + 1; omega⟩
            (liftLeft (if (groverCircuit inState hin G ε).isInv ⟨0, by
                change 0 < 1 + 2 * (M - 1); omega⟩ then Q.symm else Q)
              ((groverCircuit inState hin G ε).runPrefix Q 0 (Nat.zero_le _))) :=
        (groverCircuit inState hin G ε).runPrefix_succ Q 0 (by
          change 0 + 1 ≤ 1 + 2 * (M - 1); omega)
      rw [hrun1, QuantumOracleCircuit.runPrefix_zero]
      have hinit : liftLeft Q (groverCircuit inState hin G ε).init =
          tensorState ψ_full (tensorState (uniformFin M) inState) := by
        simp only [groverCircuit, liftLeft_tensorState, hQeq]
        rfl
      have hstep0 : (groverCircuit inState hin G ε).step 0 = LinearIsometryEquiv.refl ℂ _ := by
        simp [groverCircuit]
      have hisInv0 : (groverCircuit inState hin G ε).isInv ⟨0, by
          change 0 < 1 + 2 * (M - 1); omega⟩ = false := by
        simp [groverCircuit]
      rw [hstep0, hisInv0]
      simp only [LinearIsometryEquiv.coe_refl, id_eq, Bool.false_eq_true, ↓reduceIte, hinit]
      by_cases hM1 : M - 1 = 0
      · have hstep1 : (groverCircuit inState hin G ε).step ⟨1, by
            change 1 < 1 + 2 * (M - 1) + 1; omega⟩ =
            swapActiveParked ((X × Bool) × Anc) M (M - 1) := by
          have heqT : 1 + 2 * (groverRange ε - 1) = 1 := by
            change groverRange ε - 1 = 0 at hM1; omega
          simp only [groverCircuit, groverQueryCount, M, Nat.one_ne_zero, heqT, ↓reduceIte]
        rw [hstep1, swapActiveParked_apply]
        have hj0 : j.1 = 0 := by omega
        simp [hM1, hj0, uniformFin]
        ring
      · have hstep1 : (groverCircuit inState hin G ε).step ⟨1, by
            change 1 < 1 + 2 * (M - 1) + 1; omega⟩ =
            (ctrlActiveLt M 0 (liftLeft (coordRefl G))).trans
              (swapActiveParked ((X × Bool) × Anc) M 0) := by
          have hne : (1 : ℕ) ≠ 1 + 2 * (groverRange ε - 1) := by
            change groverRange ε - 1 ≠ 0 at hM1; omega
          simp only [groverCircuit, groverQueryCount, M, Nat.one_ne_zero, hne, ↓reduceIte]
        rw [hstep1, LinearIsometryEquiv.trans_apply, swapActiveParked_apply]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceIte, le_refl, ctrlActiveLt_apply, lt_irrefl, pow_zero,
            tensorState_apply, uniformFin]
          change ψ_full.ofLp p * ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * inState.ofLp a) =
            (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (inState.ofLp a * ψ_full.ofLp p)
          ring
        · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
          have hnotle : ¬ j.1 ≤ 0 := not_le.mpr hjpos
          simp only [hj0, ↓reduceIte, hnotle, ctrlActiveLt_apply, hjpos, pow_zero,
            tensorState_apply, uniformFin]
          have hfac : (WithLp.toLp 2 fun a' =>
              ψ_full.ofLp a' * ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * inState.ofLp p)) =
              ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * inState.ofLp p) • ψ_full := by
            ext a'; simp [mul_comm]
          rw [hfac, map_smul]
          change ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * inState.ofLp p) *
              (liftLeft (coordRefl G) ψ_full).ofLp a =
            (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
              ((liftLeft (coordRefl G) ψ_full).ofLp a * inState.ofLp p)
          ring
  | succ r ih =>
      have hle1 : 1 + 2 * r ≤ groverQueryCount ε := by
        change 1 + 2 * r ≤ 1 + 2 * (M - 1); omega
      have hle2 : 2 + 2 * r ≤ groverQueryCount ε := by
        change 2 + 2 * r ≤ 1 + 2 * (M - 1); omega
      have hih := ih (Nat.le_of_succ_le hr)
      have hmid : ∀ (a : (X × Bool) × Anc) (j : Fin M) (p : (X × Bool) × Anc),
          ((groverCircuit inState hin G ε).runPrefix Q (2 + 2 * r) hle2).ofLp (a, j, p) =
            (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
              if j.1 ≤ r then
                (Q.symm inState).ofLp a * ((D_op ^ j.1) ψ_full).ofLp p
              else
                (((stateRefl inState hin).trans negUnit)
                  (Q.symm (liftLeft (coordRefl G) ((D_op ^ r) ψ_full)))).ofLp a *
                    inState.ofLp p := by
        intro a j p
        have hstep2 : (groverCircuit inState hin G ε).step ⟨2 + 2 * r, by
            change 2 + 2 * r < 1 + 2 * (M - 1) + 1; omega⟩ =
            ctrlActiveLt M r ((stateRefl inState hin).trans negUnit) := by
          have hne0 : 2 + 2 * r ≠ 0 := by omega
          have hneT : 2 + 2 * r ≠ 1 + 2 * (groverRange ε - 1) := by omega
          have hmod : (2 + 2 * r) % 2 ≠ 1 := by omega
          have hdiv : (2 + 2 * r - 2) / 2 = r := by omega
          simp only [groverCircuit, groverQueryCount, M, hne0, hneT, hmod, hdiv, ↓reduceIte]
        have hisInv1 : (groverCircuit inState hin G ε).isInv ⟨1 + 2 * r, by
            change 1 + 2 * r < 1 + 2 * (M - 1); omega⟩ = true := by
          have hmod : (1 + 2 * r) % 2 = 1 := by omega
          simp [groverCircuit, hmod]
        have hrun2 : (groverCircuit inState hin G ε).runPrefix Q (2 + 2 * r) hle2 =
            (groverCircuit inState hin G ε).step ⟨2 + 2 * r, by
              change 2 + 2 * r < 1 + 2 * (M - 1) + 1; omega⟩
              (liftLeft (if (groverCircuit inState hin G ε).isInv ⟨1 + 2 * r, by
                  change 1 + 2 * r < 1 + 2 * (M - 1); omega⟩ then Q.symm else Q)
                ((groverCircuit inState hin G ε).runPrefix Q (1 + 2 * r) hle1)) := by
          have h2eq : (2 + 2 * r : ℕ) = (1 + 2 * r) + 1 := by omega
          simpa only [h2eq] using
            (groverCircuit inState hin G ε).runPrefix_succ Q (1 + 2 * r) (by
              change (1 + 2 * r) + 1 ≤ 1 + 2 * (M - 1); omega)
        rw [hrun2, hstep2, hisInv1]
        simp only [↓reduceIte, ctrlActiveLt_apply]
        by_cases hj : j.1 ≤ r
        · have hnotlt : ¬ r < j.1 := not_lt.mpr hj
          simp only [hj, hnotlt, ↓reduceIte, liftLeft_apply]
          have hslice : (WithLp.toLp 2 fun a' =>
              ((groverCircuit inState hin G ε).runPrefix Q (1 + 2 * r) hle1).ofLp (a', j, p)) =
              ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ((D_op ^ j.1) ψ_full).ofLp p) • inState := by
            ext a'
            rw [hih a' j p]
            simp only [hj, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hslice, map_smul]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          ring
        · have hlt : r < j.1 := not_le.mp hj
          simp only [hj, hlt, ↓reduceIte]
          have hsliceQ : ∀ a' : (X × Bool) × Anc,
              (liftLeft Q.symm ((groverCircuit inState hin G ε).runPrefix Q (1 + 2 * r) hle1)).ofLp
                (a', j, p) =
              ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * inState.ofLp p) *
                (Q.symm (liftLeft (coordRefl G) ((D_op ^ r) ψ_full))).ofLp a' := by
            intro a'
            rw [liftLeft_apply]
            have hslice : (WithLp.toLp 2 fun a'' =>
                ((groverCircuit inState hin G ε).runPrefix Q (1 + 2 * r) hle1).ofLp (a'', j, p)) =
                ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * inState.ofLp p) •
                  (liftLeft (coordRefl G) ((D_op ^ r) ψ_full)) := by
              ext a''
              rw [hih a'' j p]
              simp only [hj, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
              ring
            rw [hslice, map_smul]
            rfl
          simp_rw [hsliceQ]
          rw [hlinSlice]
          ring
      have hbefore : ∀ (a : (X × Bool) × Anc) (j : Fin M) (p : (X × Bool) × Anc),
          (liftLeft Q ((groverCircuit inState hin G ε).runPrefix Q (2 + 2 * r) hle2)).ofLp
              (a, j, p) =
            (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
              if j.1 ≤ r then
                inState.ofLp a * ((D_op ^ j.1) ψ_full).ofLp p
              else
                ((D_op ^ (r + 1)) ψ_full).ofLp a * inState.ofLp p := by
        intro a j p
        rw [liftLeft_apply]
        by_cases hj : j.1 ≤ r
        · have hslice : (WithLp.toLp 2 fun a' =>
              ((groverCircuit inState hin G ε).runPrefix Q (2 + 2 * r) hle2).ofLp (a', j, p)) =
              ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ((D_op ^ j.1) ψ_full).ofLp p) • (Q.symm inState) := by
            ext a'
            rw [hmid a' j p]
            simp only [hj, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hslice, map_smul, Q.apply_symm_apply]
          simp only [hj, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          ring
        · have hslice : (WithLp.toLp 2 fun a' =>
              ((groverCircuit inState hin G ε).runPrefix Q (2 + 2 * r) hle2).ofLp (a', j, p)) =
              ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * inState.ofLp p) •
                (((stateRefl inState hin).trans negUnit)
                  (Q.symm (liftLeft (coordRefl G) ((D_op ^ r) ψ_full)))) := by
            ext a'
            rw [hmid a' j p]
            simp only [hj, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            ring
          have hQneg : Q (((stateRefl inState hin).trans negUnit)
              (Q.symm (liftLeft (coordRefl G) ((D_op ^ r) ψ_full)))) =
              (D_op ^ (r + 1)) ψ_full := by
            have hpow : (D_op ^ (r + 1)) ψ_full = D_op ((D_op ^ r) ψ_full) := by
              rw [pow_succ']; rfl
            rw [hpow, hDfact]
            simp only [LinearIsometryEquiv.trans_apply, negUnit_apply, map_neg]
          rw [hslice, map_smul, hQneg]
          simp only [hj, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          ring
      intro a j p
      have hrun3 : (groverCircuit inState hin G ε).runPrefix Q (1 + 2 * (r + 1)) (by
          change 1 + 2 * (r + 1) ≤ 1 + 2 * (M - 1); omega) =
          (groverCircuit inState hin G ε).step ⟨1 + 2 * (r + 1), by
            change 1 + 2 * (r + 1) < 1 + 2 * (M - 1) + 1; omega⟩
            (liftLeft (if (groverCircuit inState hin G ε).isInv ⟨2 + 2 * r, by
                change 2 + 2 * r < 1 + 2 * (M - 1); omega⟩ then Q.symm else Q)
              ((groverCircuit inState hin G ε).runPrefix Q (2 + 2 * r) hle2)) := by
        have h3eq : (1 + 2 * (r + 1) : ℕ) = (2 + 2 * r) + 1 := by omega
        simpa only [h3eq] using
          (groverCircuit inState hin G ε).runPrefix_succ Q (2 + 2 * r) (by
            change (2 + 2 * r) + 1 ≤ 1 + 2 * (M - 1); omega)
      have hisInv2 : (groverCircuit inState hin G ε).isInv ⟨2 + 2 * r, by
          change 2 + 2 * r < 1 + 2 * (M - 1); omega⟩ = false := by
        simp only [groverCircuit]
        split_ifs
        · rfl
        · rw [decide_eq_false_iff_not]; omega
      rw [hrun3, hisInv2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlast : r + 1 = M - 1
      · have hstep3 : (groverCircuit inState hin G ε).step ⟨1 + 2 * (r + 1), by
            change 1 + 2 * (r + 1) < 1 + 2 * (M - 1) + 1; omega⟩ =
            swapActiveParked ((X × Bool) × Anc) M (M - 1) := by
          have heqT : 1 + 2 * (r + 1) = 1 + 2 * (groverRange ε - 1) := by
            change r + 1 = groverRange ε - 1 at hlast; omega
          have hne0 : 1 + 2 * (groverRange ε - 1) ≠ 0 := by omega
          simp only [groverCircuit, groverQueryCount, M, heqT, hne0, ↓reduceIte]
        rw [hstep3, swapActiveParked_apply]
        have hjle : j.1 ≤ r + 1 := by omega
        by_cases hjeq : j.1 = M - 1
        · simp only [hjeq, ↓reduceIte]
          rw [hbefore p j a]
          split_ifs <;> first | omega | (rw [hlast]; ring)
        · have hjler : j.1 ≤ r := by omega
          simp only [hjeq, ↓reduceIte, hjle]
          rw [hbefore a j p]
          simp only [hjler, ↓reduceIte]
      · have hstep3 : (groverCircuit inState hin G ε).step ⟨1 + 2 * (r + 1), by
            change 1 + 2 * (r + 1) < 1 + 2 * (M - 1) + 1; omega⟩ =
            (ctrlActiveLt M (r + 1) (liftLeft (coordRefl G))).trans
              (swapActiveParked ((X × Bool) × Anc) M (r + 1)) := by
          have hne0 : 1 + 2 * (r + 1) ≠ 0 := by omega
          have hneT : 1 + 2 * (r + 1) ≠ 1 + 2 * (groverRange ε - 1) := by
            change r + 1 ≠ groverRange ε - 1 at hlast; omega
          have hmod : (1 + 2 * (r + 1)) % 2 = 1 := by omega
          have hdiv : (1 + 2 * (r + 1) - 1) / 2 = r + 1 := by omega
          simp only [groverCircuit, groverQueryCount, M, hne0, hneT, hmod, hdiv, ↓reduceIte]
        rw [hstep3, LinearIsometryEquiv.trans_apply, swapActiveParked_apply]
        by_cases hjeq : j.1 = r + 1
        · simp only [hjeq, ↓reduceIte, ctrlActiveLt_apply, lt_irrefl]
          rw [hbefore p j a]
          split_ifs <;> first | omega | ring
        · simp only [hjeq, ↓reduceIte, ctrlActiveLt_apply]
          by_cases hjler : j.1 ≤ r
          · have hjle' : j.1 ≤ r + 1 := by omega
            have hnotlt : ¬ r + 1 < j.1 := by omega
            simp only [hjle', hnotlt, ↓reduceIte]
            rw [hbefore a j p]
            simp only [hjler, ↓reduceIte]
          · have hlt : r + 1 < j.1 := by omega
            have hnotle' : ¬ j.1 ≤ r + 1 := not_le.mpr hlt
            simp only [hlt, hnotle', ↓reduceIte]
            have hslice : (WithLp.toLp 2 fun a' =>
                (liftLeft Q ((groverCircuit inState hin G ε).runPrefix Q (2 + 2 * r) hle2)).ofLp
                  (a', j, p)) =
                ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * inState.ofLp p) • ((D_op ^ (r + 1)) ψ_full) := by
              ext a'
              rw [hbefore a' j p]
              simp only [hjler, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
              ring
            rw [hslice, map_smul]
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            ring

/-- Exact final-state formula for `groverCircuit.run Q`. -/
theorem groverCircuit_run_apply [DecidableEq X]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q)
    (G : Finset (X × Bool)) (ε : ℝ)
    (a : (X × Bool) × Anc) (j : Fin (groverRange ε)) (xb : X × Bool) (anc : Anc) :
    ((groverCircuit inState hin G ε).run Q).ofLp (a, j, (xb, anc)) =
      (((Real.sqrt (groverRange ε))⁻¹ : ℝ) : ℂ) * inState.ofLp a *
        ((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ j.1)
          (quantumSample D c)).ofLp xb * anc0.ofLp anc := by
  classical
  have hodd := groverCircuit_runPrefix_odd hin hanc hQ G ε (groverRange ε - 1) le_rfl a j (xb, anc)
  have hjle : j.1 ≤ groverRange ε - 1 := Nat.le_pred_of_lt j.2
  simp only [hjle, ↓reduceIte] at hodd
  rw [QuantumOracleCircuit.run_eq_runPrefix]
  change ((groverCircuit inState hin G ε).runPrefix Q (1 + 2 * (groverRange ε - 1)) le_rfl).ofLp
    (a, j, (xb, anc)) = _
  rw [hodd, groverOp_pow_tensorState D c G hanc j.1, tensorState_apply]
  ring

/-- Exact output probability of `groverCircuit` at any labelled pair `(x, b)`: the uniform average
over `j < M` of the `j`-iteration Grover measurement probability. -/
theorem groverCircuit_outputPMF_apply [DecidableEq X]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q)
    (G : Finset (X × Bool)) (ε : ℝ) (xb : X × Bool) :
    (groverCircuit inState hin G ε).outputPMF Q xb =
      ENNReal.ofReal
        ((∑ j ∈ range (groverRange ε),
          ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ j)
            (quantumSample D c)).ofLp xb‖ ^ 2) / groverRange ε) := by
  rw [QuantumOracleCircuit.outputPMF_eq_measureOut, measureOut_eq_ofReal_measureProb]
  congr 1
  unfold measureProb
  set M := groverRange ε
  have hfilt : (univ.filter fun q : ((X × Bool) × Anc) × GroverWork X Anc M =>
      (groverCircuit inState hin G ε).out q = xb) =
      univ.filter fun q => q.2.2.1 = xb := rfl
  rw [hfilt, sum_filter, Fintype.sum_prod_type]
  have hsum_w : ∀ a : (X × Bool) × Anc,
      ∑ w : GroverWork X Anc M,
        (if w.2.1 = xb then ‖((groverCircuit inState hin G ε).run Q) (a, w)‖ ^ 2 else 0) =
      ∑ j : Fin M,
        ((M : ℝ)⁻¹ * ‖inState.ofLp a‖ ^ 2 *
          ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ j.1)
            (quantumSample D c)).ofLp xb‖ ^ 2) := by
    intro a
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single xb]
    · simp only [↓reduceIte]
      have hterm : ∀ anc : Anc,
          ‖((groverCircuit inState hin G ε).run Q) (a, j, xb, anc)‖ ^ 2 =
          ((M : ℝ)⁻¹ * ‖inState.ofLp a‖ ^ 2 * ‖anc0.ofLp anc‖ ^ 2) *
            ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ j.1)
              (quantumSample D c)).ofLp xb‖ ^ 2 := by
        intro anc
        rw [groverCircuit_run_apply hin hanc hQ G ε a j xb anc]
        simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg (groverRange ε))]
        dsimp only [M]
        ring
      simp_rw [hterm, ← sum_mul]
      congr 1
      rw [← mul_sum, ← EuclideanSpace.norm_sq_eq, hanc, one_pow, mul_one]
    · intro xb' _ hne; simp [hne]
    · intro h; exact absurd (mem_univ xb) h
  rw [sum_congr rfl fun a _ => hsum_w a]
  rw [sum_comm]
  have hsum_a : ∀ j : Fin M,
      ∑ a : (X × Bool) × Anc, (M : ℝ)⁻¹ * ‖inState.ofLp a‖ ^ 2 *
        ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ j.1)
          (quantumSample D c)).ofLp xb‖ ^ 2 =
      (M : ℝ)⁻¹ *
        ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ j.1)
          (quantumSample D c)).ofLp xb‖ ^ 2 := by
    intro j
    rw [← sum_mul, ← mul_sum, ← EuclideanSpace.norm_sq_eq, hin, one_pow, mul_one]
  rw [sum_congr rfl fun j _ => hsum_a j, ← mul_sum, inv_mul_eq_div]
  dsimp only [M]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ j)
      (quantumSample D c)).ofLp xb‖ ^ 2)
    (groverRange ε)

/-- Exact probability that Algorithm 1 outputs a good pair `(x, b) ∈ G`:
`p_s(θ) = (1 / M) ∑_{j < M} sin²((2j + 1) θ)`. -/
theorem groverCircuit_success_prob_eq [DecidableEq X]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q)
    (G : Finset (X × Bool)) (ε : ℝ) :
    ((groverCircuit inState hin G ε).outputPMF Q).toOuterMeasure (G : Set (X × Bool)) =
      ENNReal.ofReal
        ((∑ j ∈ range (groverRange ε),
          Real.sin ((2 * j + 1) * groverTheta D c G) ^ 2) / groverRange ε) := by
  rw [PMF.toOuterMeasure_apply_fintype]
  have hsumG : ∑ xb : X × Bool, (G : Set (X × Bool)).indicator
      (⇑((groverCircuit inState hin G ε).outputPMF Q)) xb =
      ∑ xb ∈ G, (groverCircuit inState hin G ε).outputPMF Q xb := by
    rw [← sum_subset (subset_univ G) (fun xb _ hxb => by simp [Set.indicator, hxb])]
    exact sum_congr rfl fun xb hxb => by simp [Set.indicator, hxb]
  rw [hsumG]
  simp_rw [groverCircuit_outputPMF_apply hin hanc hQ G ε]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  congr 1
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact measureProb_groverOp_pow_good D c G j

/-- Algorithm 1 never outputs a mislabelled pair `(x, b)` with `b ≠ c x`. -/
theorem groverCircuit_outputPMF_eq_zero_of_ne [DecidableEq X]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q)
    (G : Finset (X × Bool)) (ε : ℝ) {x : X} {b : Bool} (hbc : b ≠ c x) :
    (groverCircuit inState hin G ε).outputPMF Q (x, b) = 0 := by
  rw [groverCircuit_outputPMF_apply hin hanc hQ G ε (x, b)]
  simp [norm_sq_groverOp_pow_quantumSample, hbc]

/-! ### Theorem 3.2(ii) and (iii): Success probability and conditional distribution -/

/-- Boyer–Brassard–Høyer–Tapp lower bound (Theorem 3.2(ii)): if `M ≥ 2 / √ε` and `sin θ ≥ √ε`
with `θ ∈ [0, π/2]`, then the average success probability `(1/M) ∑_{j < M} sin²((2j+1)θ)` is at
least `1 / 4` (and in particular at least `9 / 100 = 0.09`). -/
theorem avg_sin_sq_ge_quarter {M : ℕ} {θ ε : ℝ} (hε : 0 < ε) (hM : 2 / Real.sqrt ε ≤ M)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) (hsin : Real.sqrt ε ≤ Real.sin θ) :
    (1 / 4 : ℝ) ≤ (∑ j ∈ range M, Real.sin ((2 * j + 1) * θ) ^ 2) / M := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hMpos_real : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hMpos : 0 < M := Nat.cast_pos.mp hMpos_real
  rcases eq_or_lt_of_le hθpi with rfl | hθlt
  · have hone : ∀ j : ℕ, Real.sin ((2 * (j : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := fun j => by
      rw [Real.sin_sq, show (2 * (j : ℝ) + 1) * (Real.pi / 2) = j * Real.pi + Real.pi / 2 by
        ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
      ring
    simp only [hone, sum_const, card_range, nsmul_eq_mul, mul_one, div_self hMpos_real.ne']
    norm_num
  have hθpos : 0 < θ := by
    by_contra h
    have h0 : θ = 0 := le_antisymm (not_lt.mp h) hθ0
    rw [h0, Real.sin_zero] at hsin
    linarith
  have hsin2_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  by_cases h1 : θ ≤ Real.pi / 4
  · have hcos : (1 / 2 : ℝ) ≤ Real.cos θ := by
      have hle : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn ⟨hθ0, by linarith⟩ ⟨by positivity, by linarith⟩ h1
      rw [Real.cos_pi_div_four] at hle
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
      linarith
    have hMsin : (1 : ℝ) ≤ M * Real.sin (2 * θ) := by
      rw [Real.sin_two_mul]
      have hMθ : 2 / Real.sin θ ≤ M := by
        calc 2 / Real.sin θ ≤ 2 / Real.sqrt ε := by gcongr
          _ ≤ M := hM
      have hMθ' : 2 ≤ M * Real.sin θ := (div_le_iff₀ (by linarith)).mp hMθ
      calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
        _ ≤ (M * Real.sin θ) * Real.cos θ := mul_le_mul hMθ' hcos (by norm_num) (by positivity)
        _ ≤ 2 * ((M * Real.sin θ) * Real.cos θ) := by
            have hnn : 0 ≤ (M * Real.sin θ) * Real.cos θ :=
              mul_nonneg (by positivity) (by linarith)
            linarith
        _ = M * (2 * Real.sin θ * Real.cos θ) := by ring
    have hbound := Cslib.Quantum.le_sum_sin_sq θ M hsin2_pos
    rw [le_div_iff₀ hMpos_real]
    have hinv : 1 / (4 * Real.sin (2 * θ)) ≤ M / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  · push Not at h1
    by_cases h2 : θ ≤ (1 / 2 - 1 / (4 * M)) * Real.pi
    · have hu0 : 0 ≤ Real.pi - 2 * θ := by linarith
      have hupi : Real.pi - 2 * θ ≤ Real.pi / 2 := by linarith
      have hlin : (2 / Real.pi) * (Real.pi - 2 * θ) ≤ Real.sin (Real.pi - 2 * θ) :=
        Real.mul_le_sin hu0 hupi
      rw [Real.sin_pi_sub] at hlin
      have hgap : Real.pi / (2 * M) ≤ Real.pi - 2 * θ := by
        have : 2 * θ ≤ Real.pi - Real.pi / (2 * M) := by
          calc 2 * θ ≤ 2 * ((1 / 2 - 1 / (4 * M)) * Real.pi) := by linarith
            _ = Real.pi - Real.pi / (2 * M) := by field_simp; ring
        linarith
      have hsin_ge : 1 / (M : ℝ) ≤ Real.sin (2 * θ) := by
        calc 1 / (M : ℝ) = (2 / Real.pi) * (Real.pi / (2 * M)) := by
              field_simp [Real.pi_pos.ne', hMpos_real.ne']
          _ ≤ (2 / Real.pi) * (Real.pi - 2 * θ) := by gcongr
          _ ≤ Real.sin (2 * θ) := hlin
      have hMsin : (1 : ℝ) ≤ M * Real.sin (2 * θ) := by
        have := (div_le_iff₀ hMpos_real).mp hsin_ge
        linarith
      have hbound := Cslib.Quantum.le_sum_sin_sq θ M hsin2_pos
      rw [le_div_iff₀ hMpos_real]
      have hinv : 1 / (4 * Real.sin (2 * θ)) ≤ M / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        linarith
      linarith
    · push Not at h2
      rw [Cslib.Quantum.sum_sin_sq_div θ hMpos hsin2_pos.ne']
      have h4M_lo : (2 * (M : ℝ) - 1) * Real.pi ≤ 4 * M * θ := by
        have hmul := mul_le_mul_of_nonneg_left h2.le (by positivity : (0 : ℝ) ≤ 4 * M)
        have hlhs : 4 * (M : ℝ) * ((1 / 2 - 1 / (4 * M)) * Real.pi) =
            (2 * (M : ℝ) - 1) * Real.pi := by
          field_simp [hMpos_real.ne']
          ring
        linarith
      have h4M_hi : 4 * (M : ℝ) * θ ≤ 2 * (M : ℝ) * Real.pi := by nlinarith
      set α := 4 * (M : ℝ) * θ - ((M - 1 : ℕ) : ℝ) * (2 * Real.pi)
      have hM1cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hMpos, Nat.cast_one]
      have hα_lo : Real.pi ≤ α := by
        simp only [α, hM1cast]; linarith
      have hα_hi : α ≤ 2 * Real.pi := by
        simp only [α, hM1cast]; linarith
      have hsin_eq : Real.sin (4 * (M : ℝ) * θ) = Real.sin α := by
        have harg : 4 * (M : ℝ) * θ = α + ((M - 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          simp only [α]; ring
        rw [harg, Real.sin_add_nat_mul_two_pi]
      have hsin_nonpos : Real.sin (4 * (M : ℝ) * θ) ≤ 0 := by
        rw [hsin_eq]
        have hsub : Real.sin (α - Real.pi) = -Real.sin α := Real.sin_sub_pi α
        have hnn : 0 ≤ Real.sin (α - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      have hquot : Real.sin (4 * (M : ℝ) * θ) / (4 * M * Real.sin (2 * θ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hsin_nonpos (by positivity)
      linarith

/-- **Theorem 3.2(ii)** (`thm:Grover_promises`): if `P_{X∼D}[(X, c X) ∈ G] ≥ ε` (`ε > 0`), then
Algorithm 1 outputs a good labelled example `(x, c x) ∈ G` with probability at least `1/4`
(and hence at least `0.09`). -/
theorem groverCircuit_success_prob_ge_quarter [DecidableEq X]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q)
    (G : Finset (X × Bool)) {ε : ℝ} (hε : 0 < ε) (hgood : ε ≤ goodProb D c G) :
    ENNReal.ofReal (1 / 4) ≤
      ((groverCircuit inState hin G ε).outputPMF Q).toOuterMeasure (G : Set (X × Bool)) := by
  rw [groverCircuit_success_prob_eq hin hanc hQ G ε]
  refine ENNReal.ofReal_le_ofReal ?_
  exact avg_sin_sq_ge_quarter hε (two_div_sqrt_le_groverRange ε)
    (groverTheta_nonneg D c G) (groverTheta_le_pi_div_two D c G)
    (by rw [sin_groverTheta]; exact Real.sqrt_le_sqrt hgood)

/-- Paper-constant form of **Theorem 3.2(ii)** (`p = 0.09`). -/
theorem groverCircuit_success_prob_ge [DecidableEq X]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q)
    (G : Finset (X × Bool)) {ε : ℝ} (hε : 0 < ε) (hgood : ε ≤ goodProb D c G) :
    ENNReal.ofReal (9 / 100) ≤
      ((groverCircuit inState hin G ε).outputPMF Q).toOuterMeasure (G : Set (X × Bool)) :=
  (ENNReal.ofReal_le_ofReal (by norm_num)).trans
    (groverCircuit_success_prob_ge_quarter hin hanc hQ G hε hgood)

/-- **Theorem 3.2(iii)** (`thm:Grover_promises`): whenever `P[(X, c X) ∈ G] > 0`, Algorithm 1
succeeds with strictly positive probability, and conditional on succeeding, outputs `(x, c x) ∈ G`
with exact probability `D(x) / P[(X, c X) ∈ G]`. -/
theorem groverCircuit_cond_prob [DecidableEq X]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q)
    (G : Finset (X × Bool)) (ε : ℝ) (hpos : 0 < goodProb D c G) :
    0 < (((groverCircuit inState hin G ε).outputPMF Q).toOuterMeasure
        (G : Set (X × Bool))).toReal ∧
      ∀ x : X, (x, c x) ∈ G →
        (((groverCircuit inState hin G ε).outputPMF Q (x, c x)).toReal) /
          (((groverCircuit inState hin G ε).outputPMF Q).toOuterMeasure
            (G : Set (X × Bool))).toReal =
          (D x).toReal / goodProb D c G := by
  set M := groverRange ε
  have hMpos : 0 < M := groverRange_pos ε
  have hMposR : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  set S := (∑ j ∈ range M, Real.sin ((2 * j + 1) * groverTheta D c G) ^ 2) / M
  have hSpos : 0 < S := by
    have h0mem : 0 ∈ range M := mem_range.mpr hMpos
    have h0term : Real.sin ((2 * (0 : ℕ) + 1) * groverTheta D c G) ^ 2 = goodProb D c G := by
      simp [sin_groverTheta, Real.sq_sqrt hpos.le]
    have hle : goodProb D c G ≤
        ∑ j ∈ range M, Real.sin ((2 * (j : ℝ) + 1) * groverTheta D c G) ^ 2 := by
      rw [← h0term]
      exact single_le_sum (f := fun j : ℕ => Real.sin ((2 * (j : ℝ) + 1) * groverTheta D c G) ^ 2)
        (fun j _ => sq_nonneg _) h0mem
    exact div_pos (hpos.trans_le hle) hMposR
  have hsucc : (((groverCircuit inState hin G ε).outputPMF Q).toOuterMeasure
      (G : Set (X × Bool))).toReal = S := by
    rw [groverCircuit_success_prob_eq hin hanc hQ G ε, ENNReal.toReal_ofReal hSpos.le]
  refine ⟨hsucc ▸ hSpos, fun x hx => ?_⟩
  rw [hsucc, groverCircuit_outputPMF_apply hin hanc hQ G ε (x, c x)]
  have hcoord : ∀ j : ℕ,
      ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ j)
          (quantumSample D c)).ofLp (x, c x)‖ ^ 2 =
      Real.sin ((2 * j + 1) * groverTheta D c G) ^ 2 * ((D x).toReal / goodProb D c G) := by
    intro j
    rw [norm_sq_groverOp_pow_quantumSample]
    simp [hx, hpos.ne']
  simp_rw [hcoord, ← sum_mul, mul_div_right_comm]
  rw [ENNReal.toReal_ofReal (mul_nonneg hSpos.le (div_nonneg ENNReal.toReal_nonneg hpos.le)),
    mul_div_cancel_left₀ _ hSpos.ne']

omit [Fintype X] [Fintype Anc] in
theorem groverQueryCount_pos (ε : ℝ) : 0 < groverQueryCount ε := by
  unfold groverQueryCount; omega

theorem groverCircuit_out_apply [DecidableEq X]
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (G : Finset (X × Bool)) (ε : ℝ)
    (q : ((X × Bool) × Anc) × GroverWork X Anc (groverRange ε)) :
    (groverCircuit inState hin G ε).out q = q.2.2.1 := by
  rfl

theorem groverCircuit_isInv_congr [DecidableEq X]
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (G₁ G₂ : Finset (X × Bool)) (ε : ℝ) (t : Fin (groverQueryCount ε)) :
    (groverCircuit inState hin G₁ ε).isInv t = (groverCircuit inState hin G₂ ε).isInv t := by
  rfl

theorem groverCircuit_init_congr [DecidableEq X]
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (G₁ G₂ : Finset (X × Bool)) (ε : ℝ) :
    (groverCircuit inState hin G₁ ε).init = (groverCircuit inState hin G₂ ε).init := by
  rfl

end Algorithm1

end Papers.arxiv_2309_10887
