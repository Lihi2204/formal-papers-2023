module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabgyun Jeong, "Sample-size-reduction of
   quantum states for the noisy linear problem", arXiv:2301.02988v1,
   https://arxiv.org/abs/2301.02988v1, DOI: https://doi.org/10.1016/j.aop.2022.169215. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Noisy Linear Problem: QFT/BV Recovery, Test Candidate, and Proposition 4

This module formalizes the quantum noisy linear problem (NLP / LWE) algorithms and analysis of
`arXiv:2301.02988`:

- **Section II** (`main.tex:59-103`, Eqs. (1)–(4)): superposed quantum sample state `|ψ⟩_{DA}`,
  tensor-product QFT `QFT_q^{⊗(n+1)}` built directly from `Cslib.Quantum.qft`, Born-rule
  Bernstein–Vazirani (BV) measurement distribution, and the exact success probability lower bound
  `Pr[x' = x] ≥ (α / t) cos²(2πα)`.
- **Lemma 8** (`main.tex:394-404`): Test Candidate (`TC(x', M)`) acceptance probability:
  `1` if `x' = x̃`, and `≤ ((2t + 1) / q)^M` if `x' ≠ x̃`.
- **Lemma 9** (`main.tex:407-415`): BV success probability on a subset sample `|ψ_V⟩` (`≥ |V| /
  (20 t q^{m*})`) and on the full reduced sample `|ψ̃⟩` (`≥ 1 / (20 t) ≥ 1 / (20 t q^{m* - 1})`),
  together with a concrete counterexample (`lemma_9_counterexample_large_noise`) showing that a
  noise-vs-modulus condition (such as `6 t ≤ q`) is required.
- **Proposition 4** (`main.tex:170-206`): single-shot quantum recovery (`proposition_4_main`),
  boosted `NLP-A(L, M)` failure probability union bound (`proposition_4_nlp_algorithm_fail_bound`),
  high-probability recovery (`proposition_4_high_probability`), joint parameter existence
  (`proposition_4_exists_parameters`), and linearithmic sample-size reduction
  `⌈√(C d log d)⌉ < d` for sufficiently large `d` (`sample_size_reduction_lt`).
-/

public section

namespace Papers.arxiv_2301_02988

open scoped BigOperators Matrix Real NNReal ENNReal
open Cslib.Quantum Matrix

/-! ### Modular magnitude and finite-field helpers -/

/-- Symmetric modular magnitude `|z|_q = min(z.val, q - z.val)` in `ZMod q` (`main.tex:102,175`). -/
def modAbs {q : ℕ} (z : ZMod q) : ℕ :=
  min z.val (q - z.val)

theorem modAbs_zero (q : ℕ) : modAbs (0 : ZMod q) = 0 := by
  simp [modAbs]

theorem modAbs_le_val {q : ℕ} (z : ZMod q) : modAbs z ≤ z.val :=
  min_le_left _ _

theorem modAbs_neg {q : ℕ} [NeZero q] (z : ZMod q) : modAbs (-z) = modAbs z := by
  by_cases hz : z = 0
  · subst hz; simp [modAbs]
  have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero z).mp h))
  have hlt : z.val < q := z.val_lt
  have hneg : (-z).val = q - z.val := by
    rw [ZMod.neg_val']
    have hmod : (q - z.val) % q = q - z.val := Nat.mod_eq_of_lt (by omega)
    exact hmod
  simp only [modAbs, hneg]
  rw [Nat.sub_sub_self hlt.le, min_comm]

/-- Every element `z : ZMod q` has a signed integer representative `k` with `|k| = modAbs z`. -/
theorem exists_int_rep_modAbs {q : ℕ} [NeZero q] (z : ZMod q) :
    ∃ k : ℤ, (k : ZMod q) = z ∧ |k| = (modAbs z : ℤ) := by
  by_cases h : z.val ≤ q - z.val
  · refine ⟨(z.val : ℤ), by simp, ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg z.val)]
    simp [modAbs, min_eq_left h]
  · push Not at h
    have hlt : z.val < q := z.val_lt
    refine ⟨(z.val : ℤ) - (q : ℤ), ?_, ?_⟩
    · simp
    · have hneg : (z.val : ℤ) - (q : ℤ) ≤ 0 := by omega
      rw [abs_of_nonpos hneg]
      simp only [modAbs, min_eq_right h.le]
      omega

/-- At most `2 * t + 1` elements of `ZMod q` satisfy `modAbs z ≤ t`. -/
theorem card_filter_modAbs_le {q : ℕ} [NeZero q] (t : ℕ) :
    (Finset.univ.filter fun z : ZMod q => modAbs z ≤ t).card ≤ 2 * t + 1 := by
  let S : Finset ℤ := Finset.Icc (-(t : ℤ)) (t : ℤ)
  have hsub :
      (Finset.univ.filter fun z : ZMod q => modAbs z ≤ t) ⊆ S.image (Int.cast : ℤ → ZMod q) := by
    intro z hz
    have hle : modAbs z ≤ t := (Finset.mem_filter.mp hz).2
    obtain ⟨k, hk_eq, hk_abs⟩ := exists_int_rep_modAbs z
    rw [Finset.mem_image]
    refine ⟨k, ?_, hk_eq⟩
    rw [Finset.mem_Icc]
    have habs : |k| ≤ (t : ℤ) := by omega
    exact abs_le.mp habs
  calc (Finset.univ.filter fun z : ZMod q => modAbs z ≤ t).card
      ≤ (S.image (Int.cast : ℤ → ZMod q)).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = 2 * t + 1 := by
        dsimp only [S]
        rw [Int.card_Icc]
        omega

/-! ### Quantum sample state and tensor-product QFT -/

/-- Superposed quantum sample state
`|ψ_V⟩_{DA} = |V|^{-1/2} ∑_{a ∈ V} |a⟩_D |a · x + δ_a mod q⟩_A` (`main.tex:61,173,410`). -/
noncomputable def quantumSampleState {n q : ℕ}
    (V : Finset (Fin n → ZMod q)) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) :
    EuclideanSpace ℂ ((Fin n → ZMod q) × ZMod q) :=
  WithLp.toLp 2 fun p =>
    if p.1 ∈ V ∧ p.2 = dotProduct p.1 x + δ p.1 then (((Real.sqrt V.card)⁻¹ : ℝ) : ℂ) else 0

theorem norm_quantumSampleState {n q : ℕ} [NeZero q]
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) :
    ‖quantumSampleState V x δ‖ = 1 := by
  have hcard : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  have hsq : ‖quantumSampleState V x δ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [quantumSampleState, WithLp.ofLp_toLp]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin n → ZMod q,
        ∑ y : ZMod q, ‖if a ∈ V ∧ y = dotProduct a x + δ a then
            (((Real.sqrt V.card)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 =
          if a ∈ V then (V.card : ℝ)⁻¹ else 0 := by
      intro a
      by_cases ha : a ∈ V
      · simp only [ha, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (dotProduct a x + δ a)]
        · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
            Real.sq_sqrt hcard.le]
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [ha]
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard.ne']
  nlinarith [norm_nonneg (quantumSampleState V x δ)]

/-- The `(n + 1)`-register tensor-product QFT `QFT_q^{⊗ n} ⊗ QFT_q`, built directly from
`Cslib.Quantum.qft q` (`main.tex:89-90`). -/
noncomputable def qftTensorMatrix (n q : ℕ) [NeZero q] :
    Matrix ((Fin n → ZMod q) × ZMod q) ((Fin n → ZMod q) × ZMod q) ℂ :=
  Matrix.of fun p₁ p₂ =>
    (∏ j : Fin n, (qft q : Matrix (ZMod q) (ZMod q) ℂ) (p₁.1 j) (p₂.1 j)) *
      (qft q : Matrix (ZMod q) (ZMod q) ℂ) p₁.2 p₂.2

theorem qftTensorMatrix_mem_unitaryGroup (n q : ℕ) [NeZero q] :
    qftTensorMatrix n q ∈ Matrix.unitaryGroup ((Fin n → ZMod q) × ZMod q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hq : (qft q : Matrix (ZMod q) (ZMod q) ℂ) * (qft q : Matrix (ZMod q) (ZMod q) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (qft q).property
  have hq_entry : ∀ u v : ZMod q,
      ∑ w : ZMod q, (qft q : Matrix (ZMod q) (ZMod q) ℂ) u w *
          star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) v w) = if u = v then 1 else 0 := by
    intro u v
    have h := congrFun (congrFun hq u) v
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp only [Matrix.mul_apply, Matrix.one_apply]
  have hconj : ∀ x : (Fin n → ZMod q) × ZMod q,
      (qftTensorMatrix n q)ᴴ x (b', c') =
        star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) c' x.2) *
          ∏ j : Fin n, star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) (b' j) (x.1 j)) := by
    intro x
    simp only [Matrix.conjTranspose_apply, qftTensorMatrix, Matrix.of_apply, star_mul', star_prod]
    rw [mul_comm]
  have hqft_app : ∀ x : (Fin n → ZMod q) × ZMod q,
      qftTensorMatrix n q (b, c) x =
        (∏ j : Fin n, (qft q : Matrix (ZMod q) (ZMod q) ℂ) (b j) (x.1 j)) *
          (qft q : Matrix (ZMod q) (ZMod q) ℂ) c x.2 := fun _ => rfl
  have hstep : ∑ x : (Fin n → ZMod q) × ZMod q,
      qftTensorMatrix n q (b, c) x * (qftTensorMatrix n q)ᴴ x (b', c') =
      ∑ x : (Fin n → ZMod q) × ZMod q,
        ((∏ j : Fin n, (qft q : Matrix (ZMod q) (ZMod q) ℂ) (b j) (x.1 j)) *
          (qft q : Matrix (ZMod q) (ZMod q) ℂ) c x.2) *
        (star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) c' x.2) *
          ∏ j : Fin n, star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) (b' j) (x.1 j))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hconj x, hqft_app x]
  rw [hstep, Fintype.sum_prod_type]
  have hfact : ∀ a : Fin n → ZMod q,
      ∑ y : ZMod q,
          (∏ j : Fin n, (qft q : Matrix (ZMod q) (ZMod q) ℂ) (b j) (a j)) *
            (qft q : Matrix (ZMod q) (ZMod q) ℂ) c y *
          (star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) c' y) *
            ∏ j : Fin n, star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) (b' j) (a j))) =
        ((∏ j : Fin n, (qft q : Matrix (ZMod q) (ZMod q) ℂ) (b j) (a j) *
            star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) (b' j) (a j))) *
          ∑ y : ZMod q, (qft q : Matrix (ZMod q) (ZMod q) ℂ) c y *
            star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) c' y)) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hfact, ← Finset.sum_mul, hq_entry c c']
  have hprod : ∑ a : Fin n → ZMod q,
      ∏ j : Fin n, (qft q : Matrix (ZMod q) (ZMod q) ℂ) (b j) (a j) *
        star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) (b' j) (a j)) =
      ∏ j : Fin n, ∑ w : ZMod q, (qft q : Matrix (ZMod q) (ZMod q) ℂ) (b j) w *
        star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) (b' j) w) :=
    (Fintype.prod_sum fun j w => (qft q : Matrix (ZMod q) (ZMod q) ℂ) (b j) w *
      star ((qft q : Matrix (ZMod q) (ZMod q) ℂ) (b' j) w)).symm
  rw [hprod]
  simp_rw [hq_entry]
  by_cases hbc : (b, c) = (b', c')
  · rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
    simp
  · simp only [hbc, ↓reduceIte]
    by_cases hc : c = c'
    · subst hc
      have hb : b ≠ b' := fun h => hbc (by simp [h])
      obtain ⟨j0, hj0⟩ : ∃ j : Fin n, b j ≠ b' j := Function.ne_iff.mp hb
      have hzero : ∏ j : Fin n, (if b j = b' j then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])
      rw [hzero, zero_mul]
    · simp [hc]

/-- The post-QFT quantum state `(QFT_q^{⊗ n} ⊗ QFT_q) |ψ_V⟩_{DA}` (`main.tex:89-90`). -/
noncomputable def bvPostQFTState {n q : ℕ} [NeZero q]
    (V : Finset (Fin n → ZMod q)) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) :
    EuclideanSpace ℂ ((Fin n → ZMod q) × ZMod q) :=
  Matrix.toEuclideanLin (qftTensorMatrix n q) (quantumSampleState V x δ)

theorem norm_bvPostQFTState {n q : ℕ} [NeZero q]
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) :
    ‖bvPostQFTState V x δ‖ = 1 := by
  have hU := qftTensorMatrix_mem_unitaryGroup n q
  have hU' : (qftTensorMatrix n q)ᴴ * qftTensorMatrix n q = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖bvPostQFTState V x δ‖ ^ 2 = ‖quantumSampleState V x δ‖ ^ 2 := by
    have hinner : inner ℂ (bvPostQFTState V x δ) (bvPostQFTState V x δ) =
        inner ℂ (quantumSampleState V x δ) (quantumSampleState V x δ) := by
      have hmul : (bvPostQFTState V x δ).ofLp =
          qftTensorMatrix n q *ᵥ (quantumSampleState V x δ).ofLp := rfl
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, hmul,
        Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU',
        Matrix.one_mulVec, dotProduct_comm]
    have hre := congrArg Complex.re hinner
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  rw [norm_quantumSampleState hV] at hsq
  nlinarith [norm_nonneg (bvPostQFTState V x δ)]

/-- Exact amplitude formula for the post-QFT state (`main.tex:90`). -/
theorem bvPostQFTState_apply {n q : ℕ} [NeZero q]
    (V : Finset (Fin n → ZMod q)) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) (b : Fin n → ZMod q) (c : ZMod q) :
    (bvPostQFTState V x δ).ofLp (b, c) =
      ((((Real.sqrt V.card)⁻¹ * (Real.sqrt q)⁻¹ ^ (n + 1) : ℝ)) : ℂ) *
        ∑ a ∈ V, ZMod.stdAddChar (dotProduct a (b + c • x) + c * δ a) := by
  change (qftTensorMatrix n q *ᵥ (quantumSampleState V x δ).ofLp) (b, c) = _
  conv_lhs => simp only [Matrix.mulVec, dotProduct]
  have hqft_app : ∀ x : (Fin n → ZMod q) × ZMod q,
      qftTensorMatrix n q (b, c) x =
        (∏ j : Fin n, (qft q : Matrix (ZMod q) (ZMod q) ℂ) (b j) (x.1 j)) *
          (qft q : Matrix (ZMod q) (ZMod q) ℂ) c x.2 := fun _ => rfl
  simp_rw [hqft_app]
  simp only [quantumSampleState, WithLp.ofLp_toLp]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a : Fin n → ZMod q,
      ∑ y : ZMod q,
          (∏ j : Fin n, (qft q : Matrix (ZMod q) (ZMod q) ℂ) (b j) (a j)) *
            (qft q : Matrix (ZMod q) (ZMod q) ℂ) c y *
          (if a ∈ V ∧ y = dotProduct a x + δ a then (((Real.sqrt V.card)⁻¹ : ℝ) : ℂ) else 0) =
        if a ∈ V then
          ((((Real.sqrt V.card)⁻¹ * (Real.sqrt q)⁻¹ ^ (n + 1) : ℝ)) : ℂ) *
            ZMod.stdAddChar (dotProduct a (b + c • x) + c * δ a)
        else 0 := by
    intro a
    by_cases ha : a ∈ V
    · simp only [ha, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (dotProduct a x + δ a)]
      · simp only [↓reduceIte, qft_apply, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        have hsum_prod : ∀ s : Finset (Fin n),
            ∏ j ∈ s, ZMod.stdAddChar (b j * a j) = ZMod.stdAddChar (∑ j ∈ s, b j * a j) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons j s hjs ih =>
            rw [Finset.prod_cons, Finset.sum_cons, AddChar.map_add_eq_mul, ih]
        have hchar : (∏ j : Fin n, ZMod.stdAddChar (b j * a j)) *
            ZMod.stdAddChar (c * (dotProduct a x + δ a)) =
            ZMod.stdAddChar (dotProduct a (b + c • x) + c * δ a) := by
          rw [hsum_prod, ← AddChar.map_add_eq_mul]
          congr 1
          simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib, Finset.mul_sum]
          have h1 : ∑ j : Fin n, b j * a j = ∑ j : Fin n, a j * b j :=
            Finset.sum_congr rfl fun j _ => mul_comm _ _
          have h2 : ∑ j : Fin n, c * (a j * x j) = ∑ j : Fin n, a j * (c * x j) :=
            Finset.sum_congr rfl fun j _ => by ring
          rw [h1, h2]
          ring
        rw [← hchar]
        push_cast
        rw [pow_succ]
        ring
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [ha]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

/-! ### Born-rule Bernstein–Vazirani measurement distribution -/

/-- Computational-basis Born-rule measurement distribution of `bvPostQFTState V x δ`. -/
noncomputable def bvMeasurePMF {n q : ℕ} [NeZero q]
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) :
    PMF ((Fin n → ZMod q) × ZMod q) :=
  PMF.ofFintype (fun p => ENNReal.ofReal (‖(bvPostQFTState V x δ).ofLp p‖ ^ 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => sq_nonneg _)]
    have hsum : ∑ p : (Fin n → ZMod q) × ZMod q, ‖(bvPostQFTState V x δ).ofLp p‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_bvPostQFTState hV, one_pow]
    rw [hsum, ENNReal.ofReal_one])

/-- Output distribution of the Bernstein–Vazirani algorithm on `|ψ_V⟩`: measure `(b, c)` and
output `some (-c⁻¹ • b)` if `c ≠ 0`, else `none` (`main.tex:95-101`). -/
noncomputable def bvOutcomePMF {n q : ℕ} [Fact (Nat.Prime q)]
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) :
    PMF (Option (Fin n → ZMod q)) :=
  (bvMeasurePMF hV x δ).map fun p => if p.2 = 0 then none else some (-(p.2⁻¹ • p.1))

/-- Exact probability that the BV algorithm outputs the secret `x` (`main.tex:99`, Eq. (4)). -/
theorem bvOutcomePMF_some_eq {n q : ℕ} [Fact (Nat.Prime q)]
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) :
    (bvOutcomePMF hV x δ (some x)).toReal =
      ((V.card : ℝ) * (q : ℝ) ^ (n + 1))⁻¹ *
        ∑ c ∈ Finset.univ.filter (fun c : ZMod q => c ≠ 0),
          ‖∑ a ∈ V, ZMod.stdAddChar (c * δ a)‖ ^ 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hV_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  have hcoeff_sq : (((Real.sqrt V.card)⁻¹ * (Real.sqrt q)⁻¹ ^ (n + 1)) : ℝ) ^ 2 =
      ((V.card : ℝ) * (q : ℝ) ^ (n + 1))⁻¹ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hV_pos.le, ← pow_mul, mul_comm (n + 1) 2, pow_mul,
      inv_pow, Real.sq_sqrt hq_pos.le, inv_pow, ← mul_inv]
  rw [bvOutcomePMF, PMF.map_apply, tsum_fintype]
  have hpre : ∀ p : (Fin n → ZMod q) × ZMod q,
      (if some x = (if p.2 = 0 then none else some (-(p.2⁻¹ • p.1))) then
          bvMeasurePMF hV x δ p else 0) =
        if p.2 ≠ 0 ∧ p.1 = -(p.2 • x) then bvMeasurePMF hV x δ p else 0 := by
    rintro ⟨b, c⟩
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte, Option.some.injEq, ne_eq, not_false_eq_true, true_and]
      have hiff : x = -(c⁻¹ • b) ↔ b = -(c • x) := by
        constructor
        · intro hx
          have h1 : c • x = c • (-(c⁻¹ • b)) := congrArg (c • ·) hx
          rw [smul_neg, smul_smul, mul_inv_cancel₀ hc, one_smul] at h1
          have h2 := congrArg Neg.neg h1
          simpa using h2.symm
        · intro hb
          rw [hb, smul_neg, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_neg]
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  have hsum_pre :
      (∑ p : (Fin n → ZMod q) × ZMod q,
        @ite ℝ≥0∞ (some x = if p.2 = 0 then none else some (-(p.2⁻¹ • p.1)))
          (Classical.propDecidable _) (bvMeasurePMF hV x δ p) 0) =
      ∑ p : (Fin n → ZMod q) × ZMod q,
        if p.2 ≠ 0 ∧ p.1 = -(p.2 • x) then bvMeasurePMF hV x δ p else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hpre p]
    split_ifs <;> rfl
  rw [hsum_pre, Fintype.sum_prod_type_right]
  have hinner : ∀ c : ZMod q,
      ∑ b : Fin n → ZMod q,
          (if c ≠ 0 ∧ b = -(c • x) then bvMeasurePMF hV x δ (b, c) else 0) =
        if c ≠ 0 then bvMeasurePMF hV x δ (-(c • x), c) else 0 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (-(c • x))]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, ← Finset.sum_filter]
  have hterm : ∀ c : ZMod q,
      bvMeasurePMF hV x δ (-(c • x), c) =
        ENNReal.ofReal (((V.card : ℝ) * (q : ℝ) ^ (n + 1))⁻¹ *
          ‖∑ a ∈ V, ZMod.stdAddChar (c * δ a)‖ ^ 2) := by
    intro c
    simp only [bvMeasurePMF, PMF.ofFintype_apply]
    congr 1
    rw [bvPostQFTState_apply]
    have hcancel : -(c • x) + c • x = 0 := neg_add_cancel _
    simp only [hcancel, dotProduct_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, abs_of_pos (by positivity), abs_of_pos (by positivity), hcoeff_sq]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => by positivity),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun c _ => by positivity), ← Finset.mul_sum]

/-- Real part lower bound for `stdAddChar (c * δ)` when `modAbs δ ≤ t` and `c * t ≤ α * q`. -/
private theorem cos_le_re_stdAddChar {q : ℕ} [NeZero q] {c t : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 1 / 4) (hct : (c : ℝ) * t ≤ α * q)
    {z : ZMod q} (hz : modAbs z ≤ t) :
    Real.cos (2 * π * α) ≤ (ZMod.stdAddChar ((c : ZMod q) * z)).re := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  obtain ⟨k, hk_eq, hk_abs⟩ := exists_int_rep_modAbs z
  have hmul : (c : ZMod q) * z = (((c : ℤ) * k : ℤ) : ZMod q) := by
    rw [← hk_eq]; push_cast; rfl
  rw [hmul, ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  have hexp : ((Complex.exp (2 * π * Complex.I * (((c : ℤ) * k : ℤ) : ℂ) / q)).re) =
      Real.cos (2 * π * ((c : ℝ) * (k : ℝ)) / q) := by
    have harg : (2 * π * Complex.I * (((c : ℤ) * k : ℤ) : ℂ) / q) =
        ((2 * π * ((c : ℝ) * (k : ℝ)) / q : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [hexp]
  have habs_le : |2 * π * ((c : ℝ) * (k : ℝ)) / q| ≤ 2 * π * α := by
    have hk_le : |(k : ℝ)| ≤ (t : ℝ) := by
      have : |k| ≤ (t : ℤ) := by omega
      exact_mod_cast this
    have h1 : |2 * π * ((c : ℝ) * (k : ℝ)) / q| =
        2 * π * ((c : ℝ) * |(k : ℝ)|) / q := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg c), abs_of_pos hq_pos]
    rw [h1]
    have h2 : (c : ℝ) * |(k : ℝ)| ≤ α * q :=
      le_trans (mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg c)) hct
    have h3 : 2 * π * ((c : ℝ) * |(k : ℝ)|) ≤ 2 * π * (α * q) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [div_le_iff₀ hq_pos]
    linarith
  have hcos_abs : Real.cos (2 * π * ((c : ℝ) * (k : ℝ)) / q) =
      Real.cos |2 * π * ((c : ℝ) * (k : ℝ)) / q| := by
    rcases le_total 0 (2 * π * ((c : ℝ) * (k : ℝ)) / q) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  rw [hcos_abs]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg _, le_trans habs_le (by nlinarith [Real.pi_pos])⟩
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩ habs_le

/-- **Section II Eq. (4) (`main.tex:99-101`) & general subset BV lower bound**:
Counting all `c ∈ {1, ..., ⌊α q / t⌋}` and their negatives `-c`, the BV success probability
satisfies `Pr[BV outputs x] ≥ (|V| / q^n) * (2 * ⌊α q / t⌋ / q) * cos²(2πα)` whenever
`0 ≤ α < 1/4` and `2 * ⌊α q / t⌋ < q`. -/
theorem bvOutcomePMF_some_ge_cos_sq {n q t : ℕ} [Fact (Nat.Prime q)]
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) (hδ : ∀ a ∈ V, modAbs (δ a) ≤ t)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 4) (ht : 0 < t) :
    ((V.card : ℝ) / (q : ℝ) ^ n) *
        ((2 * (Nat.floor (α * q / t) : ℝ)) / q) * Real.cos (2 * π * α) ^ 2 ≤
      (bvOutcomePMF hV x δ (some x)).toReal := by
  have hq_prime : Nat.Prime q := Fact.out
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_prime.pos
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hcos_pos : 0 < Real.cos (2 * π * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let K : ℕ := Nat.floor (α * q / t)
  have hK_le : (K : ℝ) * t ≤ α * q := by
    have h1 : (K : ℝ) ≤ α * q / t := Nat.floor_le (by positivity)
    exact (le_div_iff₀ ht_pos).mp h1
  have h2K_lt : 2 * K < q := by
    have h1 : (2 * K : ℝ) < q := by
      have hKt : (K : ℝ) ≤ α * q / t := Nat.floor_le (by positivity)
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hdiv : α * q / t ≤ α * q := div_le_self (by positivity) ht1
      nlinarith
    exact_mod_cast h1
  -- Build the set of `2 * K` distinct nonzero residues `± 1, ..., ± K` in `ZMod q`.
  let posSet : Finset (ZMod q) := (Finset.Icc 1 K).image (Nat.cast : ℕ → ZMod q)
  let negSet : Finset (ZMod q) := (Finset.Icc 1 K).image (fun k : ℕ => -(k : ZMod q))
  have hpos_card : posSet.card = K := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      have h1 : a % q = b % q := by
        have := congrArg ZMod.val hab
        simpa [ZMod.val_natCast] using this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      exact h1
  have hneg_card : negSet.card = K := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      have hab' : (a : ZMod q) = (b : ZMod q) := neg_inj.mp hab
      have h1 : a % q = b % q := by
        have := congrArg ZMod.val hab'
        simpa [ZMod.val_natCast] using this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      exact h1
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hz2
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    have hsum0 : ((a + b : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [← hab, neg_add_cancel]
    have hdvd : q ∣ (a + b) := (ZMod.natCast_eq_zero_iff (a + b) q).mp hsum0
    have hpos_ab : 0 < a + b := by omega
    have hle_ab : q ≤ a + b := Nat.le_of_dvd hpos_ab hdvd
    omega
  have hsub : posSet ∪ negSet ⊆ Finset.univ.filter (fun c : ZMod q => c ≠ 0) := by
    intro z hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ z, ?_⟩
    rcases Finset.mem_union.mp hz with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      have ha' := Finset.mem_Icc.mp ha
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff a q).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2
      have hb' := Finset.mem_Icc.mp hb
      intro h0
      have h0' : (b : ZMod q) = 0 := neg_eq_zero.mp h0
      have hdvd := (ZMod.natCast_eq_zero_iff b q).mp h0'
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have hterm_ge : ∀ c ∈ posSet ∪ negSet,
      ((V.card : ℝ) * Real.cos (2 * π * α)) ^ 2 ≤
        ‖∑ a ∈ V, ZMod.stdAddChar (c * δ a)‖ ^ 2 := by
    intro c hc
    have hre_ge : (V.card : ℝ) * Real.cos (2 * π * α) ≤
        ‖∑ a ∈ V, ZMod.stdAddChar (c * δ a)‖ := by
      rcases Finset.mem_union.mp hc with h1 | h2
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
        have hk' := Finset.mem_Icc.mp hk
        have hkt : (k : ℝ) * t ≤ α * q :=
          le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk'.2) ht_pos.le) hK_le
        calc (V.card : ℝ) * Real.cos (2 * π * α)
            = ∑ _a ∈ V, Real.cos (2 * π * α) := by simp
          _ ≤ ∑ a ∈ V, (ZMod.stdAddChar ((k : ZMod q) * δ a)).re :=
              Finset.sum_le_sum fun a ha => cos_le_re_stdAddChar hα0 hα hkt (hδ a ha)
          _ = (∑ a ∈ V, ZMod.stdAddChar ((k : ZMod q) * δ a)).re := by simp
          _ ≤ ‖∑ a ∈ V, ZMod.stdAddChar ((k : ZMod q) * δ a)‖ := Complex.re_le_norm _
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
        have hk' := Finset.mem_Icc.mp hk
        have hkt : (k : ℝ) * t ≤ α * q :=
          le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk'.2) ht_pos.le) hK_le
        have hconj : ∑ a ∈ V, ZMod.stdAddChar (-(k : ZMod q) * δ a) =
            star (∑ a ∈ V, ZMod.stdAddChar ((k : ZMod q) * δ a)) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [neg_mul, AddChar.map_neg_eq_conj, Complex.star_def]
        rw [hconj, norm_star]
        calc (V.card : ℝ) * Real.cos (2 * π * α)
            = ∑ _a ∈ V, Real.cos (2 * π * α) := by simp
          _ ≤ ∑ a ∈ V, (ZMod.stdAddChar ((k : ZMod q) * δ a)).re :=
              Finset.sum_le_sum fun a ha => cos_le_re_stdAddChar hα0 hα hkt (hδ a ha)
          _ = (∑ a ∈ V, ZMod.stdAddChar ((k : ZMod q) * δ a)).re := by simp
          _ ≤ ‖∑ a ∈ V, ZMod.stdAddChar ((k : ZMod q) * δ a)‖ := Complex.re_le_norm _
    exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hcos_pos.le) hre_ge 2
  rw [bvOutcomePMF_some_eq]
  have hsum_ge : (2 * K : ℝ) * ((V.card : ℝ) * Real.cos (2 * π * α)) ^ 2 ≤
      ∑ c ∈ Finset.univ.filter (fun c : ZMod q => c ≠ 0),
        ‖∑ a ∈ V, ZMod.stdAddChar (c * δ a)‖ ^ 2 := by
    calc (2 * K : ℝ) * ((V.card : ℝ) * Real.cos (2 * π * α)) ^ 2
        = ((posSet ∪ negSet).card : ℝ) * ((V.card : ℝ) * Real.cos (2 * π * α)) ^ 2 := by
          rw [Finset.card_union_of_disjoint hdisj, hpos_card, hneg_card]
          push_cast; ring
      _ = ∑ _c ∈ posSet ∪ negSet, ((V.card : ℝ) * Real.cos (2 * π * α)) ^ 2 := by simp
      _ ≤ ∑ c ∈ posSet ∪ negSet, ‖∑ a ∈ V, ZMod.stdAddChar (c * δ a)‖ ^ 2 :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ c ∈ Finset.univ.filter (fun c : ZMod q => c ≠ 0),
            ‖∑ a ∈ V, ZMod.stdAddChar (c * δ a)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsum_ge
    (inv_nonneg.mpr (by positivity : 0 ≤ (V.card : ℝ) * (q : ℝ) ^ (n + 1)))
  have hV_ne : (V.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hV.card_pos).ne'
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hrew : ((V.card : ℝ) * (q : ℝ) ^ (n + 1))⁻¹ *
      ((2 * (K : ℝ)) * ((V.card : ℝ) * Real.cos (2 * π * α)) ^ 2) =
      ((V.card : ℝ) / (q : ℝ) ^ n) * ((2 * (K : ℝ)) / q) * Real.cos (2 * π * α) ^ 2 := by
    rw [pow_succ, mul_pow]
    field_simp
  rw [hrew] at hmul
  exact hmul

/-- **Lemma 9 (general subset version, `main.tex:407-415` & `main.tex:186`)**:
For prime `q ≥ 6 * t` (`t ≥ 1`), any nonempty `V ⊆ 𝔽_q^n`, and noise bounded by `t`,
the BV algorithm returns `x` with probability at least `|V| / (20 * t * q^n)`. -/
theorem lemma_9_bv_subset {n q t : ℕ} [Fact (Nat.Prime q)]
    (ht : 1 ≤ t) (hqt : 6 * t ≤ q)
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) (hδ : ∀ a ∈ V, modAbs (δ a) ≤ t) :
    (V.card : ℝ) / (20 * (t : ℝ) * (q : ℝ) ^ n) ≤ (bvOutcomePMF hV x δ (some x)).toReal := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hV_nn : (0 : ℝ) ≤ V.card / (q : ℝ) ^ n := by positivity
  by_cases h8 : 8 * t ≤ q
  · -- Take `α = 1 / 8`: `cos(π/4)^2 = 1/2` and `2 * ⌊q / (8t)⌋ ≥ q / (8t)`.
    have hbase := bvOutcomePMF_some_ge_cos_sq hV x δ hδ (α := 1 / 8) (by norm_num) (by norm_num) ht
    have hcos : Real.cos (2 * π * (1 / 8 : ℝ)) ^ 2 = 1 / 2 := by
      have : 2 * π * (1 / 8 : ℝ) = π / 4 := by ring
      rw [this, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hcos] at hbase
    have hx_ge : (1 : ℝ) ≤ (1 / 8 : ℝ) * q / t := by
      rw [le_div_iff₀ ht_pos]
      have : (8 * t : ℝ) ≤ q := by exact_mod_cast h8
      linarith
    have hfloor : (1 / 8 : ℝ) * q / t ≤ 2 * (Nat.floor ((1 / 8 : ℝ) * q / t) : ℝ) := by
      have h1 : (1 / 8 : ℝ) * q / t - 1 < (Nat.floor ((1 / 8 : ℝ) * q / t) : ℝ) :=
        Nat.sub_one_lt_floor _
      have h2 : (1 : ℝ) ≤ (Nat.floor ((1 / 8 : ℝ) * q / t) : ℝ) := by
        exact_mod_cast (Nat.le_floor (by norm_num; exact hx_ge) : 1 ≤ Nat.floor _)
      linarith
    have hstep : 1 / (20 * (t : ℝ)) ≤
        (2 * (Nat.floor ((1 / 8 : ℝ) * q / t) : ℝ)) / q * (1 / 2) := by
      have h1 : (1 / 16 : ℝ) / t ≤ (2 * (Nat.floor ((1 / 8 : ℝ) * q / t) : ℝ)) / q * (1 / 2) := by
        have hdiv := div_le_div_of_nonneg_right hfloor hq_pos.le
        have hlhs : ((1 / 8 : ℝ) * q / t) / q * (1 / 2) = (1 / 16 : ℝ) / t := by field_simp; ring
        linarith
      have h2 : 1 / (20 * (t : ℝ)) ≤ (1 / 16 : ℝ) / t := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact le_trans h2 h1
    have hmul := mul_le_mul_of_nonneg_left hstep hV_nn
    have hrew : (V.card : ℝ) / (q : ℝ) ^ n * (1 / (20 * (t : ℝ))) =
        (V.card : ℝ) / (20 * (t : ℝ) * (q : ℝ) ^ n) := by ring
    rw [hrew, ← mul_assoc] at hmul
    exact le_trans hmul hbase
  · -- `6 * t ≤ q < 8 * t`: take `α = 1 / 6`, `cos(π/3)^2 = 1/4`, `⌊q/(6t)⌋ ≥ 1`.
    have hq_lt : (q : ℝ) < 8 * t := by exact_mod_cast (not_le.mp h8)
    have hbase := bvOutcomePMF_some_ge_cos_sq hV x δ hδ (α := 1 / 6) (by norm_num) (by norm_num) ht
    have hcos : Real.cos (2 * π * (1 / 6 : ℝ)) ^ 2 = 1 / 4 := by
      have : 2 * π * (1 / 6 : ℝ) = π / 3 := by ring
      rw [this, Real.cos_pi_div_three]
      norm_num
    rw [hcos] at hbase
    have hx_ge : (1 : ℝ) ≤ (1 / 6 : ℝ) * q / t := by
      rw [le_div_iff₀ ht_pos]
      have : (6 * t : ℝ) ≤ q := by exact_mod_cast hqt
      linarith
    have hfloor1 : (1 : ℝ) ≤ (Nat.floor ((1 / 6 : ℝ) * q / t) : ℝ) := by
      exact_mod_cast (Nat.le_floor (by norm_num; exact hx_ge) : 1 ≤ Nat.floor _)
    have hstep : 1 / (20 * (t : ℝ)) ≤
        (2 * (Nat.floor ((1 / 6 : ℝ) * q / t) : ℝ)) / q * (1 / 4) := by
      have h1 : 1 / (2 * (q : ℝ)) ≤
          (2 * (Nat.floor ((1 / 6 : ℝ) * q / t) : ℝ)) / q * (1 / 4) := by
        have : (2 : ℝ) / q * (1 / 4) = 1 / (2 * (q : ℝ)) := by field_simp; ring
        rw [← this]
        have h2 : (2 : ℝ) ≤ 2 * (Nat.floor ((1 / 6 : ℝ) * q / t) : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 hq_pos.le) (by norm_num)
      have h2 : 1 / (20 * (t : ℝ)) ≤ 1 / (2 * (q : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact le_trans h2 h1
    have hmul := mul_le_mul_of_nonneg_left hstep hV_nn
    have hrew : (V.card : ℝ) / (q : ℝ) ^ n * (1 / (20 * (t : ℝ))) =
        (V.card : ℝ) / (20 * (t : ℝ) * (q : ℝ) ^ n) := by ring
    rw [hrew, ← mul_assoc] at hmul
    exact le_trans hmul hbase

/-- **Lemma 9 (full reduced sample `|V| = q^{m*}`, `main.tex:407-415`)**:
On `V = univ ⊆ 𝔽_q^{m*}` (`m* ≥ 1`, prime `q ≥ 6 t`, `t ≥ 1`), the BV algorithm returns `x̃`
with probability at least `1 / (20 t) ≥ 1 / (20 t q^{m* - 1})`. -/
theorem lemma_9_bv_full {mStar q t : ℕ} [Fact (Nat.Prime q)]
    (hm : 1 ≤ mStar) (ht : 1 ≤ t) (hqt : 6 * t ≤ q)
    (x : Fin mStar → ZMod q) (δ : (Fin mStar → ZMod q) → ZMod q)
    (hδ : ∀ a, modAbs (δ a) ≤ t) :
    1 / (20 * (t : ℝ) * (q : ℝ) ^ ((mStar : ℤ) - 1)) ≤
      (bvOutcomePMF (V := Finset.univ) Finset.univ_nonempty x δ (some x)).toReal := by
  have hsub := lemma_9_bv_subset (V := Finset.univ) ht hqt Finset.univ_nonempty x δ
    (fun a _ => hδ a)
  have hcard : ((Finset.univ : Finset (Fin mStar → ZMod q)).card : ℝ) = (q : ℝ) ^ mStar := by
    simp [ZMod.card]
  rw [hcard] at hsub
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have h1 : (q : ℝ) ^ mStar / (20 * (t : ℝ) * (q : ℝ) ^ mStar) = 1 / (20 * (t : ℝ)) := by
    have hne : (q : ℝ) ^ mStar ≠ 0 := (pow_pos hq_pos mStar).ne'
    field_simp
  rw [h1] at hsub
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ ((mStar : ℤ) - 1) :=
    one_le_zpow₀ (by exact_mod_cast (Fact.out : Nat.Prime q).one_le) (by omega)
  have hle : 1 / (20 * (t : ℝ) * (q : ℝ) ^ ((mStar : ℤ) - 1)) ≤ 1 / (20 * (t : ℝ)) :=
    one_div_le_one_div_of_le (by positivity)
      (by nlinarith [(Nat.cast_pos (α := ℝ)).mpr ht])
  exact le_trans hle hsub

/-- **Counterexample showing a noise-vs-modulus bound is necessary in Lemma 9 / Prop. 4**:
When `q = 2` and `t = 1` (so every noise element in `𝔽_2` satisfies `modAbs δ ≤ 1`), adversarial
noise `δ a = -(a · x)` for `x ≠ 0` makes the BV success probability equal to `0`. -/
theorem lemma_9_counterexample_large_noise :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let x : Fin 1 → ZMod 2 := fun _ => 1
    let δ : (Fin 1 → ZMod 2) → ZMod 2 := fun a => -(dotProduct a x)
    (∀ a, modAbs (δ a) ≤ 1) ∧
      (bvOutcomePMF (V := Finset.univ) Finset.univ_nonempty x δ (some x)).toReal = 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun a => ?_, ?_⟩
  · have hlt : (-(dotProduct a fun _ => (1 : ZMod 2))).val < 2 := ZMod.val_lt _
    exact le_trans (modAbs_le_val _) (Nat.lt_succ_iff.mp hlt)
  · rw [bvOutcomePMF_some_eq]
    have hfilt : Finset.univ.filter (fun c : ZMod 2 => c ≠ 0) = {1} := by decide
    rw [hfilt, Finset.sum_singleton]
    simp only [one_mul]
    have hsum0 :
        ∑ a : Fin 1 → ZMod 2, ZMod.stdAddChar (-(dotProduct a (fun _ => (1 : ZMod 2)))) = 0 := by
      have heq : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ => 0, fun _ => 1} := by decide
      rw [heq, Finset.sum_pair (by decide)]
      simp only [dotProduct, Fin.sum_univ_one, zero_mul, one_mul, neg_zero]
      have h1 : ZMod.stdAddChar (-(1 : ZMod 2)) = -1 := by
        rw [show -(1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by decide,
          ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
        convert Complex.exp_pi_mul_I using 2
        push_cast; ring
      rw [AddChar.map_zero_eq_one, h1]
      ring
    rw [hsum0, norm_zero, zero_pow (by norm_num), mul_zero]

/-! ### Lemma 8 (`main.tex:394-404`): Test Candidate (`TC`) -/

/-- Single trial of the Test Candidate (`TC`) procedure (`main.tex:102,394-402`): draw `a' ∈ 𝔽_q^n`
uniformly at random and accept iff `|a' · x + e - a' · x'|_q ≤ t`. -/
noncomputable def testCandidateSinglePMF {n q : ℕ} [NeZero q]
    (x x' : Fin n → ZMod q) (e : ZMod q) (t : ℕ) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).map fun a' =>
    decide (modAbs (dotProduct a' x + e - dotProduct a' x') ≤ t)

/-- `M` independent trials of `TC(x', M)`, accepting iff all `M` trials pass
(`main.tex:102,397`). -/
noncomputable def testCandidatePMF {n q : ℕ} [NeZero q]
    (x x' : Fin n → ZMod q) (noiseDist : PMF (ZMod q)) (t : ℕ) : ℕ → PMF Bool
  | 0 => PMF.pure true
  | M + 1 =>
    noiseDist.bind fun e =>
      (testCandidateSinglePMF x x' e t).bind fun ok =>
        if ok then testCandidatePMF x x' noiseDist t M else PMF.pure false

/-- **Lemma 8 (completeness, `main.tex:399`)**:
If `x' = x̃` and the noise distribution is supported on `{e | modAbs e ≤ t}`, then `TC(x̃, M)`
accepts with probability `1`. -/
theorem lemma_8_testCandidate_accept_true {n q : ℕ} [NeZero q]
    (x : Fin n → ZMod q) (noiseDist : PMF (ZMod q)) (t : ℕ)
    (hnoise : ∀ e ∈ noiseDist.support, modAbs e ≤ t) (M : ℕ) :
    (testCandidatePMF x x noiseDist t M true).toReal = 1 := by
  have h1 : testCandidatePMF x x noiseDist t M true = 1 := by
    induction M with
    | zero => simp [testCandidatePMF]
    | succ M ih =>
      rw [testCandidatePMF, PMF.bind_apply]
      have hterm : ∀ e : ZMod q,
          noiseDist e * ((testCandidateSinglePMF x x e t).bind fun ok =>
            if ok then testCandidatePMF x x noiseDist t M else PMF.pure false) true =
          noiseDist e := by
        intro e
        by_cases he : noiseDist e = 0
        · simp [he]
        have hle : modAbs e ≤ t := hnoise e ((PMF.mem_support_iff noiseDist e).mpr he)
        have hsingle : testCandidateSinglePMF x x e t = PMF.pure true := by
          have hconst : (fun a' : Fin n → ZMod q =>
              decide (modAbs (dotProduct a' x + e - dotProduct a' x) ≤ t)) =
              Function.const _ true := by
            funext a'
            simp [Function.const, add_sub_cancel_left, hle]
          rw [testCandidateSinglePMF, hconst, PMF.map_const]
        simp [hsingle, ih]
      simp_rw [hterm]
      exact noiseDist.tsum_coe
  rw [h1, ENNReal.toReal_one]

/-- **Lemma 8 (soundness, `main.tex:400`)**:
For prime `q` and any candidate `x' ≠ x̃`, `TC(x', M)` accepts with probability at most
`((2t + 1) / q)^M`. -/
theorem lemma_8_testCandidate_accept_false {n q : ℕ} [Fact (Nat.Prime q)]
    {x x' : Fin n → ZMod q} (hne : x' ≠ x) (noiseDist : PMF (ZMod q)) (t M : ℕ) :
    (testCandidatePMF x x' noiseDist t M true).toReal ≤ ((2 * (t : ℝ) + 1) / q) ^ M := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  -- First prove the single-trial bound for every fixed noise value `e`.
  have hsingle_le : ∀ e : ZMod q,
      testCandidateSinglePMF x x' e t true ≤ ENNReal.ofReal ((2 * (t : ℝ) + 1) / q) := by
    intro e
    obtain ⟨j0, hj0⟩ : ∃ j : Fin n, x j - x' j ≠ 0 := by
      have ⟨j0, hj0⟩ := Function.ne_iff.mp hne.symm
      exact ⟨j0, sub_ne_zero.mpr hj0⟩
    let v : Fin n → ZMod q := x - x'
    have hv0 : v j0 ≠ 0 := hj0
    -- For each `z : ZMod q`, the fiber `{a' | a' · v + e = z}` has size `q^(n - 1)`.
    let φ : (Fin n → ZMod q) → ZMod q := fun a' => dotProduct a' v + e
    have hfiber : ∀ z : ZMod q,
        (Finset.univ.filter fun a' : Fin n → ZMod q => φ a' = z).card = q ^ (n - 1) := by
      intro z
      let equiv : {a' : Fin n → ZMod q // φ a' = z} ≃ ({j : Fin n // j ≠ j0} → ZMod q) :=
        { toFun := fun a' j => a'.1 j.1
          invFun := fun f =>
            ⟨Function.update (fun j => if h : j ≠ j0 then f ⟨j, h⟩ else 0) j0
              ((v j0)⁻¹ * (z - e - ∑ j ∈ Finset.univ.erase j0,
                (if h : j ≠ j0 then f ⟨j, h⟩ else 0) * v j)), by
              dsimp only [φ, dotProduct]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), Function.update_self]
              have hrest : ∑ j ∈ Finset.univ.erase j0,
                  Function.update (fun j => if h : j ≠ j0 then f ⟨j, h⟩ else 0) j0
                    ((v j0)⁻¹ * (z - e - ∑ k ∈ Finset.univ.erase j0,
                      (if h : k ≠ j0 then f ⟨k, h⟩ else 0) * v k)) j * v j =
                  ∑ j ∈ Finset.univ.erase j0,
                    (if h : j ≠ j0 then f ⟨j, h⟩ else 0) * v j := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [hrest, mul_comm ((v j0)⁻¹), mul_assoc, inv_mul_cancel₀ hv0, mul_one]
              ring⟩
          left_inv := fun ⟨a', ha'⟩ => by
            apply Subtype.ext
            funext j
            by_cases hj : j = j0
            · subst hj
              simp only [Function.update_self]
              have hsum : ∑ k ∈ Finset.univ.erase j,
                  (if h : k ≠ j then a' k else 0) * v k =
                  ∑ k ∈ Finset.univ.erase j, a' k * v k :=
                Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
              rw [hsum]
              have hdot : a' j * v j + ∑ k ∈ Finset.univ.erase j, a' k * v k + e = z := by
                have := ha'
                dsimp only [φ, dotProduct] at this
                rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at this
              have h1 : z - e - ∑ k ∈ Finset.univ.erase j, a' k * v k = a' j * v j := by
                linear_combination -hdot
              rw [h1, mul_comm (a' j), ← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
            · simp [hj]
          right_inv := fun f => by
            funext ⟨j, hj⟩
            simp [hj] }
      have hcard_eq : (Finset.univ.filter fun a' : Fin n → ZMod q => φ a' = z).card =
          Fintype.card ({j : Fin n // j ≠ j0} → ZMod q) := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr equiv
      rw [hcard_eq, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_subtype_eq]
    have hcount : (Finset.univ.filter fun a' : Fin n → ZMod q =>
        modAbs (dotProduct a' x + e - dotProduct a' x') ≤ t).card ≤ (2 * t + 1) * q ^ (n - 1) := by
      have heq_f : ∀ a' : Fin n → ZMod q,
          dotProduct a' x + e - dotProduct a' x' = φ a' := fun a' => by
        simp only [φ, v, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        ring
      simp_rw [heq_f]
      have hpart : (Finset.univ.filter fun a' : Fin n → ZMod q => modAbs (φ a') ≤ t).card =
          ∑ z ∈ Finset.univ.filter (fun z : ZMod q => modAbs z ≤ t),
            (Finset.univ.filter fun a' : Fin n → ZMod q => φ a' = z).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext a'
          simp
        · intro z1 _ z2 _ h12
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a' h1 h2
          exact h12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart]
      simp_rw [hfiber, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_modAbs_le t)
    rw [testCandidateSinglePMF, PMF.map_apply, tsum_fintype]
    have hhn : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 => by
      subst hn0; exact hne (Subsingleton.elim _ _)
    have hpow_split : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
      have : (n - 1) + 1 = n := by omega
      conv_lhs => rw [← this, pow_succ, mul_comm]
    have hreal : ((Finset.univ.filter fun a' : Fin n → ZMod q =>
          modAbs (dotProduct a' x + e - dotProduct a' x') ≤ t).card : ℝ) / (q : ℝ) ^ n ≤
        (2 * (t : ℝ) + 1) / q := by
      have hc : ((Finset.univ.filter fun a' : Fin n → ZMod q =>
          modAbs (dotProduct a' x + e - dotProduct a' x') ≤ t).card : ℝ) ≤
          (2 * (t : ℝ) + 1) * (q : ℝ) ^ (n - 1) := by exact_mod_cast hcount
      rw [hpow_split, div_le_div_iff₀ (by positivity) hq_pos]
      nlinarith
    have hconv : ((Finset.univ.filter fun a' : Fin n → ZMod q =>
          modAbs (dotProduct a' x + e - dotProduct a' x') ≤ t).card : ℝ≥0∞) *
          ((q : ℝ≥0∞) ^ n)⁻¹ =
        ENNReal.ofReal (((Finset.univ.filter fun a' : Fin n → ZMod q =>
          modAbs (dotProduct a' x + e - dotProduct a' x') ≤ t).card : ℝ) / (q : ℝ) ^ n) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos (pow_pos hq_pos n), ENNReal.ofReal_pow hq_pos.le,
        ENNReal.ofReal_natCast]
    have hsum_eq :
        ∑ b : Fin n → ZMod q,
          (if true = decide (modAbs (dotProduct b x + e - dotProduct b x') ≤ t) then
            Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q) b else 0) =
        ((Finset.univ.filter fun a' : Fin n → ZMod q =>
            modAbs (dotProduct a' x + e - dotProduct a' x') ≤ t).card : ℝ≥0∞) *
          ((q : ℝ≥0∞) ^ n)⁻¹ := by
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Nat.cast_pow, eq_comm (a := true), decide_eq_true_eq,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hgoal_eq :
        (∑ b : Fin n → ZMod q,
          @ite ℝ≥0∞ (true = decide (modAbs (dotProduct b x + e - dotProduct b x') ≤ t))
            (Classical.propDecidable _)
            (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q) b) 0) =
        ((Finset.univ.filter fun a' : Fin n → ZMod q =>
            modAbs (dotProduct a' x + e - dotProduct a' x') ≤ t).card : ℝ≥0∞) *
          ((q : ℝ≥0∞) ^ n)⁻¹ := by
      rw [← hsum_eq]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> rfl
    rw [hgoal_eq, hconv]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Induction on `M`.
  have henn : testCandidatePMF x x' noiseDist t M true ≤
      ENNReal.ofReal (((2 * (t : ℝ) + 1) / q) ^ M) := by
    induction M with
    | zero => simp [testCandidatePMF]
    | succ M ih =>
      rw [testCandidatePMF, PMF.bind_apply]
      have hstep : ∀ e : ZMod q,
          noiseDist e * ((testCandidateSinglePMF x x' e t).bind fun ok =>
            if ok then testCandidatePMF x x' noiseDist t M else PMF.pure false) true ≤
          noiseDist e * ENNReal.ofReal (((2 * (t : ℝ) + 1) / q) ^ (M + 1)) := by
        intro e
        rw [PMF.bind_apply, tsum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false,
          mul_zero, zero_add]
        have hprod : testCandidateSinglePMF x x' e t true *
            testCandidatePMF x x' noiseDist t M true ≤
            ENNReal.ofReal (((2 * (t : ℝ) + 1) / q) ^ (M + 1)) := by
          rw [pow_succ', ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul' (hsingle_le e) ih
        gcongr
      calc ∑' e : ZMod q, noiseDist e *
              ((testCandidateSinglePMF x x' e t).bind fun ok =>
                if ok then testCandidatePMF x x' noiseDist t M else PMF.pure false) true
          ≤ ∑' e : ZMod q, noiseDist e * ENNReal.ofReal (((2 * (t : ℝ) + 1) / q) ^ (M + 1)) :=
            tsum_le_tsum hstep
        _ = (∑' e : ZMod q, noiseDist e) * ENNReal.ofReal (((2 * (t : ℝ) + 1) / q) ^ (M + 1)) :=
            ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (((2 * (t : ℝ) + 1) / q) ^ (M + 1)) := by
            rw [noiseDist.tsum_coe, one_mul]
  calc (testCandidatePMF x x' noiseDist t M true).toReal
      ≤ (ENNReal.ofReal (((2 * (t : ℝ) + 1) / q) ^ M)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    _ = ((2 * (t : ℝ) + 1) / q) ^ M := ENNReal.toReal_ofReal (by positivity)

/-! ### Proposition 4 (`main.tex:170-206`): Main Result and `NLP-A(L, M)` -/

/-- The boosted `NLP-A(L, M)` algorithm from the proof of Proposition 4 (`main.tex:178-202`):
repeat up to `L` independent iterations of (1) run BV on `|ψ_V⟩` to get a candidate `x'`, and
(2) test `x'` via `TC(x', M)`, returning the first accepted candidate (or `none` if all `L`
iterations reject). -/
noncomputable def nlpAlgorithmPMF {n q : ℕ} [Fact (Nat.Prime q)]
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty) (x : Fin n → ZMod q)
    (δ : (Fin n → ZMod q) → ZMod q) (noiseDist : PMF (ZMod q)) (t M : ℕ) :
    ℕ → PMF (Option (Fin n → ZMod q))
  | 0 => PMF.pure none
  | L + 1 =>
    (bvOutcomePMF hV x δ).bind fun cand =>
      match cand with
      | none => nlpAlgorithmPMF hV x δ noiseDist t M L
      | some x' =>
        (testCandidatePMF x x' noiseDist t M).bind fun ok =>
          if ok then PMF.pure (some x') else nlpAlgorithmPMF hV x δ noiseDist t M L

/-- **Proposition 4 (single-shot statement, `main.tex:170-175`)**:
Given the prepared netized quantum sample `|ψ̃⟩_{DA}` over `𝔽_q^{m*}` with bounded noise
`modAbs (δ a) ≤ t` (`1 ≤ t`, prime `q ≥ 6 t`, `1 ≤ m*`), the quantum BV algorithm outputs `x̃`
with probability at least `1 / (20 * t * q^{m* - 1})` (and in fact at least `1 / (20 * t)`). -/
theorem proposition_4_main {mStar q t : ℕ} [Fact (Nat.Prime q)]
    (hm : 1 ≤ mStar) (ht : 1 ≤ t) (hqt : 6 * t ≤ q)
    (x : Fin mStar → ZMod q) (δ : (Fin mStar → ZMod q) → ZMod q)
    (hδ : ∀ a, modAbs (δ a) ≤ t) :
    1 / (20 * (t : ℝ) * (q : ℝ) ^ ((mStar : ℤ) - 1)) ≤
      (bvOutcomePMF (V := Finset.univ) Finset.univ_nonempty x δ (some x)).toReal :=
  lemma_9_bv_full hm ht hqt x δ hδ

/-- **Proposition 4 (`NLP-A(L, M)` failure probability union bound, `main.tex:197-202`, Eq. (13))**:
Under bounded noise `1 ≤ t`, `6 * t ≤ q`, and `V ⊆ 𝔽_q^{m*}` nonempty, the probability that
`NLP-A(L, M)` fails to output `some x̃` is at most
`(1 - |V| / (20 * t * q^{m*}))^L + (3 * t / q)^M * L`. -/
theorem proposition_4_nlp_algorithm_fail_bound {mStar q t : ℕ} [Fact (Nat.Prime q)]
    (ht : 1 ≤ t) (hqt : 6 * t ≤ q)
    {V : Finset (Fin mStar → ZMod q)} (hV : V.Nonempty) (x : Fin mStar → ZMod q)
    (δ : (Fin mStar → ZMod q) → ZMod q) (hδ : ∀ a ∈ V, modAbs (δ a) ≤ t)
    (noiseDist : PMF (ZMod q)) (hnoise : ∀ e ∈ noiseDist.support, modAbs e ≤ t)
    (L M : ℕ) :
    1 - (nlpAlgorithmPMF hV x δ noiseDist t M L (some x)).toReal ≤
      (1 - (V.card : ℝ) / (20 * (t : ℝ) * (q : ℝ) ^ mStar)) ^ L +
        ((3 * (t : ℝ)) / q) ^ M * L := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hp_ge : (V.card : ℝ) / (20 * (t : ℝ) * (q : ℝ) ^ mStar) ≤
      (bvOutcomePMF hV x δ (some x)).toReal :=
    lemma_9_bv_subset ht hqt hV x δ hδ
  have hp_le1 : (bvOutcomePMF hV x δ (some x)).toReal ≤ 1 := by
    have := PMF.coe_le_one (bvOutcomePMF hV x δ) (some x)
    exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).mpr this
  have h2t1_le : (2 * (t : ℝ) + 1) / q ≤ (3 * (t : ℝ)) / q := by
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
  let pSucc : ℝ := (bvOutcomePMF hV x δ (some x)).toReal
  let qFalse : ℝ := ((3 * (t : ℝ)) / q) ^ M
  have hqFalse_nn : 0 ≤ qFalse := by positivity
  -- Prove the sharper bound `(1 - pSucc)^L + qFalse * L` by induction on `L`.
  have hind : ∀ k : ℕ,
      1 - (nlpAlgorithmPMF hV x δ noiseDist t M k (some x)).toReal ≤
        (1 - pSucc) ^ k + qFalse * k := by
    intro k
    induction k with
    | zero =>
      simp [nlpAlgorithmPMF]
    | succ k ih =>
      -- Compute the one-step recursion for `(nlpAlgorithmPMF ... (k + 1) (some x))`.
      have hrec : nlpAlgorithmPMF hV x δ noiseDist t M (k + 1) (some x) =
          bvOutcomePMF hV x δ (some x) +
            (bvOutcomePMF hV x δ none +
              ∑ x' : Fin mStar → ZMod q,
                if x' = x then 0
                else bvOutcomePMF hV x δ (some x') *
                  testCandidatePMF x x' noiseDist t M false) *
              nlpAlgorithmPMF hV x δ noiseDist t M k (some x) := by
        rw [nlpAlgorithmPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_option]
        have hsome : ∑ x' : Fin mStar → ZMod q,
            bvOutcomePMF hV x δ (some x') *
              ((testCandidatePMF x x' noiseDist t M).bind fun ok =>
                if ok then PMF.pure (some x') else nlpAlgorithmPMF hV x δ noiseDist t M k)
              (some x) =
            bvOutcomePMF hV x δ (some x) +
              (∑ x' : Fin mStar → ZMod q,
                if x' = x then 0
                else bvOutcomePMF hV x δ (some x') *
                  testCandidatePMF x x' noiseDist t M false) *
              nlpAlgorithmPMF hV x δ noiseDist t M k (some x) := by
          have hterm : ∀ x' : Fin mStar → ZMod q,
              bvOutcomePMF hV x δ (some x') *
                ((testCandidatePMF x x' noiseDist t M).bind fun ok =>
                  if ok then PMF.pure (some x') else nlpAlgorithmPMF hV x δ noiseDist t M k)
                (some x) =
              (if x' = x then bvOutcomePMF hV x δ (some x) else 0) +
                (if x' = x then 0
                 else bvOutcomePMF hV x δ (some x') *
                   testCandidatePMF x x' noiseDist t M false *
                   nlpAlgorithmPMF hV x δ noiseDist t M k (some x)) := by
            intro x'
            rw [PMF.bind_apply, tsum_bool]
            by_cases hx' : x' = x
            · rcases hx' with rfl
              have htc1 : testCandidatePMF x' x' noiseDist t M true = 1 := by
                have htr := lemma_8_testCandidate_accept_true x' noiseDist t hnoise M
                exact (ENNReal.toReal_eq_one_iff _).mp htr
              have htc0 : testCandidatePMF x' x' noiseDist t M false = 0 := by
                have hsum := (testCandidatePMF x' x' noiseDist t M).tsum_coe
                rw [tsum_bool, htc1] at hsum
                have hfin : testCandidatePMF x' x' noiseDist t M false ≠ ⊤ := PMF.apply_ne_top _ _
                have hre := congrArg ENNReal.toReal hsum
                rw [ENNReal.toReal_add hfin ENNReal.one_ne_top, ENNReal.toReal_one] at hre
                have h0 : (testCandidatePMF x' x' noiseDist t M false).toReal = 0 := by linarith
                exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin
              simp [htc1, htc0]
            · simp only [hx', ↓reduceIte, Bool.false_eq_true, zero_add, PMF.pure_apply,
                Option.some.injEq, Ne.symm hx', mul_zero, add_zero]
              ring
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_mul]
          simp only [Finset.mem_univ, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun x' _ => ?_
          split_ifs <;> simp [mul_assoc]
        dsimp only
        rw [hsome, add_mul]
        ac_rfl
      -- Continuation probability `pCont` and false-acceptance probability `pFalse` satisfy
      -- `pSucc + pCont + pFalse = 1`.
      let pContENN : ℝ≥0∞ := bvOutcomePMF hV x δ none +
        ∑ x' : Fin mStar → ZMod q,
          if x' = x then 0
          else bvOutcomePMF hV x δ (some x') * testCandidatePMF x x' noiseDist t M false
      let pFalseENN : ℝ≥0∞ :=
        ∑ x' : Fin mStar → ZMod q,
          if x' = x then 0
          else bvOutcomePMF hV x δ (some x') * testCandidatePMF x x' noiseDist t M true
      have htot : bvOutcomePMF hV x δ (some x) + pContENN + pFalseENN = 1 := by
        have hbv := (bvOutcomePMF hV x δ).tsum_coe
        rw [tsum_fintype, Fintype.sum_option] at hbv
        have hsplit : ∑ x' : Fin mStar → ZMod q, bvOutcomePMF hV x δ (some x') =
            bvOutcomePMF hV x δ (some x) +
              (∑ x' : Fin mStar → ZMod q,
                if x' = x then 0
                else bvOutcomePMF hV x δ (some x') * testCandidatePMF x x' noiseDist t M false) +
              (∑ x' : Fin mStar → ZMod q,
                if x' = x then 0
                else bvOutcomePMF hV x δ (some x') * testCandidatePMF x x' noiseDist t M true) := by
          have h1 : ∀ x' : Fin mStar → ZMod q,
              bvOutcomePMF hV x δ (some x') =
                (if x' = x then bvOutcomePMF hV x δ (some x) else 0) +
                  ((if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                      testCandidatePMF x x' noiseDist t M false) +
                   (if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                      testCandidatePMF x x' noiseDist t M true)) := by
            intro x'
            by_cases hx' : x' = x
            · subst hx'; simp
            · simp only [hx', ↓reduceIte, zero_add, ← mul_add]
              have hsum := (testCandidatePMF x x' noiseDist t M).tsum_coe
              rw [tsum_bool] at hsum
              rw [hsum, mul_one]
          calc ∑ x' : Fin mStar → ZMod q, bvOutcomePMF hV x δ (some x')
              = ∑ x' : Fin mStar → ZMod q,
                  ((if x' = x then bvOutcomePMF hV x δ (some x) else 0) +
                    ((if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                        testCandidatePMF x x' noiseDist t M false) +
                     (if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                        testCandidatePMF x x' noiseDist t M true))) :=
                Finset.sum_congr rfl fun x' _ => h1 x'
            _ = (∑ x' : Fin mStar → ZMod q,
                    if x' = x then bvOutcomePMF hV x δ (some x) else 0) +
                  ((∑ x' : Fin mStar → ZMod q,
                    if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                      testCandidatePMF x x' noiseDist t M false) +
                   (∑ x' : Fin mStar → ZMod q,
                    if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                      testCandidatePMF x x' noiseDist t M true)) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ = bvOutcomePMF hV x δ (some x) +
                  (∑ x' : Fin mStar → ZMod q,
                    if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                      testCandidatePMF x x' noiseDist t M false) +
                  (∑ x' : Fin mStar → ZMod q,
                    if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                      testCandidatePMF x x' noiseDist t M true) := by
                rw [Finset.sum_ite_eq']
                simp [add_assoc]
        rw [hsplit] at hbv
        dsimp only [pContENN, pFalseENN]
        calc bvOutcomePMF hV x δ (some x) +
              (bvOutcomePMF hV x δ none +
                (∑ x', if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                  testCandidatePMF x x' noiseDist t M false)) +
              (∑ x', if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                testCandidatePMF x x' noiseDist t M true)
            = bvOutcomePMF hV x δ none +
              (bvOutcomePMF hV x δ (some x) +
                (∑ x', if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                  testCandidatePMF x x' noiseDist t M false) +
                (∑ x', if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                  testCandidatePMF x x' noiseDist t M true)) := by ac_rfl
          _ = 1 := hbv
      have hpCont_ne : pContENN ≠ ⊤ := by
        intro htop; rw [htop] at htot; simp at htot
      have hpFalse_ne : pFalseENN ≠ ⊤ := by
        intro htop; rw [htop] at htot; simp at htot
      have htot_real : pSucc + pContENN.toReal + pFalseENN.toReal = 1 := by
        have hre := congrArg ENNReal.toReal htot
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hpCont_ne⟩)
            hpFalse_ne,
          ENNReal.toReal_add (PMF.apply_ne_top _ _) hpCont_ne, ENNReal.toReal_one] at hre
        exact hre
      have hpFalse_le : pFalseENN.toReal ≤ qFalse := by
        have hle_enn : pFalseENN ≤ ENNReal.ofReal qFalse := by
          dsimp only [pFalseENN]
          have hterm : ∀ x' : Fin mStar → ZMod q,
              (if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                testCandidatePMF x x' noiseDist t M true) ≤
              bvOutcomePMF hV x δ (some x') * ENNReal.ofReal qFalse := by
            intro x'
            by_cases hx' : x' = x
            · simp [hx']
            · simp only [hx', ↓reduceIte]
              gcongr
              have h1 := lemma_8_testCandidate_accept_false hx' noiseDist t M
              have h2 : ((2 * (t : ℝ) + 1) / q) ^ M ≤ qFalse :=
                pow_le_pow_left₀ (by positivity) h2t1_le M
              have h3 : (testCandidatePMF x x' noiseDist t M true).toReal ≤ qFalse :=
                le_trans h1 h2
              rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal h3
          calc ∑ x' : Fin mStar → ZMod q,
                  (if x' = x then 0 else bvOutcomePMF hV x δ (some x') *
                    testCandidatePMF x x' noiseDist t M true)
              ≤ ∑ x' : Fin mStar → ZMod q,
                  bvOutcomePMF hV x δ (some x') * ENNReal.ofReal qFalse :=
                Finset.sum_le_sum fun x' _ => hterm x'
            _ = (∑ x' : Fin mStar → ZMod q, bvOutcomePMF hV x δ (some x')) *
                  ENNReal.ofReal qFalse := (Finset.sum_mul _ _ _).symm
            _ ≤ 1 * ENNReal.ofReal qFalse := by
                gcongr
                have hbv := (bvOutcomePMF hV x δ).tsum_coe
                rw [tsum_fintype, Fintype.sum_option] at hbv
                exact le_trans le_add_self hbv.le
            _ = ENNReal.ofReal qFalse := one_mul _
        calc pFalseENN.toReal ≤ (ENNReal.ofReal qFalse).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
          _ = qFalse := ENNReal.toReal_ofReal hqFalse_nn
      have hrec_real : (nlpAlgorithmPMF hV x δ noiseDist t M (k + 1) (some x)).toReal =
          pSucc + pContENN.toReal *
            (nlpAlgorithmPMF hV x δ noiseDist t M k (some x)).toReal := by
        have hre := congrArg ENNReal.toReal hrec
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _)
            (ENNReal.mul_ne_top hpCont_ne (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul] at hre
        exact hre
      have hpCont_le : pContENN.toReal ≤ 1 - pSucc := by
        linarith [ENNReal.toReal_nonneg (a := pFalseENN)]
      have hpCont_nn : 0 ≤ pContENN.toReal := ENNReal.toReal_nonneg
      have hfail_nn : 0 ≤ 1 - (nlpAlgorithmPMF hV x δ noiseDist t M k (some x)).toReal := by
        have := PMF.coe_le_one (nlpAlgorithmPMF hV x δ noiseDist t M k) (some x)
        have hle := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).mpr this
        rw [ENNReal.toReal_one] at hle
        linarith
      calc 1 - (nlpAlgorithmPMF hV x δ noiseDist t M (k + 1) (some x)).toReal
          = pFalseENN.toReal + pContENN.toReal *
              (1 - (nlpAlgorithmPMF hV x δ noiseDist t M k (some x)).toReal) := by
            rw [hrec_real]; linarith
        _ ≤ qFalse + (1 - pSucc) * ((1 - pSucc) ^ k + qFalse * k) := by
            have hmul := mul_le_mul hpCont_le ih hfail_nn (by linarith)
            linarith
        _ ≤ qFalse + (1 - pSucc) ^ (k + 1) + qFalse * k := by
            have h1 : (1 - pSucc) * (qFalse * k) ≤ 1 * (qFalse * k) := by
              have : 0 ≤ pSucc := ENNReal.toReal_nonneg
              nlinarith [mul_nonneg hqFalse_nn (Nat.cast_nonneg k)]
            rw [pow_succ']
            linarith
        _ = (1 - pSucc) ^ (k + 1) + qFalse * ((k + 1 : ℕ) : ℝ) := by
            push_cast; ring
  have h1 : 1 - pSucc ≤ 1 - (V.card : ℝ) / (20 * (t : ℝ) * (q : ℝ) ^ mStar) := by linarith
  have hpow : (1 - pSucc) ^ L ≤ (1 - (V.card : ℝ) / (20 * (t : ℝ) * (q : ℝ) ^ mStar)) ^ L :=
    pow_le_pow_left₀ (by linarith) h1 L
  linarith [hind L]

/-- **Proposition 4 high-probability corollary (`main.tex:205`)**:
For any target failure probability `0 < η ≤ 1`, prime `q ≥ 6 * t` (`t ≥ 1`), choosing
`L ≥ 20 * t * log (2 / η)` and `M` with `(3 * t / q)^M * L ≤ η / 2`, `NLP-A(L, M)` on the full
reduced sample outputs `some x̃` with probability at least `1 - η`. -/
theorem proposition_4_high_probability {mStar q t L M : ℕ} [Fact (Nat.Prime q)]
    (ht : 1 ≤ t) (hqt : 6 * t ≤ q)
    (x : Fin mStar → ZMod q) (δ : (Fin mStar → ZMod q) → ZMod q)
    (hδ : ∀ a, modAbs (δ a) ≤ t)
    (noiseDist : PMF (ZMod q)) (hnoise : ∀ e ∈ noiseDist.support, modAbs e ≤ t)
    {η : ℝ} (hη0 : 0 < η)
    (hL : 20 * (t : ℝ) * Real.log (2 / η) ≤ L)
    (hM : ((3 * (t : ℝ)) / q) ^ M * L ≤ η / 2) :
    1 - η ≤
      (nlpAlgorithmPMF (V := Finset.univ) Finset.univ_nonempty x δ noiseDist t M L
        (some x)).toReal := by
  have hfail := proposition_4_nlp_algorithm_fail_bound (V := Finset.univ) ht hqt
    Finset.univ_nonempty x δ (fun a _ => hδ a) noiseDist hnoise L M
  have hcard : ((Finset.univ : Finset (Fin mStar → ZMod q)).card : ℝ) = (q : ℝ) ^ mStar := by
    simp [ZMod.card]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hdiv : (q : ℝ) ^ mStar / (20 * (t : ℝ) * (q : ℝ) ^ mStar) = 1 / (20 * (t : ℝ)) := by
    have hne : (q : ℝ) ^ mStar ≠ 0 := (pow_pos hq_pos mStar).ne'
    field_simp
  rw [hcard, hdiv] at hfail
  have h1 : (1 - 1 / (20 * (t : ℝ))) ^ L ≤ Real.exp (-(L : ℝ) / (20 * (t : ℝ))) := by
    have hbase : 1 - 1 / (20 * (t : ℝ)) ≤ Real.exp (-(1 / (20 * (t : ℝ)))) := by
      have := Real.add_one_le_exp (-(1 / (20 * (t : ℝ))))
      linarith
    have hnn : 0 ≤ 1 - 1 / (20 * (t : ℝ)) := by
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have : 1 / (20 * (t : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    calc (1 - 1 / (20 * (t : ℝ))) ^ L
        ≤ Real.exp (-(1 / (20 * (t : ℝ)))) ^ L := pow_le_pow_left₀ hnn hbase L
      _ = Real.exp (-(L : ℝ) / (20 * (t : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
  have h2 : Real.exp (-(L : ℝ) / (20 * (t : ℝ))) ≤ η / 2 := by
    have hexp : -(L : ℝ) / (20 * (t : ℝ)) ≤ -Real.log (2 / η) := by
      have ht_pos : (0 : ℝ) < 20 * (t : ℝ) := by positivity
      rw [div_le_iff₀ ht_pos]
      linarith
    calc Real.exp (-(L : ℝ) / (20 * (t : ℝ)))
        ≤ Real.exp (-Real.log (2 / η)) := Real.exp_le_exp.mpr hexp
      _ = (Real.exp (Real.log (2 / η)))⁻¹ := Real.exp_neg _
      _ = (2 / η)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = η / 2 := by field_simp
  linarith

/-- For any `η > 0`, `t ≥ 1`, and prime `q ≥ 6 * t`, there exist repetition counts `L, M`
satisfying both hypotheses of `proposition_4_high_probability`, so `NLP-A(L, M)` succeeds with
probability at least `1 - η`. -/
theorem proposition_4_exists_parameters {mStar q t : ℕ} [Fact (Nat.Prime q)]
    (ht : 1 ≤ t) (hqt : 6 * t ≤ q)
    (x : Fin mStar → ZMod q) (δ : (Fin mStar → ZMod q) → ZMod q)
    (hδ : ∀ a, modAbs (δ a) ≤ t)
    (noiseDist : PMF (ZMod q)) (hnoise : ∀ e ∈ noiseDist.support, modAbs e ≤ t)
    {η : ℝ} (hη0 : 0 < η) :
    ∃ L M : ℕ,
      20 * (t : ℝ) * Real.log (2 / η) ≤ L ∧
      ((3 * (t : ℝ)) / q) ^ M * L ≤ η / 2 ∧
      1 - η ≤
        (nlpAlgorithmPMF (V := Finset.univ) Finset.univ_nonempty x δ noiseDist t M L
          (some x)).toReal := by
  let L : ℕ := Nat.ceil (20 * (t : ℝ) * Real.log (2 / η))
  have hL : 20 * (t : ℝ) * Real.log (2 / η) ≤ L := Nat.le_ceil _
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hr0 : 0 ≤ (3 * (t : ℝ)) / q := by positivity
  have hr1 : (3 * (t : ℝ)) / q < 1 := by
    rw [div_lt_one hq_pos]
    have hqt' : (6 * t : ℝ) ≤ q := by exact_mod_cast hqt
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    linarith
  by_cases hL0 : L = 0
  · have hL' : 20 * (t : ℝ) * Real.log (2 / η) ≤ ((0 : ℕ) : ℝ) := by
      rw [hL0] at hL; exact hL
    have hM' : ((3 * (t : ℝ)) / q) ^ 0 * ((0 : ℕ) : ℝ) ≤ η / 2 := by
      simp only [pow_zero, CharP.cast_eq_zero, mul_zero]
      positivity
    exact ⟨0, 0, hL', hM',
      proposition_4_high_probability ht hqt x δ hδ noiseDist hnoise hη0 hL' hM'⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
  have htend : Filter.Tendsto (fun M : ℕ => ((3 * (t : ℝ)) / q) ^ M)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hball : Set.Iio (η / (2 * (L : ℝ))) ∈ nhds (0 : ℝ) :=
    Iio_mem_nhds (by positivity)
  obtain ⟨M, hM0⟩ := (htend.eventually hball).exists
  have hM : ((3 * (t : ℝ)) / q) ^ M * L ≤ η / 2 := by
    have hlt : ((3 * (t : ℝ)) / q) ^ M < η / (2 * (L : ℝ)) := hM0
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp hlt
    linarith
  exact ⟨L, M, hL, hM,
    proposition_4_high_probability ht hqt x δ hδ noiseDist hnoise hη0 hL hM⟩

/-- Linearithmic sample-size reduction (`main.tex:66,175`): for any constant `C > 0`,
the reduced dimension `m* = ⌈√(C d log d)⌉` satisfies `m* < d` for all sufficiently large `d`. -/
theorem sample_size_reduction_lt {C : ℝ} (hC : 0 < C) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → Nat.ceil (Real.sqrt (C * d * Real.log d)) < d := by
  -- Use `log d ≤ 2 * √d` (from `log x ≤ x` applied to `x = √d`), so `C d log d ≤ 2 C d^(3/2)`,
  -- and choose `D` large enough that `√(2 C d^(3/2)) < d - 1`.
  let D : ℕ := max 4 (Nat.ceil ((8 * C + 2) ^ 2) + 2)
  refine ⟨D, fun d hd => ?_⟩
  have hd4 : 4 ≤ d := le_trans (le_max_left _ _) hd
  have hd_gt : (8 * C + 2) ^ 2 < (d : ℝ) := by
    have h1 : Nat.ceil ((8 * C + 2) ^ 2) + 2 ≤ d := le_trans (le_max_right _ _) hd
    have h2 : (8 * C + 2) ^ 2 ≤ (Nat.ceil ((8 * C + 2) ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((8 * C + 2) ^ 2) : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast h1
    linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsqrt_gt : 8 * C + 2 < Real.sqrt d := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 8 * C + 2)]
    exact Real.sqrt_lt_sqrt (by positivity) hd_gt
  have hlog_le : Real.log d ≤ 2 * Real.sqrt d := by
    have h1 : Real.log (Real.sqrt d) ≤ Real.sqrt d := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hd_pos)
      linarith
    have h2 : Real.log d = 2 * Real.log (Real.sqrt d) := by
      conv_lhs => rw [← Real.sq_sqrt hd_pos.le, Real.log_pow]
      norm_num
    linarith
  have hd4r : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hprod_lt : C * (d : ℝ) * Real.log d < ((d : ℝ) - 1) ^ 2 := by
    have h1 : C * (d : ℝ) * Real.log d ≤ 2 * C * (d : ℝ) * Real.sqrt d := by
      have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ C * (d : ℝ))
      linarith
    have h2 : 2 * C * Real.sqrt d < (d : ℝ) / 4 := by
      have hsq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      nlinarith [Real.sqrt_pos.mpr hd_pos]
    have h3 : 2 * C * (d : ℝ) * Real.sqrt d < (d : ℝ) ^ 2 / 4 := by
      have := mul_lt_mul_of_pos_left h2 hd_pos
      linarith
    nlinarith
  have hsqrt_lt : Real.sqrt (C * d * Real.log d) < (d : ℝ) - 1 := by
    rw [Real.sqrt_lt' (by linarith : (0 : ℝ) < (d : ℝ) - 1)]
    exact hprod_lt
  have hceil_lt : (Nat.ceil (Real.sqrt (C * d * Real.log d)) : ℝ) < (d : ℝ) := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (C * d * Real.log d))
    linarith
  exact_mod_cast hceil_lt

/-- Non-degenerate joint-hypothesis witness for Proposition 4, Lemma 8, and Lemma 9
at `q = 7` (prime), `t = 1` (`6 * t ≤ q`), `m* = 2`, nonzero secret `x = (1, 1)`, and nonzero
bounded noise `δ a = 1`. -/
theorem witness_proposition_4_nondegenerate :
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    let x : Fin 2 → ZMod 7 := fun _ => 1
    let δ : (Fin 2 → ZMod 7) → ZMod 7 := fun _ => 1
    (∀ a, modAbs (δ a) ≤ 1) ∧
      1 / (20 * (1 : ℝ) * (7 : ℝ) ^ ((2 : ℤ) - 1)) ≤
        (bvOutcomePMF (V := Finset.univ) Finset.univ_nonempty x δ (some x)).toReal := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let x : Fin 2 → ZMod 7 := fun _ => 1
  let δ : (Fin 2 → ZMod 7) → ZMod 7 := fun _ => 1
  have hδ : ∀ a, modAbs (δ a) ≤ 1 := fun _ => by
    have h1 : (1 : ZMod 7).val = 1 := by decide
    simp [δ, modAbs, h1]
  exact ⟨hδ, by
    simpa using proposition_4_main (mStar := 2) (q := 7) (t := 1) (by decide) le_rfl (by decide)
      x δ hδ⟩

end Papers.arxiv_2301_02988
