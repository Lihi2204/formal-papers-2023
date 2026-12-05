module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00209.Defs
public import Papers.arxiv_2303_00209.FidelityAndTruncation
public import Papers.arxiv_2303_00209.Whitening
public import Papers.arxiv_2303_00209.TruncatedProgram
public import Papers.arxiv_2303_00209.TargetSystem
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Lemma 5.2 (`lemma:badness`): Bounding the Badness Probability

This module proves **Lemma 5.2** (`lemma:badness`, `main.tex:752-755`): for every fixed classical
memory state `w ∈ W` and target distribution `P` with `‖P‖₂ ≤ 4 · 2^ℓ · 2^{-n/2}`, the fraction of
samples `a ∈ A` for which `(w, a)` is bad is at most `2^{-k} = 2^{-(k' - 1)}`.
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

section BadnessLemma

variable {X A V W : Type*}

/-- Positive scaling of a vector preserves positivity of `(condXOfVecBip ρ v).trace.re`. -/
private theorem condXOfVecBip_smul_trace_pos [Fintype X] [Fintype V]
    (ρ : Matrix (X × V) (X × V) ℂ) (v : EuclideanSpace ℂ V) {c : ℝ} (hc : 0 < c)
    (hpos : 0 < (condXOfVecBip ρ v).trace.re) :
    0 < (condXOfVecBip ρ ((c : ℂ) • v)).trace.re := by
  have hsm : ∀ x : X, (condXOfVecBip ρ ((c : ℂ) • v) x x).re =
      c ^ 2 * (condXOfVecBip ρ v x x).re := by
    intro x
    have h1 : condXOfVecBip ρ ((c : ℂ) • v) x x =
        ((c ^ 2 : ℝ) : ℂ) * condXOfVecBip ρ v x x := by
      simp only [condXOfVecBip_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr : (condXOfVecBip ρ ((c : ℂ) • v)).trace.re =
      c ^ 2 * (condXOfVecBip ρ v).trace.re := by
    simp only [Matrix.trace, diag_apply, Complex.re_sum, hsm, ← Finset.mul_sum]
  rw [htr]; positivity

/-- Trace of `condXOfVecBip` equals `1` for any unit vector when `partialTraceLeft ρ = 1`. -/
private theorem trace_condXOfVecBip_eq_one_of_whitened [Fintype X] [Fintype V] [DecidableEq V]
    {ρ : Matrix (X × V) (X × V) ℂ} (hpt : partialTraceLeft ρ = 1)
    {u : EuclideanSpace ℂ V} (hu : ‖u‖ = 1) :
    (condXOfVecBip ρ u).trace.re = 1 := by
  rw [trace_condXOfVecBip_eq_quadForm, hpt, one_mulVec]
  have hsq : ∑ i : V, ‖u.ofLp i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
  have hterm (i : V) : star (u.ofLp i) * u.ofLp i = ((‖u.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [dotProduct, Pi.star_apply, hterm, ← Complex.ofReal_sum, hsq, Complex.ofReal_one,
    Complex.one_re]

/-- Pulling back a unit vector through a whitening map `Q` yields a unit vector with identical
induced distribution and positive trace. -/
private theorem pull_unit_vec_of_whitened [Fintype X] [Fintype V]
    {V' : Type*} [Fintype V'] [DecidableEq V']
    {ρ : Matrix (X × V) (X × V) ℂ} {Q : Matrix V V' ℂ} {ρ' : Matrix (X × V') (X × V') ℂ}
    (hpt : partialTraceLeft ρ' = 1)
    (hcond : ∀ u : EuclideanSpace ℂ V',
      condXOfVecBip ρ' u = condXOfVecBip ρ (WithLp.toLp 2 (Q *ᵥ u.ofLp)))
    {u : EuclideanSpace ℂ V'} (hu : ‖u‖ = 1) :
    ∃ v : EuclideanSpace ℂ V, ‖v‖ = 1 ∧ 0 < (condXOfVecBip ρ v).trace.re ∧
      inducedDistBip ρ' u = inducedDistBip ρ v := by
  have htr1 : (condXOfVecBip ρ' u).trace.re = 1 :=
    trace_condXOfVecBip_eq_one_of_whitened hpt hu
  let z : EuclideanSpace ℂ V := WithLp.toLp 2 (Q *ᵥ u.ofLp)
  have hz_tr : (condXOfVecBip ρ z).trace.re = 1 := by rw [← hcond u, htr1]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, trace_condXOfVecBip_eq_quadForm, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero,
      Complex.zero_re] at hz_tr
    norm_num at hz_tr
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let v : EuclideanSpace ℂ V := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hv_norm : ‖v‖ = 1 := by
    simp only [v, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hz_pos)]
    exact inv_mul_cancel₀ hz_pos.ne'
  have hc : (((‖z‖⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast inv_ne_zero hz_pos.ne'
  have hdist_eq : inducedDistBip ρ' u = inducedDistBip ρ v := by
    have h1 : inducedDistBip ρ' u = inducedDistBip ρ z := by
      funext x; simp only [inducedDistBip_apply, hcond u, z]
    rw [h1]
    exact (inducedDistBip_smul ρ z hc).symm
  have hv_tr : 0 < (condXOfVecBip ρ v).trace.re :=
    condXOfVecBip_smul_trace_pos ρ z (inv_pos.mpr hz_pos) (by linarith)
  exact ⟨v, hv_norm, hv_tr, hdist_eq⟩

/-- Conjugating a bipartite matrix by `1 ⊗ U` pulls `condXOfVecBip` back along `U *ᵥ ·`. -/
private theorem condXOfVecBip_conj_kronecker [Fintype X] [DecidableEq X]
    {V' V'' : Type*} [Fintype V'] [Fintype V'']
    (σ : Matrix (X × V') (X × V') ℂ) (U : Matrix V' V'' ℂ) (z : EuclideanSpace ℂ V'') :
    condXOfVecBip (((1 : Matrix X X ℂ) ⊗ₖ U)ᴴ * σ * ((1 : Matrix X X ℂ) ⊗ₖ U)) z =
      condXOfVecBip σ (WithLp.toLp 2 (U *ᵥ z.ofLp)) := by
  have hent : ∀ x x' i j,
      (((1 : Matrix X X ℂ) ⊗ₖ U)ᴴ * σ * ((1 : Matrix X X ℂ) ⊗ₖ U)) (x, i) (x', j) =
        ∑ a : V', ∑ c : V', star (U a i) * σ (x, a) (x', c) * U c j := by
    intro x x' i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x']
    · have hinner : ∀ c : V',
          (((1 : Matrix X X ℂ) ⊗ₖ U)ᴴ * σ) (x, i) (x', c) *
              ((1 : Matrix X X ℂ) ⊗ₖ U) (x', c) (x', j) =
            ∑ a : V', star (U a i) * σ (x, a) (x', c) * U c j := by
        intro c
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_eq_single x]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul]
        · intro y _ hy
          refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => ?_) _
          simp [conjTranspose_apply, kroneckerMap_apply, hy]
        · intro h; exact absurd (Finset.mem_univ x) h
      simp_rw [hinner]
      exact Finset.sum_comm
    · intro y _ hy
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [kroneckerMap_apply, hy]
    · intro h; exact absurd (Finset.mem_univ x') h
  ext x x'
  simp only [condXOfVecBip_apply, hent, mulVec, dotProduct, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  let F : (V'' × V'') × (V' × V') → ℂ := fun ⟨⟨i, j⟩, ⟨a, c⟩⟩ =>
    star (z.ofLp i) * (star (U a i) * σ (x, a) (x', c) * U c j) * z.ofLp j
  have hL : (∑ i : V'', ∑ j : V'', ∑ a : V', ∑ c : V',
      star (z.ofLp i) * (star (U a i) * σ (x, a) (x', c) * U c j) * z.ofLp j) =
      ∑ t : (V'' × V'') × (V' × V'), F t := by
    simp only [Fintype.sum_prod_type, F]
  have hR : (∑ a : V', ∑ c : V', ∑ i : V'', ∑ j : V'',
      star (z.ofLp i) * star (U a i) * σ (x, a) (x', c) * (U c j * z.ofLp j)) =
      ∑ t : (V'' × V'') × (V' × V'), F t := by
    let e : (V' × V') × (V'' × V'') ≃ (V'' × V'') × (V' × V') := Equiv.prodComm _ _
    rw [← Fintype.sum_equiv e (fun s => F (e s)) F (fun _ => rfl)]
    simp only [Fintype.sum_prod_type, F, e, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hL, ← hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Isometry of multiplication by a matrix `U` with orthonormal columns (`Uᴴ * U = 1`). -/
private theorem norm_mulVec_of_gram_one {V' V'' : Type*} [Fintype V'] [Fintype V'']
    [DecidableEq V'']
    {U : Matrix V' V'' ℂ} (hU : Uᴴ * U = 1) (z : EuclideanSpace ℂ V'') :
    ‖WithLp.toLp 2 (U *ᵥ z.ofLp)‖ = ‖z‖ := by
  have hsq : ‖WithLp.toLp 2 (U *ᵥ z.ofLp)‖ ^ 2 = ‖z‖ ^ 2 := by
    have hL : (‖WithLp.toLp 2 (U *ᵥ z.ofLp)‖ ^ 2 : ℝ) =
        (star (U *ᵥ z.ofLp) ⬝ᵥ (U *ᵥ z.ofLp)).re := by
      rw [EuclideanSpace.norm_sq_eq]
      have ht (a : V') : (star ((U *ᵥ z.ofLp) a) * (U *ᵥ z.ofLp) a).re =
          ‖(U *ᵥ z.ofLp) a‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, ht]
    have hR : (‖z‖ ^ 2 : ℝ) = (star z.ofLp ⬝ᵥ z.ofLp).re := by
      rw [EuclideanSpace.norm_sq_eq]
      have ht (j : V'') : (star (z.ofLp j) * z.ofLp j).re = ‖z.ofLp j‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, ht]
    have hdot : star (U *ᵥ z.ofLp) ⬝ᵥ (U *ᵥ z.ofLp) = star z.ofLp ⬝ᵥ z.ofLp := by
      calc star (U *ᵥ z.ofLp) ⬝ᵥ (U *ᵥ z.ofLp)
          = (star z.ofLp ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ z.ofLp) := by rw [star_mulVec]
        _ = star z.ofLp ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ z.ofLp)) := (dotProduct_mulVec _ _ _).symm
        _ = star z.ofLp ⬝ᵥ ((Uᴴ * U) *ᵥ z.ofLp) := by rw [mulVec_mulVec]
        _ = star z.ofLp ⬝ᵥ z.ofLp := by rw [hU, one_mulVec]
    rw [hL, hdot, hR]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z), hsq]

/-- Numerical parameter check for `card_bad_rows_of_whitened_hermitian` with `δ = 1/2`. -/
private theorem badness_delta_bound {d q : ℕ} {r r' : ℝ}
    (hpos : 0 < d) (hd : d ≤ 2 ^ q) (hr7 : 7 ≤ r) (hqr : (q : ℝ) + r + 1 - r' ≤ -2 * r - 6) :
    d = 1 ∨
      4 * Real.sqrt ((d : ℝ) * ((2 : ℝ) ^ (-r') / ((1 / 2 : ℝ) * (2 : ℝ) ^ (-r)))) +
        Real.exp (-(d : ℝ)) ≤ (1 / 2 : ℝ) := by
  by_cases h1 : d = 1
  · exact Or.inl h1
  · right
    have hge2 : 2 ≤ d := by omega
    have hcard_r : (d : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by exact_mod_cast hd
    have hratio : (2 : ℝ) ^ (-r') / ((1 / 2 : ℝ) * (2 : ℝ) ^ (-r)) =
        (2 : ℝ) ^ (r + 1 - r') := by
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
        show ((1 / 2 : ℝ)⁻¹ : ℝ) = (2 : ℝ) ^ (1 : ℝ) by norm_num]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hrad : (d : ℝ) * ((2 : ℝ) ^ (-r') / ((1 / 2 : ℝ) * (2 : ℝ) ^ (-r))) ≤
        (2 : ℝ) ^ (-20 : ℝ) := by
      rw [hratio]
      calc (d : ℝ) * (2 : ℝ) ^ (r + 1 - r')
          ≤ (2 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (r + 1 - r') :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = (2 : ℝ) ^ ((q : ℝ) + r + 1 - r') := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-20 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hterm1 : 4 * Real.sqrt ((d : ℝ) * ((2 : ℝ) ^ (-r') / ((1 / 2 : ℝ) * (2 : ℝ) ^ (-r)))) ≤
        1 / 256 := by
      have hsq : Real.sqrt ((2 : ℝ) ^ (-20 : ℝ)) = 1 / 1024 := by
        have : (2 : ℝ) ^ (-20 : ℝ) = (1 / 1024 : ℝ) ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
      calc 4 * Real.sqrt _ ≤ 4 * Real.sqrt ((2 : ℝ) ^ (-20 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
        _ = 4 * (1 / 1024) := by rw [hsq]
        _ = 1 / 256 := by norm_num
    have hterm2 : Real.exp (-(d : ℝ)) ≤ 729 / 4096 := by
      have hge2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge2
      calc Real.exp (-(d : ℝ))
          ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ) := by rw [← Real.exp_add]; norm_num
        _ ≤ (27 / 64 : ℝ) * (27 / 64 : ℝ) :=
            mul_le_mul exp_neg_one_le exp_neg_one_le (Real.exp_pos _).le (by norm_num)
        _ = 729 / 4096 := by norm_num
    linarith

/-- Total-variation bound between `inducedDistBip σ' u` and `inducedDistBip σG u` given a
trace-norm bound on `σ' - σG`. -/
private theorem l1_dist_sub_proj_le [Fintype X] [DecidableEq X] {V' : Type*} [Fintype V']
    [DecidableEq V']
    {σ' σG : Matrix (X × V') (X × V') ℂ} (hσG_psd : σG.PosSemidef)
    {u : EuclideanSpace ℂ V'} (hu : ‖u‖ = 1) {n r : ℝ} {q : ℕ}
    (hq : (q : ℝ) ≤ r - 7) (_hr7 : 7 ≤ r)
    (htn_diff : (σ' - σG).traceNorm ≤ 12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n))
    (htr_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (-n) ≤ (condXOfVecBip σ' u).trace.re) :
    0 < (condXOfVecBip σG u).trace.re ∧
    ∑ x : X, |inducedDistBip σ' u x - inducedDistBip σG u x| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
  have htr_σu_pos : 0 < (condXOfVecBip σ' u).trace.re := by linarith
  have htn_u : (condXOfVecBip σ' u - condXOfVecBip σG u).traceNorm ≤
      12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n) := by
    have hsub_cond : condXOfVecBip σ' u - condXOfVecBip σG u =
        condXOfVecBip (σ' - σG) u := by
      ext x x'
      simp only [Matrix.sub_apply, condXOfVecBip_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsub_cond]
    exact (traceNorm_condXOfVecBip_le (σ' - σG) hu).trans htn_diff
  have htr_diff_le : |(condXOfVecBip σ' u).trace.re - (condXOfVecBip σG u).trace.re| ≤
      (condXOfVecBip σ' u - condXOfVecBip σG u).traceNorm := by
    have h1 : |(condXOfVecBip σ' u).trace.re - (condXOfVecBip σG u).trace.re| ≤
        ∑ x : X, ‖(condXOfVecBip σ' u - condXOfVecBip σG u) x x‖ := by
      simp only [Matrix.trace, diag_apply, Complex.re_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [← Complex.sub_re, ← Matrix.sub_apply]
      exact Complex.abs_re_le_norm _
    exact h1.trans (sum_norm_diag_le_traceNorm _)
  have h48_le : 48 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) := by
    have hq1 : (q : ℝ) - 2 * r ≤ -r - 7 := by linarith
    calc 48 * (2 : ℝ) ^ ((q : ℝ) - 2 * r)
        ≤ 48 * (2 : ℝ) ^ (-r - 7) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1)
            (by norm_num)
      _ = (48 / 128 : ℝ) * (2 : ℝ) ^ (-r) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num; ring
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (-r) := by positivity
          linarith
  have htr_σG_pos : 0 < (condXOfVecBip σG u).trace.re := by
    have h1 := (abs_le.mp (htr_diff_le.trans htn_u)).2
    have h3 : (2 : ℝ) ^ (-r) ≤ 1 := by
      calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    have h4 : 12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n) ≤
        (1 / 8 : ℝ) * (2 : ℝ) ^ (-n) := by
      have : 12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) ≤ 1 / 8 := by linarith
      exact mul_le_mul_of_nonneg_right this h2n_pos.le
    linarith
  refine ⟨htr_σG_pos, ?_⟩
  set tu := (condXOfVecBip σ' u).trace.re
  set tg := (condXOfVecBip σG u).trace.re
  have hstep : ∑ x : X, |inducedDistBip σ' u x - inducedDistBip σG u x| ≤
      (condXOfVecBip σ' u - condXOfVecBip σG u).traceNorm / tu + |tu - tg| / tu := by
    have htri : ∀ x : X, |inducedDistBip σ' u x - inducedDistBip σG u x| ≤
        |(condXOfVecBip σ' u x x).re - (condXOfVecBip σG u x x).re| / tu +
          (condXOfVecBip σG u x x).re * (|tu - tg| / (tu * tg)) := by
      intro x
      simp only [inducedDistBip_apply]
      have hnn_g : 0 ≤ (condXOfVecBip σG u x x).re := condXOfVecBip_diag_nonneg hσG_psd u x
      have hsplit : (condXOfVecBip σ' u x x).re / tu - (condXOfVecBip σG u x x).re / tg =
          ((condXOfVecBip σ' u x x).re - (condXOfVecBip σG u x x).re) / tu +
            (condXOfVecBip σG u x x).re * ((tg - tu) / (tu * tg)) := by
        field_simp [htr_σu_pos.ne', htr_σG_pos.ne']; ring
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos htr_σu_pos]
      · rw [abs_mul, abs_of_nonneg hnn_g, abs_div,
          abs_of_pos (mul_pos htr_σu_pos htr_σG_pos), abs_sub_comm]
    calc ∑ x : X, |inducedDistBip σ' u x - inducedDistBip σG u x|
        ≤ ∑ x : X, (|(condXOfVecBip σ' u x x).re - (condXOfVecBip σG u x x).re| / tu +
            (condXOfVecBip σG u x x).re * (|tu - tg| / (tu * tg))) :=
          Finset.sum_le_sum fun x _ => htri x
      _ = (∑ x : X, |(condXOfVecBip σ' u x x).re - (condXOfVecBip σG u x x).re|) / tu +
            tg * (|tu - tg| / (tu * tg)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
          congr 2
          simp [tg, Matrix.trace, diag_apply, Complex.re_sum]
      _ ≤ (condXOfVecBip σ' u - condXOfVecBip σG u).traceNorm / tu + |tu - tg| / tu := by
          have hdiag_le : ∑ x : X,
              |(condXOfVecBip σ' u x x).re - (condXOfVecBip σG u x x).re| ≤
              (condXOfVecBip σ' u - condXOfVecBip σG u).traceNorm := by
            refine (Finset.sum_le_sum fun x _ => ?_).trans (sum_norm_diag_le_traceNorm _)
            rw [← Complex.sub_re, ← Matrix.sub_apply]
            exact Complex.abs_re_le_norm _
          have hcancel : tg * (|tu - tg| / (tu * tg)) = |tu - tg| / tu := by
            field_simp [htr_σu_pos.ne', htr_σG_pos.ne']
          rw [hcancel]
          exact add_le_add_left (div_le_div_of_nonneg_right hdiag_le htr_σu_pos.le) _
  calc ∑ x : X, |inducedDistBip σ' u x - inducedDistBip σG u x|
      ≤ 2 * (condXOfVecBip σ' u - condXOfVecBip σG u).traceNorm / tu := by
        have h1 : (condXOfVecBip σ' u - condXOfVecBip σG u).traceNorm / tu + |tu - tg| / tu ≤
            2 * (condXOfVecBip σ' u - condXOfVecBip σG u).traceNorm / tu := by
          rw [← add_div, two_mul]
          exact div_le_div_of_nonneg_right (add_le_add_right htr_diff_le _) htr_σu_pos.le
        exact hstep.trans h1
    _ ≤ 2 * (12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n)) /
          ((1 / 2 : ℝ) * (2 : ℝ) ^ (-n)) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htn_u (by norm_num))
          htr_σu_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) htr_ge)
    _ = 48 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) := by field_simp [h2n_pos.ne']; ring
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) := h48_le

/-- Spectral truncation of a whitened target bipartite state `σ' = sigmaBipOfTau τ' P` onto
eigenvalues `≥ θlam`, producing the restricted PSD matrix `σsub` on `V''`. -/
private theorem spectral_truncation_subspace.{u} [Fintype X] [DecidableEq X]
    {V' : Type u} [Fintype V'] [DecidableEq V']
    {τ' : Matrix (X × V') (X × V') ℂ} (hτ'_psd : τ'.PosSemidef)
    (hpt : partialTraceLeft τ' = 1)
    {P : X → ℝ} (hP_nn : ∀ x, 0 ≤ P x)
    {ℓ ℓ' r : ℝ} {q : ℕ} (hcardV' : Fintype.card V' ≤ 2 ^ q)
    (hℓ_eq : 5 * ℓ + 13 * r + 2 = ℓ')
    (hP_l2 : vecL2Norm P ≤ 4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2))
    (hlinf_u : ∀ u : EuclideanSpace ℂ V', ‖u‖ = 1 →
      lInfNorm (inducedDistBip τ' u) ≤
        (2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))))
    (hip_u_le : ∀ u : EuclideanSpace ℂ V', ‖u‖ = 1 →
      realInner (inducedDistBip τ' u) P ≤
        16 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)))) :
    let n : ℝ := Real.logb 2 (Fintype.card X)
    let σ' := sigmaBipOfTau τ' P
    ∃ (V'' : Type u) (_ : Fintype V'') (_ : DecidableEq V'')
      (Usub : Matrix V' V'' ℂ) (P_V : Matrix V' V' ℂ) (σsub : Matrix (X × V'') (X × V'') ℂ),
      Fintype.card V'' ≤ Fintype.card V' ∧
      Usubᴴ * Usub = 1 ∧
      P_V = Usub * Usubᴴ ∧
      IsOrthProj P_V ∧
      σsub = ((1 : Matrix X X ℂ) ⊗ₖ Usub)ᴴ * σ' * ((1 : Matrix X X ℂ) ⊗ₖ Usub) ∧
      σsub.PosSemidef ∧
      (σ' - ((1 : Matrix X X ℂ) ⊗ₖ P_V) * σ' * ((1 : Matrix X X ℂ) ⊗ₖ P_V)).traceNorm ≤
        12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n) ∧
      ∀ z : EuclideanSpace ℂ V'', ‖z‖ = 1 → 0 < (condXOfVecBip σsub z).trace.re →
        vecL2Norm (inducedDistBip σsub z) ≤ (2 : ℝ) ^ ℓ' * (2 : ℝ) ^ (-n / 2) := by
  classical
  set n : ℝ := Real.logb 2 (Fintype.card X)
  let σ' : Matrix (X × V') (X × V') ℂ := sigmaBipOfTau τ' P
  have hσ'_psd : σ'.PosSemidef := sigmaBipOfTau_posSemidef hτ'_psd P
  let Hσ : Matrix V' V' ℂ := partialTraceLeft σ'
  have hHσ_psd : Hσ.PosSemidef := posSemidef_partialTraceLeft hσ'_psd
  have hHσ : Hσ.IsHermitian := hHσ_psd.isHermitian
  let b : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V') := hHσ.eigenvectorBasis
  let lam : V' → ℝ := hHσ.eigenvalues
  have hbv_eq : ∀ i : V', Hσ *ᵥ (b i).ofLp = (lam i : ℂ) • (b i).ofLp := fun i => by
    ext a
    simpa only [b, lam, Pi.smul_apply, smul_eq_mul, Complex.real_smul] using
      congrFun (hHσ.mulVec_eigenvectorBasis i) a
  have htr1 : ∀ u : EuclideanSpace ℂ V', ‖u‖ = 1 → (condXOfVecBip τ' u).trace.re = 1 :=
    fun u hu => trace_condXOfVecBip_eq_one_of_whitened hpt hu
  have hlam_eq : ∀ i : V', (condXOfVecBip σ' (b i)).trace.re = lam i := by
    intro i
    rw [trace_condXOfVecBip_eq_quadForm, hbv_eq i, dotProduct_smul, smul_eq_mul]
    have hnorm : star (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
      have hsq : ∑ j : V', ‖(b i).ofLp j‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, b.orthonormal.1 i, one_pow]
      have hterm (j : V') : star ((b i).ofLp j) * (b i).ofLp j =
          ((‖(b i).ofLp j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [dotProduct, Pi.star_apply, hterm, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    rw [hnorm, mul_one, Complex.ofReal_re]
  have htr_σ'_eq : σ'.trace.re = ∑ i : V', lam i := by
    have h1 : σ'.trace = Hσ.trace := (trace_partialTraceLeft σ').symm
    rw [h1, hHσ.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have htr_σ'_le : σ'.trace.re ≤
      (Fintype.card V' : ℝ) * (16 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n)) := by
    rw [htr_σ'_eq]
    calc ∑ i : V', lam i
        = ∑ i : V', (condXOfVecBip σ' (b i)).trace.re :=
          Finset.sum_congr rfl fun i _ => (hlam_eq i).symm
      _ ≤ ∑ _i : V', 16 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hbi := b.orthonormal.1 i
          rw [trace_condXOfVecBip_sigmaBipOfTau τ' hP_nn (b i) (by rw [htr1 _ hbi]; norm_num),
            htr1 _ hbi, one_mul]
          exact hip_u_le (b i) hbi
      _ = (Fintype.card V' : ℝ) * (16 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  let θlam : ℝ := (2 : ℝ) ^ (-4 * r - 2 * ℓ) * (2 : ℝ) ^ (-n)
  let V'' := {i : V' // θlam ≤ lam i}
  let Usub : Matrix V' V'' ℂ := Matrix.of fun a j => (b j.1).ofLp a
  have hUsub_gram : Usubᴴ * Usub = 1 := by
    apply Matrix.ext; intro j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∑ a : V', Usubᴴ j a * Usub a k = inner ℂ (b j.1) (b k.1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [conjTranspose_apply, Usub, Matrix.of_apply, Pi.star_apply]
      ring
    rw [hterm]
    by_cases h : j = k
    · subst h; rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j.1]; simp
    · simp [h, b.orthonormal.2 (fun heq => h (Subtype.ext heq))]
  let P_V : Matrix V' V' ℂ := Usub * Usubᴴ
  have hPV_orth : IsOrthProj P_V := by
    refine ⟨?_, ?_⟩
    · simp only [P_V, conjTranspose_mul, conjTranspose_conjTranspose]
    · calc P_V * P_V = Usub * (Usubᴴ * Usub) * Usubᴴ := by simp only [P_V, Matrix.mul_assoc]
        _ = Usub * (1 : Matrix V'' V'' ℂ) * Usubᴴ := by rw [hUsub_gram]
        _ = P_V := by rw [Matrix.mul_one]
  let σG : Matrix (X × V') (X × V') ℂ :=
    ((1 : Matrix X X ℂ) ⊗ₖ P_V) * σ' * ((1 : Matrix X X ℂ) ⊗ₖ P_V)
  have htn_diff : (σ' - σG).traceNorm ≤ 12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n) := by
    let PX : Matrix (X × V') (X × V') ℂ := (1 : Matrix X X ℂ) ⊗ₖ P_V
    have hPX : IsOrthProj PX := isOrthProj_one.kronecker hPV_orth
    have hdw := prop_distance_weight hσ'_psd hPX
    have htr_PX : (PX * σ').trace.re = ∑ j : V'', lam j.1 := by
      have h1 : (PX * σ').trace = (P_V * Hσ).trace := by
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, PX, kroneckerMap_apply,
          Matrix.one_apply, Hσ, partialTraceLeft_apply, Fintype.sum_prod_type]
        calc ∑ x : X, ∑ a : V', ∑ y : X, ∑ c : V',
              (if x = y then 1 else 0) * P_V a c * σ' (y, c) (x, a)
            = ∑ x : X, ∑ a : V', ∑ c : V', P_V a c * σ' (x, c) (x, a) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single x]
              · simp only [ite_true, one_mul]
              · intro y _ hy; simp [Ne.symm hy]
              · intro h; exact absurd (Finset.mem_univ x) h
          _ = ∑ a : V', ∑ c : V', P_V a c * ∑ x : X, σ' (x, c) (x, a) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      have h2 : (P_V * Hσ).trace = (Usubᴴ * Hσ * Usub).trace := by
        calc (P_V * Hσ).trace = (Usub * (Usubᴴ * Hσ)).trace := by simp only [P_V, Matrix.mul_assoc]
          _ = (Usubᴴ * Hσ * Usub).trace := trace_mul_comm Usub (Usubᴴ * Hσ)
      rw [h2]
      have hdiag_j : ∀ j : V'', (Usubᴴ * Hσ * Usub) j j = (lam j.1 : ℂ) := by
        intro j
        have hcol : ∀ a : V', (Hσ * Usub) a j = (lam j.1 : ℂ) * (b j.1).ofLp a := fun a => by
          rw [Matrix.mul_apply]
          simpa only [Usub, Matrix.of_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
            congrFun (hbv_eq j.1) a
        calc (Usubᴴ * Hσ * Usub) j j = (Usubᴴ * (Hσ * Usub)) j j := by rw [Matrix.mul_assoc]
          _ = ∑ a : V', star ((b j.1).ofLp a) * ((lam j.1 : ℂ) * (b j.1).ofLp a) := by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [hcol a, conjTranspose_apply]
              simp only [Usub, Matrix.of_apply]
          _ = (lam j.1 : ℂ) * ∑ a : V', star ((b j.1).ofLp a) * (b j.1).ofLp a := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = (lam j.1 : ℂ) := by
              have h1' : ∑ a : V', star ((b j.1).ofLp a) * (b j.1).ofLp a = 1 := by
                have hg := congrFun (congrFun hUsub_gram j) j
                rw [Matrix.mul_apply, Matrix.one_apply_eq] at hg
                simpa only [conjTranspose_apply, Usub, Matrix.of_apply] using hg
              rw [h1', mul_one]
      simp only [Matrix.trace, diag_apply, hdiag_j, Complex.re_sum, Complex.ofReal_re]
    have htr_diff : σ'.trace.re - (PX * σ').trace.re ≤ (Fintype.card V' : ℝ) * θlam := by
      rw [htr_σ'_eq, htr_PX]
      have hsub : (∑ j : V'', lam j.1) =
          ∑ i ∈ Finset.univ.filter (fun i : V' => θlam ≤ lam i), lam i :=
        Finset.sum_nbij (fun j : V'' => j.1)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub]
      have hsplit : ∑ i : V', lam i =
          (∑ i ∈ Finset.univ.filter (fun i : V' => θlam ≤ lam i), lam i) +
          (∑ i ∈ Finset.univ.filter (fun i : V' => ¬ θlam ≤ lam i), lam i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : V' => θlam ≤ lam i) lam).symm
      rw [hsplit, add_sub_cancel_left]
      calc ∑ i ∈ Finset.univ.filter (fun i : V' => ¬ θlam ≤ lam i), lam i
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : V' => ¬ θlam ≤ lam i), θlam :=
            Finset.sum_le_sum fun i hi => le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2)
        _ = ((Finset.univ.filter (fun i : V' => ¬ θlam ≤ lam i)).card : ℝ) * θlam := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card V' : ℝ) * θlam :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
    have htr_PX_nn : 0 ≤ (PX * σ').trace.re :=
      (Complex.nonneg_iff.mp (hPX.posSemidef.trace_mul_nonneg hσ'_psd)).1
    have htr_σ'_nn : 0 ≤ σ'.trace.re := (Complex.nonneg_iff.mp hσ'_psd.trace_nonneg).1
    have htr_PX_le : (PX * σ').trace.re ≤ σ'.trace.re := by
      have h1 := (Complex.nonneg_iff.mp (hPX.one_sub.posSemidef.trace_mul_nonneg hσ'_psd)).1
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h1
      linarith
    have hcard_le_2q : (Fintype.card V' : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by exact_mod_cast hcardV'
    have hsq_le : (σ' - σG).traceNorm ^ 2 ≤
        (12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n)) ^ 2 := by
      have h8 : 4 * σ'.trace.re ^ 2 - 4 * (PX * σ').trace.re ^ 2 ≤
          8 * (σ'.trace.re - (PX * σ').trace.re) * σ'.trace.re := by
        have hfac : 4 * σ'.trace.re ^ 2 - 4 * (PX * σ').trace.re ^ 2 =
            4 * (σ'.trace.re - (PX * σ').trace.re) * (σ'.trace.re + (PX * σ').trace.re) := by ring
        rw [hfac]; nlinarith
      calc (σ' - σG).traceNorm ^ 2
          ≤ 4 * σ'.trace.re ^ 2 - 4 * (PX * σ').trace.re ^ 2 := hdw
        _ ≤ 8 * (σ'.trace.re - (PX * σ').trace.re) * σ'.trace.re := h8
        _ ≤ 8 * ((Fintype.card V' : ℝ) * θlam) *
              ((Fintype.card V' : ℝ) * (16 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left htr_diff (by norm_num)) htr_σ'_le htr_σ'_nn
              (by positivity)
        _ ≤ 8 * ((2 : ℝ) ^ (q : ℝ) * θlam) *
              ((2 : ℝ) ^ (q : ℝ) * (16 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcard_le_2q (by positivity)) (by norm_num))
              (mul_le_mul_of_nonneg_right hcard_le_2q (by positivity))
              (by positivity) (by positivity)
        _ = 128 * ((2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n)) ^ 2 := by
            simp only [θlam]
            have hpow : (2 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (q : ℝ) *
                ((2 : ℝ) ^ (-4 * r - 2 * ℓ) * (2 : ℝ) ^ (2 * ℓ)) =
                ((2 : ℝ) ^ ((q : ℝ) - 2 * r)) ^ 2 := by
              rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
            calc 8 * ((2 : ℝ) ^ (q : ℝ) * ((2 : ℝ) ^ (-4 * r - 2 * ℓ) * (2 : ℝ) ^ (-n))) *
                  ((2 : ℝ) ^ (q : ℝ) * (16 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n)))
                = 128 * ((2 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (q : ℝ) *
                    ((2 : ℝ) ^ (-4 * r - 2 * ℓ) * (2 : ℝ) ^ (2 * ℓ))) *
                    ((2 : ℝ) ^ (-n) * (2 : ℝ) ^ (-n)) := by ring
              _ = 128 * ((2 : ℝ) ^ ((q : ℝ) - 2 * r)) ^ 2 * ((2 : ℝ) ^ (-n)) ^ 2 := by
                  rw [hpow, ← sq ((2 : ℝ) ^ (-n))]
              _ = 128 * ((2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n)) ^ 2 := by ring
        _ ≤ (12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n)) ^ 2 := by
            nlinarith [sq_nonneg ((2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n))]
    calc (σ' - σG).traceNorm
        = Real.sqrt ((σ' - σG).traceNorm ^ 2) := (Real.sqrt_sq (traceNorm_nonneg _)).symm
      _ ≤ Real.sqrt ((12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = 12 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (2 : ℝ) ^ (-n) := Real.sqrt_sq (by positivity)
  let σsub : Matrix (X × V'') (X × V'') ℂ :=
    ((1 : Matrix X X ℂ) ⊗ₖ Usub)ᴴ * σ' * ((1 : Matrix X X ℂ) ⊗ₖ Usub)
  have hσsub_psd : σsub.PosSemidef := hσ'_psd.conjTranspose_mul_mul_same _
  have hl2_sub : ∀ z : EuclideanSpace ℂ V'', ‖z‖ = 1 → 0 < (condXOfVecBip σsub z).trace.re →
      vecL2Norm (inducedDistBip σsub z) ≤ (2 : ℝ) ^ ℓ' * (2 : ℝ) ^ (-n / 2) := by
    intro z hz _
    let u : EuclideanSpace ℂ V' := WithLp.toLp 2 (Usub *ᵥ z.ofLp)
    have hu_norm : ‖u‖ = 1 := by rw [norm_mulVec_of_gram_one hUsub_gram z, hz]
    have htr_u_ge : θlam ≤ (condXOfVecBip σ' u).trace.re := by
      have hHu : Hσ *ᵥ u.ofLp = Usub *ᵥ (fun j : V'' => (lam j.1 : ℂ) * z.ofLp j) := by
        funext a
        simp only [u, Usub, Matrix.of_apply, mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 := congrFun (hbv_eq j.1) a
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
        calc ∑ c : V', Hσ a c * ((b j.1).ofLp c * z.ofLp j)
            = (∑ c : V', Hσ a c * (b j.1).ofLp c) * z.ofLp j := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
          _ = ((lam j.1 : ℂ) * (b j.1).ofLp a) * z.ofLp j := by rw [h1]
          _ = (b j.1).ofLp a * ((lam j.1 : ℂ) * z.ofLp j) := by ring
      have hquad : star u.ofLp ⬝ᵥ (Hσ *ᵥ u.ofLp) =
          ∑ j : V'', ((lam j.1 * ‖z.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
        rw [hHu]
        calc star (Usub *ᵥ z.ofLp) ⬝ᵥ (Usub *ᵥ fun j => (lam j.1 : ℂ) * z.ofLp j)
            = (star z.ofLp ᵥ* Usubᴴ) ⬝ᵥ (Usub *ᵥ fun j => (lam j.1 : ℂ) * z.ofLp j) := by
              rw [star_mulVec]
          _ = star z.ofLp ⬝ᵥ (Usubᴴ *ᵥ (Usub *ᵥ fun j => (lam j.1 : ℂ) * z.ofLp j)) :=
              (dotProduct_mulVec _ _ _).symm
          _ = star z.ofLp ⬝ᵥ ((Usubᴴ * Usub) *ᵥ fun j => (lam j.1 : ℂ) * z.ofLp j) := by
              rw [mulVec_mulVec]
          _ = star z.ofLp ⬝ᵥ fun j => (lam j.1 : ℂ) * z.ofLp j := by rw [hUsub_gram, one_mulVec]
          _ = ∑ j : V'', ((lam j.1 * ‖z.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
              simp only [dotProduct, Pi.star_apply]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hsq : star (z.ofLp j) * z.ofLp j = ((‖z.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              calc star (z.ofLp j) * ((lam j.1 : ℂ) * z.ofLp j)
                  = (lam j.1 : ℂ) * (star (z.ofLp j) * z.ofLp j) := by ring
                _ = ((lam j.1 * ‖z.ofLp j‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, Complex.ofReal_mul]
      rw [trace_condXOfVecBip_eq_quadForm, hquad, Complex.re_sum]
      have hsum_z : ∑ j : V'', ‖z.ofLp j‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hz, one_pow]
      calc θlam = ∑ j : V'', θlam * ‖z.ofLp j‖ ^ 2 := by rw [← Finset.mul_sum, hsum_z, mul_one]
        _ ≤ ∑ j : V'', lam j.1 * ‖z.ofLp j‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right j.2 (sq_nonneg _)
        _ = ∑ j : V'', ((lam j.1 * ‖z.ofLp j‖ ^ 2 : ℝ) : ℂ).re :=
            Finset.sum_congr rfl fun j _ => (Complex.ofReal_re _).symm
    have htr_u_eq : (condXOfVecBip σ' u).trace.re = realInner (inducedDistBip τ' u) P := by
      rw [trace_condXOfVecBip_sigmaBipOfTau τ' hP_nn u (by rw [htr1 u hu_norm]; norm_num),
        htr1 u hu_norm, one_mul]
    have hip_ge : θlam ≤ realInner (inducedDistBip τ' u) P := by rwa [← htr_u_eq]
    have hip_pos : 0 < realInner (inducedDistBip τ' u) P := lt_of_lt_of_le (by positivity) hip_ge
    have hdist_eq : inducedDistBip σsub z = inducedDistBip σ' u := by
      funext x
      simp only [inducedDistBip_apply, σsub, condXOfVecBip_conj_kronecker, u]
    rw [hdist_eq]
    have hinv_le : (realInner (inducedDistBip τ' u) P)⁻¹ ≤ θlam⁻¹ :=
      inv_anti₀ (by positivity) hip_ge
    calc vecL2Norm (inducedDistBip σ' u)
        ≤ (realInner (inducedDistBip τ' u) P)⁻¹ * lInfNorm (inducedDistBip τ' u) * vecL2Norm P :=
          vecL2Norm_inducedDistBip_sigmaBipOfTau_le hτ'_psd hP_nn u
            (by rw [htr1 u hu_norm]; norm_num) hip_pos
      _ ≤ θlam⁻¹ * ((2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-n)) *
            (4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2)) :=
          mul_le_mul
            (mul_le_mul hinv_le (hlinf_u u hu_norm) (lInfNorm_nonneg _) (by positivity))
            hP_l2 (vecL2Norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ ℓ' * (2 : ℝ) ^ (-n / 2) := by
          simp only [θlam, mul_inv]
          have h2n_ne : (2 : ℝ) ^ (-n) ≠ 0 := by positivity
          have hpow : ((2 : ℝ) ^ (-4 * r - 2 * ℓ))⁻¹ * (2 : ℝ) ^ (2 * ℓ + 9 * r) *
              (4 * (2 : ℝ) ^ ℓ) = (2 : ℝ) ^ ℓ' := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            calc (2 : ℝ) ^ (-(-4 * r - 2 * ℓ)) * (2 : ℝ) ^ (2 * ℓ + 9 * r) *
                  (4 * (2 : ℝ) ^ ℓ)
                = (2 : ℝ) ^ (-(-4 * r - 2 * ℓ)) * (2 : ℝ) ^ (2 * ℓ + 9 * r) *
                  ((2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ℓ) := by rw [h4]
              _ = (2 : ℝ) ^ (-(-4 * r - 2 * ℓ) + (2 * ℓ + 9 * r) + (2 + ℓ)) := by
                  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              _ = (2 : ℝ) ^ ℓ' := by congr 1; linarith
          calc ((2 : ℝ) ^ (-4 * r - 2 * ℓ))⁻¹ * ((2 : ℝ) ^ (-n))⁻¹ *
                ((2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-n)) *
                (4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2))
              = (((2 : ℝ) ^ (-4 * r - 2 * ℓ))⁻¹ * (2 : ℝ) ^ (2 * ℓ + 9 * r) *
                  (4 * (2 : ℝ) ^ ℓ)) *
                  (((2 : ℝ) ^ (-n))⁻¹ * (2 : ℝ) ^ (-n)) * (2 : ℝ) ^ (-n / 2) := by ring
            _ = (2 : ℝ) ^ ℓ' * 1 * (2 : ℝ) ^ (-n / 2) := by
                rw [hpow, inv_mul_cancel₀ h2n_ne]
            _ = (2 : ℝ) ^ ℓ' * (2 : ℝ) ^ (-n / 2) := by ring
  exact ⟨V'', inferInstance, inferInstance, Usub, P_V, σsub,
    Fintype.card_subtype_le _, hUsub_gram, rfl, hPV_orth, rfl, hσsub_psd, htn_diff, hl2_sub⟩

/-- **Lemma 5.2** (`lemma:badness`, `main.tex:752-755`): for every fixed `w ∈ W`, the fraction of
`a ∈ A` such that `(w, a)` is bad is at most `2^{-k} = 2^{-(k' - 1)}`. -/
theorem lemma_badness [Fintype X] [DecidableEq X] [Fintype A] [Nonempty A]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {M : A → X → ℝ} {k' ℓ' r' ℓ r : ℝ} {q : ℕ}
    (hM_sign : IsSignMatrix M)
    (hM : IsL2Extractor M k' ℓ' r')
    (hV : Fintype.card V ≤ 2 ^ q)
    (hr7 : 7 ≤ r) (hqr : (q : ℝ) + r + 1 - r' ≤ -2 * r - 6) (hq : (q : ℝ) ≤ r - 7)
    (hℓ_eq : 5 * ℓ + 13 * r + 2 = ℓ')
    {τ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τ)
    {P : X → ℝ} (hP_nn : ∀ x, 0 ≤ P x)
    (hP_l2 : vecL2Norm P ≤ 4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2))
    (w : W) :
    let τStar := tauStarOf τ ℓ
    let τCirc := tauCircOf τStar ℓ r
    let τInf := tauInfOf τStar τCirc ℓ r
    ((@Finset.filter A (fun a : A =>
      IsBadEvent M (tauAOf M τInf r a) P r w a) (fun _ => Classical.propDecidable _)
      Finset.univ).card : ℝ) / (Fintype.card A : ℝ) ≤
        (2 : ℝ) ^ (-(k' - 1)) := by
  classical
  set τStar := tauStarOf τ ℓ
  set τCirc := tauCircOf τStar ℓ r
  set τInf := tauInfOf τStar τCirc ℓ r
  have hτStar : IsCQSystem τStar := by
    rw [show τStar = truncateCQ τ (propG2 τ ℓ) from tauStarOf_eq τ ℓ]
    exact truncateCQ_isCQSystem hτ _
  have hτCirc : IsCQSystem τCirc := tauCircOf_isCQSystem hτStar ℓ r
  have hτInf : IsCQSystem τInf := by
    rw [show τInf = truncateCQ τCirc
        (fun v w => propGInf τCirc ℓ r v w ∧ propGt τStar τCirc r v w) from
      tauInfOf_eq τStar τCirc ℓ r]
    exact truncateCQ_isCQSystem hτCirc _
  have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  set n : ℝ := Real.logb 2 (Fintype.card X)
  let Sbad := Finset.univ.filter fun a : A => IsBadEvent M (tauAOf M τInf r a) P r w a
  let A' := Finset.univ.filter fun a : A =>
    ∃ v : EuclideanSpace ℂ V, ‖v‖ = 1 ∧ 0 < (condXOfVecBip (condXV τInf w) v).trace.re ∧
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-n) ≤ realInner (inducedDistBip (condXV τInf w) v) P ∧
      (2 : ℝ) ^ (-r) < |realInner (M a) (inducedDistBip (sigmaBipOfTau (condXV τInf w) P) v)|
  have hsub_A' : Sbad ⊆ A' := by
    intro a ha
    have hbad : IsBadEvent M (tauAOf M τInf r a) P r w a := (Finset.mem_filter.mp ha).2
    rw [isBadEvent_iff] at hbad
    obtain ⟨v, _, hpos_a, hip_a, hMa_a⟩ := hbad
    obtain ⟨v', hv'_norm, _, hpos_inf, _, hdist_eq, _⟩ :=
      lemma_id_dist τInf (propGa M τInf r a) v w (by rw [← tauAOf_eq]; exact hpos_a)
    rw [← tauAOf_eq] at hdist_eq
    have hip_inf : (1 / 2 : ℝ) * (2 : ℝ) ^ (-n) ≤ realInner (inducedDist τInf v' w) P := by
      rwa [← hdist_eq]
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
    have hsig_eq : inducedDist (sigmaOfTau (tauAOf M τInf r a) P) v w =
        inducedDist (sigmaOfTau τInf P) v' w := by
      funext x
      rw [inducedDist_eq_inducedDistBip, condXV_sigmaOfTau,
        inducedDistBip_sigmaBipOfTau (condXV (tauAOf M τInf r a) w) hP_nn v
          (by rwa [← condXOfVec_eq_condXOfVecBip])
          (by rw [← inducedDist_eq_inducedDistBip]; linarith),
        inducedDist_eq_inducedDistBip, condXV_sigmaOfTau,
        inducedDistBip_sigmaBipOfTau (condXV τInf w) hP_nn v'
          (by rwa [← condXOfVec_eq_condXOfVecBip])
          (by rw [← inducedDist_eq_inducedDistBip]; linarith),
        ← inducedDist_eq_inducedDistBip, ← inducedDist_eq_inducedDistBip, hdist_eq]
    rw [hsig_eq] at hMa_a
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨v', hv'_norm,
      by rwa [← condXOfVec_eq_condXOfVecBip],
      by rwa [← inducedDist_eq_inducedDistBip],
      by rwa [← condXV_sigmaOfTau, ← inducedDist_eq_inducedDistBip]⟩⟩
  suffices hA'_le : (A'.card : ℝ) / (Fintype.card A : ℝ) ≤ (2 : ℝ) ^ (-(k' - 1)) by
    have hcard_le : (Sbad.card : ℝ) ≤ (A'.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_A')
    exact (div_le_div_of_nonneg_right hcard_le hcardA.le).trans hA'_le
  obtain ⟨V', hFV', hDV', Q, τ', hcardV', hτ'_psd, hpt, hcond, hsurj⟩ :=
    exists_whitening_of_posSemidef (posSemidef_condXV hτInf.partialDensity.posSemidef w)
  by_cases hV'_empty : IsEmpty V'
  · have hA'_empty : A' = ∅ := by
      ext a
      simp only [A', Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists]
      rintro v ⟨_, hpos, _, _⟩
      obtain ⟨u, hu, _⟩ := hsurj v hpos
      have hu0 : u = 0 := by ext j; exact hV'_empty.elim j
      rw [hu0, norm_zero] at hu; norm_num at hu
    simp only [hA'_empty, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  have htr1 : ∀ u : EuclideanSpace ℂ V', ‖u‖ = 1 → (condXOfVecBip τ' u).trace.re = 1 :=
    fun u hu => trace_condXOfVecBip_eq_one_of_whitened hpt hu
  have h1mr : (1 - (2 : ℝ) ^ (-r))⁻¹ ≤ 2 := by
    have h1 : (2 : ℝ) ^ (-r) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
  have hl2_u : ∀ u : EuclideanSpace ℂ V', ‖u‖ = 1 →
      vecL2Norm (inducedDistBip τ' u) ≤ 2 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2) := by
    intro u hu
    obtain ⟨v, _, hv_tr, hdist_eq⟩ := pull_unit_vec_of_whitened hpt hcond hu
    rw [hdist_eq, ← inducedDist_eq_inducedDistBip]
    have h2n := lemma_2norm hτ (by linarith : 1 ≤ r) v w (by rwa [condXOfVec_eq_condXOfVecBip])
    exact h2n.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1mr (by positivity)) (by positivity))
  have hlinf_u : ∀ u : EuclideanSpace ℂ V', ‖u‖ = 1 →
      lInfNorm (inducedDistBip τ' u) ≤ (2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-n) := by
    intro u hu
    obtain ⟨v, _, hv_tr, hdist_eq⟩ := pull_unit_vec_of_whitened hpt hcond hu
    rw [hdist_eq, ← inducedDist_eq_inducedDistBip]
    obtain ⟨v', _, _, _, ⟨hGinf, _⟩, hdist1, _⟩ :=
      lemma_id_dist τCirc (fun u w => propGInf τCirc ℓ r u w ∧ propGt τStar τCirc r u w) v w
        (by rw [← tauInfOf_eq, condXOfVec_eq_condXOfVecBip]; exact hv_tr)
    rw [show τInf = truncateCQ τCirc
          (fun u w => propGInf τCirc ℓ r u w ∧ propGt τStar τCirc r u w) from
        tauInfOf_eq τStar τCirc ℓ r, hdist1]
    exact (propGInf_iff τCirc ℓ r v' w).mp hGinf
  have hip_u_le : ∀ u : EuclideanSpace ℂ V', ‖u‖ = 1 →
      realInner (inducedDistBip τ' u) P ≤ 16 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n) := by
    intro u hu
    have hcs : realInner (inducedDistBip τ' u) P ≤
        vecL2Norm (inducedDistBip τ' u) * vecL2Norm P :=
      (le_abs_self _).trans (abs_realInner_le_l2_mul _ _)
    have hsq : (2 : ℝ) ^ (-n / 2) * (2 : ℝ) ^ (-n / 2) = (2 : ℝ) ^ (-n) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
    calc realInner (inducedDistBip τ' u) P
        ≤ (2 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2)) * (4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2)) :=
          hcs.trans (mul_le_mul (hl2_u u hu) hP_l2 (vecL2Norm_nonneg _) (by positivity))
      _ = 8 * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ (-n / 2) * (2 : ℝ) ^ (-n / 2)) := by ring
      _ = 8 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n) := by
          rw [hsq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show ℓ + ℓ = 2 * ℓ by ring]
      _ ≤ 16 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n) := by
          have : 0 ≤ (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n) := by positivity
          linarith
  obtain ⟨V'', hFV'', hDV'', Usub, P_V, σsub, hcardV'', hUsub_gram, hPV_eq, hPV_orth,
      hσsub_eq, hσsub_psd, htn_diff, hl2_sub⟩ :=
    spectral_truncation_subspace hτ'_psd hpt hP_nn (hcardV'.trans hV) hℓ_eq hP_l2 hlinf_u hip_u_le
  let σ' := sigmaBipOfTau τ' P
  let σG := ((1 : Matrix X X ℂ) ⊗ₖ P_V) * σ' * ((1 : Matrix X X ℂ) ⊗ₖ P_V)
  have hσ'_psd : σ'.PosSemidef := sigmaBipOfTau_posSemidef hτ'_psd P
  have hσG_psd : σG.PosSemidef := by
    have hP_herm := (isOrthProj_one (ι := X)).kronecker hPV_orth
    have h1 : σG = ((1 : Matrix X X ℂ) ⊗ₖ P_V) * σ' * ((1 : Matrix X X ℂ) ⊗ₖ P_V)ᴴ := by
      rw [hP_herm.herm]
    rw [h1]; exact hσ'_psd.mul_mul_conjTranspose_same _
  have hA'_sub : ∀ a ∈ A', ∃ z : EuclideanSpace ℂ V'', ‖z‖ = 1 ∧
      0 < (condXOfVecBip σsub z).trace.re ∧
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) ≤ |realInner (M a) (inducedDistBip σsub z)| := by
    intro a ha
    obtain ⟨v0, _, hpos0, hip0, hMa0⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨u, hu_norm, hdist_u⟩ := hsurj v0 hpos0
    have hu_tr : (condXOfVecBip τ' u).trace.re = 1 := htr1 u hu_norm
    have hip_u : (1 / 2 : ℝ) * (2 : ℝ) ^ (-n) ≤ realInner (inducedDistBip τ' u) P := by
      rwa [← hdist_u]
    have htr_σu : (condXOfVecBip σ' u).trace.re = realInner (inducedDistBip τ' u) P := by
      rw [trace_condXOfVecBip_sigmaBipOfTau τ' hP_nn u (by rw [hu_tr]; norm_num), hu_tr, one_mul]
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
    have hsig_u_eq : inducedDistBip (sigmaBipOfTau (condXV τInf w) P) v0 =
        inducedDistBip σ' u := by
      funext x
      rw [inducedDistBip_sigmaBipOfTau (condXV τInf w) hP_nn v0 hpos0 (by linarith),
        inducedDistBip_sigmaBipOfTau τ' hP_nn u (by rw [hu_tr]; norm_num) (by linarith), hdist_u]
    rw [hsig_u_eq] at hMa0
    obtain ⟨htr_σG_pos, hL1_le⟩ :=
      l1_dist_sub_proj_le hσG_psd hu_norm hq hr7 htn_diff (by rwa [htr_σu])
    let z0 : EuclideanSpace ℂ V'' := WithLp.toLp 2 (Usubᴴ *ᵥ u.ofLp)
    have hcond_G : condXOfVecBip σG u = condXOfVecBip σsub z0 := by
      have hproj := condXOfVecBip_proj σ' hPV_orth.herm u
      have hmul : P_V *ᵥ u.ofLp = Usub *ᵥ z0.ofLp := by simp only [hPV_eq, z0, mulVec_mulVec]
      rw [hproj, hmul, hσsub_eq, condXOfVecBip_conj_kronecker]
    have hz0_tr : 0 < (condXOfVecBip σsub z0).trace.re := by rwa [← hcond_G]
    have hz0_ne : z0 ≠ 0 := by
      intro h0
      rw [h0, trace_condXOfVecBip_eq_quadForm, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero,
        Complex.zero_re] at hz0_tr
      exact lt_irrefl 0 hz0_tr
    have hz0_pos : 0 < ‖z0‖ := norm_pos_iff.mpr hz0_ne
    let z : EuclideanSpace ℂ V'' := ((‖z0‖⁻¹ : ℝ) : ℂ) • z0
    have hz_norm : ‖z‖ = 1 := by
      simp only [z, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hz0_pos)]
      exact inv_mul_cancel₀ hz0_pos.ne'
    have hc : (((‖z0‖⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast inv_ne_zero hz0_pos.ne'
    have hdist_z : inducedDistBip σsub z = inducedDistBip σG u := by
      rw [inducedDistBip_smul σsub z0 hc]
      funext x; simp [inducedDistBip_apply, hcond_G]
    have hz_tr : 0 < (condXOfVecBip σsub z).trace.re :=
      condXOfVecBip_smul_trace_pos σsub z0 (inv_pos.mpr hz0_pos) hz0_tr
    have hinner_diff : |realInner (M a) (inducedDistBip σ' u) -
        realInner (M a) (inducedDistBip σG u)| ≤
        ∑ x : X, |inducedDistBip σ' u x - inducedDistBip σG u x| := by
      simp only [realInner_eq_sum, ← Finset.sum_sub_distrib, ← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul, hM_sign.abs_eq_one a x, one_mul]
    have htri_ip : (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) ≤ |realInner (M a) (inducedDistBip σsub z)| := by
      rw [hdist_z]
      have h1 := abs_sub_abs_le_abs_sub (realInner (M a) (inducedDistBip σ' u))
        (realInner (M a) (inducedDistBip σG u))
      linarith
    exact ⟨z, hz_norm, hz_tr, htri_ip⟩
  obtain ⟨V''', hFV''', hDV''', Q2, σ'', hcardV''', hσ''_psd, hpt2, hcond2, hsurj2⟩ :=
    exists_whitening_of_posSemidef hσsub_psd
  by_cases hV'''_empty : IsEmpty V'''
  · have hA'_empty : A' = ∅ := by
      ext a; simp only [Finset.notMem_empty, iff_false]; intro ha
      obtain ⟨z, _, hz_tr, _⟩ := hA'_sub a ha
      obtain ⟨u, hu, _⟩ := hsurj2 z hz_tr
      have hu0 : u = 0 := by ext j; exact hV'''_empty.elim j
      rw [hu0, norm_zero] at hu; norm_num at hu
    simp only [hA'_empty, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  have : Nonempty V''' := not_isEmpty_iff.mp hV'''_empty
  have hl2'' : ∀ u : EuclideanSpace ℂ V''', ‖u‖ = 1 →
      vecL2Norm (inducedDistBip σ'' u) ≤ (2 : ℝ) ^ ℓ' * (2 : ℝ) ^ (-n / 2) := by
    intro u hu
    obtain ⟨z, hz_norm, hz_tr, hdist_eq⟩ := pull_unit_vec_of_whitened hpt2 hcond2 hu
    rw [hdist_eq]
    exact hl2_sub z hz_norm hz_tr
  have hS_cond : ∀ a ∈ A', ∃ u : EuclideanSpace ℂ V''', ‖u‖ = 1 ∧
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) ≤ |realInner (M a) (inducedDistBip σ'' u)| := by
    intro a ha
    obtain ⟨z, _, hz_tr, hMa⟩ := hA'_sub a ha
    obtain ⟨u, hu, hdist_u⟩ := hsurj2 z hz_tr
    exact ⟨u, hu, by rwa [← hdist_u]⟩
  have hθ_ge : (2 : ℝ) ^ (-r') ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) := by
    have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) = (2 : ℝ) ^ (-r - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num; ring
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hcard_le_2q : Fintype.card V''' ≤ 2 ^ q :=
    hcardV'''.trans (hcardV''.trans (hcardV'.trans hV))
  have hδ := badness_delta_bound Fintype.card_pos hcard_le_2q hr7 hqr
  have hmain := card_bad_rows_of_whitened_hermitian hM hσ''_psd hpt2 hl2'' A' (by positivity)
    hθ_ge (by norm_num) (by norm_num) hδ hS_cond
  rw [div_le_iff₀ hcardA]
  have h2k : (2 : ℝ) ^ (-(k' - 1)) = 2 * (2 : ℝ) ^ (-k') := by
    rw [show -(k' - 1) = 1 + (-k') by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one]
  rw [h2k]
  linarith

end BadnessLemma

end Papers.arxiv_2303_00209
