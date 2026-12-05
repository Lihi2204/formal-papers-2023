module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Nat.Size

/-!
# Bit-size and norm invariants for the LLL basis reduction algorithm

This module proves polynomial bit-size bounds for every intermediate integer basis vector and
rational Gram–Schmidt quantity encountered during exact rational LLL reduction
(Lenstra–Lenstra–Lovász 1982, (1.26)–(1.37)), together with a step-wise `Vector` LLL transition
`vecLllStep` whose combined correctness and norm invariant (`LLLFullInv`) drives the multi-tape
polynomial-time implementation in `PolyTimeLLL.lean`.

## Main definitions

* `Papers.«lipics-itcs-2023-98».lllStepFactor`: the per-step growth factor `3 (n + 1) M^{n + 1}`.
* `Papers.«lipics-itcs-2023-98».LLLNormInv`: the three-part loop invariant bounding Gram–Schmidt
  norms, non-active rows, and the active row `k`.
* `Papers.«lipics-itcs-2023-98».lllBitCap`: explicit polynomial bit-length ceiling in `(n, m, sM)`.
* `Papers.«lipics-itcs-2023-98».vecReduceStep`, `vecReduceRow`, `vecLllStep`: single-step
  `Vector`-based LLL transitions matching `Cslib.Algorithms.LatticeReduction.lllLoop`.

## Main results

* `Papers.«lipics-itcs-2023-98».prefixProj_mul_gramPrefixDet_int`: Cramer's rule integrality for
  every partial orthogonal projection and Gram–Schmidt vector.
* `Papers.«lipics-itcs-2023-98».norm_sq_gramSchmidt_swap_le`: exchange steps never increase the
  maximum squared Gram–Schmidt length.
* `Papers.«lipics-itcs-2023-98».vecLllStep_preserves_inv`: simultaneous preservation of linear
  independence, lattice span, `PrefixReduced (3/4)`, potential progress, and `LLLNormInv`.
* `Papers.«lipics-itcs-2023-98».vecLllStep_iterate_reduced`: after `fuel` iterations, the output
  is `3/4`-reduced, linearly independent, and spans the original lattice.
-/

public section

namespace Papers.lipics_itcs_2023_98

open InnerProductSpace Cslib.Algorithms.LatticeReduction

/-! ### Elementary rational and size helpers -/

/-- A rational `q` cleared by a positive integer `d` with `|(q : ℝ)| ≤ R` has `q.den ≤ d` and
`|(q.num : ℝ)| ≤ R * d`. -/
theorem rat_den_num_le_of_mul_int {q : ℚ} {d : ℕ} {z : ℤ} {R : ℝ}
    (hd : 0 < d) (hmul : (d : ℝ) * (q : ℝ) = (z : ℝ)) (hR : |(q : ℝ)| ≤ R) :
    q.den ≤ d ∧ (q.num.natAbs : ℝ) ≤ R * (d : ℝ) := by
  have hmulQ : (d : ℚ) * q = (z : ℚ) := by
    exact_mod_cast hmul
  have hdvd : q.den ∣ d := by
    have hq : q = (z : ℚ) / (d : ℚ) := by
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp [hd0]
      linarith
    rw [hq, Rat.div_def']
    have h1 : (Rat.divInt z (d : ℤ)).den ∣ d := by
      rw [Rat.den_divInt]
      have hdvd_gcd : Int.gcd (d : ℤ) z ∣ d := by
        simpa [Int.gcd] using Nat.gcd_dvd_left d z.natAbs
      simpa [hd.ne'] using Nat.div_dvd_of_dvd hdvd_gcd
    simpa [Rat.divInt_eq_div] using h1
  have hden : q.den ≤ d := Nat.le_of_dvd hd hdvd
  have hnum : (q.num.natAbs : ℝ) ≤ R * (d : ℝ) := by
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den q).symm
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
    have h1 : |(q.num : ℝ)| = |(q : ℝ)| * (q.den : ℝ) := by
      rw [hq_eq, abs_div, abs_of_pos hden_pos, div_mul_cancel₀ _ hden_pos.ne']
    have h2 : (q.num.natAbs : ℝ) = |(q.num : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hR0 : 0 ≤ R := (abs_nonneg _).trans hR
    calc (q.num.natAbs : ℝ)
        = |(q : ℝ)| * (q.den : ℝ) := by rw [h2, h1]
      _ ≤ R * (d : ℝ) :=
          mul_le_mul hR (Nat.cast_le.mpr hden) (Nat.cast_nonneg _) hR0
  exact ⟨hden, hnum⟩

/-- If a natural `a` satisfies `(a : ℝ) < 2 ^ k`, then `a.size ≤ k`. -/
theorem nat_size_le_of_cast_lt_two_pow {a k : ℕ} (h : (a : ℝ) < (2 : ℝ) ^ k) :
    a.size ≤ k := by
  refine Nat.size_le.mpr ?_
  exact_mod_cast h

/-- Coordinate bound from Euclidean norm for `ratToEuclidean`. -/
theorem abs_le_norm_ratToEuclidean {m : ℕ} (v : Fin m → ℚ) (c : Fin m) :
    |(v c : ℝ)| ≤ ‖ratToEuclidean v‖ := by
  have h := PiLp.norm_apply_le (ratToEuclidean v) c
  rw [ratToEuclidean_apply, Real.norm_eq_abs] at h
  exact h

/-- Coordinate bound from Euclidean norm for `intToEuclidean`. -/
theorem abs_le_norm_intToEuclidean {m : ℕ} (v : Fin m → ℤ) (c : Fin m) :
    |(v c : ℝ)| ≤ ‖intToEuclidean v‖ := by
  rw [intToEuclidean_eq_ratToEuclidean]
  simpa using abs_le_norm_ratToEuclidean (fun k => (v k : ℚ)) c

/-! ### Cramer's rule integrality for partial Gram–Schmidt projections -/

section Cramer

variable {m n : ℕ}

/-- The `r`-th partial Gram–Schmidt projection of row `t`:
`∑_{j < r} μ_{t, j} b*ⱼ`. -/
noncomputable def partialGSProj (B : Vector (Vector ℤ m) n) (t : Fin n) (r : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < r),
    gramSchmidtCoeff ℝ (realRows B) t j • gramSchmidt ℝ (realRows B) j

/-- The `r`-th partial projection equals the `Fin r`-indexed sum when `r ≤ n`. -/
theorem partialGSProj_eq_sum_fin (B : Vector (Vector ℤ m) n) (t : Fin n) {r : ℕ} (hr : r ≤ n) :
    partialGSProj B t r =
      ∑ j : Fin r,
        gramSchmidtCoeff ℝ (realRows B) t (Fin.castLE hr j) •
          gramSchmidt ℝ (realRows B) (Fin.castLE hr j) := by
  unfold partialGSProj
  symm
  refine Finset.sum_bij (fun j _ => Fin.castLE hr j) (fun j _ => by simp)
    (fun _ _ _ _ h => Fin.castLE_injective hr h)
    (fun j hj => ⟨⟨j, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ => rfl)

/-- Every partial Gram–Schmidt projection of `bₜ` lies in the span of `{b₀, …, bᵣ₋₁}` and its
residual `bₜ - Pᵣ` is orthogonal to `{b₀, …, bᵣ₋₁}`. -/
theorem partialGSProj_mem_span_and_orth (B : Vector (Vector ℤ m) n)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin n) {r : ℕ} (hr : r ≤ n) :
    partialGSProj B t r ∈
        Submodule.span ℝ (Set.range (realRows B ∘ Fin.castLE hr)) ∧
      realRows B t - partialGSProj B t r ∈
        (Submodule.span ℝ (Set.range (realRows B ∘ Fin.castLE hr)))ᗮ := by
  let S := Submodule.span ℝ (Set.range (realRows B ∘ Fin.castLE hr))
  have hmem_gs : ∀ j : Fin r, gramSchmidt ℝ (realRows B) (Fin.castLE hr j) ∈ S := by
    intro j
    have hsub : gramSchmidt ℝ (realRows B) (Fin.castLE hr j) - realRows B (Fin.castLE hr j) ∈
        Submodule.span ℝ (realRows B '' Set.Iio (Fin.castLE hr j)) :=
      gramSchmidt_sub_mem_span_Iio ℝ (realRows B) (Fin.castLE hr j)
    have hle : Submodule.span ℝ (realRows B '' Set.Iio (Fin.castLE hr j)) ≤ S := by
      refine Submodule.span_mono ?_
      rintro _ ⟨l, hl, rfl⟩
      have hlr : (l : ℕ) < r := lt_trans (Fin.lt_def.1 hl) j.isLt
      exact ⟨⟨l, hlr⟩, by simp [Function.comp_apply]⟩
    have hb : realRows B (Fin.castLE hr j) ∈ S :=
      Submodule.subset_span ⟨j, rfl⟩
    simpa using add_mem (hle hsub) hb
  have hP_mem : partialGSProj B t r ∈ S := by
    rw [partialGSProj_eq_sum_fin B t hr]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem_gs j)
  have hS_eq : S = Submodule.span ℝ (Set.range fun j : Fin r =>
      gramSchmidt ℝ (realRows B) (Fin.castLE hr j)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [Function.comp_apply]
      rw [gramSchmidt_add_sum_coeff (𝕜 := ℝ) (realRows B) (Fin.castLE hr i)]
      refine add_mem (Submodule.subset_span ⟨i, rfl⟩) (Submodule.sum_mem _ fun l hl => ?_)
      have hlr : (l : ℕ) < r := lt_trans (Fin.lt_def.1 (Finset.mem_Iio.1 hl)) i.isLt
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, hlr⟩, by simp⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hmem_gs j
  have horth : realRows B t - partialGSProj B t r ∈ Sᗮ := by
    rw [hS_eq, Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun _ _ _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [inner_smul_right, hx, mul_zero]) hu
    rintro _ ⟨i, rfl⟩
    rw [real_inner_comm, inner_sub_right, partialGSProj_eq_sum_fin B t hr, inner_sum]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [inner_smul_right, gramSchmidtCoeff, real_inner_self_eq_norm_sq]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      have hne : ‖gramSchmidt ℝ (realRows B) (Fin.castLE hr i)‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero _ hli))
      rw [div_mul_cancel₀ _ hne, sub_self]
    · intro j _ hji
      rw [inner_smul_right, gramSchmidt_orthogonal ℝ (realRows B)
        (fun h => hji (Fin.castLE_injective hr h.symm)), mul_zero]
  exact ⟨hP_mem, horth⟩

/-- Both the partial projection `Pᵣ` and its residual `bₜ - Pᵣ` have norm at most `‖bₜ‖`. -/
theorem norm_partialGSProj_le (B : Vector (Vector ℤ m) n)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin n) {r : ℕ} (hr : r ≤ n) :
    ‖partialGSProj B t r‖ ≤ ‖realRows B t‖ ∧
      ‖realRows B t - partialGSProj B t r‖ ≤ ‖realRows B t‖ := by
  obtain ⟨hmem, horth⟩ := partialGSProj_mem_span_and_orth B hli t hr
  have hinner : inner ℝ (realRows B t - partialGSProj B t r) (partialGSProj B t r) = 0 :=
    (Submodule.mem_orthogonal' _ _).1 horth _ hmem
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (realRows B t - partialGSProj B t r) (partialGSProj B t r) hinner
  rw [sub_add_cancel] at hpyth
  have h1 : ‖partialGSProj B t r‖ ^ 2 ≤ ‖realRows B t‖ ^ 2 := by
    nlinarith [sq_nonneg ‖realRows B t - partialGSProj B t r‖, sq_nonneg ‖realRows B t‖,
      sq_nonneg ‖partialGSProj B t r‖]
  have h2 : ‖realRows B t - partialGSProj B t r‖ ^ 2 ≤ ‖realRows B t‖ ^ 2 := by
    nlinarith [sq_nonneg ‖realRows B t - partialGSProj B t r‖, sq_nonneg ‖realRows B t‖,
      sq_nonneg ‖partialGSProj B t r‖]
  exact ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1,
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2⟩

/-- **Cramer's rule integrality**: multiplying `partialGSProj B t r` by the integer prefix Gram
determinant `dᵣ = gramPrefixDet (realRows B) r` yields an integer vector in `ℤᵐ`. -/
theorem prefixProj_mul_gramPrefixDet_int (B : Vector (Vector ℤ m) n)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin n) {r : ℕ} (hr : r ≤ n) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) = gramPrefixDet (realRows B) r ∧
      (∃ z : Fin m → ℤ, (d : ℝ) • partialGSProj B t r = intToEuclidean z) ∧
      (∃ z : Fin m → ℤ, (d : ℝ) • (realRows B t - partialGSProj B t r) = intToEuclidean z) := by
  let Gint : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of fun i j => dotProduct (rows B (Fin.castLE hr i)) (rows B (Fin.castLE hr j))
  have hGcast :
      (Int.castRingHom ℝ).mapMatrix Gint = Matrix.gram ℝ (realRows B ∘ Fin.castLE hr) := by
    ext i j
    simp [Gint, Matrix.gram_apply, inner_realRows]
  have hdet_eq : (Gint.det : ℝ) = gramPrefixDet (realRows B) r := by
    rw [gramPrefixDet_eq_det (realRows B) hr, ← hGcast, ← RingHom.map_det]
    rfl
  have hdet_pos : 0 < Gint.det := by
    have hpos := gramPrefixDet_pos hli r
    exact_mod_cast (hdet_eq.symm ▸ hpos)
  let d : ℕ := Gint.det.toNat
  have hd_cast : (d : ℤ) = Gint.det := Int.toNat_of_nonneg hdet_pos.le
  have hd_pos : 1 ≤ d := by omega
  have hd_real : (d : ℝ) = gramPrefixDet (realRows B) r := by
    rw [← hdet_eq, ← hd_cast, Int.cast_natCast]
  let vint : Fin r → ℤ := fun i => dotProduct (rows B (Fin.castLE hr i)) (rows B t)
  let wint : Fin r → ℤ := Gint.adjugate.mulVec vint
  have hGw : Gint.mulVec wint = Gint.det • vint := by
    simp only [wint, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  let zP : Fin m → ℤ := ∑ j : Fin r, wint j • rows B (Fin.castLE hr j)
  let pVec : EuclideanSpace ℝ (Fin m) := ((d : ℝ)⁻¹) • intToEuclidean zP
  have hP_eq : partialGSProj B t r = pVec := by
    obtain ⟨hP_mem, hP_orth⟩ := partialGSProj_mem_span_and_orth B hli t hr
    let S := Submodule.span ℝ (Set.range (realRows B ∘ Fin.castLE hr))
    have hpVec_mem : pVec ∈ S := by
      have hzP : intToEuclidean zP =
          ∑ j : Fin r, (wint j : ℝ) • realRows B (Fin.castLE hr j) := by
        simp only [zP, map_sum, map_zsmul, Int.cast_smul_eq_zsmul, realRows_eq_intToEuclidean]
      rw [show pVec = ((d : ℝ)⁻¹) • intToEuclidean zP from rfl, hzP]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have hdiff_mem : partialGSProj B t r - pVec ∈ S := Submodule.sub_mem _ hP_mem hpVec_mem
    have hpVec_orth : realRows B t - pVec ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction ?_ (inner_zero_right _)
        (fun _ _ _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun _ _ _ hx => by rw [inner_smul_right, hx, mul_zero]) hu
      rintro _ ⟨i, rfl⟩
      simp only [Function.comp_apply]
      rw [real_inner_comm, inner_sub_right]
      have hzP : intToEuclidean zP =
          ∑ j : Fin r, (wint j : ℝ) • realRows B (Fin.castLE hr j) := by
        simp only [zP, map_sum, map_zsmul, Int.cast_smul_eq_zsmul, realRows_eq_intToEuclidean]
      have hinner_zP : inner ℝ (realRows B (Fin.castLE hr i)) (intToEuclidean zP) =
          (d : ℝ) * inner ℝ (realRows B (Fin.castLE hr i)) (realRows B t) := by
        rw [hzP, inner_sum]
        have hsum : ∑ j : Fin r, inner ℝ (realRows B (Fin.castLE hr i))
              ((wint j : ℝ) • realRows B (Fin.castLE hr j)) =
            ((Gint.mulVec wint i : ℤ) : ℝ) := by
          simp only [inner_smul_right, inner_realRows, Matrix.mulVec, dotProduct, Gint,
            Matrix.of_apply, Int.cast_sum, Int.cast_mul, mul_comm]
        rw [hsum, hGw, Pi.smul_apply, smul_eq_mul, Int.cast_mul, ← hd_cast, Int.cast_natCast,
          inner_realRows]
      rw [show pVec = ((d : ℝ)⁻¹) • intToEuclidean zP from rfl, inner_smul_right, hinner_zP]
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd0]
      ring
    have hdiff_orth : partialGSProj B t r - pVec ∈ Sᗮ := by
      have : partialGSProj B t r - pVec =
          (realRows B t - pVec) - (realRows B t - partialGSProj B t r) := by abel
      rw [this]
      exact Submodule.sub_mem _ hpVec_orth hP_orth
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint S) _
      hdiff_mem hdiff_orth)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (d : ℝ) • partialGSProj B t r = intToEuclidean zP := by
    rw [hP_eq, show pVec = ((d : ℝ)⁻¹) • intToEuclidean zP from rfl, smul_smul,
      mul_inv_cancel₀ hd0, one_smul]
  have h2 : (d : ℝ) • (realRows B t - partialGSProj B t r) =
      intToEuclidean ((d : ℤ) • rows B t - zP) := by
    rw [smul_sub, h1, map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast,
      realRows_eq_intToEuclidean]
  exact ⟨d, hd_pos, hd_real, ⟨zP, h1⟩, ⟨(d : ℤ) • rows B t - zP, h2⟩⟩

/-- Every Gram–Schmidt vector `b*ₜ` is cleared to an integer vector by `dₜ = gramPrefixDet B t`. -/
theorem gramSchmidt_mul_gramPrefixDet_int (B : Vector (Vector ℤ m) n)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin n) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) = gramPrefixDet (realRows B) t ∧
      ∃ z : Fin m → ℤ, (d : ℝ) • gramSchmidt ℝ (realRows B) t = intToEuclidean z := by
  obtain ⟨d, hd, hdeq, -, ⟨z, hz⟩⟩ :=
    prefixProj_mul_gramPrefixDet_int B hli t (le_of_lt t.isLt)
  have hres : realRows B t - partialGSProj B t t = gramSchmidt ℝ (realRows B) t := by
    have hgs := gramSchmidt_add_sum_coeff (𝕜 := ℝ) (realRows B) t
    have hP : partialGSProj B t t =
        ∑ j ∈ Finset.Iio t,
          gramSchmidtCoeff ℝ (realRows B) t j • gramSchmidt ℝ (realRows B) j := by
      unfold partialGSProj
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [hP]
    exact sub_eq_of_eq_add hgs
  exact ⟨d, hd, hdeq, z, hres ▸ hz⟩

/-- Every Gram–Schmidt coefficient `μ_{t, j}` is cleared to an integer by `d_{j+1}`. -/
theorem gramSchmidtCoeff_mul_gramPrefixDet_int (B : Vector (Vector ℤ m) n)
    (hli : LinearIndependent ℝ (realRows B)) (t j : Fin n) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) = gramPrefixDet (realRows B) ((j : ℕ) + 1) ∧
      ∃ z : ℤ, (d : ℝ) * gramSchmidtCoeff ℝ (realRows B) t j = (z : ℝ) := by
  obtain ⟨dj, hdj, hdjeq, ⟨zj, hzj⟩⟩ := gramSchmidt_mul_gramPrefixDet_int B hli j
  have hsucc : gramPrefixDet (realRows B) ((j : ℕ) + 1) =
      gramPrefixDet (realRows B) j * ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 :=
    gramPrefixDet_succ (realRows B) j
  obtain ⟨d1z, hd1z⟩ :=
    exists_int_gramPrefixDet (hasIntegralGram_realRows B) (Nat.succ_le_of_lt j.isLt)
  have hd1_pos : 0 < d1z := by
    have hpos := gramPrefixDet_pos hli ((j : ℕ) + 1)
    exact_mod_cast (hd1z.symm ▸ hpos)
  let d1 : ℕ := d1z.toNat
  have hd1_cast : (d1 : ℤ) = d1z := Int.toNat_of_nonneg hd1_pos.le
  have hd1_real : (d1 : ℝ) = gramPrefixDet (realRows B) ((j : ℕ) + 1) := by
    rw [hd1z, ← hd1_cast, Int.cast_natCast]
  refine ⟨d1, by omega, hd1_real, dotProduct zj (rows B t), ?_⟩
  have hne : ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero j hli))
  rw [hd1_real, hsucc, gramSchmidtCoeff]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [mul_div_assoc', show gramPrefixDet (realRows B) ↑j * ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 *
      inner ℝ (gramSchmidt ℝ (realRows B) j) (realRows B t) =
      (gramPrefixDet (realRows B) ↑j * inner ℝ (gramSchmidt ℝ (realRows B) j) (realRows B t)) *
        ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 by ring,
    mul_div_cancel_right₀ _ hne, ← hdjeq, ← real_inner_smul_left, hzj, realRows_eq_intToEuclidean]
  simp [intToEuclidean_eq_ratToEuclidean, inner_ratToEuclidean, dotProduct]

/-- Bound `gramPrefixDet (realRows B) r ≤ M ^ r` from `∀ l, ‖b*ₗ‖² ≤ M`. -/
theorem gramPrefixDet_le_of_gs_le {M : ℝ} {B : Vector (Vector ℤ m) n}
    (hgs : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M) {r : ℕ} (hr : r ≤ n) :
    gramPrefixDet (realRows B) r ≤ M ^ r := by
  unfold gramPrefixDet
  have hcard : (Finset.univ.filter fun l : Fin n => (l : ℕ) < r).card = r := by
    rw [Fin.card_filter_val_lt, min_eq_right hr]
  calc ∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < r), ‖gramSchmidt ℝ (realRows B) l‖ ^ 2
      ≤ ∏ _l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < r), M :=
        Finset.prod_le_prod₀ (fun l _ => sq_nonneg _) (fun l _ => hgs l)
    _ = M ^ r := by rw [Finset.prod_const, hcard]

end Cramer

/-! ### Preservation of max Gram–Schmidt norm under swaps -/

section SwapBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Swapping adjacent vectors `i` and `j = i + 1` leaves `b*ₗ` unchanged for `j < l`. -/
theorem gramSchmidt_swap_of_gt {b : Fin n → E} {i j l : Fin n} (hij : (j : ℕ) = i + 1)
    (hl : j < l) : gramSchmidt ℝ (b ∘ Equiv.swap i j) l = gramSchmidt ℝ b l := by
  have hil : i < l := lt_trans (Fin.lt_def.2 (by omega)) hl
  have himg : (b ∘ Equiv.swap i j) '' Set.Iio l = b '' Set.Iio l := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Equiv.swap i j u, ?_, rfl⟩
      rcases eq_or_ne u i with rfl | hui
      · simpa using hl
      · rcases eq_or_ne u j with rfl | huj
        · simpa using hil
        · simpa [Equiv.swap_apply_of_ne_of_ne hui huj] using hu
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Equiv.swap i j u, ?_, by simp⟩
      rcases eq_or_ne u i with rfl | hui
      · simpa using hl
      · rcases eq_or_ne u j with rfl | huj
        · simpa using hil
        · simpa [Equiv.swap_apply_of_ne_of_ne hui huj] using hu
  have hfl : (b ∘ Equiv.swap i j) l = b l := by
    simp [Equiv.swap_apply_of_ne_of_ne hil.ne' hl.ne']
  symm
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
  · rw [himg, hfl]
    exact gramSchmidt_sub_mem_span_Iio ℝ b l
  · rw [himg]
    exact gramSchmidt_mem_orthogonal_span_Iio ℝ b l

/-- After swapping `i` and `j = i + 1`, the new `j`-th Gram–Schmidt vector is no longer than the
old `i`-th Gram–Schmidt vector: `‖b*'ⱼ‖ ≤ ‖b*ᵢ‖`. -/
theorem norm_gramSchmidt_swap_succ_le {b : Fin n → E} {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    ‖gramSchmidt ℝ (b ∘ Equiv.swap i j) j‖ ≤ ‖gramSchmidt ℝ b i‖ := by
  let b' := b ∘ Equiv.swap i j
  have hsub_img : b '' Set.Iio i ⊆ b' '' Set.Iio j := by
    rintro _ ⟨u, hu, rfl⟩
    have hui : u ≠ i := ne_of_lt hu
    have huj : u ≠ j := (lt_trans hu (Fin.lt_def.2 (by omega))).ne
    refine ⟨u, lt_trans hu (Fin.lt_def.2 (by omega)), ?_⟩
    simp [b', Equiv.swap_apply_of_ne_of_ne hui huj]
  have hspan_le : Submodule.span ℝ (b '' Set.Iio i) ≤ Submodule.span ℝ (b' '' Set.Iio j) :=
    Submodule.span_mono hsub_img
  have hdiff : gramSchmidt ℝ b' j - gramSchmidt ℝ b i ∈ Submodule.span ℝ (b' '' Set.Iio j) := by
    have h1 : gramSchmidt ℝ b' j - b' j ∈ Submodule.span ℝ (b' '' Set.Iio j) :=
      gramSchmidt_sub_mem_span_Iio ℝ b' j
    have h2 : gramSchmidt ℝ b i - b i ∈ Submodule.span ℝ (b' '' Set.Iio j) :=
      hspan_le (gramSchmidt_sub_mem_span_Iio ℝ b i)
    have hbj : b' j = b i := by simp [b']
    rw [hbj] at h1
    simpa using Submodule.sub_mem _ h1 h2
  have horth : inner ℝ (gramSchmidt ℝ b' j) (gramSchmidt ℝ b' j - gramSchmidt ℝ b i) = 0 :=
    (Submodule.mem_orthogonal' _ _).1 (gramSchmidt_mem_orthogonal_span_Iio ℝ b' j) _ hdiff
  rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at horth
  have hcs := norm_inner_le_norm (𝕜 := ℝ) (gramSchmidt ℝ b' j) (gramSchmidt ℝ b i)
  rw [← horth, Real.norm_of_nonneg (sq_nonneg _), sq] at hcs
  rcases (norm_nonneg (gramSchmidt ℝ b' j)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left hcs hpos

/-- An exchange step with `δ ≤ 1` preserves an upper bound `M` on all squared Gram–Schmidt norms. -/
theorem norm_sq_gramSchmidt_swap_le {δ M : ℝ} (hδ1 : δ ≤ 1) {b c : Fin n → E}
    (hswap : IsSwapStep δ b c) (hM : ∀ l : Fin n, ‖gramSchmidt ℝ b l‖ ^ 2 ≤ M) :
    ∀ l : Fin n, ‖gramSchmidt ℝ c l‖ ^ 2 ≤ M := by
  obtain ⟨i, j, hij, rfl, hlt⟩ := hswap.exists_norm_sq_lt
  intro l
  rcases lt_trichotomy l i with hli | hli | hil
  · rw [gramSchmidt_swap_of_lt hij hli]
    exact hM l
  · rw [hli]
    have hMi := hM i
    have hsq : 0 ≤ ‖gramSchmidt ℝ b i‖ ^ 2 := sq_nonneg _
    nlinarith
  · rcases eq_or_ne l j with hlj | hlj
    · rw [hlj]
      calc ‖gramSchmidt ℝ (b ∘ Equiv.swap i j) j‖ ^ 2
          ≤ ‖gramSchmidt ℝ b i‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_gramSchmidt_swap_succ_le hij) 2
        _ ≤ M := hM i
    · have hjlt : j < l := by
        rw [Fin.lt_def]
        have h1 : (i : ℕ) < (l : ℕ) := Fin.lt_def.1 hil
        have h2 : (l : ℕ) ≠ (j : ℕ) := fun h => hlj (Fin.ext h)
        omega
      rw [gramSchmidt_swap_of_gt hij hjlt]
      exact hM l

end SwapBounds

/-! ### Exposed single-step `Vector` LLL transitions -/

section VecLLL

variable {m n : ℕ}

/-- Exposed single size-reduction step `bᵢ ← bᵢ - ⌊μᵢⱼ⌉ bⱼ`. -/
@[expose] def vecReduceStep (G : Vector (Vector ℚ m) n) (B : Vector (Vector ℤ m) n)
    (i j : Fin n) : Vector (Vector ℤ m) n :=
  subRow B i j (round (gsCoeff G B i j))

theorem isSizeStep_vecReduceStep (G : Vector (Vector ℚ m) n) (B : Vector (Vector ℤ m) n)
    {i j : Fin n} (hji : j < i) :
    IsSizeStep (realRows B) (realRows (vecReduceStep G B i j)) :=
  ⟨i, j, hji, _, realRows_subRow B i j _⟩

theorem rows_vecReduceStep_self (G : Vector (Vector ℚ m) n) (B : Vector (Vector ℤ m) n)
    (i j : Fin n) :
    rows (vecReduceStep G B i j) i = rows B i - round (gsCoeff G B i j) • rows B j := by
  rw [vecReduceStep, rows_subRow, Function.update_self]

theorem rows_vecReduceStep_of_ne (G : Vector (Vector ℚ m) n) (B : Vector (Vector ℤ m) n)
    {i j i' : Fin n} (h : i' ≠ i) :
    rows (vecReduceStep G B i j) i' = rows B i' := by
  rw [vecReduceStep, rows_subRow, Function.update_of_ne h]

theorem realRows_vecReduceStep_of_ne (G : Vector (Vector ℚ m) n) (B : Vector (Vector ℤ m) n)
    {i j i' : Fin n} (h : i' ≠ i) :
    realRows (vecReduceStep G B i j) i' = realRows B i' := by
  rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean, rows_vecReduceStep_of_ne G B h]

theorem span_vecReduceStep (G : Vector (Vector ℚ m) n) (B : Vector (Vector ℤ m) n)
    {i j : Fin n} (hji : j < i) :
    Submodule.span ℤ (Set.range (rows (vecReduceStep G B i j))) =
      Submodule.span ℤ (Set.range (rows B)) := by
  rw [vecReduceStep, rows_subRow, Submodule.span_range_update_sub_smul (ne_of_lt hji)]

theorem abs_gramSchmidtCoeff_vecReduceStep_le {G : Vector (Vector ℚ m) n}
    {B : Vector (Vector ℤ m) n} (hG : IsGramSchmidtRows G B) {i j : Fin n} (hji : j < i)
    (hli : LinearIndependent ℝ (realRows B)) :
    |gramSchmidtCoeff ℝ (realRows (vecReduceStep G B i j)) i j| ≤ 1 / 2 := by
  rw [vecReduceStep, realRows_subRow, ← Rat.round_cast (α := ℝ), hG.cast_gsCoeff]
  exact abs_gramSchmidtCoeff_round_le hli hji

theorem gramSchmidtCoeff_vecReduceStep_of_lt (G : Vector (Vector ℚ m) n)
    (B : Vector (Vector ℤ m) n) {i j l : Fin n} (hji : j < i) (hjl : j < l) :
    gramSchmidtCoeff ℝ (realRows (vecReduceStep G B i j)) i l =
      gramSchmidtCoeff ℝ (realRows B) i l := by
  rw [vecReduceStep, realRows_subRow, gramSchmidtCoeff_update_sub_smul _ hji,
    gramSchmidtCoeff_eq_zero_of_lt ℝ _ hjl, mul_zero, sub_zero]

/-- Exposed row size-reduction loop reducing row `i` against `t - 1, …, 0`. -/
@[expose] def vecReduceRow (G : Vector (Vector ℚ m) n) (i : Fin n) :
    ℕ → Vector (Vector ℤ m) n → Vector (Vector ℤ m) n
  | 0, B => B
  | t + 1, B => if h : t < n then vecReduceRow G i t (vecReduceStep G B i ⟨t, h⟩) else B

theorem vecReduceRow_zero (G : Vector (Vector ℚ m) n) (i : Fin n)
    (B : Vector (Vector ℤ m) n) : vecReduceRow G i 0 B = B := by rfl

theorem vecReduceRow_succ (G : Vector (Vector ℚ m) n) (i : Fin n) {t : ℕ} (ht : t < n)
    (B : Vector (Vector ℤ m) n) :
    vecReduceRow G i (t + 1) B = vecReduceRow G i t (vecReduceStep G B i ⟨t, ht⟩) := by
  simp [vecReduceRow, ht]

theorem span_vecReduceRow (G : Vector (Vector ℚ m) n) (i : Fin n) :
    ∀ (t : ℕ) (B : Vector (Vector ℤ m) n), t ≤ i →
      Submodule.span ℤ (Set.range (rows (vecReduceRow G i t B))) =
        Submodule.span ℤ (Set.range (rows B)) := by
  intro t B ht
  induction t generalizing B with
  | zero => rfl
  | succ t ih =>
    have htn : t < n := by omega
    simp only [vecReduceRow, htn, dite_true]
    rw [ih _ (by omega), span_vecReduceStep _ _ (Fin.mk_lt_mk.2 (by omega))]

theorem vecReduceRow_spec (G : Vector (Vector ℚ m) n) (i : Fin n) :
    ∀ (t : ℕ) (B : Vector (Vector ℤ m) n), t ≤ i → IsGramSchmidtRows G B →
    LinearIndependent ℝ (realRows B) →
    Relation.ReflTransGen IsSizeStep (realRows B) (realRows (vecReduceRow G i t B)) ∧
    (∀ i', i' ≠ i → rows (vecReduceRow G i t B) i' = rows B i') ∧
    (∀ l : Fin n, (l : ℕ) < t →
      |gramSchmidtCoeff ℝ (realRows (vecReduceRow G i t B)) i l| ≤ 1 / 2) ∧
    (∀ l : Fin n, t ≤ (l : ℕ) → l < i →
      gramSchmidtCoeff ℝ (realRows (vecReduceRow G i t B)) i l =
        gramSchmidtCoeff ℝ (realRows B) i l) := by
  intro t B ht hG hli
  induction t generalizing B with
  | zero =>
    exact ⟨Relation.ReflTransGen.refl, fun _ _ => rfl, fun l hl => absurd hl (Nat.not_lt_zero _),
      fun _ _ _ => rfl⟩
  | succ t ih =>
    have htn : t < n := by have := i.isLt; omega
    have hti : (⟨t, htn⟩ : Fin n) < i := by simp only [Fin.lt_def]; omega
    simp only [vecReduceRow, htn, dite_true]
    have hstep := isSizeStep_vecReduceStep G B hti
    obtain ⟨h1, h2, h3, h4⟩ := ih (vecReduceStep G B i ⟨t, htn⟩) (by omega)
      (hG.of_isSizeStep hstep) (hstep.linearIndependent hli)
    refine ⟨Relation.ReflTransGen.head hstep h1, fun i' hi' => ?_, fun l hl => ?_,
      fun l hl hli' => ?_⟩
    · rw [h2 i' hi', rows_vecReduceStep_of_ne G B hi']
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
      · exact h3 l hl
      · obtain rfl : l = ⟨t, htn⟩ := Fin.ext hl
        rw [h4 _ le_rfl hti]
        exact abs_gramSchmidtCoeff_vecReduceStep_le hG hti hli
    · rw [h4 l (by omega) hli']
      exact gramSchmidtCoeff_vecReduceStep_of_lt G B hti (by simp only [Fin.lt_def]; omega)

/-- Exposed single step of the `3/4`-LLL loop on `(B, k)`. -/
@[expose] def vecLllStep (st : Vector (Vector ℤ m) n × ℕ) : Vector (Vector ℤ m) n × ℕ :=
  let B := st.1
  let k := st.2
  if hk : k < n then
    if k = 0 then (B, 1)
    else
      let G := gramSchmidtRows B
      let B₁ := vecReduceStep G B ⟨k, hk⟩ ⟨k - 1, by omega⟩
      if exchangeCondQ (3 / 4) G B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩ then
        (vecReduceRow G ⟨k, hk⟩ (k - 1) B₁, k + 1)
      else
        (swapRows B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩, k - 1)
  else (B, k)

theorem vecLllStep_of_not_lt {B : Vector (Vector ℤ m) n} {k : ℕ} (hk : ¬ k < n) :
    vecLllStep (B, k) = (B, k) := by
  simp [vecLllStep, hk]

theorem vecLllStep_zero {B : Vector (Vector ℤ m) n} (hn : 0 < n) :
    vecLllStep (B, 0) = (B, 1) := by
  simp [vecLllStep, hn]

theorem vecLllStep_pos_of_exchange {B : Vector (Vector ℤ m) n} {k : ℕ} (hk : k < n) (hk0 : k ≠ 0)
    (hex : exchangeCondQ (3 / 4) (gramSchmidtRows B)
      (vecReduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩)
      ⟨k - 1, by omega⟩ ⟨k, hk⟩) :
    vecLllStep (B, k) =
      (vecReduceRow (gramSchmidtRows B) ⟨k, hk⟩ (k - 1)
        (vecReduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩), k + 1) := by
  simp [vecLllStep, hk, hk0, hex]

theorem vecLllStep_pos_of_not_exchange {B : Vector (Vector ℤ m) n} {k : ℕ} (hk : k < n)
    (hk0 : k ≠ 0)
    (hex : ¬ exchangeCondQ (3 / 4) (gramSchmidtRows B)
      (vecReduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩)
      ⟨k - 1, by omega⟩ ⟨k, hk⟩) :
    vecLllStep (B, k) =
      (swapRows (vecReduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩)
        ⟨k - 1, by omega⟩ ⟨k, hk⟩, k - 1) := by
  simp [vecLllStep, hk, hk0, hex]

theorem span_vecLllStep (st : Vector (Vector ℤ m) n × ℕ) :
    Submodule.span ℤ (Set.range (rows (vecLllStep st).1)) =
      Submodule.span ℤ (Set.range (rows st.1)) := by
  unfold vecLllStep
  dsimp only
  split_ifs with hk h0 hex
  · rfl
  · rw [span_vecReduceRow _ _ _ _ (by simp only; omega),
      span_vecReduceStep _ _ (by rw [Fin.mk_lt_mk]; omega)]
  · rw [span_rows_swapRows, span_vecReduceStep _ _ (by rw [Fin.mk_lt_mk]; omega)]
  · rfl

end VecLLL

/-! ### Three-part LLL norm invariant -/

section LLLNormInvariant

variable {m n : ℕ}

/-- The per-step norm growth factor `3 (n + 1) M^{n + 1}` during a descending swap chain or
size-reduction sweep of LLL. -/
noncomputable def lllStepFactor (n : ℕ) (M : ℝ) : ℝ :=
  3 * ((n : ℝ) + 1) * M ^ (n + 1)

theorem one_le_lllStepFactor (n : ℕ) {M : ℝ} (hM : 1 ≤ M) : 1 ≤ lllStepFactor n M := by
  unfold lllStepFactor
  have hpow : 1 ≤ M ^ (n + 1) := one_le_pow₀ hM
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Three-part norm invariant maintained along `vecLllStep` from an initial linearly independent
integer basis `B₀` with `1 ≤ M` and `∀ i, ‖realRows B₀ i‖² ≤ M`. -/
structure LLLNormInv (M : ℝ) (B : Vector (Vector ℤ m) n) (k : ℕ) : Prop where
  /-- Stage index is at most `n`. -/
  k_le : k ≤ n
  /-- Every Gram–Schmidt vector has squared norm at most `M`. -/
  gs_le : ∀ i : Fin n, ‖gramSchmidt ℝ (realRows B) i‖ ^ 2 ≤ M
  /-- Every row other than the active row `k` has squared norm at most `n * M`. -/
  other_le : ∀ i : Fin n, (i : ℕ) ≠ k → ‖realRows B i‖ ^ 2 ≤ (n : ℝ) * M
  /-- At stage `k = 0`, every row (including row `0`) has squared norm at most `n * M`. -/
  zero_le : k = 0 → ∀ i : Fin n, ‖realRows B i‖ ^ 2 ≤ (n : ℝ) * M
  /-- Active row `k` (when `k < n`) is bounded by `C^{n - k} √(n M)`. -/
  cur_le : ∀ hk : k < n,
    ‖realRows B ⟨k, hk⟩‖ ≤ (lllStepFactor n M) ^ (n - k) * Real.sqrt ((n : ℝ) * M)

/-- Initial basis `B₀` at stage `0` satisfies `LLLNormInv M B₀ 0`. -/
theorem lllNormInv_init {M : ℝ} (hM : 1 ≤ M) (B : Vector (Vector ℤ m) n)
    (hB : ∀ i : Fin n, ‖realRows B i‖ ^ 2 ≤ M) :
    LLLNormInv M B 0 := by
  have hrow_nM : ∀ i : Fin n, ‖realRows B i‖ ^ 2 ≤ (n : ℝ) * M := by
    intro i
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero (Fin.pos i).ne')
    nlinarith [hB i]
  refine ⟨Nat.zero_le n, fun i => ?_, fun i _ => hrow_nM i, fun _ => hrow_nM, fun hk => ?_⟩
  · exact (pow_le_pow_left₀ (norm_nonneg _) (norm_gramSchmidt_le ℝ (realRows B) i) 2).trans (hB i)
  · have hC : 1 ≤ (lllStepFactor n M) ^ (n - 0) := one_le_pow₀ (one_le_lllStepFactor n hM)
    have hnorm : ‖realRows B ⟨0, hk⟩‖ ≤ Real.sqrt ((n : ℝ) * M) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hrow_nM ⟨0, hk⟩)
    calc ‖realRows B ⟨0, hk⟩‖
        ≤ 1 * Real.sqrt ((n : ℝ) * M) := by simpa using hnorm
      _ ≤ (lllStepFactor n M) ^ (n - 0) * Real.sqrt ((n : ℝ) * M) :=
          mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

/-- Stage `0 → 1` preserves `LLLNormInv`. -/
theorem LLLNormInv.step_zero {M : ℝ} (hM : 1 ≤ M) {B : Vector (Vector ℤ m) n}
    (hinv : LLLNormInv M B 0) (hn : 0 < n) :
    LLLNormInv M B 1 := by
  have hall := hinv.zero_le rfl
  refine ⟨hn, hinv.gs_le, fun i _ => hall i, fun h => absurd h Nat.one_ne_zero, fun hk => ?_⟩
  have hC : 1 ≤ (lllStepFactor n M) ^ (n - 1) := one_le_pow₀ (one_le_lllStepFactor n hM)
  have hnorm : ‖realRows B ⟨1, hk⟩‖ ≤ Real.sqrt ((n : ℝ) * M) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hall ⟨1, hk⟩)
  calc ‖realRows B ⟨1, hk⟩‖
      ≤ 1 * Real.sqrt ((n : ℝ) * M) := by simpa using hnorm
    _ ≤ (lllStepFactor n M) ^ (n - 1) * Real.sqrt ((n : ℝ) * M) :=
        mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

/-- Lower bound on `‖b*ⱼ‖²` from integrality of prefix Gram determinants and `gs_le`:
`1 / M^n ≤ ‖b*ⱼ‖²`. -/
theorem inv_pow_le_norm_sq_gramSchmidt {M : ℝ} (hM : 1 ≤ M) {B : Vector (Vector ℤ m) n}
    (hli : LinearIndependent ℝ (realRows B))
    (hgs : ∀ i : Fin n, ‖gramSchmidt ℝ (realRows B) i‖ ^ 2 ≤ M) (j : Fin n) :
    (M ^ n)⁻¹ ≤ ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 := by
  have h1 : 1 ≤ gramPrefixDet (realRows B) ((j : ℕ) + 1) :=
    one_le_gramPrefixDet hli (hasIntegralGram_realRows B) (Nat.succ_le_of_lt j.isLt)
  rw [gramPrefixDet_succ] at h1
  have hdj : gramPrefixDet (realRows B) j ≤ M ^ (j : ℕ) :=
    gramPrefixDet_le_of_gs_le hgs j.isLt.le
  have hdj_n : gramPrefixDet (realRows B) j ≤ M ^ n :=
    hdj.trans (pow_le_pow_right₀ hM j.isLt.le)
  have hMpos : 0 < M ^ n := pow_pos (by linarith) n
  rw [inv_le_iff_one_le_mul₀' hMpos]
  calc 1 ≤ gramPrefixDet (realRows B) j * ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 := h1
    _ ≤ M ^ n * ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hdj_n (sq_nonneg _)

/-- Upper bound on `|μ_{i, j}|` from `gs_le`: `|μ_{i, j}| ≤ ‖bᵢ‖ * M^n`. -/
theorem abs_gramSchmidtCoeff_le_norm_mul_pow {M : ℝ} (hM : 1 ≤ M) {B : Vector (Vector ℤ m) n}
    (hli : LinearIndependent ℝ (realRows B))
    (hgs : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M) (i j : Fin n) :
    |gramSchmidtCoeff ℝ (realRows B) i j| ≤ ‖realRows B i‖ * M ^ n := by
  have hnorm_pos : 0 < ‖gramSchmidt ℝ (realRows B) j‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero j hli)
  have hcs : |inner ℝ (gramSchmidt ℝ (realRows B) j) (realRows B i)| ≤
      ‖gramSchmidt ℝ (realRows B) j‖ * ‖realRows B i‖ := by
    simpa [Real.norm_eq_abs] using
      norm_inner_le_norm (𝕜 := ℝ) (gramSchmidt ℝ (realRows B) j) (realRows B i)
  have hdiv : |gramSchmidtCoeff ℝ (realRows B) i j| ≤
      ‖realRows B i‖ / ‖gramSchmidt ℝ (realRows B) j‖ := by
    rw [gramSchmidtCoeff]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [abs_div, abs_of_pos (pow_pos hnorm_pos 2),
      div_le_div_iff₀ (pow_pos hnorm_pos 2) hnorm_pos]
    calc |inner ℝ (gramSchmidt ℝ (realRows B) j) (realRows B i)| * ‖gramSchmidt ℝ (realRows B) j‖
        ≤ (‖gramSchmidt ℝ (realRows B) j‖ * ‖realRows B i‖) * ‖gramSchmidt ℝ (realRows B) j‖ :=
          mul_le_mul_of_nonneg_right hcs hnorm_pos.le
      _ = ‖realRows B i‖ * ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 := by ring
  have hinv_sq : (M ^ n)⁻¹ ≤ ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 :=
    inv_pow_le_norm_sq_gramSchmidt hM hli hgs j
  have hinv : (M ^ n)⁻¹ ≤ ‖gramSchmidt ℝ (realRows B) j‖ := by
    have hM1 : 1 ≤ M ^ n := one_le_pow₀ hM
    have hle1 : (M ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have hsq_le : ((M ^ n)⁻¹) ^ 2 ≤ (M ^ n)⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) hle1
    exact (pow_le_pow_iff_left₀ (inv_nonneg.2 (by linarith)) hnorm_pos.le two_ne_zero).1
      (hsq_le.trans hinv_sq)
  have hrec : 1 / ‖gramSchmidt ℝ (realRows B) j‖ ≤ M ^ n := by
    rw [div_le_iff₀ hnorm_pos]
    have hMpos : 0 < M ^ n := pow_pos (by linarith) n
    calc 1 = M ^ n * (M ^ n)⁻¹ := (mul_inv_cancel₀ hMpos.ne').symm
      _ ≤ M ^ n * ‖gramSchmidt ℝ (realRows B) j‖ := mul_le_mul_of_nonneg_left hinv hMpos.le
  calc |gramSchmidtCoeff ℝ (realRows B) i j|
      ≤ ‖realRows B i‖ / ‖gramSchmidt ℝ (realRows B) j‖ := hdiv
    _ = ‖realRows B i‖ * (1 / ‖gramSchmidt ℝ (realRows B) j‖) := by ring
    _ ≤ ‖realRows B i‖ * M ^ n := mul_le_mul_of_nonneg_left hrec (norm_nonneg _)

/-- A single `vecReduceStep` multiplies the norm bound `R ≥ √(n M)` of row `i` by at most
`lllStepFactor n M`. -/
theorem norm_vecReduceStep_le {M R : ℝ} (hM : 1 ≤ M) {G : Vector (Vector ℚ m) n}
    {B : Vector (Vector ℤ m) n} (hG : IsGramSchmidtRows G B)
    (hli : LinearIndependent ℝ (realRows B))
    (hgs : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M)
    {i j : Fin n}
    (hj : ‖realRows B j‖ ^ 2 ≤ (n : ℝ) * M)
    (hi : ‖realRows B i‖ ≤ R) (hR : Real.sqrt ((n : ℝ) * M) ≤ R) :
    ‖realRows (vecReduceStep G B i j) i‖ ≤ lllStepFactor n M * R := by
  have hR0 : 0 ≤ R := (Real.sqrt_nonneg _).trans hR
  have hbj : ‖realRows B j‖ ≤ Real.sqrt ((n : ℝ) * M) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hj
  have hmu : |gramSchmidtCoeff ℝ (realRows B) i j| ≤ ‖realRows B i‖ * M ^ n :=
    abs_gramSchmidtCoeff_le_norm_mul_pow hM hli hgs i j
  have hround :
      |(round (gsCoeff G B i j) : ℝ)| ≤ |gramSchmidtCoeff ℝ (realRows B) i j| + 1 / 2 := by
    have h1 : |(round (gsCoeff G B i j) : ℝ) - (gsCoeff G B i j : ℝ)| ≤ 1 / 2 := by
      have := abs_sub_round (gsCoeff G B i j : ℝ)
      rw [Rat.round_cast (α := ℝ)] at this
      simpa [abs_sub_comm] using this
    rw [hG.cast_gsCoeff] at h1
    have htri := abs_sub_abs_le_abs_sub (round (gsCoeff G B i j) : ℝ)
      (gramSchmidtCoeff ℝ (realRows B) i j)
    linarith
  have hsq_nM : Real.sqrt ((n : ℝ) * M) ≤ ((n : ℝ) + 1) * M := by
    have hnM : (n : ℝ) * M ≤ (((n : ℝ) + 1) * M) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    calc Real.sqrt ((n : ℝ) * M)
        ≤ Real.sqrt ((((n : ℝ) + 1) * M) ^ 2) := Real.sqrt_le_sqrt hnM
      _ = ((n : ℝ) + 1) * M := Real.sqrt_sq (by positivity)
  have hstep_eq : realRows (vecReduceStep G B i j) i =
      realRows B i - (round (gsCoeff G B i j) : ℝ) • realRows B j := by
    rw [vecReduceStep, realRows_subRow, Function.update_self, Int.cast_smul_eq_zsmul]
  rw [hstep_eq]
  calc ‖realRows B i - (round (gsCoeff G B i j) : ℝ) • realRows B j‖
      ≤ ‖realRows B i‖ + ‖(round (gsCoeff G B i j) : ℝ) • realRows B j‖ := norm_sub_le _ _
    _ = ‖realRows B i‖ + |(round (gsCoeff G B i j) : ℝ)| * ‖realRows B j‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ R + (R * M ^ n + 1 / 2) * Real.sqrt ((n : ℝ) * M) := by
        have hmuR : |gramSchmidtCoeff ℝ (realRows B) i j| ≤ R * M ^ n :=
          hmu.trans (mul_le_mul_of_nonneg_right hi (pow_nonneg (by linarith) n))
        have h1 : |(round (gsCoeff G B i j) : ℝ)| ≤ R * M ^ n + 1 / 2 := by linarith
        have h2 : |(round (gsCoeff G B i j) : ℝ)| * ‖realRows B j‖ ≤
            (R * M ^ n + 1 / 2) * Real.sqrt ((n : ℝ) * M) :=
          mul_le_mul h1 hbj (norm_nonneg _) (by positivity)
        linarith
    _ = R + R * (M ^ n * Real.sqrt ((n : ℝ) * M)) + (1 / 2) * Real.sqrt ((n : ℝ) * M) := by ring
    _ ≤ R + R * (M ^ n * (((n : ℝ) + 1) * M)) + (1 / 2) * R := by
        have h1 : R * (M ^ n * Real.sqrt ((n : ℝ) * M)) ≤
            R * (M ^ n * (((n : ℝ) + 1) * M)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq_nM (pow_nonneg (by linarith) n)) hR0
        linarith
    _ = (3 / 2 + ((n : ℝ) + 1) * M ^ (n + 1)) * R := by rw [pow_succ]; ring
    _ ≤ lllStepFactor n M * R := by
        unfold lllStepFactor
        have h1 : 1 ≤ ((n : ℝ) + 1) * M ^ (n + 1) := by
          have := one_le_pow₀ (n := n + 1) hM
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith

/-- If row `i` is size-reduced against all `l < i`, then `‖bᵢ‖² ≤ n * M`. -/
theorem norm_sq_le_of_sizeReduced_row {M : ℝ} (hM : 0 ≤ M) {B : Vector (Vector ℤ m) n}
    (hgs : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M)
    {i : Fin n} (hsize : ∀ l : Fin n, l < i → |gramSchmidtCoeff ℝ (realRows B) i l| ≤ 1 / 2) :
    ‖realRows B i‖ ^ 2 ≤ (n : ℝ) * M := by
  have hsum_eq : realRows B i =
      gramSchmidt ℝ (realRows B) i +
        ∑ l ∈ Finset.Iio i,
          gramSchmidtCoeff ℝ (realRows B) i l • gramSchmidt ℝ (realRows B) l :=
    gramSchmidt_add_sum_coeff (𝕜 := ℝ) (realRows B) i
  have hpyth_sum : ∀ s : Finset (Fin n),
      ‖∑ l ∈ s, gramSchmidtCoeff ℝ (realRows B) i l • gramSchmidt ℝ (realRows B) l‖ ^ 2 =
        ∑ l ∈ s, gramSchmidtCoeff ℝ (realRows B) i l ^ 2 *
          ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have horth : inner ℝ
          (gramSchmidtCoeff ℝ (realRows B) i a • gramSchmidt ℝ (realRows B) a)
          (∑ l ∈ s, gramSchmidtCoeff ℝ (realRows B) i l • gramSchmidt ℝ (realRows B) l) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hne : a ≠ l := fun h => ha (h ▸ hl)
        rw [inner_smul_left, inner_smul_right,
          gramSchmidt_orthogonal ℝ (realRows B) hne, mul_zero, mul_zero]
      have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      rw [norm_smul, Real.norm_eq_abs] at hsq
      rw [sq, hsq, ← sq, ← sq, ih, mul_pow, sq_abs]
  have horth_head : inner ℝ (gramSchmidt ℝ (realRows B) i)
      (∑ l ∈ Finset.Iio i,
        gramSchmidtCoeff ℝ (realRows B) i l • gramSchmidt ℝ (realRows B) l) = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [inner_smul_right,
      gramSchmidt_orthogonal ℝ (realRows B) (ne_of_gt (Finset.mem_Iio.1 hl)), mul_zero]
  have hnorm_sq : ‖realRows B i‖ ^ 2 =
      ‖gramSchmidt ℝ (realRows B) i‖ ^ 2 +
        ∑ l ∈ Finset.Iio i,
          gramSchmidtCoeff ℝ (realRows B) i l ^ 2 * ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 := by
    rw [hsum_eq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_head, ← sq,
      ← sq, hpyth_sum]
  have hsum_le : ∑ l ∈ Finset.Iio i,
      gramSchmidtCoeff ℝ (realRows B) i l ^ 2 * ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤
      ((i : ℕ) : ℝ) * M := by
    have hcard : (Finset.Iio i).card = (i : ℕ) := by simp
    calc ∑ l ∈ Finset.Iio i,
          gramSchmidtCoeff ℝ (realRows B) i l ^ 2 * ‖gramSchmidt ℝ (realRows B) l‖ ^ 2
        ≤ ∑ _l ∈ Finset.Iio i, M := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hμ := hsize l (Finset.mem_Iio.1 hl)
          have hμ2 : gramSchmidtCoeff ℝ (realRows B) i l ^ 2 ≤ 1 := by
            nlinarith [sq_abs (gramSchmidtCoeff ℝ (realRows B) i l),
              abs_nonneg (gramSchmidtCoeff ℝ (realRows B) i l)]
          calc gramSchmidtCoeff ℝ (realRows B) i l ^ 2 * ‖gramSchmidt ℝ (realRows B) l‖ ^ 2
              ≤ 1 * M := mul_le_mul hμ2 (hgs l) (sq_nonneg _) zero_le_one
            _ = M := one_mul M
      _ = ((i : ℕ) : ℝ) * M := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hi_le : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  calc ‖realRows B i‖ ^ 2
      ≤ M + ((i : ℕ) : ℝ) * M := by linarith [hnorm_sq, hgs i, hsum_le]
    _ = (((i : ℕ) : ℝ) + 1) * M := by ring
    _ ≤ (n : ℝ) * M := mul_le_mul_of_nonneg_right hi_le hM

/-- Norm bound through `vecReduceRow G i t B`: starting with `‖B[i]‖ ≤ C^a √(n M)`, every step
multiplies by at most `C`, ending with `‖(vecReduceRow G i t B)[i]‖ ≤ C^(a + t) √(n M)`. -/
theorem norm_vecReduceRow_le {M : ℝ} (hM : 1 ≤ M) (G : Vector (Vector ℚ m) n) (i : Fin n) :
    ∀ (t a : ℕ) (B : Vector (Vector ℤ m) n),
      t ≤ (i : ℕ) → IsGramSchmidtRows G B → LinearIndependent ℝ (realRows B) →
      (∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M) →
      (∀ l : Fin n, l ≠ i → ‖realRows B l‖ ^ 2 ≤ (n : ℝ) * M) →
      ‖realRows B i‖ ≤ (lllStepFactor n M) ^ a * Real.sqrt ((n : ℝ) * M) →
      ‖realRows (vecReduceRow G i t B) i‖ ≤
        (lllStepFactor n M) ^ (a + t) * Real.sqrt ((n : ℝ) * M) := by
  intro t
  induction t with
  | zero =>
    intro a B _ _ _ _ _ hi
    simpa [vecReduceRow] using hi
  | succ t ih =>
    intro a B ht hG hli hgs hother hi
    have htn : t < n := lt_of_le_of_lt (Nat.le_of_succ_le ht) i.isLt
    have hti : (⟨t, htn⟩ : Fin n) < i := Fin.mk_lt_mk.2 ht
    simp only [vecReduceRow, htn, dite_true]
    have hstep := isSizeStep_vecReduceStep G B hti
    have hC1 : 1 ≤ (lllStepFactor n M) ^ a := one_le_pow₀ (one_le_lllStepFactor n hM)
    have hR : Real.sqrt ((n : ℝ) * M) ≤ (lllStepFactor n M) ^ a * Real.sqrt ((n : ℝ) * M) := by
      calc Real.sqrt ((n : ℝ) * M) = 1 * Real.sqrt ((n : ℝ) * M) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)
    have hi' : ‖realRows (vecReduceStep G B i ⟨t, htn⟩) i‖ ≤
        (lllStepFactor n M) ^ (a + 1) * Real.sqrt ((n : ℝ) * M) := by
      have h1 := norm_vecReduceStep_le hM hG hli hgs (hother ⟨t, htn⟩ hti.ne) hi hR
      calc ‖realRows (vecReduceStep G B i ⟨t, htn⟩) i‖
          ≤ lllStepFactor n M * ((lllStepFactor n M) ^ a * Real.sqrt ((n : ℝ) * M)) := h1
        _ = (lllStepFactor n M) ^ (a + 1) * Real.sqrt ((n : ℝ) * M) := by rw [pow_succ]; ring
    have hgs' : ∀ l : Fin n,
        ‖gramSchmidt ℝ (realRows (vecReduceStep G B i ⟨t, htn⟩)) l‖ ^ 2 ≤ M := by
      intro l; rw [hstep.gramSchmidt_eq]; exact hgs l
    have hother' : ∀ l : Fin n, l ≠ i →
        ‖realRows (vecReduceStep G B i ⟨t, htn⟩) l‖ ^ 2 ≤ (n : ℝ) * M := by
      intro l hl
      rw [realRows_vecReduceStep_of_ne G B hl]
      exact hother l hl
    have hres := ih (a + 1) (vecReduceStep G B i ⟨t, htn⟩) (Nat.le_of_succ_le ht)
      (hG.of_isSizeStep hstep) (hstep.linearIndependent hli) hgs' hother' hi'
    rwa [show a + 1 + t = a + (t + 1) by omega] at hres

/-- Case 2 (exchange holds at `0 < k < n`): `vecReduceRow` restores `‖row i‖² ≤ n * M` for EVERY
row `i`, so `LLLNormInv M B' (k + 1)` holds. -/
theorem LLLNormInv.step_case2 {M : ℝ} (hM : 1 ≤ M) {B : Vector (Vector ℤ m) n} {k : ℕ}
    (hk : k < n) (hk0 : 0 < k) (hli : LinearIndependent ℝ (realRows B))
    (hinv : LLLNormInv M B k) :
    let G := gramSchmidtRows B
    let B₁ := vecReduceStep G B ⟨k, hk⟩ ⟨k - 1, by omega⟩
    let B' := vecReduceRow G ⟨k, hk⟩ (k - 1) B₁
    LLLNormInv M B' (k + 1) ∧
      (∀ i : Fin n, ‖realRows B' i‖ ^ 2 ≤ (n : ℝ) * M) := by
  intro G B₁ B'
  have hk1 : (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hk⟩ := Fin.mk_lt_mk.2 (by omega)
  have hG := isGramSchmidtRows_gramSchmidtRows B
  have hstep := isSizeStep_vecReduceStep G B hk1
  have hG₁ : IsGramSchmidtRows G B₁ := hG.of_isSizeStep hstep
  have hli₁ := hstep.linearIndependent hli
  obtain ⟨h1, h2, h3, h4⟩ := vecReduceRow_spec G ⟨k, hk⟩ (k - 1) B₁ (by simp) hG₁ hli₁
  obtain ⟨hgs_eq, -, -, -⟩ := reflTransGen_isSizeStep (Relation.ReflTransGen.head hstep h1)
  have hgs' : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B') l‖ ^ 2 ≤ M := by
    intro l; rw [hgs_eq]; exact hinv.gs_le l
  have hmu_k1 : |gramSchmidtCoeff ℝ (realRows B') ⟨k, hk⟩ ⟨k - 1, by omega⟩| ≤ 1 / 2 := by
    rw [h4 ⟨k - 1, by omega⟩ le_rfl hk1]
    exact abs_gramSchmidtCoeff_vecReduceStep_le hG hk1 hli
  have hsize_k : ∀ l : Fin n, l < ⟨k, hk⟩ →
      |gramSchmidtCoeff ℝ (realRows B') ⟨k, hk⟩ l| ≤ 1 / 2 := by
    intro l hl
    rcases Nat.lt_or_ge (l : ℕ) (k - 1) with hl' | hl'
    · exact h3 l hl'
    · have hl_eq : l = ⟨k - 1, by omega⟩ := Fin.ext (by
        have : (l : ℕ) < k := Fin.lt_def.1 hl
        simp only; omega)
      rw [hl_eq]
      exact hmu_k1
  have hall : ∀ i : Fin n, ‖realRows B' i‖ ^ 2 ≤ (n : ℝ) * M := by
    intro i
    rcases eq_or_ne i ⟨k, hk⟩ with rfl | hne
    · exact norm_sq_le_of_sizeReduced_row (by linarith) hgs' hsize_k
    · have hrow : realRows B' i = realRows B i := by
        rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean, h2 i hne,
          rows_vecReduceStep_of_ne G B hne]
      rw [hrow]
      exact hinv.other_le i (fun h => hne (Fin.ext h))
  refine ⟨⟨hk, hgs', fun i _ => hall i, fun h => absurd h (Nat.succ_ne_zero k), fun hk' => ?_⟩,
    hall⟩
  have hC : 1 ≤ (lllStepFactor n M) ^ (n - (k + 1)) := one_le_pow₀ (one_le_lllStepFactor n hM)
  have hnorm : ‖realRows B' ⟨k + 1, hk'⟩‖ ≤ Real.sqrt ((n : ℝ) * M) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hall ⟨k + 1, hk'⟩)
  calc ‖realRows B' ⟨k + 1, hk'⟩‖
      ≤ 1 * Real.sqrt ((n : ℝ) * M) := by simpa using hnorm
    _ ≤ (lllStepFactor n M) ^ (n - (k + 1)) * Real.sqrt ((n : ℝ) * M) :=
        mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

/-- Case 1 (exchange fails at `0 < k < n`): `swapRows B₁ (k - 1) k` preserves `LLLNormInv` at
stage `k - 1`. -/
theorem LLLNormInv.step_case1 {M : ℝ} (hM : 1 ≤ M) {B : Vector (Vector ℤ m) n} {k : ℕ}
    (hk : k < n) (hk0 : 0 < k) (hli : LinearIndependent ℝ (realRows B))
    (hinv : LLLNormInv M B k)
    (hnot : ¬ exchangeCondQ (3 / 4) (gramSchmidtRows B)
      (vecReduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩)
      ⟨k - 1, by omega⟩ ⟨k, hk⟩) :
    let G := gramSchmidtRows B
    let B₁ := vecReduceStep G B ⟨k, hk⟩ ⟨k - 1, by omega⟩
    let B' := swapRows B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩
    LLLNormInv M B' (k - 1) := by
  intro G B₁ B'
  have hk1 : (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hk⟩ := Fin.mk_lt_mk.2 (by omega)
  have hG := isGramSchmidtRows_gramSchmidtRows B
  have hstep := isSizeStep_vecReduceStep G B hk1
  have hG₁ : IsGramSchmidtRows G B₁ := hG.of_isSizeStep hstep
  have hswap : IsSwapStep ((3 / 4 : ℚ) : ℝ) (realRows B₁) (realRows B') :=
    ⟨⟨k - 1, by omega⟩, ⟨k, hk⟩, by simp; omega,
      (hG₁.exchangeCondQ_iff (3 / 4) hk1).not.1 hnot, realRows_swapRows _ _ _⟩
  have hgs₁ : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B₁) l‖ ^ 2 ≤ M := by
    intro l; rw [hstep.gramSchmidt_eq]; exact hinv.gs_le l
  have hgs' : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B') l‖ ^ 2 ≤ M :=
    norm_sq_gramSchmidt_swap_le (by norm_num) hswap hgs₁
  have hother' : ∀ i : Fin n, (i : ℕ) ≠ k - 1 → ‖realRows B' i‖ ^ 2 ≤ (n : ℝ) * M := by
    intro i hi
    rcases eq_or_ne i ⟨k, hk⟩ with rfl | hik
    · have hrow : realRows B' ⟨k, hk⟩ = realRows B ⟨k - 1, by omega⟩ := by
        rw [realRows_swapRows, Function.comp_apply, Equiv.swap_apply_right,
          realRows_vecReduceStep_of_ne G B hk1.ne]
      rw [hrow]
      exact hinv.other_le ⟨k - 1, by omega⟩ (by simp; omega)
    · have hik1 : i ≠ ⟨k - 1, by omega⟩ := fun h => hi (congrArg Fin.val h)
      have hrow : realRows B' i = realRows B i := by
        rw [realRows_swapRows, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hik1 hik,
          realRows_vecReduceStep_of_ne G B hik]
      rw [hrow]
      exact hinv.other_le i (fun h => hik (Fin.ext h))
  have hzero' : k - 1 = 0 → ∀ i : Fin n, ‖realRows B' i‖ ^ 2 ≤ (n : ℝ) * M := by
    intro hk1_0 i
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by simp [hi0, hk1_0])
      rw [hi_eq]
      have hrow : realRows B' ⟨k - 1, by omega⟩ = realRows B₁ ⟨k, hk⟩ := by
        rw [realRows_swapRows, Function.comp_apply, Equiv.swap_apply_left]
      rw [hrow]
      have hsize : ∀ l : Fin n, l < ⟨k, hk⟩ →
          |gramSchmidtCoeff ℝ (realRows B₁) ⟨k, hk⟩ l| ≤ 1 / 2 := by
        intro l hl
        have hl0 : (l : ℕ) = 0 := by
          have : (l : ℕ) < k := Fin.lt_def.1 hl
          omega
        have hl_eq : l = ⟨k - 1, by omega⟩ := Fin.ext (by simp [hl0, hk1_0])
        rw [hl_eq]
        exact abs_gramSchmidtCoeff_vecReduceStep_le hG hk1 hli
      exact norm_sq_le_of_sizeReduced_row (by linarith) hgs₁ hsize
    · exact hother' i (by omega)
  have hcur' : ∀ hk' : k - 1 < n,
      ‖realRows B' ⟨k - 1, hk'⟩‖ ≤
        (lllStepFactor n M) ^ (n - (k - 1)) * Real.sqrt ((n : ℝ) * M) := by
    intro hk'
    have hrow : realRows B' ⟨k - 1, hk'⟩ = realRows B₁ ⟨k, hk⟩ := by
      have : (⟨k - 1, hk'⟩ : Fin n) = ⟨k - 1, by omega⟩ := rfl
      rw [this, realRows_swapRows, Function.comp_apply, Equiv.swap_apply_left]
    rw [hrow]
    have hC1 : 1 ≤ (lllStepFactor n M) ^ (n - k) := one_le_pow₀ (one_le_lllStepFactor n hM)
    have hR : Real.sqrt ((n : ℝ) * M) ≤
        (lllStepFactor n M) ^ (n - k) * Real.sqrt ((n : ℝ) * M) := by
      calc Real.sqrt ((n : ℝ) * M) = 1 * Real.sqrt ((n : ℝ) * M) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)
    have h1 := norm_vecReduceStep_le hM hG hli hinv.gs_le
      (hinv.other_le ⟨k - 1, by omega⟩ (by simp; omega)) (hinv.cur_le hk) hR
    have hexp : n - (k - 1) = (n - k) + 1 := by omega
    rw [hexp, pow_succ]
    calc ‖realRows B₁ ⟨k, hk⟩‖
        ≤ lllStepFactor n M * ((lllStepFactor n M) ^ (n - k) * Real.sqrt ((n : ℝ) * M)) := h1
      _ = (lllStepFactor n M) ^ (n - k) * lllStepFactor n M * Real.sqrt ((n : ℝ) * M) := by ring
  exact ⟨by omega, hgs', hother', hzero', hcur'⟩

/-- Every row of a basis satisfying `LLLNormInv M B k` has norm at most `C^n √(n M)`. -/
theorem LLLNormInv.norm_row_le {M : ℝ} (hM : 1 ≤ M) {B : Vector (Vector ℤ m) n} {k : ℕ}
    (hinv : LLLNormInv M B k) (i : Fin n) :
    ‖realRows B i‖ ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) := by
  by_cases hi : (i : ℕ) = k
  · have hk : k < n := hi ▸ i.isLt
    have hieq : i = ⟨k, hk⟩ := Fin.ext hi
    rw [hieq]
    have hpow : (lllStepFactor n M) ^ (n - k) ≤ (lllStepFactor n M) ^ n :=
      pow_le_pow_right₀ (one_le_lllStepFactor n hM) (Nat.sub_le n k)
    exact (hinv.cur_le hk).trans (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))
  · have hnorm : ‖realRows B i‖ ≤ Real.sqrt ((n : ℝ) * M) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hinv.other_le i hi)
    have hC : 1 ≤ (lllStepFactor n M) ^ n := one_le_pow₀ (one_le_lllStepFactor n hM)
    calc ‖realRows B i‖ ≤ 1 * Real.sqrt ((n : ℝ) * M) := by simpa using hnorm
      _ ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) :=
          mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

/-! ### Combined invariant and termination for `vecLllStep` -/

/-- Full loop invariant for `vecLllStep` combining reducedness, linear independence, potential
budget, lattice span preservation, and the three-part norm bound. -/
structure LLLFullInv (M : ℝ) (B₀ B : Vector (Vector ℤ m) n) (k s : ℕ) : Prop where
  li : LinearIndependent ℝ (realRows B)
  prefixRed : PrefixReduced ((3 / 4 : ℚ) : ℝ) (realRows B) k
  pot_lt : potential (realRows B) < (((3 / 4 : ℚ) : ℝ)⁻¹) ^ s
  span_eq : Submodule.span ℤ (Set.range (rows B)) = Submodule.span ℤ (Set.range (rows B₀))
  normInv : LLLNormInv M B k

/-- One step of `vecLllStep` preserves `LLLFullInv` and reduces the termination measure
`n - k + 2 * s` whenever `k < n`. -/
theorem vecLllStep_preserves_inv {M : ℝ} (hM : 1 ≤ M) {B₀ B : Vector (Vector ℤ m) n} {k s : ℕ}
    (hinv : LLLFullInv M B₀ B k s) :
    ∃ s' : ℕ, LLLFullInv M B₀ (vecLllStep (B, k)).1 (vecLllStep (B, k)).2 s' ∧
      (k < n → n - (vecLllStep (B, k)).2 + 2 * s' < n - k + 2 * s) := by
  unfold vecLllStep
  dsimp only
  by_cases hk : k < n
  · simp only [hk, dite_true]
    by_cases h0 : k = 0
    · subst h0
      simp only [↓reduceIte]
      exact ⟨s, ⟨hinv.li, PrefixReduced.one _ _, hinv.pot_lt, hinv.span_eq,
        hinv.normInv.step_zero hM hk⟩, fun _ => by omega⟩
    · simp only [h0, ↓reduceIte]
      have hk0 : 0 < k := Nat.pos_of_ne_zero h0
      have hk1 : (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hk⟩ := Fin.mk_lt_mk.2 (by omega)
      have hG := isGramSchmidtRows_gramSchmidtRows B
      have hstep := isSizeStep_vecReduceStep (gramSchmidtRows B) B hk1
      set B₁ := vecReduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩ with hB₁
      have hG₁ : IsGramSchmidtRows (gramSchmidtRows B) B₁ := hG.of_isSizeStep hstep
      have hli₁ := hstep.linearIndependent hinv.li
      by_cases hex : exchangeCondQ (3 / 4) (gramSchmidtRows B) B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩
      · simp only [hex, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := vecReduceRow_spec (gramSchmidtRows B) ⟨k, hk⟩ (k - 1) B₁
          (by simp only; omega) hG₁ hli₁
        set B' := vecReduceRow (gramSchmidtRows B) ⟨k, hk⟩ (k - 1) B₁ with hB'
        obtain ⟨hgs, hpot', hli', -⟩ :=
          reflTransGen_isSizeStep (Relation.ReflTransGen.head hstep h1)
        have hpre' : PrefixReduced ((3 / 4 : ℚ) : ℝ) (realRows B') k :=
          hinv.prefixRed.congr fun i hi => by
            have hne : i ≠ ⟨k, hk⟩ := Fin.ne_of_lt hi
            rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean, h2 i hne,
              rows_vecReduceStep_of_ne _ _ hne]
        have hmu : gramSchmidtCoeff ℝ (realRows B') ⟨k, hk⟩ ⟨k - 1, by omega⟩ =
            gramSchmidtCoeff ℝ (realRows B₁) ⟨k, hk⟩ ⟨k - 1, by omega⟩ :=
          h4 _ le_rfl hk1
        have hpre_succ : PrefixReduced ((3 / 4 : ℚ) : ℝ) (realRows B') (k + 1) := by
          refine hpre'.succ hk (fun l hl => ?_) fun _ => ?_
          · rcases Nat.lt_or_ge (l : ℕ) (k - 1) with hl' | hl'
            · exact h3 l hl'
            · have hl_eq : l = ⟨k - 1, by omega⟩ := Fin.ext (by simp only; omega)
              rw [hl_eq, hmu]
              exact abs_gramSchmidtCoeff_vecReduceStep_le hG hk1 hinv.li
          · simpa only [ExchangeCondAt, (reflTransGen_isSizeStep h1).1, hmu] using
              (hG₁.exchangeCondQ_iff (3 / 4) hk1).1 hex
        have hspan' : Submodule.span ℤ (Set.range (rows B')) =
            Submodule.span ℤ (Set.range (rows B₀)) := by
          rw [span_vecReduceRow _ _ _ _ (by simp only; omega),
            span_vecReduceStep _ _ hk1, hinv.span_eq]
        have hnorm' := (hinv.normInv.step_case2 hM hk hk0 hinv.li).1
        exact ⟨s, ⟨hli' hinv.li, hpre_succ, hpot'.symm ▸ hinv.pot_lt, hspan', hnorm'⟩,
          fun _ => by omega⟩
      · simp only [hex, ↓reduceIte]
        have hswap : IsSwapStep ((3 / 4 : ℚ) : ℝ) (realRows B₁)
            (realRows (swapRows B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩)) :=
          ⟨⟨k - 1, by omega⟩, ⟨k, hk⟩, by simp only; omega,
            (hG₁.exchangeCondQ_iff (3 / 4) hk1).not.1 hex, realRows_swapRows _ _ _⟩
        obtain _ | s' := s
        · have hpos : 1 ≤ potential (realRows B₁) :=
            one_le_potential hli₁ (hasIntegralGram_realRows B₁)
          have hlt1 := hinv.pot_lt
          rw [pow_zero, ← hstep.potential_eq] at hlt1
          exact absurd hlt1 (not_lt.2 hpos)
        · have hpre' : PrefixReduced ((3 / 4 : ℚ) : ℝ)
              (realRows (swapRows B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩)) (k - 1) := by
            refine (hinv.prefixRed.mono (Nat.sub_le k 1)).congr fun i hi => ?_
            have hne1 : i ≠ ⟨k - 1, by omega⟩ := Fin.ne_of_lt hi
            have hne2 : i ≠ ⟨k, hk⟩ := Fin.ne_of_lt (Fin.lt_def.2 (by simp only; omega))
            rw [realRows_swapRows, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
              realRows_vecReduceStep_of_ne _ _ hne2]
          have hpot' : potential (realRows (swapRows B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩)) <
              (((3 / 4 : ℚ) : ℝ)⁻¹) ^ s' := by
            have hδ0 : (0 : ℝ) < ((3 / 4 : ℚ) : ℝ) := by norm_num
            calc potential (realRows (swapRows B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩))
                < ((3 / 4 : ℚ) : ℝ) * potential (realRows B₁) := hswap.potential_lt hli₁
              _ = ((3 / 4 : ℚ) : ℝ) * potential (realRows B) := by rw [hstep.potential_eq]
              _ < ((3 / 4 : ℚ) : ℝ) * (((3 / 4 : ℚ) : ℝ)⁻¹) ^ (s' + 1) :=
                  mul_lt_mul_of_pos_left hinv.pot_lt hδ0
              _ = (((3 / 4 : ℚ) : ℝ)⁻¹) ^ s' := by rw [pow_succ]; field_simp
          have hspan' :
              Submodule.span ℤ (Set.range (rows (swapRows B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩))) =
                Submodule.span ℤ (Set.range (rows B₀)) := by
            rw [span_rows_swapRows, span_vecReduceStep _ _ hk1, hinv.span_eq]
          have hnorm' := hinv.normInv.step_case1 hM hk hk0 hinv.li hex
          exact ⟨s', ⟨hswap.linearIndependent hli₁, hpre', hpot', hspan', hnorm'⟩,
            fun _ => by omega⟩
  · simp only [hk, dite_false]
    exact ⟨s, hinv, False.elim⟩

/-- Iterating `vecLllStep` preserves `LLLFullInv` at every step and reaches `k ≥ n` (a `3/4`-reduced
basis) within `n - k + 2 * s` steps. -/
theorem vecLllStep_iterate_inv {M : ℝ} (hM : 1 ≤ M) {B₀ : Vector (Vector ℤ m) n} :
    ∀ (t : ℕ) (B : Vector (Vector ℤ m) n) (k s : ℕ),
      LLLFullInv M B₀ B k s →
      ∃ s' : ℕ, LLLFullInv M B₀ (vecLllStep^[t] (B, k)).1 (vecLllStep^[t] (B, k)).2 s' ∧
        (n - k + 2 * s ≤ t → n ≤ (vecLllStep^[t] (B, k)).2) := by
  intro t
  induction t with
  | zero =>
    intro B k s hinv
    refine ⟨s, hinv, fun h => ?_⟩
    by_contra hk
    push Not at hk
    obtain rfl : s = 0 := by omega
    have hpos := one_le_potential hinv.li (hasIntegralGram_realRows B)
    have hlt := hinv.pot_lt
    rw [pow_zero] at hlt
    linarith
  | succ t ih =>
    intro B k s hinv
    rw [Function.iterate_succ_apply]
    obtain ⟨s₁, hinv₁, hdec⟩ := vecLllStep_preserves_inv hM hinv
    obtain ⟨s', hinv', hdone⟩ := ih (vecLllStep (B, k)).1 (vecLllStep (B, k)).2 s₁ hinv₁
    refine ⟨s', hinv', fun hfuel => ?_⟩
    by_cases hk : k < n
    · exact hdone (by have := hdec hk; omega)
    · have hfix : vecLllStep (B, k) = (B, k) := by
        unfold vecLllStep; simp [hk]
      rw [hfix] at hdone ⊢
      have hfix_t : ∀ u, vecLllStep^[u] (B, k) = (B, k) := by
        intro u; induction u with
        | zero => rfl
        | succ u ihu => rw [Function.iterate_succ_apply, hfix, ihu]
      rw [hfix_t t]
      exact not_lt.1 hk

/-- After `fuel ≥ n + 2 * (swapBudget n (sqNormSum B₀) + 1)` iterations of `vecLllStep` starting
from a linearly independent integer basis `B₀`, the result is `3/4`-reduced, linearly independent,
and spans the same lattice. -/
theorem vecLllStep_iterate_reduced (B₀ : Vector (Vector ℤ m) n)
    (hli : LinearIndependent ℝ (realRows B₀)) {fuel : ℕ}
    (hfuel : n + 2 * (swapBudget n (sqNormSum B₀) + 1) ≤ fuel) :
    let B' := (vecLllStep^[fuel] (B₀, 0)).1
    IsReduced (3 / 4) (realRows B') ∧
      LinearIndependent ℝ (realRows B') ∧
      Submodule.span ℤ (Set.range (rows B')) = Submodule.span ℤ (Set.range (rows B₀)) := by
  let M : ℝ := (sqNormSum B₀ : ℝ) + 1
  have hM : 1 ≤ M := by simp [M]
  have hB₀ : ∀ i : Fin n, ‖realRows B₀ i‖ ^ 2 ≤ M := fun i =>
    (norm_sq_realRows_le B₀ i).trans (by simp [M])
  have hinit : LLLFullInv M B₀ B₀ 0 (swapBudget n (sqNormSum B₀) + 1) :=
    ⟨hli, PrefixReduced.zero _ _, potential_realRows_lt B₀, rfl, lllNormInv_init hM B₀ hB₀⟩
  obtain ⟨_, hfin, hdone⟩ := vecLllStep_iterate_inv hM fuel B₀ 0 _ hinit
  have hk_ge : n ≤ (vecLllStep^[fuel] (B₀, 0)).2 := hdone (by omega)
  have hq : (3 / 4 : ℝ) = ((3 / 4 : ℚ) : ℝ) := by norm_num
  exact ⟨hq ▸ hfin.prefixRed.isReduced hk_ge, hfin.li, hfin.span_eq⟩

/-! ### Explicit bit-length ceiling `lllBitCap` -/

/-- Explicit polynomial bit-length ceiling for every integer entry and intermediate rational
numerator/denominator encountered during LLL on an `n × m` integer basis with `M = sqNormSum + 1`
having binary size `sM = M.size`. -/
@[expose] def lllBitCap (n m sM : ℕ) : ℕ :=
  6 * (n + 1) * (n + 1) * (sM + 2) + m + 32

theorem lllBitCap_eq (n m sM : ℕ) :
    lllBitCap n m sM = 6 * (n + 1) * (n + 1) * (sM + 2) + m + 32 := by rfl

theorem le_lllBitCap (n m sM : ℕ) : sM ≤ lllBitCap n m sM := by
  unfold lllBitCap
  have : 1 * (sM + 2) ≤ 6 * (n + 1) * (n + 1) * (sM + 2) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  omega

theorem one_le_lllBitCap (n m sM : ℕ) : 1 ≤ lllBitCap n m sM := by
  unfold lllBitCap; omega

/-- Power-of-two bound on `lllStepFactor n M`: if `M ≤ 2 ^ sM`, then
`lllStepFactor n M ≤ 2 ^ ((n + 1) * (sM + 1) + 2)`. -/
theorem lllStepFactor_le_two_pow (n sM : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hMs : M ≤ (2 : ℝ) ^ sM) :
    lllStepFactor n M ≤ (2 : ℝ) ^ ((n + 1) * (sM + 1) + 2) := by
  unfold lllStepFactor
  have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
  have hn1 : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (n + 1) := by
    have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have hpow : M ^ (n + 1) ≤ ((2 : ℝ) ^ sM) ^ (n + 1) := pow_le_pow_left₀ hM0 hMs (n + 1)
  calc 3 * ((n : ℝ) + 1) * M ^ (n + 1)
      ≤ (2 : ℝ) ^ 2 * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ sM) ^ (n + 1) := by
        have h1 : 3 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ 2 * (2 : ℝ) ^ (n + 1) :=
          mul_le_mul h3 hn1 (by positivity) (by positivity)
        exact mul_le_mul h1 hpow (pow_nonneg hM0 _) (by positivity)
    _ = (2 : ℝ) ^ ((n + 1) * (sM + 1) + 2) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1; ring

/-- Power-of-two bound on `(lllStepFactor n M) ^ n * √(n * M)`. -/
theorem rowBound_le_two_pow (n sM : ℕ) {M : ℝ} (hM : 1 ≤ M) (hMs : M ≤ (2 : ℝ) ^ sM) :
    (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) ≤
      (2 : ℝ) ^ (n * ((n + 1) * (sM + 1) + 2) + n + sM) := by
  have hC := lllStepFactor_le_two_pow n sM (by linarith : 0 ≤ M) hMs
  have hCn : (lllStepFactor n M) ^ n ≤ ((2 : ℝ) ^ ((n + 1) * (sM + 1) + 2)) ^ n :=
    pow_le_pow_left₀ (by linarith [one_le_lllStepFactor n hM]) hC n
  have hsq : Real.sqrt ((n : ℝ) * M) ≤ (2 : ℝ) ^ (n + sM) := by
    have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have hprod : (n : ℝ) * M ≤ ((2 : ℝ) ^ (n + sM)) ^ 2 := by
      have h1 : (n : ℝ) * M ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ sM :=
        mul_le_mul hn hMs (by linarith) (by positivity)
      have h2 : (2 : ℝ) ^ (n + sM) ≤ ((2 : ℝ) ^ (n + sM)) ^ 2 := by
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + sM) := one_le_pow₀ (by norm_num)
        nlinarith
      rw [← pow_add] at h1
      exact h1.trans h2
    calc Real.sqrt ((n : ℝ) * M) ≤ Real.sqrt (((2 : ℝ) ^ (n + sM)) ^ 2) :=
          Real.sqrt_le_sqrt hprod
      _ = (2 : ℝ) ^ (n + sM) := Real.sqrt_sq (by positivity)
  calc (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)
      ≤ ((2 : ℝ) ^ ((n + 1) * (sM + 1) + 2)) ^ n * (2 : ℝ) ^ (n + sM) :=
        mul_le_mul hCn hsq (Real.sqrt_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (n * ((n + 1) * (sM + 1) + 2) + n + sM) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring

private lemma lllBitCap_gt_exponents (n m sM : ℕ) :
    (m + 1) + (n * ((n + 1) * (sM + 1) + 2) + n + sM) + (n + 1) * sM + 2 * n * sM <
      lllBitCap n m sM := by
  have hdiff : lllBitCap n m sM =
      (m + 1) + (n * ((n + 1) * (sM + 1) + 2) + n + sM) + (n + 1) * sM + 2 * n * sM +
        (5 * n * n * sM + 11 * n * n + 8 * n * sM + 20 * n + 4 * sM + 43) := by
    unfold lllBitCap; ring
  omega

/-- Master arithmetic helper: if `q` is cleared by `d ≤ M^(2n)` and
`|q| ≤ (m + 1) * C^n √(n M) * M^(n+1)`, then both `q.num.natAbs.size` and `q.den.size` are at
most `lllBitCap n m sM`. -/
theorem rat_sizes_le_lllBitCap {n m sM : ℕ} {M : ℝ} (hM : 1 ≤ M) (hMs : M ≤ (2 : ℝ) ^ sM)
    {q : ℚ} {d : ℕ} {z : ℤ} (hd : 0 < d) (hdM : (d : ℝ) ≤ M ^ (2 * n))
    (hmul : (d : ℝ) * (q : ℝ) = (z : ℝ))
    (habs : |(q : ℝ)| ≤ ((m : ℝ) + 1) *
      ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) * M ^ (n + 1)) :
    q.num.natAbs.size ≤ lllBitCap n m sM ∧ q.den.size ≤ lllBitCap n m sM := by
  obtain ⟨hden_le, hnum_le⟩ := rat_den_num_le_of_mul_int hd hmul habs
  have hMpow : M ^ (2 * n) ≤ (2 : ℝ) ^ (2 * n * sM) := by
    calc M ^ (2 * n) ≤ ((2 : ℝ) ^ sM) ^ (2 * n) := pow_le_pow_left₀ (by linarith) hMs _
      _ = (2 : ℝ) ^ (2 * n * sM) := by rw [← pow_mul, mul_comm]
  have hgt := lllBitCap_gt_exponents n m sM
  have hden_size : q.den.size ≤ lllBitCap n m sM := by
    refine nat_size_le_of_cast_lt_two_pow ?_
    have hexp : 2 * n * sM < lllBitCap n m sM := by omega
    calc (q.den : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hden_le
      _ ≤ M ^ (2 * n) := hdM
      _ ≤ (2 : ℝ) ^ (2 * n * sM) := hMpow
      _ < (2 : ℝ) ^ (lllBitCap n m sM) := pow_lt_pow_right₀ (by norm_num) hexp
  have hnum_size : q.num.natAbs.size ≤ lllBitCap n m sM := by
    refine nat_size_le_of_cast_lt_two_pow ?_
    have hm1 : ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
    have hrow := rowBound_le_two_pow n sM hM hMs
    have hMn1 : M ^ (n + 1) ≤ (2 : ℝ) ^ ((n + 1) * sM) := by
      calc M ^ (n + 1) ≤ ((2 : ℝ) ^ sM) ^ (n + 1) := pow_le_pow_left₀ (by linarith) hMs _
        _ = (2 : ℝ) ^ ((n + 1) * sM) := by rw [← pow_mul, mul_comm]
    have hC0 : 0 ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) :=
      mul_nonneg (pow_nonneg (by linarith [one_le_lllStepFactor n hM]) n) (Real.sqrt_nonneg _)
    calc (q.num.natAbs : ℝ)
        ≤ (((m : ℝ) + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) * M ^ (n + 1)) *
            (d : ℝ) := hnum_le
      _ ≤ ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (n * ((n + 1) * (sM + 1) + 2) + n + sM) *
            (2 : ℝ) ^ ((n + 1) * sM)) * (2 : ℝ) ^ (2 * n * sM) := by
          have h1 : ((m : ℝ) + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) ≤
              (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (n * ((n + 1) * (sM + 1) + 2) + n + sM) :=
            mul_le_mul hm1 hrow hC0 (by positivity)
          have h2 := mul_le_mul h1 hMn1 (pow_nonneg (by linarith) _) (by positivity)
          exact mul_le_mul h2 (hdM.trans hMpow) (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ ((m + 1) + (n * ((n + 1) * (sM + 1) + 2) + n + sM) +
            (n + 1) * sM + 2 * n * sM) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℝ) ^ (lllBitCap n m sM) := pow_lt_pow_right₀ (by norm_num) hgt
  exact ⟨hnum_size, hden_size⟩

/-- Every integer coordinate of a vector with norm `≤ C^n √(n M)` has binary size
`≤ lllBitCap n m sM`. -/
theorem int_size_le_lllBitCap_of_norm_le {n m sM : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (hMs : M ≤ (2 : ℝ) ^ sM) {v : Fin m → ℤ}
    (hv : ‖intToEuclidean v‖ ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M))
    (c : Fin m) :
    (v c).natAbs.size ≤ lllBitCap n m sM := by
  refine nat_size_le_of_cast_lt_two_pow ?_
  have h1 : ((v c).natAbs : ℝ) = |(v c : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h2 := (abs_le_norm_intToEuclidean v c).trans hv
  have h3 := rowBound_le_two_pow n sM hM hMs
  have hgt := lllBitCap_gt_exponents n m sM
  have hexp : n * ((n + 1) * (sM + 1) + 2) + n + sM < lllBitCap n m sM := by omega
  calc ((v c).natAbs : ℝ)
      = |(v c : ℝ)| := h1
    _ ≤ (2 : ℝ) ^ (n * ((n + 1) * (sM + 1) + 2) + n + sM) := h2.trans h3
    _ < (2 : ℝ) ^ (lllBitCap n m sM) := pow_lt_pow_right₀ (by norm_num) hexp

end LLLNormInvariant

end Papers.lipics_itcs_2023_98
