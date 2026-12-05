module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansong Feng, Abderrahmane Nitaj, Yanbin
   Pan, "Generalized Implicit Factorization Problem", arXiv:2304.08718,
   https://arxiv.org/abs/2304.08718, DOI: https://doi.org/10.1007/978-3-031-53368-6_18. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lattices, SVP, and the LLL Norm Bound (`arXiv:2304.08718`, Section 2.1)

Formalizes the lattice preliminaries in Section 2.1 of Feng, Nitaj, and Pan,
*Generalized Implicit Factorization Problem* (`arXiv:2304.08718`, `main.tex:189-225`):

- **Definition (Lattice)** (`main.tex:191-198`): integer span `latticeSpan` and Gram determinant
  `latticeDet v = √(det (Matrix.gram ℝ v))`, including basis invariance and the full-rank
  identity `latticeDet = |det B|`.
- **Definition (Shortest Vector Problem)** (`main.tex:211-213`): `IsSVPSolution`, directly
  instantiating `Cslib.Crypto.SVP.IsSolution 1` from `CslibFrontier`, with its exact elementwise
  characterization `isSVPSolution_iff`.
- **Theorem (LLL Algorithm)** (`main.tex:217-222`): proves the May (2003) /
  Theorem `\ref{LLL}` norm bound
  `‖v_i‖ ≤ 2^(n(n-1)/(4(n-i))) * det(L)^(1/(n-i))` (0-indexed `i : Fin n`) for every `3/4`-reduced
  basis with integral Gram matrix (`isReduced_norm_le_det`), applies `CslibFrontier`'s executable
  `Cslib.Algorithms.LatticeReduction.lll` (`lll_theorem`), proves the `i = 0` bound for all real
  lattices (`isReduced_norm_zero_le_det`), and exhibits a concrete real-lattice counterexample
  (`lll_bound_false_real_lattice`) showing that the integral-Gram hypothesis is required for
  `i ≥ 1`.
-/

public section

namespace Papers.arxiv_2304_08718

open InnerProductSpace Cslib.Algorithms.LatticeReduction

/-! ### Lattices and Determinants (`main.tex:191-198`) -/

/-- The lattice spanned by `n` vectors `v : Fin n → EuclideanSpace ℝ (Fin m)`: the set of all
integer linear combinations `∑ i, a i • v i` (`main.tex:191-196`). -/
abbrev latticeSpan {m n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℤ (Set.range v)

/-- The determinant `det(L) = √(det (B Bᵀ))` of a lattice with basis `v` (`main.tex:198`),
defined via the Gram matrix `Matrix.gram ℝ v`. -/
noncomputable def latticeDet {m n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (Matrix.gram ℝ v).det

/-- The lattice determinant equals the product of the Euclidean norms of its Gram–Schmidt
vectors. -/
theorem latticeDet_eq_prod_norm_gramSchmidt {m n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    latticeDet v = ∏ i : Fin n, ‖gramSchmidt ℝ v i‖ := by
  rw [latticeDet, det_gram_eq_prod_norm_gramSchmidt_sq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Finset.prod_pow, Real.sqrt_sq (Finset.prod_nonneg fun _ _ => norm_nonneg _)]

/-- The lattice determinant is always nonnegative. -/
theorem latticeDet_nonneg {m n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    0 ≤ latticeDet v :=
  Real.sqrt_nonneg _

/-- The lattice determinant of a linearly independent family is strictly positive. -/
theorem latticeDet_pos {m n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin m)}
    (hv : LinearIndependent ℝ v) : 0 < latticeDet v := by
  rw [latticeDet_eq_prod_norm_gramSchmidt]
  exact Finset.prod_pos fun i _ => norm_pos_iff.mpr (gramSchmidt_ne_zero i hv)

/-- For a full-rank lattice (`n = m`) with row matrix `B : Matrix (Fin n) (Fin n) ℝ`,
the Gram matrix is `B * Bᵀ` and `det(L) = |det(B)|` (`main.tex:198`). -/
theorem latticeDet_eq_abs_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    latticeDet (fun i => WithLp.toLp 2 (B i)) = |B.det| := by
  have hgram : Matrix.gram ℝ (fun i => WithLp.toLp 2 (B i)) = B * B.transpose := by
    ext i j
    simp [Matrix.gram_apply, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [latticeDet, hgram, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- The determinant of a lattice is independent of the choice of linearly independent `ℤ`-basis. -/
theorem latticeDet_eq_of_span_eq {m n : ℕ} {v w : Fin n → EuclideanSpace ℝ (Fin m)}
    (hw : LinearIndependent ℝ w)
    (hspan : latticeSpan v = latticeSpan w) :
    latticeDet v = latticeDet w := by
  have hspan' : Submodule.span ℤ (Set.range v) = Submodule.span ℤ (Set.range w) := hspan
  have hmem_w : ∀ i : Fin n, w i ∈ Submodule.span ℤ (Set.range v) := fun i =>
    hspan'.symm ▸ Submodule.subset_span ⟨i, rfl⟩
  have hmem_v : ∀ i : Fin n, v i ∈ Submodule.span ℤ (Set.range w) := fun i =>
    hspan' ▸ Submodule.subset_span ⟨i, rfl⟩
  choose U hU using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hmem_w i)
  choose V hV using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hmem_v i)
  let MU : Matrix (Fin n) (Fin n) ℤ := Matrix.of U
  let MV : Matrix (Fin n) (Fin n) ℤ := Matrix.of V
  have hUV : MU * MV = 1 := by
    ext i j
    have hEq : ∑ l : Fin n, ((MU * MV) i l : ℝ) • w l = w i := by
      calc
        ∑ l : Fin n, ((MU * MV) i l : ℝ) • w l
            = ∑ l : Fin n, (∑ k : Fin n, (U i k : ℝ) * (V k l : ℝ)) • w l := by
                simp [MU, MV, Matrix.mul_apply]
        _ = ∑ k : Fin n, (U i k : ℝ) • ∑ l : Fin n, (V k l : ℝ) • w l := by
              simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
              exact Finset.sum_comm
        _ = ∑ k : Fin n, (U i k : ℝ) • v k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk := hV k
              simp_rw [← Int.cast_smul_eq_zsmul ℝ] at hk
              rw [hk]
        _ = w i := by
              have hi := hU i
              simp_rw [← Int.cast_smul_eq_zsmul ℝ] at hi
              exact hi
    have hEq2 : ∑ l : Fin n, ((1 : Matrix (Fin n) (Fin n) ℤ) i l : ℝ) • w l = w i := by
      simp [Matrix.one_apply]
    have hlin := Fintype.linearIndependent_iff.mp hw
      (fun l => ((MU * MV) i l : ℝ) - ((1 : Matrix (Fin n) (Fin n) ℤ) i l : ℝ))
      (by simp_rw [sub_smul, Finset.sum_sub_distrib, hEq, hEq2, sub_self]) j
    exact_mod_cast sub_eq_zero.mp hlin
  have hdet_sq : (MU.det : ℝ) ^ 2 = 1 := by
    have hmul : MU.det * MV.det = 1 := by
      rw [← Matrix.det_mul, hUV, Matrix.det_one]
    have h1 : MU.det = 1 ∨ MU.det = -1 :=
      Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨MV.det, hmul⟩)
    rcases h1 with h1 | h1 <;> simp [h1]
  let MUR : Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix MU
  have hgram : Matrix.gram ℝ w = MUR * Matrix.gram ℝ v * MUR.transpose := by
    ext i j
    have hi : w i = ∑ k : Fin n, (U i k : ℝ) • v k := by
      have h := hU i
      simp_rw [← Int.cast_smul_eq_zsmul ℝ] at h
      exact h.symm
    have hj : w j = ∑ l : Fin n, (U j l : ℝ) • v l := by
      have h := hU j
      simp_rw [← Int.cast_smul_eq_zsmul ℝ] at h
      exact h.symm
    simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, MUR,
      RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, MU, Matrix.of_apply]
    rw [hi, hj, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hdet_eq : (Matrix.gram ℝ w).det = (Matrix.gram ℝ v).det := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hMUR : MUR.det = (MU.det : ℝ) := by
      simpa [MUR] using ((Int.castRingHom ℝ).map_det MU).symm
    rw [hMUR]
    calc
      (MU.det : ℝ) * (Matrix.gram ℝ v).det * (MU.det : ℝ)
          = (MU.det : ℝ) ^ 2 * (Matrix.gram ℝ v).det := by ring
      _ = (Matrix.gram ℝ v).det := by rw [hdet_sq, one_mul]
  rw [latticeDet, latticeDet, hdet_eq]

/-! ### Shortest Vector Problem (`main.tex:211-213`) -/

/-- Definition (Shortest Vector Problem, `main.tex:211-213`): `v` is an exact shortest nonzero
vector in a lattice `L`, reusing `Cslib.Crypto.SVP.IsSolution 1` from `CslibFrontier`. -/
abbrev IsSVPSolution {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (v : EuclideanSpace ℝ (Fin m)) : Prop :=
  Cslib.Crypto.SVP.IsSolution 1 L v

/-- Elementwise characterization of `IsSVPSolution` matching `main.tex:211-213`:
`v ∈ L \ {0}` and `‖v‖ ≤ ‖w‖` for every nonzero `w ∈ L`. -/
theorem isSVPSolution_iff {m : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    {v : EuclideanSpace ℝ (Fin m)} :
    IsSVPSolution L v ↔ v ∈ L ∧ v ≠ 0 ∧ ∀ w ∈ L, w ≠ 0 → ‖v‖ ≤ ‖w‖ := by
  constructor
  · intro hv
    refine ⟨hv.mem, hv.ne_zero, fun w hw hw0 => ?_⟩
    have h1 : ‖v‖ ≤ ZLattice.minimum L := by simpa using hv.norm_le
    exact h1.trans (ZLattice.minimum_le_norm hw hw0)
  · rintro ⟨hvL, hv0, hmin⟩
    have hL : L ≠ ⊥ := (Submodule.ne_bot_iff L).mpr ⟨v, hvL, hv0⟩
    refine ⟨hvL, hv0, ?_⟩
    rw [one_mul, ZLattice.le_minimum_iff hL]
    exact hmin

/-! ### LLL Basis Norm Bounds (`main.tex:217-222`) -/

private theorem norm_sq_eq_gramSchmidt_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (b : Fin n → E) (i : Fin n) :
    ‖b i‖ ^ 2 = ‖gramSchmidt ℝ b i‖ ^ 2 +
      ∑ j ∈ Finset.Iio i, (gramSchmidtCoeff ℝ b i j) ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 := by
  have hexp := gramSchmidt_add_sum_coeff (𝕜 := ℝ) b i
  rw [← real_inner_self_eq_norm_sq, hexp, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq]
  have hcross1 : inner ℝ (gramSchmidt ℝ b i)
      (∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j) = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j hj => by
      rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (ne_of_gt (Finset.mem_Iio.mp hj)), mul_zero]
  have hcross2 : inner ℝ (∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j)
      (gramSchmidt ℝ b i) = 0 := by
    rw [real_inner_comm, hcross1]
  have hsum : inner ℝ (∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j)
      (∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j) =
      ∑ j ∈ Finset.Iio i, (gramSchmidtCoeff ℝ b i j) ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
      ring
    · intro l _ hlj
      rw [inner_smul_left, inner_smul_right, conj_trivial, gramSchmidt_orthogonal ℝ b hlj.symm,
        mul_zero, mul_zero]
    · intro hnot; exact absurd hj hnot
  rw [hcross1, hcross2, hsum]
  ring

private theorem sum_range_two_pow_sub (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℝ) ^ (k - j) = (2 : ℝ) ^ (k + 1) - 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [ih, pow_succ, pow_succ]
    ring

/-- For a `3/4`-LLL-reduced family `b`, `‖b i‖² ≤ 2^i * ‖b*ᵢ‖²`. -/
theorem isReduced_norm_sq_le_two_pow_gramSchmidt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {b : Fin n → E} (hb : IsReduced (3 / 4) b) (i : Fin n) :
    ‖b i‖ ^ 2 ≤ (2 : ℝ) ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  rw [norm_sq_eq_gramSchmidt_sum b i]
  by_cases hi0 : (i : ℕ) = 0
  · have hIio : Finset.Iio i = ∅ := by
      ext j
      simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
      omega
    rw [hIio, Finset.sum_empty, hi0, pow_zero, one_mul, add_zero]
  · have hterm : ∀ j ∈ Finset.Iio i,
        (gramSchmidtCoeff ℝ b i j) ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 ≤
          (1 / 4 : ℝ) * (2 : ℝ) ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
      intro j hj
      have hji : j < i := Finset.mem_Iio.mp hj
      have hμ : (gramSchmidtCoeff ℝ b i j) ^ 2 ≤ 1 / 4 := by
        have habs := hb.sizeReduced i j hji
        nlinarith [sq_abs (gramSchmidtCoeff ℝ b i j), abs_nonneg (gramSchmidtCoeff ℝ b i j)]
      have hchain := hb.norm_sq_gramSchmidt_chain (by norm_num) j ((i : ℕ) - (j : ℕ))
        (by have := Fin.lt_def.mp hji; have := i.isLt; omega)
      have hidx : (⟨(j : ℕ) + ((i : ℕ) - (j : ℕ)),
          by have := Fin.lt_def.mp hji; have := i.isLt; omega⟩ : Fin n) = i := by
        ext; dsimp; have := Fin.lt_def.mp hji; omega
      rw [hidx, show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at hchain
      calc
        (gramSchmidtCoeff ℝ b i j) ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2
            ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖ ^ 2) :=
              mul_le_mul hμ hchain (sq_nonneg _) (by norm_num)
        _ = (1 / 4 : ℝ) * (2 : ℝ) ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖ ^ 2 := by ring
    have hsum_le : ∑ j ∈ Finset.Iio i,
        (gramSchmidtCoeff ℝ b i j) ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 ≤
        (1 / 4 : ℝ) * (∑ j ∈ Finset.range (i : ℕ), (2 : ℝ) ^ ((i : ℕ) - j)) *
          ‖gramSchmidt ℝ b i‖ ^ 2 := by
      calc
        ∑ j ∈ Finset.Iio i, (gramSchmidtCoeff ℝ b i j) ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2
            ≤ ∑ j ∈ Finset.Iio i,
                (1 / 4 : ℝ) * (2 : ℝ) ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖ ^ 2 :=
              Finset.sum_le_sum hterm
        _ = (1 / 4 : ℝ) * (∑ j ∈ Finset.Iio i, (2 : ℝ) ^ ((i : ℕ) - (j : ℕ))) *
              ‖gramSchmidt ℝ b i‖ ^ 2 := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = (1 / 4 : ℝ) * (∑ j ∈ Finset.range (i : ℕ), (2 : ℝ) ^ ((i : ℕ) - j)) *
              ‖gramSchmidt ℝ b i‖ ^ 2 := by
              congr 2
              refine Finset.sum_bij (fun j _ => (j : ℕ))
                (fun j hj => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hj)))
                (fun _ _ _ _ h => Fin.ext h)
                (fun j hj => ⟨⟨j, (Finset.mem_range.mp hj).trans i.isLt⟩,
                  Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Finset.mem_range.mp hj)), rfl⟩)
                (fun _ _ => rfl)
    rw [sum_range_two_pow_sub] at hsum_le
    have hcoeff : (1 : ℝ) + (1 / 4 : ℝ) * ((2 : ℝ) ^ ((i : ℕ) + 1) - 2) ≤ (2 : ℝ) ^ (i : ℕ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((i : ℕ) - 1) := one_le_pow₀ (by norm_num)
      have hpow1 : (2 : ℝ) ^ (i : ℕ) = 2 * (2 : ℝ) ^ ((i : ℕ) - 1) := by
        conv_lhs => rw [show (i : ℕ) = ((i : ℕ) - 1) + 1 by omega, pow_succ]
        ring
      have hpow2 : (2 : ℝ) ^ ((i : ℕ) + 1) = 4 * (2 : ℝ) ^ ((i : ℕ) - 1) := by
        rw [pow_succ, hpow1]; ring
      linarith
    calc
      ‖gramSchmidt ℝ b i‖ ^ 2 +
          ∑ j ∈ Finset.Iio i, (gramSchmidtCoeff ℝ b i j) ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2
          ≤ ‖gramSchmidt ℝ b i‖ ^ 2 +
              (1 / 4 : ℝ) * ((2 : ℝ) ^ ((i : ℕ) + 1) - 2) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
            gcongr
      _ = (1 + (1 / 4 : ℝ) * ((2 : ℝ) ^ ((i : ℕ) + 1) - 2)) * ‖gramSchmidt ℝ b i‖ ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ ^ 2 := by gcongr

/-- For a `3/4`-LLL-reduced family `b` and `i ≤ k`, `‖b i‖² ≤ 2^k * ‖b*_k‖²`. -/
theorem isReduced_norm_sq_le_two_pow_gramSchmidt_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {b : Fin n → E} (hb : IsReduced (3 / 4) b)
    {i k : Fin n} (hik : i ≤ k) :
    ‖b i‖ ^ 2 ≤ (2 : ℝ) ^ (k : ℕ) * ‖gramSchmidt ℝ b k‖ ^ 2 := by
  have h1 := isReduced_norm_sq_le_two_pow_gramSchmidt hb i
  have hchain := hb.norm_sq_gramSchmidt_chain (by norm_num) i ((k : ℕ) - (i : ℕ))
    (by have := Fin.le_def.mp hik; have := k.isLt; omega)
  have hidx : (⟨(i : ℕ) + ((k : ℕ) - (i : ℕ)),
      by have := Fin.le_def.mp hik; have := k.isLt; omega⟩ : Fin n) = k := by
    ext; dsimp; have := Fin.le_def.mp hik; omega
  rw [hidx, show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at hchain
  calc
    ‖b i‖ ^ 2 ≤ (2 : ℝ) ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ ^ 2 := h1
    _ ≤ (2 : ℝ) ^ (i : ℕ) * ((2 : ℝ) ^ ((k : ℕ) - (i : ℕ)) * ‖gramSchmidt ℝ b k‖ ^ 2) := by gcongr
    _ = (2 : ℝ) ^ (k : ℕ) * ‖gramSchmidt ℝ b k‖ ^ 2 := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (Fin.le_def.mp hik)]

private theorem isReduced_pow_norm_sq_le_det_div_prefix {m n : ℕ}
    {b : Fin n → EuclideanSpace ℝ (Fin m)} (hb : IsReduced (3 / 4) b)
    (hli : LinearIndependent ℝ b) (i : Fin n) :
    (‖b i‖ ^ 2) ^ (n - (i : ℕ)) * gramPrefixDet b (i : ℕ) ≤
      (2 : ℝ) ^ (n * (n - 1) / 2) * latticeDet b ^ 2 := by
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n => (i : ℕ) ≤ (k : ℕ)
  have hcard : S.card = n - (i : ℕ) := by
    have hbij : S.card = (Finset.Ico (i : ℕ) n).card := by
      refine Finset.card_bij (fun k _ => (k : ℕ))
        (fun k hk => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  have hprod_le : (‖b i‖ ^ 2) ^ (n - (i : ℕ)) ≤
      (∏ k ∈ S, (2 : ℝ) ^ (k : ℕ)) * (∏ k ∈ S, ‖gramSchmidt ℝ b k‖ ^ 2) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun k hk =>
      isReduced_norm_sq_le_two_pow_gramSchmidt_of_le hb
        (Fin.le_def.mpr (Finset.mem_filter.mp hk).2)
  have hsum_k : ∑ k ∈ S, (k : ℕ) ≤ n * (n - 1) / 2 := by
    calc
      ∑ k ∈ S, (k : ℕ) ≤ ∑ k : Fin n, (k : ℕ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ k ∈ Finset.range n, k := Fin.sum_univ_eq_sum_range id n
      _ = n * (n - 1) / 2 := Finset.sum_range_id n
  have hpow2 : (∏ k ∈ S, (2 : ℝ) ^ (k : ℕ)) ≤ (2 : ℝ) ^ (n * (n - 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (by norm_num) hsum_k
  have hsplit : (∏ k ∈ S, ‖gramSchmidt ℝ b k‖ ^ 2) * gramPrefixDet b (i : ℕ) =
      latticeDet b ^ 2 := by
    rw [latticeDet_eq_prod_norm_gramSchmidt, ← Finset.prod_pow, gramPrefixDet]
    have hdisj : Disjoint S (Finset.univ.filter fun k : Fin n => (k : ℕ) < (i : ℕ)) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2; omega
    have hunion : S ∪ Finset.univ.filter (fun k : Fin n => (k : ℕ) < (i : ℕ)) = Finset.univ := by
      ext k
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.prod_union hdisj, hunion]
  have hpref_pos : 0 ≤ gramPrefixDet b (i : ℕ) := (gramPrefixDet_pos hli _).le
  calc
    (‖b i‖ ^ 2) ^ (n - (i : ℕ)) * gramPrefixDet b (i : ℕ)
        ≤ (∏ k ∈ S, (2 : ℝ) ^ (k : ℕ)) * (∏ k ∈ S, ‖gramSchmidt ℝ b k‖ ^ 2) *
            gramPrefixDet b (i : ℕ) := by gcongr
    _ = (∏ k ∈ S, (2 : ℝ) ^ (k : ℕ)) * latticeDet b ^ 2 := by rw [mul_assoc, hsplit]
    _ ≤ (2 : ℝ) ^ (n * (n - 1) / 2) * latticeDet b ^ 2 := by gcongr

private theorem norm_le_of_pow_norm_sq_le {n : ℕ} {x D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D)
    {d : ℕ} (hd : 0 < d)
    (h : (x ^ 2) ^ d ≤ (2 : ℝ) ^ (n * (n - 1) / 2) * D ^ 2) :
    x ≤ (2 : ℝ) ^ (((n * (n - 1) : ℕ) : ℝ) / (4 * (d : ℝ))) * D ^ ((1 : ℝ) / (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2d : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have heven : 2 ∣ n * (n - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  have hdiv : ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_div heven (by norm_num), Nat.cast_ofNat]
  have hpow : x ^ (2 * d) ≤ (2 : ℝ) ^ (n * (n - 1) / 2) * D ^ 2 := by
    rwa [pow_mul]
  have hrpow := Real.rpow_le_rpow (pow_nonneg hx (2 * d)) hpow
    (by positivity : (0 : ℝ) ≤ (2 * (d : ℝ))⁻¹)
  have hlhs : (x ^ (2 * d)) ^ (2 * (d : ℝ))⁻¹ = x := by
    rw [← Real.rpow_natCast x (2 * d), ← Real.rpow_mul hx]
    have hmul : ((2 * d : ℕ) : ℝ) * (2 * (d : ℝ))⁻¹ = 1 := by
      push_cast; field_simp
    rw [hmul, Real.rpow_one]
  have hrhs : ((2 : ℝ) ^ (n * (n - 1) / 2) * D ^ 2) ^ (2 * (d : ℝ))⁻¹ =
      (2 : ℝ) ^ (((n * (n - 1) : ℕ) : ℝ) / (4 * (d : ℝ))) * D ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg D),
      ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast D 2, ← Real.rpow_mul hD, hdiv]
    congr 1
    · congr 1; field_simp; ring
    · congr 1; push_cast; field_simp
  rwa [hlhs, hrhs] at hrpow

/-- The `i = 0` (1-indexed `i = 1`) LLL norm bound holds for every real lattice basis `b`
without any integrality assumption. -/
theorem isReduced_norm_zero_le_det {m n : ℕ} (hn : 0 < n)
    {b : Fin n → EuclideanSpace ℝ (Fin m)} (hb : IsReduced (3 / 4) b)
    (hli : LinearIndependent ℝ b) :
    ‖b ⟨0, hn⟩‖ ≤ (2 : ℝ) ^ (((n * (n - 1) : ℕ) : ℝ) / (4 * (n : ℝ))) *
      latticeDet b ^ ((1 : ℝ) / (n : ℝ)) := by
  have h := isReduced_pow_norm_sq_le_det_div_prefix hb hli ⟨0, hn⟩
  have hpref : gramPrefixDet b 0 = 1 := by
    simp [gramPrefixDet]
  rw [hpref, mul_one, Nat.sub_zero] at h
  exact norm_le_of_pow_norm_sq_le (norm_nonneg _) (latticeDet_nonneg b) hn h

/-- Theorem (`\label{LLL}`, `main.tex:217-222`) for any `3/4`-LLL-reduced basis with integral
Gram matrix (in particular, any integer lattice): every basis vector `b i` (`0`-indexed `i : Fin n`,
corresponding to `1`-indexed `i + 1` with `n + 1 - (i + 1) = n - i`) satisfies
`‖b i‖ ≤ 2^(n(n-1)/(4(n - i))) * det(L)^(1/(n - i))`. -/
theorem isReduced_norm_le_det {m n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin m)}
    (hb : IsReduced (3 / 4) b) (hli : LinearIndependent ℝ b) (hint : HasIntegralGram b)
    (i : Fin n) :
    ‖b i‖ ≤ (2 : ℝ) ^ (((n * (n - 1) : ℕ) : ℝ) / (4 * ((n - (i : ℕ) : ℕ) : ℝ))) *
      latticeDet b ^ ((1 : ℝ) / ((n - (i : ℕ) : ℕ) : ℝ)) := by
  have h := isReduced_pow_norm_sq_le_det_div_prefix hb hli i
  have hpref : 1 ≤ gramPrefixDet b (i : ℕ) := one_le_gramPrefixDet hli hint i.isLt.le
  have hle : (‖b i‖ ^ 2) ^ (n - (i : ℕ)) ≤ (2 : ℝ) ^ (n * (n - 1) / 2) * latticeDet b ^ 2 := by
    calc
      (‖b i‖ ^ 2) ^ (n - (i : ℕ))
          ≤ (‖b i‖ ^ 2) ^ (n - (i : ℕ)) * gramPrefixDet b (i : ℕ) :=
            le_mul_of_one_le_right (pow_nonneg (sq_nonneg _) _) hpref
      _ ≤ (2 : ℝ) ^ (n * (n - 1) / 2) * latticeDet b ^ 2 := h
  exact norm_le_of_pow_norm_sq_le (norm_nonneg _) (latticeDet_nonneg b)
    (Nat.sub_pos_of_lt i.isLt) hle

/-- Theorem (`\label{LLL}`, `main.tex:217-222`): given any linearly independent integer basis
`B : Vector (Vector ℤ m) n`, `Cslib.Algorithms.LatticeReduction.lll B` computes a `3/4`-reduced
basis of the same lattice preserving its determinant and satisfying the May (2003) / Theorem
`\ref{LLL}` norm bound for every `i : Fin n`. -/
theorem lll_theorem {m n : ℕ} (B : Vector (Vector ℤ m) n)
    (hB : LinearIndependent ℝ (realRows B)) :
    let R := lll B
    Submodule.span ℤ (Set.range (rows R)) = Submodule.span ℤ (Set.range (rows B)) ∧
    IsReduced (3 / 4) (realRows R) ∧
    LinearIndependent ℝ (realRows R) ∧
    latticeDet (realRows R) = latticeDet (realRows B) ∧
    ∀ i : Fin n,
      ‖realRows R i‖ ≤
        (2 : ℝ) ^ (((n * (n - 1) : ℕ) : ℝ) / (4 * ((n - (i : ℕ) : ℕ) : ℝ))) *
          latticeDet (realRows B) ^ ((1 : ℝ) / ((n - (i : ℕ) : ℕ) : ℝ)) := by
  intro R
  have hspan : Submodule.span ℤ (Set.range (rows R)) = Submodule.span ℤ (Set.range (rows B)) :=
    span_lll B
  obtain ⟨hred, hli⟩ := isReduced_lll B hB
  have hspanR : latticeSpan (realRows R) = latticeSpan (realRows B) := by
    rw [latticeSpan, latticeSpan, span_realRows, span_realRows, hspan]
  have hdet : latticeDet (realRows R) = latticeDet (realRows B) :=
    latticeDet_eq_of_span_eq hB hspanR
  refine ⟨hspan, hred, hli, hdet, fun i => ?_⟩
  rw [← hdet]
  exact isReduced_norm_le_det hred hli (hasIntegralGram_realRows R) i

/-- Formalization Note counterexample for Theorem `\ref{LLL}` (`main.tex:217-222`): without an
integrality hypothesis on the lattice (such as `HasIntegralGram`), the `i ≥ 2` (0-indexed `i = 1`)
bound of Theorem `\ref{LLL}` fails on general real lattices in `ℝ²`. Specifically, the lattice
spanned by `(1/10, 0)` and `(0, 10)` has `det(L) = 1`, yet no linearly independent basis `w` of
`L` can satisfy `‖w i‖ ≤ 2^(2·1/(4(2-i))) * det(L)^(1/(2-i))` for both `i = 0, 1`. -/
theorem lll_bound_false_real_lattice :
    ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
      LinearIndependent ℝ v ∧
      latticeDet v = 1 ∧
      ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 2),
        LinearIndependent ℝ w →
        latticeSpan w = latticeSpan v →
        ¬ ∀ i : Fin 2,
          ‖w i‖ ≤ (2 : ℝ) ^ (((2 * (2 - 1) : ℕ) : ℝ) / (4 * ((2 - (i : ℕ) : ℕ) : ℝ))) *
            latticeDet v ^ ((1 : ℝ) / ((2 - (i : ℕ) : ℕ) : ℝ)) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then (1 / 10 : ℝ) else if i = 1 ∧ j = 1 then (10 : ℝ) else 0
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => WithLp.toLp 2 (B i)
  have hdetB : B.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [B, Matrix.of_apply, and_true, ↓reduceIte, zero_ne_one, and_false, one_ne_zero]
    norm_num
  have hdet : latticeDet v = 1 := by
    rw [latticeDet_eq_abs_det B, hdetB, abs_one]
  have hv_li : LinearIndependent ℝ v := by
    rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)]
    have hgram : Matrix.gram ℝ v = B * B.transpose := by
      ext i j
      simp [v, Matrix.gram_apply, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
    rw [hgram, Matrix.det_mul, Matrix.det_transpose, hdetB]
    norm_num
  refine ⟨v, hv_li, hdet, fun w hw_li hspan hbound => ?_⟩
  have hspan' : Submodule.span ℤ (Set.range w) = Submodule.span ℤ (Set.range v) := hspan
  have hsmall : ∀ i : Fin 2, ‖w i‖ < 10 := by
    intro i
    have hi := hbound i
    rw [hdet, Real.one_rpow, mul_one] at hi
    fin_cases i
    · have h2 : (2 : ℝ) ^ (((2 * (2 - 1) : ℕ) : ℝ) / (4 * ((2 - 0 : ℕ) : ℝ))) ≤ 2 := by
        have hexp : (((2 * (2 - 1) : ℕ) : ℝ) / (4 * ((2 - 0 : ℕ) : ℝ))) ≤ 1 := by norm_num
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans (by norm_num)
      linarith
    · have h2 : (2 : ℝ) ^ (((2 * (2 - 1) : ℕ) : ℝ) / (4 * ((2 - 1 : ℕ) : ℝ))) ≤ 2 := by
        have hexp : (((2 * (2 - 1) : ℕ) : ℝ) / (4 * ((2 - 1 : ℕ) : ℝ))) ≤ 1 := by norm_num
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans (by norm_num)
      linarith
  have hcoord1_zero : ∀ i : Fin 2, w i 1 = 0 := by
    intro i
    have hmem : w i ∈ Submodule.span ℤ (Set.range v) := hspan' ▸ Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    have h1 : w i 1 = (c 1 : ℝ) * 10 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hc.symm
      simpa [Fin.sum_univ_two, v, B] using this
    have habs : |(c 1 : ℝ) * 10| ≤ ‖w i‖ := by
      rw [← h1]
      exact PiLp.norm_apply_le (w i) 1
    have hc1_lt : |(c 1 : ℝ)| < 1 := by
      have h10 := hsmall i
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at habs
      linarith
    have hc1_int : c 1 = 0 := by
      have : |c 1| < 1 := by exact_mod_cast hc1_lt
      rw [abs_lt] at this
      omega
    rw [h1, hc1_int, Int.cast_zero, zero_mul]
  have hdep : w 1 0 • w 0 - w 0 0 • w 1 = 0 := by
    ext k
    fin_cases k
    · simp; ring
    · simp [hcoord1_zero 0, hcoord1_zero 1]
  have hlin := Fintype.linearIndependent_iff.mp hw_li
    (fun i : Fin 2 => match i with | ⟨0, _⟩ => w 1 0 | ⟨1, _⟩ => -w 0 0)
    (by
      rw [Fin.sum_univ_two]
      simpa [sub_eq_add_neg, neg_smul] using hdep)
  have hw00 : w 0 0 = 0 := by
    have := hlin 1
    simpa using this
  have hw0_zero : w 0 = 0 := by
    ext k
    fin_cases k
    · exact hw00
    · exact hcoord1_zero 0
  exact hw_li.ne_zero 0 hw0_zero

end Papers.arxiv_2304_08718
