module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Yumeng Zhang, Bruno Clerckx,
   "Channel Estimation for Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Group-Connected Architectures", arXiv:2307.06129 (v3), https://arxiv.org/abs/2307.06129v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06129.LeastSquaresMSE
public import Papers.arxiv_2307_06129.LowerBoundAndDecoupling
public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import PaperLib.LinearAlgebra.Matrix.Spark

import PaperLib.LinearAlgebra.Matrix.CirculantDFT

/-!
# Optimal BD-RIS Training Pattern Construction, DFT/Hadamard Instantiations, and Overhead Scaling

Formalization of Theorem 1 (`V5.tex:298-338`, equation `(13)`), its DFT and Hadamard matrix
instantiations, the inverse-free pseudoinverse simplification, Section III-C (`V5.tex:340-344`,
pilot overhead and MSE scaling), and joint intended-domain non-vacuity for `arXiv:2307.06129v3`
under standard Lean axioms (`sorry`-free).

## Main declarations

- `circShiftVec`: circular shift `\mathsf{circshift}(\mathbf{a}, s)` moving the final `s`
  entries to the first `s` positions (`V5.tex:109`).
- `theoremOneCol`, `theoremOnePattern`, `theorem_one_inner_pattern`: Theorem 1 construction of
  `\bar{\mathbf{\Phi}}` from two scaled unitary bases `\mathbf{Z}_1, \mathbf{Z}_2` and proof
  that `\bar{\mathbf{\Phi}}` solves `(12)`.
- `optimalTrainingDesign_of_groupFactor_and_bases`: combined optimality theorem showing
  `\widehat{\mathbf{\Phi}} = \mathbf{X} \otimes \bar{\mathbf{\Phi}}` solves `(9)` and `(6)`,
  simplifies `\widehat{\mathbf{\Phi}}^\dagger = \frac{1}{M} \widehat{\mathbf{\Phi}}^H`, and
  attains the minimum MSE `(N * \widehat{\sigma}^2 / P_\mathrm{u}) * \bar{M}`.
- `unnormDftMatrix`, `dftInnerPattern`, `dftTrainingDesign`,
  `isOptimalTrainingMatrix_dftTrainingDesign`, `complexOfIntMatrix`, `hadamardInnerPattern`,
  `hadamardTrainingDesign`, `isOptimalTrainingMatrix_hadamardTrainingDesign`: explicit DFT and
  Hadamard instantiations (`V5.tex:294, 336-337`).
- `minPilotOverhead`, `minLsMSE`, `minPilotOverhead_le_of_eq_total`,
  `minPilotOverhead_lt_of_eq_total`, `minLsMSE_mono_groupSize`: Section III-C scaling and
  monotonicity analysis (`V5.tex:340-344`), plus concrete intended-domain witness.

## Source correspondence

- `V5.tex`, Section III-B (`V5.tex:293-338`, Theorem 1) and
  Section III-C (`V5.tex:340-344`, Discussion).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_06129

open MeasureTheory
open scoped Matrix ComplexOrder Matrix.Norms.Frobenius

/-! ### Circular Vector Shift (`V5.tex:109`) -/

section CircShift

/-- Circular vector shift `\mathsf{circshift}(\mathbf{a}, s)` moving the final `s` entries of
`v : Fin L → ℂ` to the first `s` positions (`V5.tex:109`). -/
def circShiftVec {L : ℕ} (v : Fin L → ℂ) (s : ℕ) : Fin L → ℂ :=
  fun k ↦ v ⟨(k.val + (L - s % L)) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩

theorem circShiftVec_def {L : ℕ} (v : Fin L → ℂ) (s : ℕ) :
    circShiftVec v s =
      fun k ↦ v ⟨(k.val + (L - s % L)) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩ := by
  rfl

@[simp]
theorem circShiftVec_apply {L : ℕ} (v : Fin L → ℂ) (s : ℕ) (k : Fin L) :
    circShiftVec v s k =
      v ⟨(k.val + (L - s % L)) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩ := by
  rfl

@[simp]
theorem circShiftVec_zero {L : ℕ} (v : Fin L → ℂ) : circShiftVec v 0 = v := by
  ext k
  have hk : (k.val + L) % L = k.val := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  simp [circShiftVec_apply, hk]

/-- For `s < L` and `k < s`, `circShiftVec v s k` reads from the final `s` entries at `k + L - s`.
-/
theorem circShiftVec_apply_lt {L : ℕ} (v : Fin L → ℂ) {s : ℕ} (hs : s < L)
    {k : Fin L} (hk : (k : ℕ) < s) :
    circShiftVec v s k = v ⟨(k : ℕ) + L - s, by omega⟩ := by
  have hmod : s % L = s := Nat.mod_eq_of_lt hs
  have hidx : (k.val + (L - s % L)) % L = (k : ℕ) + L - s := by
    rw [hmod, Nat.mod_eq_of_lt (show k.val + (L - s) < L by omega)]
    omega
  simp only [circShiftVec_apply]
  congr 1
  exact Fin.ext hidx

/-- For `s < L` and `s ≤ k`, `circShiftVec v s k` reads from `k - s`. -/
theorem circShiftVec_apply_ge {L : ℕ} (v : Fin L → ℂ) {s : ℕ} (hs : s < L)
    {k : Fin L} (hk : s ≤ (k : ℕ)) :
    circShiftVec v s k = v ⟨(k : ℕ) - s, by omega⟩ := by
  have hmod : s % L = s := Nat.mod_eq_of_lt hs
  have hidx : (k.val + (L - s % L)) % L = (k : ℕ) - s := by
    rw [hmod, show k.val + (L - s) = ((k : ℕ) - s) + L by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (show (k : ℕ) - s < L by omega)
  simp only [circShiftVec_apply]
  congr 1
  exact Fin.ext hidx

/-- Block-coordinate evaluation of `circShiftVec (vecFin Z₁) (n * Mbar)` at `finProdFinEquiv (i, r)`
yields `Z₁ r (i - n)` (`V5.tex:308`). -/
theorem circShiftVec_vecFin_finProdFinEquiv {Mbar : ℕ}
    (Z₁ : Matrix (Fin Mbar) (Fin Mbar) ℂ) (n i r : Fin Mbar) :
    circShiftVec (vecFin Z₁) ((n : ℕ) * Mbar) (finProdFinEquiv (i, r)) = Z₁ r (i - n) := by
  have hM : 0 < Mbar := Nat.zero_lt_of_lt i.2
  have hs : (n : ℕ) * Mbar < Mbar * Mbar := Nat.mul_lt_mul_of_pos_right n.2 hM
  have hmod : ((n : ℕ) * Mbar) % (Mbar * Mbar) = (n : ℕ) * Mbar := Nat.mod_eq_of_lt hs
  have hsub_val : ((i - n : Fin Mbar) : ℕ) = (Mbar - (n : ℕ) + (i : ℕ)) % Mbar :=
    congrArg Fin.val (Fin.sub_def i n)
  have hidx :
      ((finProdFinEquiv (i, r)).val +
        (Mbar * Mbar - ((n : ℕ) * Mbar) % (Mbar * Mbar))) % (Mbar * Mbar) =
      (finProdFinEquiv (i - n, r)).val := by
    rw [hmod]
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, hsub_val]
    by_cases hni : (n : ℕ) ≤ (i : ℕ)
    · have hsub1 : (Mbar - (n : ℕ) + (i : ℕ)) % Mbar = (i : ℕ) - (n : ℕ) := by
        rw [show Mbar - (n : ℕ) + (i : ℕ) = ((i : ℕ) - (n : ℕ)) + Mbar by omega,
          Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (show (i : ℕ) - (n : ℕ) < Mbar by omega)
      have h1 : (n : ℕ) * Mbar ≤ Mbar * (i : ℕ) := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left Mbar hni
      have h2 : (n : ℕ) * Mbar ≤ Mbar * Mbar := hs.le
      have h3 : Mbar * ((i : ℕ) - (n : ℕ)) = Mbar * (i : ℕ) - (n : ℕ) * Mbar := by
        rw [Nat.mul_sub, Nat.mul_comm (n : ℕ) Mbar]
      have h4 : (r : ℕ) + Mbar * ((i : ℕ) - (n : ℕ)) < Mbar * Mbar := by
        have : ((i : ℕ) - (n : ℕ) + 1) * Mbar ≤ Mbar * Mbar :=
          Nat.mul_le_mul_right Mbar (by omega)
        nlinarith [r.2]
      have hsum1 : (r : ℕ) + Mbar * (i : ℕ) + (Mbar * Mbar - (n : ℕ) * Mbar) =
          ((r : ℕ) + Mbar * ((i : ℕ) - (n : ℕ))) + Mbar * Mbar := by
        rw [h3]
        omega
      rw [hsub1, hsum1, Nat.add_mod_right, Nat.mod_eq_of_lt h4]
    · have hsub2 : (Mbar - (n : ℕ) + (i : ℕ)) % Mbar = (i : ℕ) + (Mbar - (n : ℕ)) := by
        rw [Nat.add_comm]
        exact Nat.mod_eq_of_lt (show (i : ℕ) + (Mbar - (n : ℕ)) < Mbar by omega)
      have h5 : (n : ℕ) * Mbar ≤ Mbar * Mbar := hs.le
      have h6 : Mbar * ((i : ℕ) + (Mbar - (n : ℕ))) =
          Mbar * (i : ℕ) + (Mbar * Mbar - (n : ℕ) * Mbar) := by
        rw [Nat.mul_add, Nat.mul_sub, Nat.mul_comm (n : ℕ) Mbar]
      have h7 : (r : ℕ) + Mbar * ((i : ℕ) + (Mbar - (n : ℕ))) < Mbar * Mbar := by
        have : ((i : ℕ) + (Mbar - (n : ℕ)) + 1) * Mbar ≤ Mbar * Mbar :=
          Nat.mul_le_mul_right Mbar (by omega)
        nlinarith [r.2]
      have hsum2 : (r : ℕ) + Mbar * (i : ℕ) + (Mbar * Mbar - (n : ℕ) * Mbar) =
          (r : ℕ) + Mbar * ((i : ℕ) + (Mbar - (n : ℕ))) := by
        rw [h6]
        omega
      rw [hsub2, hsum2, Nat.mod_eq_of_lt h7]
  rw [circShiftVec_apply, show (⟨((finProdFinEquiv (i, r)).val +
      (Mbar * Mbar - ((n : ℕ) * Mbar) % (Mbar * Mbar))) % (Mbar * Mbar),
      Nat.mod_lt _ (Nat.zero_lt_of_lt (finProdFinEquiv (i, r)).2)⟩ : Fin (Mbar * Mbar)) =
    finProdFinEquiv (i - n, r) from Fin.ext hidx, vecFin_finProdFinEquiv]

end CircShift

/-! ### Theorem 1: Intra-Group Pattern Construction and Proof (`V5.tex:298-334`) -/

section TheoremOne

/-- Column `\bar{\bm{\phi}}_{m, n}` of the intra-group pattern `\bar{\mathbf{\Phi}}` in
equation `(13)` (`V5.tex:302`):
`\bar{\bm{\phi}}_{m,n} = \mathsf{circshift}(\mathsf{vec}(\mathbf{Z}_1), (n-1)\bar{M}) \odot
([\mathbf{Z}_2]_{:,m} \otimes \mathbf{1}_{\bar{M}})`. -/
def theoremOneCol {Mbar : ℕ} (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ) (m n : Fin Mbar) :
    Fin (Mbar * Mbar) → ℂ :=
  fun p ↦ circShiftVec (vecFin Z₁) ((n : ℕ) * Mbar) p * Z₂ (finProdFinEquiv.symm p).1 m

theorem theoremOneCol_def {Mbar : ℕ} (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ) (m n : Fin Mbar) :
    theoremOneCol Z₁ Z₂ m n =
      fun p ↦ circShiftVec (vecFin Z₁) ((n : ℕ) * Mbar) p * Z₂ (finProdFinEquiv.symm p).1 m := by
  rfl

@[simp]
theorem theoremOneCol_apply {Mbar : ℕ} (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (m n : Fin Mbar) (p : Fin (Mbar * Mbar)) :
    theoremOneCol Z₁ Z₂ m n p =
      circShiftVec (vecFin Z₁) ((n : ℕ) * Mbar) p * Z₂ (finProdFinEquiv.symm p).1 m := by
  rfl

/-- Block-coordinate formula (`V5.tex:308`): `\bar{\bm{\phi}}_{m,n,i} = [\mathbf{Z}_2]_{i,m}
[\mathbf{Z}_1]_{:, \mathsf{mod}(i - n, \bar{M}) + 1}`. -/
theorem theoremOneCol_finProdFinEquiv {Mbar : ℕ} (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (m n i r : Fin Mbar) :
    theoremOneCol Z₁ Z₂ m n (finProdFinEquiv (i, r)) = Z₂ i m * Z₁ r (i - n) := by
  rw [theoremOneCol_apply, circShiftVec_vecFin_finProdFinEquiv, Equiv.symm_apply_apply, mul_comm]

/-- Intra-group training pattern `\bar{\mathbf{\Phi}} \in \mathbb{C}^{\bar{M}^2 \times
\bar{M}^2}` from Theorem 1 (`V5.tex:299`), whose `(m, n)`-th column is `theoremOneCol Z₁ Z₂ m n`.
-/
def theoremOnePattern {Mbar : ℕ} (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ :=
  Matrix.of fun p q ↦
    theoremOneCol Z₁ Z₂ (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 p

theorem theoremOnePattern_def {Mbar : ℕ} (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    theoremOnePattern Z₁ Z₂ = Matrix.of fun p q ↦
      theoremOneCol Z₁ Z₂ (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 p := by
  rfl

@[simp]
theorem theoremOnePattern_apply_finProdFinEquiv {Mbar : ℕ}
    (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ) (i r m n : Fin Mbar) :
    theoremOnePattern Z₁ Z₂ (finProdFinEquiv (i, r)) (finProdFinEquiv (m, n)) =
      Z₂ i m * Z₁ r (i - n) := by
  rw [theoremOnePattern_def, Matrix.of_apply, Equiv.symm_apply_apply,
    theoremOneCol_finProdFinEquiv]

@[simp]
theorem unvecFin_theoremOnePattern_col {Mbar : ℕ}
    (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ) (m n : Fin Mbar) :
    unvecFin (fun p ↦ theoremOnePattern Z₁ Z₂ p (finProdFinEquiv (m, n))) =
      Matrix.of fun r i ↦ Z₂ i m * Z₁ r (i - n) := by
  ext r i
  rw [unvecFin_apply, theoremOnePattern_apply_finProdFinEquiv, Matrix.of_apply]

/-- **Theorem 1** (`V5.tex:298-333`): if `\mathbf{Z}_1^H \mathbf{Z}_1 = \alpha_1
\mathbf{I}_{\bar{M}}`, `\mathbf{Z}_2^H \mathbf{Z}_2 = \alpha_2 \mathbf{I}_{\bar{M}}`, every
entry of `\mathbf{Z}_2` has modulus `\sqrt{\alpha_2 / \bar{M}}`, and `\alpha_1 \alpha_2 =
\bar{M}`, then `theoremOnePattern Z₁ Z₂` solves `(12)` (`IsInnerPattern`). -/
theorem theorem_one_inner_pattern {Mbar : ℕ} [NeZero Mbar]
    {Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ} {α₁ α₂ : ℝ}
    (hZ₁ : Z₁ᴴ * Z₁ = (α₁ : ℂ) • 1)
    (hZ₂ : Z₂ᴴ * Z₂ = (α₂ : ℂ) • 1)
    (hmod : ∀ i m : Fin Mbar, ‖Z₂ i m‖ = Real.sqrt (α₂ / (Mbar : ℝ)))
    (hα : α₁ * α₂ = (Mbar : ℝ)) :
    IsInnerPattern (theoremOnePattern Z₁ Z₂) := by
  have hM0 : (Mbar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mbar)
  have hMpos : (0 : ℝ) < (Mbar : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Mbar))
  have hα₂_nonneg : 0 ≤ α₂ := by
    have h00 := congrArg Complex.re (congrFun (congrFun hZ₂ 0) 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, Complex.ofReal_re, Complex.re_sum, RCLike.star_def] at h00
    rw [← h00]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hZ₁_orth : ∀ c₁ c₂ : Fin Mbar,
      ∑ r : Fin Mbar, star (Z₁ r c₁) * Z₁ r c₂ = if c₁ = c₂ then (α₁ : ℂ) else 0 :=
    fun c₁ c₂ ↦ by
      have h := congrFun (congrFun hZ₁ c₁) c₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply]
        using h
  have hZ₂_orth : ∀ m₁ m₂ : Fin Mbar,
      ∑ i : Fin Mbar, star (Z₂ i m₁) * Z₂ i m₂ = if m₁ = m₂ then (α₂ : ℂ) else 0 :=
    fun m₁ m₂ ↦ by
      have h := congrFun (congrFun hZ₂ m₁) m₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply]
        using h
  rw [isInnerPattern_iff]
  refine ⟨?_, ?_⟩
  · have hMbar0 : (Mbar : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mbar)
    rw [mul_conjTranspose_eq_smul_one_iff_conjTranspose_mul hMbar0]
    ext q₁ q₂
    obtain ⟨⟨m₁, n₁⟩, rfl⟩ := finProdFinEquiv.surjective q₁
    obtain ⟨⟨m₂, n₂⟩, rfl⟩ := finProdFinEquiv.surjective q₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, theoremOnePattern_apply_finProdFinEquiv,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, finProdFinEquiv.injective.eq_iff,
      Prod.mk.injEq]
    have hinner :
        ∑ i : Fin Mbar, ∑ r : Fin Mbar,
          star (Z₂ i m₁ * Z₁ r (i - n₁)) * (Z₂ i m₂ * Z₁ r (i - n₂)) =
        ∑ i : Fin Mbar,
          (star (Z₂ i m₁) * Z₂ i m₂) * (if i - n₁ = i - n₂ then (α₁ : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        ∑ r : Fin Mbar, star (Z₂ i m₁ * Z₁ r (i - n₁)) * (Z₂ i m₂ * Z₁ r (i - n₂))
          = (star (Z₂ i m₁) * Z₂ i m₂) * ∑ r : Fin Mbar, star (Z₁ r (i - n₁)) * Z₁ r (i - n₂) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [star_mul']
              ring
        _ = (star (Z₂ i m₁) * Z₂ i m₂) * if i - n₁ = i - n₂ then (α₁ : ℂ) else 0 := by
              rw [hZ₁_orth]
    rw [hinner]
    by_cases hn : n₁ = n₂
    · subst hn
      simp only [↓reduceIte, ← Finset.sum_mul, hZ₂_orth]
      by_cases hm : m₁ = m₂
      · subst hm
        simp only [↓reduceIte, and_self, ← Complex.ofReal_mul, mul_comm α₂ α₁, hα,
          Complex.ofReal_natCast, mul_one]
      · simp [hm]
    · have hsub_ne : ∀ i : Fin Mbar, i - n₁ ≠ i - n₂ := fun i h ↦
        hn (sub_right_injective h)
      simp [hn, hsub_ne]
  · intro q
    obtain ⟨⟨m, n⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [unvecFin_theoremOnePattern_col]
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc
      ∑ r : Fin Mbar, (Matrix.of fun r' i' ↦ Z₂ i' m * Z₁ r' (i' - n))ᴴ i₁ r *
          (Matrix.of fun r' i' ↦ Z₂ i' m * Z₁ r' (i' - n)) r i₂
        = (star (Z₂ i₁ m) * Z₂ i₂ m) * ∑ r : Fin Mbar, star (Z₁ r (i₁ - n)) * Z₁ r (i₂ - n) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
            ring
      _ = (star (Z₂ i₁ m) * Z₂ i₂ m) * if i₁ - n = i₂ - n then (α₁ : ℂ) else 0 := by
            rw [hZ₁_orth]
      _ = if i₁ = i₂ then 1 else 0 := by
            by_cases hi : i₁ = i₂
            · subst hi
              have hnorm2 : star (Z₂ i₁ m) * Z₂ i₁ m = ((α₂ / (Mbar : ℝ) : ℝ) : ℂ) := by
                rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                  hmod i₁ m, Real.sq_sqrt (div_nonneg hα₂_nonneg hMpos.le)]
              simp only [↓reduceIte, hnorm2, ← Complex.ofReal_mul]
              have hval : α₂ / (Mbar : ℝ) * α₁ = 1 := by
                rw [div_mul_eq_mul_div, mul_comm α₂ α₁, hα, div_self hM0]
              rw [hval, Complex.ofReal_one]
            · have hsub_ne : i₁ - n ≠ i₂ - n := fun h ↦ hi (sub_left_injective h)
              simp [hi, hsub_ne]

/-- Combined end-to-end optimality theorem (`V5.tex:336-337`): combining an inter-group factor
`\mathbf{X}` solving `(11)` with Theorem 1 bases `\mathbf{Z}_1, \mathbf{Z}_2` produces a
training matrix `\widehat{\mathbf{\Phi}} = \mathbf{X} \otimes \bar{\mathbf{\Phi}}` that solves
`(9)` and `(6)`, simplifies `\widehat{\mathbf{\Phi}}^\dagger =
\frac{1}{M}\widehat{\mathbf{\Phi}}^H`, and attains the global minimum MSE
`\frac{N \widehat{\sigma}^2}{P_\mathrm{u}} \bar{M}`. -/
theorem optimalTrainingDesign_of_groupFactor_and_bases {N G Mbar : ℕ} [NeZero G] [NeZero Mbar]
    {P_u σSq : ℝ} (hP : 0 < P_u) (hσ : 0 ≤ σSq)
    {X : Matrix (Fin G) (Fin G) ℂ} (hX : IsGroupFactor X)
    {Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ} {α₁ α₂ : ℝ}
    (hZ₁ : Z₁ᴴ * Z₁ = (α₁ : ℂ) • 1)
    (hZ₂ : Z₂ᴴ * Z₂ = (α₂ : ℂ) • 1)
    (hmod : ∀ i m : Fin Mbar, ‖Z₂ i m‖ = Real.sqrt (α₂ / (Mbar : ℝ)))
    (hα : α₁ * α₂ = (Mbar : ℝ)) :
    let Φhat := kroneckerTrainingDesign X (theoremOnePattern Z₁ Z₂)
    IsOptimalTrainingMatrix Φhat ∧
      IsTrainingFeasible Φhat ∧
      Φhat.pinv = (((G * Mbar : ℕ) : ℂ)⁻¹) • Φhatᴴ ∧
      lsMSE N G Mbar P_u σSq Φhat = (N : ℝ) * σSq / P_u * (Mbar : ℝ) ∧
      ∀ Φhat' : Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ,
        IsTrainingFeasible Φhat' →
          lsMSE N G Mbar P_u σSq Φhat ≤ lsMSE N G Mbar P_u σSq Φhat' := by
  dsimp only
  set Φhat := kroneckerTrainingDesign X (theoremOnePattern Z₁ Z₂)
  have hInner : IsInnerPattern (theoremOnePattern Z₁ Z₂) :=
    theorem_one_inner_pattern hZ₁ hZ₂ hmod hα
  have hOpt : IsOptimalTrainingMatrix Φhat := lemma_two_kronecker_decoupling hX hInner
  obtain ⟨hGram, hCols⟩ := (isOptimalTrainingMatrix_iff Φhat).mp hOpt
  have hEq := lemma_one_equality_achieved hGram
  have hFeas : IsTrainingFeasible Φhat :=
    (isTrainingFeasible_iff Φhat).mpr ⟨hCols, hEq.1⟩
  have hMne : (((G * Mbar : ℕ) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne G) (NeZero.ne Mbar))
  have hinv : (Φhat * Φhatᴴ)⁻¹ = (((G * Mbar : ℕ) : ℂ)⁻¹) • 1 := by
    rw [hGram]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, mul_inv_cancel₀ hMne, one_smul]
  have hpinv : Φhat.pinv = (((G * Mbar : ℕ) : ℂ)⁻¹) • Φhatᴴ := by
    rw [pinv_eq_conjTranspose_mul_inv_of_fullRowRank hEq.1, hinv, Matrix.mul_smul, Matrix.mul_one]
  have hmse : lsMSE N G Mbar P_u σSq Φhat = (N : ℝ) * σSq / P_u * (Mbar : ℝ) := by
    rw [lsMSE_def, hEq.2.2]
  refine ⟨hOpt, hFeas, hpinv, hmse, fun Φhat' hFeas' ↦ ?_⟩
  obtain ⟨hCols', hRank'⟩ := (isTrainingFeasible_iff Φhat').mp hFeas'
  rw [hmse, lsMSE_def]
  have hlb := lemma_one_trace_inv_lower_bound hCols' hRank'
  have hpref : 0 ≤ (N : ℝ) * σSq / P_u :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N) hσ) hP.le
  exact mul_le_mul_of_nonneg_left hlb hpref

end TheoremOne

/-! ### DFT and Hadamard Instantiations (`V5.tex:294, 336-337`) -/

section ConcreteInstantiations

/-- Unnormalized `N × N` DFT matrix `\mathbf{F}_N = \sqrt{N} \cdot \mathrm{dftMatrix}(N)` with
entries `\exp(-2\pi i \cdot j \cdot k / N)` (`V5.tex:294, 336`). -/
def unnormDftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (Real.sqrt N : ℂ) • Matrix.dftMatrix N

theorem unnormDftMatrix_def (N : ℕ) :
    unnormDftMatrix N = (Real.sqrt N : ℂ) • Matrix.dftMatrix N := by
  rfl

@[simp]
theorem unnormDftMatrix_apply (N : ℕ) (i j : Fin N) :
    unnormDftMatrix N i j =
      Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (N : ℂ)) := by
  have hN0 : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))))
  rw [unnormDftMatrix_def, Matrix.smul_apply, Matrix.dftMatrix_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]

/-- Every entry of `unnormDftMatrix N` has unit modulus. -/
theorem norm_unnormDftMatrix_apply (N : ℕ) (i j : Fin N) :
    ‖unnormDftMatrix N i j‖ = 1 := by
  rw [unnormDftMatrix_apply,
    show -2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (N : ℂ) =
      ((-2 * Real.pi * (i : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Every entry of the normalized DFT matrix `Matrix.dftMatrix N` has modulus `1 / \sqrt{N}`. -/
theorem norm_dftMatrix_apply (N : ℕ) (i j : Fin N) :
    ‖Matrix.dftMatrix N i j‖ = Real.sqrt (1 / (N : ℝ)) := by
  rw [Matrix.dftMatrix_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg N),
    show -2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (N : ℂ) =
      ((-2 * Real.pi * (i : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, one_div, Real.sqrt_inv]

/-- `unnormDftMatrix N` satisfies `(unnormDftMatrix N)ᴴ * unnormDftMatrix N = N • 1`. -/
theorem unnormDftMatrix_conjTranspose_mul (N : ℕ) [NeZero N] :
    (unnormDftMatrix N)ᴴ * unnormDftMatrix N = (N : ℂ) • 1 := by
  rw [unnormDftMatrix_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.dftMatrix_conjTranspose_mul_self, RCLike.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]

/-- `unnormDftMatrix N` satisfies `unnormDftMatrix N * (unnormDftMatrix N)ᴴ = N • 1`. -/
theorem unnormDftMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    unnormDftMatrix N * (unnormDftMatrix N)ᴴ = (N : ℂ) • 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact (mul_conjTranspose_eq_smul_one_iff_conjTranspose_mul hN0).mpr
    (unnormDftMatrix_conjTranspose_mul N)

/-- For `G ≥ 1`, `unnormDftMatrix G` solves `(11)` (`IsGroupFactor`). -/
theorem isGroupFactor_unnormDftMatrix (G : ℕ) [NeZero G] :
    IsGroupFactor (unnormDftMatrix G) :=
  (isGroupFactor_iff (unnormDftMatrix G)).mpr
    ⟨unnormDftMatrix_mul_conjTranspose G, norm_unnormDftMatrix_apply G⟩

/-- Theorem 1 DFT intra-group pattern `\bar{\mathbf{\Phi}}_{\mathrm{DFT}}` built from
`\mathbf{Z}_1 = \mathbf{F}_{\bar{M}}` and `\mathbf{Z}_2 = \frac{1}{\sqrt{\bar{M}}}
\mathbf{F}_{\bar{M}}` (`V5.tex:336`). -/
def dftInnerPattern (Mbar : ℕ) :
    Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ :=
  theoremOnePattern (unnormDftMatrix Mbar) (Matrix.dftMatrix Mbar)

/-- For `\bar{M} ≥ 1`, `dftInnerPattern Mbar` solves `(12)` (`IsInnerPattern`). -/
theorem isInnerPattern_dftInnerPattern (Mbar : ℕ) [NeZero Mbar] :
    IsInnerPattern (dftInnerPattern Mbar) :=
  theorem_one_inner_pattern
    (unnormDftMatrix_conjTranspose_mul Mbar)
    (by simpa using Matrix.dftMatrix_conjTranspose_mul_self Mbar)
    (norm_dftMatrix_apply Mbar)
    (mul_one (Mbar : ℝ))

/-- Complete DFT-based optimal training matrix
`\widehat{\mathbf{\Phi}}_{\mathrm{DFT}} = \mathbf{F}_G \otimes
\bar{\mathbf{\Phi}}_{\mathrm{DFT}}` (`V5.tex:336`). -/
def dftTrainingDesign (G Mbar : ℕ) :
    Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ :=
  kroneckerTrainingDesign (unnormDftMatrix G) (dftInnerPattern Mbar)

/-- For `G, \bar{M} ≥ 1`, `dftTrainingDesign G Mbar` solves `(9)` (`IsOptimalTrainingMatrix`). -/
theorem isOptimalTrainingMatrix_dftTrainingDesign (G Mbar : ℕ) [NeZero G] [NeZero Mbar] :
    IsOptimalTrainingMatrix (dftTrainingDesign G Mbar) :=
  lemma_two_kronecker_decoupling (isGroupFactor_unnormDftMatrix G)
    (isInnerPattern_dftInnerPattern Mbar)

/-- For `G, \bar{M} ≥ 1`, `dftTrainingDesign G Mbar` achieves the minimum LS MSE
`\frac{N \widehat{\sigma}^2}{P_\mathrm{u}} \bar{M}` (`V5.tex:337`). -/
theorem lsMSE_dftTrainingDesign (N G Mbar : ℕ) [NeZero G] [NeZero Mbar] (P_u σSq : ℝ) :
    lsMSE N G Mbar P_u σSq (dftTrainingDesign G Mbar) =
      (N : ℝ) * σSq / P_u * (Mbar : ℝ) := by
  rw [lsMSE_def, isOptimalTrainingMatrix_attains_lower_bound
    (isOptimalTrainingMatrix_dftTrainingDesign G Mbar)]

/-- Embed an integer matrix `H : Matrix (Fin N) (Fin N) ℤ` into `Matrix (Fin N) (Fin N) ℂ`. -/
def complexOfIntMatrix {N : ℕ} (H : Matrix (Fin N) (Fin N) ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  H.map Int.cast

@[simp]
theorem complexOfIntMatrix_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℤ) (i j : Fin N) :
    complexOfIntMatrix H i j = (H i j : ℂ) := by
  rfl

/-- Every entry of `complexOfIntMatrix H` for an integer Hadamard matrix `H` has unit modulus. -/
theorem norm_complexOfIntMatrix_of_isHadamard {N : ℕ} {H : Matrix (Fin N) (Fin N) ℤ}
    (hH : H.IsHadamard) (i j : Fin N) :
    ‖complexOfIntMatrix H i j‖ = 1 := by
  rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h <;>
    simp [complexOfIntMatrix_apply, h]

/-- An integer Hadamard matrix `H` embeds as a complex matrix satisfying `A * Aᴴ = N • 1`. -/
theorem complexOfIntMatrix_mul_conjTranspose_of_isHadamard {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℤ} (hH : H.IsHadamard) :
    complexOfIntMatrix H * (complexOfIntMatrix H)ᴴ = (N : ℂ) • 1 := by
  ext i j
  have h := congrArg (Int.cast : ℤ → ℂ) (congrFun (congrFun hH.mul_conjTranspose i) j)
  simpa [complexOfIntMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply] using h

/-- An integer Hadamard matrix `H` embeds as a complex matrix satisfying `Aᴴ * A = N • 1`. -/
theorem complexOfIntMatrix_conjTranspose_mul_of_isHadamard {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℤ} (hH : H.IsHadamard) :
    (complexOfIntMatrix H)ᴴ * complexOfIntMatrix H = (N : ℂ) • 1 := by
  ext i j
  have h := congrArg (Int.cast : ℤ → ℂ) (congrFun (congrFun hH.conjTranspose_mul i) j)
  simpa [complexOfIntMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply] using h

/-- An integer Hadamard matrix `H` of order `G` embeds into `IsGroupFactor` (`(11)`). -/
theorem isGroupFactor_complexOfIntMatrix {G : ℕ} {H : Matrix (Fin G) (Fin G) ℤ}
    (hH : H.IsHadamard) :
    IsGroupFactor (complexOfIntMatrix H) :=
  (isGroupFactor_iff (complexOfIntMatrix H)).mpr
    ⟨complexOfIntMatrix_mul_conjTranspose_of_isHadamard hH,
      norm_complexOfIntMatrix_of_isHadamard hH⟩

/-- Theorem 1 Hadamard intra-group pattern `\bar{\mathbf{\Phi}}_{\mathrm{Had}}` built from
`\mathbf{Z}_1 = \mathbf{D}_{\bar{M}}` and `\mathbf{Z}_2 = \frac{1}{\sqrt{\bar{M}}}
\mathbf{D}_{\bar{M}}` (`V5.tex:336`). -/
def hadamardInnerPattern {Mbar : ℕ} (H : Matrix (Fin Mbar) (Fin Mbar) ℤ) :
    Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ :=
  theoremOnePattern (complexOfIntMatrix H) (((Real.sqrt Mbar : ℂ)⁻¹) • complexOfIntMatrix H)

/-- For `\bar{M} ≥ 1` and an integer Hadamard matrix `H`, `hadamardInnerPattern H` solves `(12)`
(`IsInnerPattern`). -/
theorem isInnerPattern_hadamardInnerPattern {Mbar : ℕ} [NeZero Mbar]
    {H : Matrix (Fin Mbar) (Fin Mbar) ℤ} (hH : H.IsHadamard) :
    IsInnerPattern (hadamardInnerPattern H) := by
  have hMpos : (0 : ℝ) < (Mbar : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Mbar))
  have hM0 : (Mbar : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mbar)
  have hsqrt_inv :
      (((Real.sqrt Mbar : ℂ)⁻¹) * ((Real.sqrt Mbar : ℂ)⁻¹)) * (Mbar : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hMpos.le, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ hM0]
  have hZ₂ :
      (((Real.sqrt Mbar : ℂ)⁻¹) • complexOfIntMatrix H)ᴴ *
        (((Real.sqrt Mbar : ℂ)⁻¹) • complexOfIntMatrix H) = (1 : ℂ) • 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      complexOfIntMatrix_conjTranspose_mul_of_isHadamard hH, smul_smul, RCLike.star_def,
      map_inv₀, Complex.conj_ofReal, hsqrt_inv]
  have hmod : ∀ i m : Fin Mbar,
      ‖(((Real.sqrt Mbar : ℂ)⁻¹) • complexOfIntMatrix H) i m‖ =
        Real.sqrt (1 / (Mbar : ℝ)) := fun i m ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg Mbar),
      norm_complexOfIntMatrix_of_isHadamard hH i m, mul_one, one_div, Real.sqrt_inv]
  exact theorem_one_inner_pattern
    (complexOfIntMatrix_conjTranspose_mul_of_isHadamard hH)
    hZ₂ hmod (mul_one (Mbar : ℝ))

/-- Complete Hadamard-based optimal training matrix
`\widehat{\mathbf{\Phi}}_{\mathrm{Had}} = \mathbf{D}_G \otimes
\bar{\mathbf{\Phi}}_{\mathrm{Had}}` (`V5.tex:336`). -/
def hadamardTrainingDesign {G Mbar : ℕ}
    (H_G : Matrix (Fin G) (Fin G) ℤ) (H_M : Matrix (Fin Mbar) (Fin Mbar) ℤ) :
    Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ :=
  kroneckerTrainingDesign (complexOfIntMatrix H_G) (hadamardInnerPattern H_M)

/-- For `\bar{M} ≥ 1` and integer Hadamard matrices `H_G, H_M`, `hadamardTrainingDesign H_G H_M`
solves `(9)` (`IsOptimalTrainingMatrix`). -/
theorem isOptimalTrainingMatrix_hadamardTrainingDesign {G Mbar : ℕ} [NeZero Mbar]
    {H_G : Matrix (Fin G) (Fin G) ℤ} {H_M : Matrix (Fin Mbar) (Fin Mbar) ℤ}
    (hG : H_G.IsHadamard) (hM : H_M.IsHadamard) :
    IsOptimalTrainingMatrix (hadamardTrainingDesign H_G H_M) :=
  lemma_two_kronecker_decoupling (isGroupFactor_complexOfIntMatrix hG)
    (isInnerPattern_hadamardInnerPattern hM)

end ConcreteInstantiations

/-! ### Section III-C Overhead / MSE Scaling (`V5.tex:340-344`) and Non-Vacuity Witness -/

section OverheadScalingAndWitness

/-- Minimum pilot training overhead `T^\mathrm{min} = G \bar{M}^2` (`V5.tex:211, 343`). -/
def minPilotOverhead (G Mbar : ℕ) : ℕ :=
  G * Mbar ^ 2

theorem minPilotOverhead_def (G Mbar : ℕ) : minPilotOverhead G Mbar = G * Mbar ^ 2 := by
  rfl

/-- Minimum achievable LS channel estimation MSE
`\mathrm{e}_{\widehat{\mathbf{Q}}}^\mathrm{min} = \frac{N \widehat{\sigma}^2}{P_\mathrm{u}}
\bar{M}` (`V5.tex:337, 343`). -/
def minLsMSE (N Mbar : ℕ) (P_u σSq : ℝ) : ℝ :=
  (N : ℝ) * σSq / P_u * (Mbar : ℝ)

theorem minLsMSE_def (N Mbar : ℕ) (P_u σSq : ℝ) :
    minLsMSE N Mbar P_u σSq = (N : ℝ) * σSq / P_u * (Mbar : ℝ) := by
  rfl

/-- `minPilotOverhead` scales linearly with the number of groups `G` (`V5.tex:343`). -/
theorem minPilotOverhead_mul_groups (k G Mbar : ℕ) :
    minPilotOverhead (k * G) Mbar = k * minPilotOverhead G Mbar := by
  simp only [minPilotOverhead_def]
  ring

/-- `minPilotOverhead` scales quadratically with the group size `\bar{M}` (`V5.tex:343`). -/
theorem minPilotOverhead_mul_groupSize (G k Mbar : ℕ) :
    minPilotOverhead G (k * Mbar) = k ^ 2 * minPilotOverhead G Mbar := by
  simp only [minPilotOverhead_def]
  ring

/-- At fixed total BD-RIS antenna count `M = G_1 \bar{M}_1 = G_2 \bar{M}_2`, a smaller group
size `\bar{M}_1 \le \bar{M}_2` yields smaller minimum pilot overhead `T^\mathrm{min}`
(`V5.tex:343`). -/
theorem minPilotOverhead_le_of_eq_total {G₁ Mbar₁ G₂ Mbar₂ : ℕ}
    (hM : G₁ * Mbar₁ = G₂ * Mbar₂) (hle : Mbar₁ ≤ Mbar₂) :
    minPilotOverhead G₁ Mbar₁ ≤ minPilotOverhead G₂ Mbar₂ := by
  calc
    minPilotOverhead G₁ Mbar₁ = (G₁ * Mbar₁) * Mbar₁ := by
      simp only [minPilotOverhead_def]
      ring
    _ = (G₂ * Mbar₂) * Mbar₁ := by rw [hM]
    _ ≤ (G₂ * Mbar₂) * Mbar₂ := Nat.mul_le_mul_left _ hle
    _ = minPilotOverhead G₂ Mbar₂ := by
      simp only [minPilotOverhead_def]
      ring

/-- Strict overhead monotonicity at fixed positive total BD-RIS antenna count (`V5.tex:343`). -/
theorem minPilotOverhead_lt_of_eq_total {G₁ Mbar₁ G₂ Mbar₂ : ℕ}
    (hpos : 0 < G₁ * Mbar₁) (hM : G₁ * Mbar₁ = G₂ * Mbar₂) (hlt : Mbar₁ < Mbar₂) :
    minPilotOverhead G₁ Mbar₁ < minPilotOverhead G₂ Mbar₂ := by
  calc
    minPilotOverhead G₁ Mbar₁ = (G₁ * Mbar₁) * Mbar₁ := by
      simp only [minPilotOverhead_def]
      ring
    _ < (G₁ * Mbar₁) * Mbar₂ := Nat.mul_lt_mul_of_pos_left hlt hpos
    _ = (G₂ * Mbar₂) * Mbar₂ := by rw [hM]
    _ = minPilotOverhead G₂ Mbar₂ := by
      simp only [minPilotOverhead_def]
      ring

/-- Minimum LS MSE increases monotonically with group size `\bar{M}` (`V5.tex:343, 368`). -/
theorem minLsMSE_mono_groupSize {N Mbar₁ Mbar₂ : ℕ} {P_u σSq : ℝ}
    (hP : 0 < P_u) (hσ : 0 ≤ σSq) (hle : Mbar₁ ≤ Mbar₂) :
    minLsMSE N Mbar₁ P_u σSq ≤ minLsMSE N Mbar₂ P_u σSq := by
  simp only [minLsMSE_def]
  have hpref : 0 ≤ (N : ℝ) * σSq / P_u :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N) hσ) hP.le
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hpref

/-- Minimum LS MSE decreases monotonically as user transmit power `P_\mathrm{u}` increases
(`V5.tex:369`). -/
theorem minLsMSE_anti_power {N Mbar : ℕ} {P₁ P₂ σSq : ℝ}
    (hP₁ : 0 < P₁) (hle : P₁ ≤ P₂) (hσ : 0 ≤ σSq) :
    minLsMSE N Mbar P₂ σSq ≤ minLsMSE N Mbar P₁ σSq := by
  simp only [minLsMSE_def]
  have hnum : 0 ≤ (N : ℝ) * σSq := mul_nonneg (Nat.cast_nonneg N) hσ
  have hdiv : (N : ℝ) * σSq / P₂ ≤ (N : ℝ) * σSq / P₁ :=
    div_le_div_of_nonneg_left hnum hP₁ hle
  exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg Mbar)

/-- **Joint intended-domain non-vacuity witness** (`N = 4` BS antennas, `G = 2` groups of
`\bar{M} = 2` BD-RIS elements, `M = 4` total RIS elements, `T = 8` pilot slots): for any
`P_\mathrm{u} > 0`, `\widehat{\sigma}^2 \ge 0`, and cascaded channel `\mathbf{Q}`, the Hadamard
training design `\widehat{\mathbf{\Phi}} = \mathbf{D}_2 \otimes \bar{\mathbf{\Phi}}(\mathbf{D}_2,
\frac{1}{\sqrt{2}}\mathbf{D}_2)` is jointly feasible `(6b)`–`(6c)`, optimal `(9)`, avoids matrix
inversion via `\widehat{\mathbf{\Phi}}^\dagger = \frac{1}{4}\widehat{\mathbf{\Phi}}^H`, and
achieves the exact expected squared Frobenius error `\frac{4\widehat{\sigma}^2}{P_\mathrm{u}}
\cdot 2` under `uplinkNoiseMeasure`. -/
theorem exists_optimal_groupConnected_bdRis_design_witness {P_u σSq : ℝ}
    (hP : 0 < P_u) (hσ : 0 ≤ σSq) (Q : Matrix (Fin 4) (Fin (2 * (2 * 2))) ℂ) :
    ∃ Φhat : Matrix (Fin (2 * (2 * 2))) (Fin (2 * (2 * 2))) ℂ,
      IsTrainingFeasible Φhat ∧
      IsOptimalTrainingMatrix Φhat ∧
      Φhat.pinv = ((4 : ℂ)⁻¹) • Φhatᴴ ∧
      (∫ ω : Fin (2 * (2 * 2)) → Fin 4 → ℂ,
          ‖lsChannelEstimate P_u (uplinkReceivedMatrix P_u Q Φhat ω) Φhat - Q‖ ^ 2
          ∂uplinkNoiseMeasure 4 (2 * (2 * 2)) σSq) =
        minLsMSE 4 2 P_u σSq := by
  set Φhat := hadamardTrainingDesign Matrix.hadamardTwo Matrix.hadamardTwo
  have hOpt : IsOptimalTrainingMatrix Φhat :=
    isOptimalTrainingMatrix_hadamardTrainingDesign
      Matrix.isHadamard_hadamardTwo Matrix.isHadamard_hadamardTwo
  obtain ⟨hGram, hCols⟩ := (isOptimalTrainingMatrix_iff Φhat).mp hOpt
  have hEq := lemma_one_equality_achieved hGram
  have hFeas : IsTrainingFeasible Φhat :=
    (isTrainingFeasible_iff Φhat).mpr ⟨hCols, hEq.1⟩
  have hinv : (Φhat * Φhatᴴ)⁻¹ = ((4 : ℂ)⁻¹) • 1 := by
    rw [hGram]
    refine Matrix.inv_eq_right_inv ?_
    norm_num [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hpinv : Φhat.pinv = ((4 : ℂ)⁻¹) • Φhatᴴ := by
    rw [pinv_eq_conjTranspose_mul_inv_of_fullRowRank hEq.1, hinv, Matrix.mul_smul, Matrix.mul_one]
  have hexp :
      (∫ ω : Fin (2 * (2 * 2)) → Fin 4 → ℂ,
          ‖lsChannelEstimate P_u (uplinkReceivedMatrix P_u Q Φhat ω) Φhat - Q‖ ^ 2
          ∂uplinkNoiseMeasure 4 (2 * (2 * 2)) σSq) =
        minLsMSE 4 2 P_u σSq := by
    rw [expected_lsEstimationErrorSq hP hσ Q hEq.1, hEq.2.2, minLsMSE_def]
  exact ⟨Φhat, hFeas, hOpt, hpinv, hexp⟩

end OverheadScalingAndWitness

end Papers.arxiv_2307_06129
