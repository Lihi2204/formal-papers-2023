module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Agin, "Constructing Displacement
   Vectors", arXiv:2308.03049, https://arxiv.org/abs/2308.03049, DOI:
   https://doi.org/10.2140/cnt.2024.13.239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import PaperLib.NumberTheory.DiophantineApproximation.DisplacementVectors.DirichletSpectrum

/-!
# Homogeneous Lattice Dynamics, Mahler Exhaustion, and Trajectory Escape

This module develops the homogeneous dynamics on unimodular lattice spaces
$\mathrm{SL}(d + 1, \mathbb{R}) / \mathrm{SL}(d + 1, \mathbb{Z})$ connecting best-approximation
long displacement vectors $\beta_n(v)$ to diagonal-flow cusp excursions:

1. **Product max seminorms, first successive minima, and Mahler compact sets**
   (`prodMaxSeminorm`, `latticeFirstMin`, `mahlerCompactSet`): lifting an arbitrary definite
   seminorm `N` on `Fin d → ℝ` to the max seminorm `prodMaxSeminorm N` on `Fin (d + 1) → ℝ`,
   defining the generalized first minimum `latticeFirstMin L M`, proving existence of nonzero
   minimizers, positivity, continuity, compactness of `mahlerCompactSet n M ε` for `ε > 0`, and
   exhaustion of the lattice space.
2. **Diagonal flows, shear matrices, and lattice embeddings** (`diagFlow`, `shearMatrix`,
   `unimodularLatticeOfVec`): the unimodular diagonal flow `diagFlow d t`, upper-unitriangular
   shear matrices `shearMatrix v`, the map `v ↦ unimodularLatticeOfVec v` with exact integer-shift
   fiber equivalence, and preservation of continuum cardinality
   (`cardinal_image_unimodularLatticeOfVec`).
3. **Trajectory-minimum calculation and escape thresholds (under standard Lean axioms)**
   (`switchTime`,
   `eventually_latticeFirstMin_diagFlow_switchTime`, `latticeFirstMin_diagFlow_le_of_mem_Icc`,
   `escapeMin_isLeast_of_tendsto_longDisplacement`, `not_isLeast_escape_zero`,
   `isGLB_escape_zero_of_tendsto_zero`): identifying the switch-time values of `latticeFirstMin`
   with `N (β_n(v)) ^ (d / (d + 1))` completely from `TauCeti.IsBestApproxSeq`, establishing the
   `IsLeast` escape threshold for `r > 0`, and proving both failure of `IsLeast` and validity of
   `IsGLB` at `r = 0`.
4. **Concrete witnesses**: compactness and membership/non-membership witnesses for
   `mahlerCompactSet 3` and the genuine `r = 0` trajectory escape witness at `v = ![0, √2]`.

## Main declarations

- `prodMaxSeminorm`, `prodMaxSeminorm_def`, `prodMaxSeminorm_apply`,
  `isDefinite_prodMaxSeminorm`.
- `latticeFirstMin`, `latticeFirstMin_def`, `latticeFirstMin_mk`,
  `latticeFirstMin_mk_eq_sInf_int`, `latticeFirstMin_nonneg`, `latticeFirstMin_le_of_mem`,
  `latticeFirstMin_mk_le_of_ne_zero`, `exists_norm_eq_latticeFirstMin`, `latticeFirstMin_pos`,
  `continuous_latticeFirstMin`.
- `mahlerCompactSet`, `mahlerCompactSet_def`, `mem_mahlerCompactSet_iff`,
  `isCompact_mahlerCompactSet`, `iUnion_pos_mahlerCompactSet_eq_univ`.
- `diagFlow`, `diagFlow_def`, `diagFlow_apply`, `diagFlow_det`, `diagFlow_zero`, `diagFlow_add`,
  `diagFlow_mulVec_castSucc`, `diagFlow_mulVec_last`.
- `shearMatrix`, `shearMatrix_def`, `shearMatrix_mulVec_castSucc`, `shearMatrix_mulVec_last`,
  `shearMatrix_zero`, `shearMatrix_add`, `shearMatrix_inv`, `shearMatrix_inv_mul_shearMatrix`.
- `unimodularLatticeOfVec`, `unimodularLatticeOfVec_def`, `unimodularLatticeOfVec_eq_iff`,
  `cardinal_image_unimodularLatticeOfVec`.
- `switchTime`, `switchTime_def`, `strictMono_switchTime`, `tendsto_switchTime_atTop`,
  `eventually_latticeFirstMin_diagFlow_switchTime`, `latticeFirstMin_diagFlow_le_of_mem_Icc`,
  `escapeMin_isLeast_of_tendsto_longDisplacement`, `not_isLeast_escape_zero`,
  `isGLB_escape_zero_of_tendsto_zero`.
- `mahlerCompactSet_finThree_witness`, `escape_zero_witness_finTwo_sqrtTwo`.

## Source correspondence

- `main.tex`, lines 241–295: $\lVert \cdot \rVert^*$
  (`prodMaxSeminorm`), $\lambda_1(L, \lVert \cdot \rVert^*)$ (`latticeFirstMin`),
  $\mathbb{K}_\varepsilon^{\lVert \cdot \rVert^*}$ (`mahlerCompactSet`), $g_t$ (`diagFlow`),
  $l_{\vec{v}}$ (`shearMatrix`), $L_{\vec{v}}$ (`unimodularLatticeOfVec`), Corollary 3
  (`escapeMin_isLeast_of_tendsto_longDisplacement`, `cardinal_image_unimodularLatticeOfVec`),
  and Remark 4 (dimension-$d$ exponent $\frac{d}{d + 1}$).

-/

@[expose] public section

open Filter Matrix Set Topology
open scoped Cardinal MatrixGroups

namespace Papers.arxiv_2308_03049

/-! ### Section 1: Product Max Seminorms, First Minima, and Mahler Compact Sets -/

section MahlerFirstMin

/-- Given a seminorm `N` on `Fin d → ℝ`, `prodMaxSeminorm N` is the product max seminorm on
`Fin (d + 1) → ℝ` given by `w ↦ max (N (fun i ↦ w i.castSucc)) |w (Fin.last d)|`. -/
noncomputable def prodMaxSeminorm {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    Seminorm ℝ (Fin (d + 1) → ℝ) :=
  (N.comp
    ({ toFun := fun w (i : Fin d) ↦ w i.castSucc
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ))) ⊔
  ((normSeminorm ℝ ℝ).comp
    ({ toFun := fun w ↦ w (Fin.last d)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ))

/-- Definitional unfolding of `prodMaxSeminorm`. -/
theorem prodMaxSeminorm_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    prodMaxSeminorm N =
      (N.comp
        ({ toFun := fun w (i : Fin d) ↦ w i.castSucc
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ))) ⊔
      ((normSeminorm ℝ ℝ).comp
        ({ toFun := fun w ↦ w (Fin.last d)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ)) := rfl

/-- Evaluation formula for `prodMaxSeminorm`. -/
@[simp, grind =]
theorem prodMaxSeminorm_apply {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (w : Fin (d + 1) → ℝ) :
    prodMaxSeminorm N w = max (N (fun i : Fin d ↦ w i.castSucc)) |w (Fin.last d)| := by
  simp [prodMaxSeminorm]

/-- If `N` is definite on `Fin d → ℝ`, then `prodMaxSeminorm N` is definite on
`Fin (d + 1) → ℝ`. -/
theorem isDefinite_prodMaxSeminorm {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} (hN : N.IsDefinite) :
    (prodMaxSeminorm N).IsDefinite := by
  intro w hw
  rw [prodMaxSeminorm_apply] at hw
  have hinit : N (fun i : Fin d ↦ w i.castSucc) = 0 :=
    le_antisymm ((le_max_left _ _).trans_eq hw) (apply_nonneg N _)
  have hlast : |w (Fin.last d)| = 0 :=
    le_antisymm ((le_max_right _ _).trans_eq hw) (abs_nonneg _)
  have hw_init : (fun i : Fin d ↦ w i.castSucc) = 0 := hN _ hinit
  have hw_last : w (Fin.last d) = 0 := abs_eq_zero.mp hlast
  ext k
  exact Fin.lastCases hw_last (fun i ↦ congr_fun hw_init i) k

private lemma exists_pos_le_le_euclidean {n : ℕ} {M : Seminorm ℝ (Fin n → ℝ)}
    (hM : M.IsDefinite) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n),
      c * ‖u‖ ≤ M u.ofLp ∧ M u.ofLp ≤ C * ‖u‖ := by
  let Meuc : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
    M.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  have hMeuc : Meuc.IsDefinite := fun u hu ↦
    WithLp.ofLp_injective 2 (hM u.ofLp hu)
  simpa [Meuc] using Seminorm.exists_pos_le_le
    (Seminorm.isDefinite_normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) hMeuc

private lemma continuous_seminorm {n : ℕ} (M : Seminorm ℝ (Fin n → ℝ)) : Continuous M := by
  let C : ℝ := ∑ i : Fin n, M (Pi.single i (1 : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg M _
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]
  have htri (a b : Fin n → ℝ) : M a - M b ≤ M (a - b) := by
    have h := map_add_le_add M (a - b) b
    rw [sub_add_cancel] at h
    linarith
  have habs : |M x - M y| ≤ M (x - y) :=
    abs_sub_le_iff.mpr ⟨htri x y, by rw [map_sub_rev M x y]; exact htri y x⟩
  refine habs.trans ?_
  have hsub : x - y = ∑ i : Fin n, (x - y) i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc M (x - y) = M (∑ i : Fin n, (x - y) i • Pi.single i (1 : ℝ)) := by conv_lhs => rw [hsub]
    _ ≤ ∑ i : Fin n, M ((x - y) i • Pi.single i (1 : ℝ)) :=
        Finset.le_sum_of_subadditive M (map_zero M).le (map_add_le_add M) _ _
    _ = ∑ i : Fin n, |(x - y) i| * M (Pi.single i (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, ‖x - y‖ * M (Pi.single i (1 : ℝ)) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm (x - y) i) (apply_nonneg M _)
    _ = C * ‖x - y‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma sl_coe_mul_inv {n : ℕ} (g : SL(n, ℝ)) : g.1 * g⁻¹.1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma sl_coe_inv_mul {n : ℕ} (g : SL(n, ℝ)) : g⁻¹.1 * g.1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma sl_mulVec_int_ne_zero {n : ℕ} (g : SL(n, ℝ)) {z : Fin n → ℤ} (hz : z ≠ 0) :
    WithLp.toLp 2 (g.1.mulVec (fun k ↦ (z k : ℝ))) ≠ 0 := fun h0 ↦ by
  have hinv := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ g⁻¹.1.mulVec u.ofLp) h0
  simp only [Matrix.mulVec_mulVec, sl_coe_inv_mul, Matrix.one_mulVec, WithLp.ofLp_zero,
    Matrix.mulVec_zero] at hinv
  exact hz (funext fun k ↦ Int.cast_injective (α := ℝ) (by simpa using congr_fun hinv k))

/-- **First successive minimum** $\lambda_1(L, M) = \inf_{u \in L \setminus \{0\}} M(u)$ of a
unimodular lattice $L \in \mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$ with respect
to a seminorm `M` on `Fin n → ℝ`. -/
noncomputable def latticeFirstMin {n : ℕ}
    (L : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n)
    (M : Seminorm ℝ (Fin n → ℝ)) : ℝ :=
  sInf ((fun u : EuclideanSpace ℝ (Fin n) ↦ M u.ofLp) ''
    {u ∈ (Dynamics.unimodularLatticeOfCoset L : Set (EuclideanSpace ℝ (Fin n))) | u ≠ 0})

/-- Definitional unfolding of `latticeFirstMin`. -/
theorem latticeFirstMin_def {n : ℕ}
    (L : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n)
    (M : Seminorm ℝ (Fin n → ℝ)) :
    latticeFirstMin L M =
      sInf ((fun u : EuclideanSpace ℝ (Fin n) ↦ M u.ofLp) ''
        {u ∈ (Dynamics.unimodularLatticeOfCoset L :
          Set (EuclideanSpace ℝ (Fin n))) | u ≠ 0}) := rfl

/-- Evaluation of `latticeFirstMin` on a coset representative `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem latticeFirstMin_mk {n : ℕ} (g : SL(n, ℝ)) (M : Seminorm ℝ (Fin n → ℝ)) :
    latticeFirstMin (QuotientGroup.mk g) M =
      sInf ((fun u : EuclideanSpace ℝ (Fin n) ↦ M u.ofLp) ''
        {u ∈ (Dynamics.unimodularLatticeOfMatrix g :
          Set (EuclideanSpace ℝ (Fin n))) | u ≠ 0}) := by
  rw [latticeFirstMin_def, Dynamics.unimodularLatticeOfCoset_mk]

/-- `latticeFirstMin (QuotientGroup.mk g) M` as an infimum over nonzero integer vectors
`z : Fin n → ℤ`. -/
theorem latticeFirstMin_mk_eq_sInf_int {n : ℕ} (g : SL(n, ℝ)) (M : Seminorm ℝ (Fin n → ℝ)) :
    latticeFirstMin (QuotientGroup.mk g) M =
      sInf ((fun z : Fin n → ℤ ↦ M (g.1.mulVec (fun i ↦ (z i : ℝ)))) ''
        {z : Fin n → ℤ | z ≠ 0}) := by
  rw [latticeFirstMin_mk]
  congr 1
  ext r
  constructor
  · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
    obtain ⟨z, rfl⟩ := Dynamics.mem_unimodularLatticeOfMatrix_iff.mp hu
    have hz0 : z ≠ 0 := by
      rintro rfl
      apply hu0
      ext i
      simp [Matrix.mulVec]
    exact ⟨z, hz0, rfl⟩
  · rintro ⟨z, hz0, rfl⟩
    exact ⟨WithLp.toLp 2 (g.1.mulVec (fun i ↦ (z i : ℝ))),
      ⟨Dynamics.mem_unimodularLatticeOfMatrix_iff.mpr ⟨z, rfl⟩,
        sl_mulVec_int_ne_zero g hz0⟩, rfl⟩

/-- `latticeFirstMin L M` is always nonnegative. -/
theorem latticeFirstMin_nonneg {n : ℕ}
    (L : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n)
    (M : Seminorm ℝ (Fin n → ℝ)) : 0 ≤ latticeFirstMin L M :=
  Real.sInf_nonneg fun _ ⟨u, _, hu⟩ ↦ hu ▸ apply_nonneg M u.ofLp

/-- Every nonzero vector in the lattice `L` bounds `latticeFirstMin L M` from above. -/
theorem latticeFirstMin_le_of_mem {n : ℕ}
    {L : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n} {M : Seminorm ℝ (Fin n → ℝ)}
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Dynamics.unimodularLatticeOfCoset L) (hu0 : u ≠ 0) :
    latticeFirstMin L M ≤ M u.ofLp :=
  csInf_le ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ apply_nonneg M w.ofLp⟩ ⟨u, ⟨hu, hu0⟩, rfl⟩

/-- Every nonzero integer vector `z : Fin n → ℤ` bounds `latticeFirstMin (QuotientGroup.mk g) M`
from above. -/
theorem latticeFirstMin_mk_le_of_ne_zero {n : ℕ} (g : SL(n, ℝ)) (M : Seminorm ℝ (Fin n → ℝ))
    {z : Fin n → ℤ} (hz : z ≠ 0) :
    latticeFirstMin (QuotientGroup.mk g) M ≤ M (g.1.mulVec (fun i ↦ (z i : ℝ))) :=
  latticeFirstMin_le_of_mem
    (by rw [Dynamics.unimodularLatticeOfCoset_mk]
        exact Dynamics.mem_unimodularLatticeOfMatrix_iff.mpr ⟨z, rfl⟩)
    (sl_mulVec_int_ne_zero g hz)

/-- For `n ≥ 1` and a definite seminorm `M`, `latticeFirstMin L M` is attained at some nonzero
lattice vector in `L`. -/
theorem exists_norm_eq_latticeFirstMin {n : ℕ} [NeZero n]
    (L : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n) {M : Seminorm ℝ (Fin n → ℝ)}
    (hM : M.IsDefinite) :
    ∃ u ∈ Dynamics.unimodularLatticeOfCoset L, u ≠ 0 ∧ M u.ofLp = latticeFirstMin L M := by
  induction L using QuotientGroup.induction_on with | H g =>
  rw [Dynamics.unimodularLatticeOfCoset_mk, latticeFirstMin_mk]
  obtain ⟨c, _, hc, _, hle⟩ := exists_pos_le_le_euclidean hM
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let z₁ : Fin n → ℤ := Pi.single i₀ 1
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by simpa [z₁] using congr_fun h0 i₀
  let R : ℝ := M (g.1.mulVec (fun k ↦ (z₁ k : ℝ)))
  let Cmat : ℝ := ⨆ i : Fin n, ∑ j : Fin n, |g⁻¹.1 i j|
  let B : ℤ := ⌈Cmat * (R / c)⌉ + 1
  let box : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-B) B).filter (· ≠ 0)
  have hB_ge1 : (1 : ℤ) ≤ B := by
    have hnn : 0 ≤ Cmat * (R / c) := by
      refine mul_nonneg ?_ (div_nonneg (apply_nonneg M _) hc.le)
      exact Real.iSup_nonneg fun i ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith [Int.ceil_nonneg hnn]
  have hz₁_mem : z₁ ∈ box := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, hz₁_ne⟩
    by_cases hi : i = i₀
    · subst hi; simp only [z₁, Pi.single_eq_same]; omega
    · simp only [z₁, Pi.single_eq_of_ne hi]; omega
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := Finset.exists_min_image box
    (fun z ↦ M (g.1.mulVec (fun k ↦ (z k : ℝ)))) ⟨z₁, hz₁_mem⟩
  have hz₀_ne : z₀ ≠ 0 := (Finset.mem_filter.mp hz₀_mem).2
  let u₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (g.1.mulVec (fun k ↦ (z₀ k : ℝ)))
  refine ⟨u₀, Dynamics.mem_unimodularLatticeOfMatrix_iff.mpr ⟨z₀, rfl⟩,
    sl_mulVec_int_ne_zero g hz₀_ne, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨R, WithLp.toLp 2 (g.1.mulVec (fun k ↦ (z₁ k : ℝ))),
      ⟨Dynamics.mem_unimodularLatticeOfMatrix_iff.mpr ⟨z₁, rfl⟩,
        sl_mulVec_int_ne_zero g hz₁_ne⟩, rfl⟩ ?_
    rintro _ ⟨w, ⟨hw_mem, hw_ne⟩, rfl⟩
    obtain ⟨z, rfl⟩ := Dynamics.mem_unimodularLatticeOfMatrix_iff.mp hw_mem
    have hz_ne : z ≠ 0 := by rintro rfl; apply hw_ne; ext i; simp [Matrix.mulVec]
    by_cases hw_le : M (g.1.mulVec (fun k ↦ (z k : ℝ))) ≤ R
    · have hw_box : z ∈ box := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, hz_ne⟩
        have hnorm : ‖WithLp.toLp 2 (g.1.mulVec (fun k ↦ (z k : ℝ)))‖ ≤ R / c :=
          (le_div_iff₀' hc).mpr ((hle _).1.trans hw_le)
        have hzi : (z i : ℝ) =
            (g⁻¹.1.mulVec (WithLp.toLp 2 (g.1.mulVec (fun k ↦ (z k : ℝ)))).ofLp) i := by
          rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, sl_coe_inv_mul, Matrix.one_mulVec]
        have hcoord : |(z i : ℝ)| ≤ Cmat * (R / c) := by
          rw [hzi, Matrix.mulVec, dotProduct]
          calc |∑ j : Fin n, g⁻¹.1 i j * (g.1.mulVec (fun k ↦ (z k : ℝ))) j|
              ≤ ∑ j : Fin n, |g⁻¹.1 i j * (g.1.mulVec (fun k ↦ (z k : ℝ))) j| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin n, |g⁻¹.1 i j| * (R / c) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  ((PiLp.norm_apply_le (WithLp.toLp 2 (g.1.mulVec (fun k ↦ (z k : ℝ)))) j).trans
                    hnorm) (abs_nonneg _)
            _ = (∑ j : Fin n, |g⁻¹.1 i j|) * (R / c) := (Finset.sum_mul _ _ _).symm
            _ ≤ Cmat * (R / c) := by
                refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (apply_nonneg M _) hc.le)
                exact le_ciSup
                  (Set.Finite.bddAbove (Set.finite_range fun k : Fin n ↦ ∑ j : Fin n, |g⁻¹.1 k j|))
                  i
        have hceil : Cmat * (R / c) < (B : ℝ) := by
          dsimp [B]; push_cast; linarith [Int.le_ceil (Cmat * (R / c))]
        have hlt_B : |(z i : ℝ)| < (B : ℝ) := hcoord.trans_lt hceil
        rw [abs_lt] at hlt_B
        exact ⟨by exact_mod_cast hlt_B.1.le, by exact_mod_cast hlt_B.2.le⟩
      exact hz₀_min z hw_box
    · exact (hz₀_min z₁ hz₁_mem).trans (le_of_not_ge hw_le)
  · exact csInf_le ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ apply_nonneg M w.ofLp⟩
      ⟨u₀, ⟨Dynamics.mem_unimodularLatticeOfMatrix_iff.mpr ⟨z₀, rfl⟩,
        sl_mulVec_int_ne_zero g hz₀_ne⟩, rfl⟩

/-- For `n ≥ 1` and a definite seminorm `M`, `latticeFirstMin L M` is strictly positive. -/
theorem latticeFirstMin_pos {n : ℕ} [NeZero n]
    (L : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n) {M : Seminorm ℝ (Fin n → ℝ)}
    (hM : M.IsDefinite) : 0 < latticeFirstMin L M := by
  obtain ⟨u, _, hu0, hu_eq⟩ := exists_norm_eq_latticeFirstMin L hM
  rw [← hu_eq]
  exact hM.pos_of_ne_zero fun h0 ↦ hu0 (WithLp.ofLp_injective 2 h0)

private lemma latticeFirstMin_zero_eq_zero (L : SL(0, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 0)
    (M : Seminorm ℝ (Fin 0 → ℝ)) : latticeFirstMin L M = 0 := by
  induction L using QuotientGroup.induction_on with | H g =>
  rw [latticeFirstMin_mk,
    show {u ∈ (Dynamics.unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin 0))) |
      u ≠ 0} = ∅ from eq_empty_iff_forall_notMem.mpr fun u hu ↦ hu.2 (Subsingleton.elim u 0)]
  simp

private lemma norm_mulVec_sub_self_le_pi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) :
    ‖A.mulVec w - w‖ ≤ (∑ i : Fin n, ∑ j : Fin n, |A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j|) *
      ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg w))]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply,
    show A.mulVec w i - w i =
        ∑ j : Fin n, (A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) * w j by
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]]
  calc |∑ j : Fin n, (A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) * w j|
      ≤ ∑ j : Fin n, |(A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) * w j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, |A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| * ‖w‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (abs_nonneg _)
    _ = (∑ j : Fin n, |A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j|) * ‖w‖ :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ k : Fin n, ∑ j : Fin n, |A k j - (1 : Matrix (Fin n) (Fin n) ℝ) k j|) * ‖w‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
        exact Finset.single_le_sum
          (f := fun k : Fin n ↦ ∑ j : Fin n, |A k j - (1 : Matrix (Fin n) (Fin n) ℝ) k j|)
          (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- For every definite seminorm `M` on `Fin n → ℝ`, `L ↦ latticeFirstMin L M` is continuous on
$\mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$. -/
theorem continuous_latticeFirstMin (n : ℕ) {M : Seminorm ℝ (Fin n → ℝ)} (hM : M.IsDefinite) :
    Continuous (fun L : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n ↦
      latticeFirstMin L M) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact continuous_const.congr fun L ↦ (latticeFirstMin_zero_eq_zero L M).symm
  have hne : NeZero n := ⟨hn.ne'⟩
  rw [(QuotientGroup.isQuotientMap_mk (Dynamics.specialLinearIntSubgroup n)).continuous_iff,
    continuous_iff_continuousAt]
  intro g₀
  obtain ⟨c, C, hc, _, hle⟩ := Seminorm.exists_pos_le_le
    (Seminorm.isDefinite_normSeminorm ℝ (Fin n → ℝ)) hM
  obtain ⟨v₀, hv₀_mem, hv₀_ne, hv₀_norm⟩ :=
    exists_norm_eq_latticeFirstMin (QuotientGroup.mk g₀) hM
  rw [Dynamics.unimodularLatticeOfCoset_mk] at hv₀_mem
  obtain ⟨z₀, rfl⟩ := Dynamics.mem_unimodularLatticeOfMatrix_iff.mp hv₀_mem
  have hz₀_ne : z₀ ≠ 0 := by rintro rfl; apply hv₀_ne; ext i; simp [Matrix.mulVec]
  let err : SL(n, ℝ) → ℝ := fun g ↦
    (C / c) * ∑ i : Fin n, ∑ j : Fin n,
      |((g₀ * g⁻¹).1 i j) - (1 : Matrix (Fin n) (Fin n) ℝ) i j|
  have hval_cont : Continuous (fun g : SL(n, ℝ) ↦ g.1) := continuous_subtype_val
  have herr_cont : Continuous err := continuous_const.mul <|
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      have h1 : Continuous (fun g : SL(n, ℝ) ↦ (g₀ * g⁻¹).1 i j) :=
        (continuous_apply_apply i j).comp
          (hval_cont.comp ((continuous_const_mul g₀).comp continuous_inv))
      (h1.sub continuous_const).abs
  have herr_zero : err g₀ = 0 := by
    simp only [err, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, sub_self, abs_zero,
      Finset.sum_const_zero, mul_zero]
  have hlower : ∀ g : SL(n, ℝ),
      latticeFirstMin (QuotientGroup.mk g₀) M / (1 + err g) ≤
        latticeFirstMin (QuotientGroup.mk g) M := fun g ↦ by
    obtain ⟨w, hw_mem, hw_ne, hw_norm⟩ := exists_norm_eq_latticeFirstMin (QuotientGroup.mk g) hM
    rw [Dynamics.unimodularLatticeOfCoset_mk] at hw_mem
    obtain ⟨z, rfl⟩ := Dynamics.mem_unimodularLatticeOfMatrix_iff.mp hw_mem
    have hz_ne : z ≠ 0 := by rintro rfl; apply hw_ne; ext i; simp [Matrix.mulVec]
    let x : Fin n → ℝ := g.1.mulVec (fun k ↦ (z k : ℝ))
    let x₀ : Fin n → ℝ := g₀.1.mulVec (fun k ↦ (z k : ℝ))
    have hx₀_eq : (g₀ * g⁻¹).1.mulVec x = x₀ := by
      simp only [x, x₀, Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
        sl_coe_inv_mul, Matrix.mul_one]
    have hsub_M : M (x₀ - x) ≤ err g * M x := by
      have hsub_norm := hx₀_eq ▸ norm_mulVec_sub_self_le_pi (g₀ * g⁻¹).1 x
      have hMx : c * ‖x‖ ≤ M x := (hle x).1
      calc M (x₀ - x) ≤ C * ‖x₀ - x‖ := (hle (x₀ - x)).2
        _ ≤ C * ((∑ i : Fin n, ∑ j : Fin n,
              |((g₀ * g⁻¹).1 i j) - (1 : Matrix (Fin n) (Fin n) ℝ) i j|) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hsub_norm (by linarith)
        _ = err g * (c * ‖x‖) := by dsimp [err]; field_simp [hc.ne']
        _ ≤ err g * M x := mul_le_mul_of_nonneg_left hMx (by
            dsimp [err]
            exact mul_nonneg (div_nonneg (by linarith) hc.le)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have htri : M x₀ - M x ≤ M (x₀ - x) := by
      have h := map_add_le_add M (x₀ - x) x
      rw [sub_add_cancel] at h
      linarith
    have hmin0 : latticeFirstMin (QuotientGroup.mk g₀) M ≤ M x₀ :=
      latticeFirstMin_mk_le_of_ne_zero g₀ M hz_ne
    have herr_nn : 0 ≤ err g := mul_nonneg (div_nonneg (by linarith) hc.le)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [div_le_iff₀ (by linarith), ← hw_norm]
    change latticeFirstMin (QuotientGroup.mk g₀) M ≤ M x * (1 + err g)
    linarith
  have hlow_lim : Tendsto (fun g : SL(n, ℝ) ↦
      latticeFirstMin (QuotientGroup.mk g₀) M / (1 + err g)) (𝓝 g₀)
      (𝓝 (latticeFirstMin (QuotientGroup.mk g₀) M)) := by
    have hdiv := (tendsto_const_nhds (x := latticeFirstMin (QuotientGroup.mk g₀) M)).div
      (tendsto_const_nhds.add (herr_zero ▸ herr_cont.tendsto g₀)) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa only [add_zero, div_one] using hdiv.congr fun g ↦ Pi.div_apply _ _ g
  have hup_lim : Tendsto (fun g : SL(n, ℝ) ↦ M (g.1.mulVec (fun k ↦ (z₀ k : ℝ)))) (𝓝 g₀)
      (𝓝 (latticeFirstMin (QuotientGroup.mk g₀) M)) := by
    have hcont : Continuous (fun g : SL(n, ℝ) ↦ M (g.1.mulVec (fun k ↦ (z₀ k : ℝ)))) :=
      (continuous_seminorm M).comp <|
        continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply_apply i j).comp hval_cont).mul continuous_const
    simpa [hv₀_norm] using hcont.tendsto g₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim hlower fun g ↦
    latticeFirstMin_mk_le_of_ne_zero g M hz₀_ne

/-- The **Mahler thick-part compact set**
$\mathbb{K}_\varepsilon^M := \{ L \in \mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z}) \mid
\varepsilon \le \lambda_1(L, M) \}$. -/
def mahlerCompactSet (n : ℕ) (M : Seminorm ℝ (Fin n → ℝ)) (ε : ℝ) :
    Set (SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n) :=
  {L | ε ≤ latticeFirstMin L M}

/-- Definitional unfolding of `mahlerCompactSet`. -/
theorem mahlerCompactSet_def (n : ℕ) (M : Seminorm ℝ (Fin n → ℝ)) (ε : ℝ) :
    mahlerCompactSet n M ε = {L | ε ≤ latticeFirstMin L M} := rfl

/-- Membership characterization of `mahlerCompactSet`. -/
@[simp, grind =]
theorem mem_mahlerCompactSet_iff (n : ℕ) (M : Seminorm ℝ (Fin n → ℝ)) (ε : ℝ)
    (L : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n) :
    L ∈ mahlerCompactSet n M ε ↔ ε ≤ latticeFirstMin L M := Iff.rfl

/-- **Mahler compactness for an arbitrary definite seminorm `M`**: for every `ε > 0`,
`mahlerCompactSet n M ε` is compact. -/
theorem isCompact_mahlerCompactSet {n : ℕ} {M : Seminorm ℝ (Fin n → ℝ)} (hM : M.IsDefinite)
    {ε : ℝ} (hε : 0 < ε) : IsCompact (mahlerCompactSet n M ε) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : mahlerCompactSet 0 M ε = ∅ := eq_empty_iff_forall_notMem.mpr fun L hL ↦ by
      rw [mem_mahlerCompactSet_iff, latticeFirstMin_zero_eq_zero] at hL
      linarith
    rw [hempty]
    exact isCompact_empty
  have hne : NeZero n := ⟨hn.ne'⟩
  obtain ⟨_, C, _, hC, hle⟩ := exists_pos_le_le_euclidean hM
  have hsub : mahlerCompactSet n M ε ⊆
      {L : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n |
        ε / C ≤ Dynamics.cosetMinkowskiSystole L} := by
    intro L hL
    rw [mem_mahlerCompactSet_iff] at hL
    obtain ⟨u, hu_mem, hu0, hu_norm⟩ := Dynamics.exists_norm_eq_cosetMinkowskiSystole L
    have hmin_le : latticeFirstMin L M ≤ C * Dynamics.cosetMinkowskiSystole L := by
      calc latticeFirstMin L M ≤ M u.ofLp := latticeFirstMin_le_of_mem hu_mem hu0
        _ ≤ C * ‖u‖ := (hle u).2
        _ = C * Dynamics.cosetMinkowskiSystole L := by rw [hu_norm]
    exact (div_le_iff₀' hC).mpr (hL.trans hmin_le)
  exact (Dynamics.isCompact_setOf_le_cosetMinkowskiSystole (div_pos hε hC)).of_isClosed_subset
    (isClosed_le continuous_const (continuous_latticeFirstMin n hM)) hsub

/-- **Mahler exhaustion**: for `n ≥ 1` and a definite seminorm `M`, the compact sets
`mahlerCompactSet n M ε` (`ε > 0`) cover the entire lattice space. -/
theorem iUnion_pos_mahlerCompactSet_eq_univ (n : ℕ) [NeZero n]
    {M : Seminorm ℝ (Fin n → ℝ)} (hM : M.IsDefinite) :
    (⋃ (ε : ℝ) (_ : 0 < ε), mahlerCompactSet n M ε) = Set.univ := by
  ext L
  simp only [mem_iUnion, mem_mahlerCompactSet_iff, exists_prop, mem_univ, iff_true]
  exact ⟨latticeFirstMin L M, latticeFirstMin_pos L hM, le_rfl⟩

end MahlerFirstMin

/-! ### Section 2: Diagonal Flow, Shear Matrices, and Lattice Embedding -/

section FlowAndShear

/-- The diagonal flow $g_t = \mathrm{diag}(e^t, \dots, e^t, e^{-dt}) \in
\mathrm{SL}(d + 1, \mathbb{R})$. -/
noncomputable def diagFlow (d : ℕ) (t : ℝ) : SL(d + 1, ℝ) :=
  ⟨Matrix.diagonal (fun i : Fin (d + 1) ↦
    if i.val < d then Real.exp t else Real.exp (-(d : ℝ) * t)), by
    rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
    have hinit : ∏ i : Fin d,
        (if (i.castSucc : Fin (d + 1)).val < d then Real.exp t else Real.exp (-(d : ℝ) * t)) =
        Real.exp ((d : ℝ) * t) := by
      simp only [Fin.val_castSucc, Fin.isLt, ↓reduceIte, Finset.prod_const, Finset.card_fin,
        ← Real.exp_nat_mul]
    have hlast : (if (Fin.last d).val < d then Real.exp t else Real.exp (-(d : ℝ) * t)) =
        Real.exp (-(d : ℝ) * t) := by simp
    rw [hinit, hlast, ← Real.exp_add, show (d : ℝ) * t + -(d : ℝ) * t = 0 by ring,
      Real.exp_zero]⟩

/-- Definitional matrix formula for `diagFlow`. -/
theorem diagFlow_def (d : ℕ) (t : ℝ) :
    (diagFlow d t).1 = Matrix.diagonal (fun i : Fin (d + 1) ↦
      if i.val < d then Real.exp t else Real.exp (-(d : ℝ) * t)) := rfl

/-- Entrywise evaluation of `diagFlow`. -/
@[simp, grind =]
theorem diagFlow_apply (d : ℕ) (t : ℝ) (i j : Fin (d + 1)) :
    (diagFlow d t).1 i j =
      if i = j then (if i.val < d then Real.exp t else Real.exp (-(d : ℝ) * t)) else 0 := by
  rw [diagFlow_def, Matrix.diagonal_apply]

/-- Determinant `1` verification for `diagFlow`. -/
theorem diagFlow_det (d : ℕ) (t : ℝ) : (diagFlow d t).1.det = 1 := (diagFlow d t).2

/-- At `t = 0`, `diagFlow d 0` is the identity matrix. -/
@[simp]
theorem diagFlow_zero (d : ℕ) : diagFlow d 0 = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : i.val < d <;> simp [hi]
  · simp [hij]

/-- Additivity / one-parameter group law `diagFlow d (s + t) = diagFlow d s * diagFlow d t`. -/
theorem diagFlow_add (d : ℕ) (s t : ℝ) : diagFlow d (s + t) = diagFlow d s * diagFlow d t := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, diagFlow_def, diagFlow_def, diagFlow_def,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hi : i.val < d
  · simp [hi, Real.exp_add]
  · simp [hi, mul_add, Real.exp_add]

/-- First `d` coordinates of `(diagFlow d t).1.mulVec w`. -/
theorem diagFlow_mulVec_castSucc (d : ℕ) (t : ℝ) (w : Fin (d + 1) → ℝ) (i : Fin d) :
    ((diagFlow d t).1.mulVec w) i.castSucc = Real.exp t * w i.castSucc := by
  rw [diagFlow_def, Matrix.mulVec_diagonal]
  simp [i.isLt]

/-- Last coordinate of `(diagFlow d t).1.mulVec w`. -/
theorem diagFlow_mulVec_last (d : ℕ) (t : ℝ) (w : Fin (d + 1) → ℝ) :
    ((diagFlow d t).1.mulVec w) (Fin.last d) = Real.exp (-(d : ℝ) * t) * w (Fin.last d) := by
  rw [diagFlow_def, Matrix.mulVec_diagonal]
  simp

/-- The upper-unitriangular shear matrix $l_v \in \mathrm{SL}(d + 1, \mathbb{R})$ having `1` on
the diagonal, `-v i` in entry `(i.castSucc, Fin.last d)`, and `0` elsewhere. -/
noncomputable def shearMatrix {d : ℕ} (v : Fin d → ℝ) : SL(d + 1, ℝ) :=
  ⟨Matrix.of (fun i j : Fin (d + 1) ↦
    (if i = j then (1 : ℝ) else 0) +
      if h : i.val < d ∧ j = Fin.last d then -v ⟨i.val, h.1⟩ else 0), by
    have hut : (Matrix.of (fun i j : Fin (d + 1) ↦
        (if i = j then (1 : ℝ) else 0) +
          if h : i.val < d ∧ j = Fin.last d then -v ⟨i.val, h.1⟩ else 0)).IsUpperTriangular := by
      intro i j hj
      have hij : i ≠ j := ne_of_gt hj
      have hjlast : j ≠ Fin.last d := fun h0 ↦ by
        have : j.val < i.val := hj
        have hle : i.val ≤ d := Nat.le_of_lt_succ i.isLt
        rw [h0] at this
        simp at this
        omega
      simp [hij, hjlast]
    rw [Matrix.det_of_isUpperTriangular hut]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hnot : ¬ (i.val < d ∧ i = Fin.last d) := fun ⟨h1, h2⟩ ↦ by
      rw [h2] at h1; simp at h1
    simp [hnot]⟩

/-- Definitional matrix formula for `shearMatrix`. -/
theorem shearMatrix_def {d : ℕ} (v : Fin d → ℝ) :
    (shearMatrix v).1 = Matrix.of (fun i j : Fin (d + 1) ↦
      (if i = j then (1 : ℝ) else 0) +
        if h : i.val < d ∧ j = Fin.last d then -v ⟨i.val, h.1⟩ else 0) := rfl

@[simp, grind =]
theorem shearMatrix_apply_castSucc_castSucc {d : ℕ} (v : Fin d → ℝ) (i j : Fin d) :
    (shearMatrix v).1 i.castSucc j.castSucc = if i = j then 1 else 0 := by
  simp [shearMatrix_def, Fin.castSucc_inj, Fin.castSucc_ne_last]

@[simp, grind =]
theorem shearMatrix_apply_castSucc_last {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    (shearMatrix v).1 i.castSucc (Fin.last d) = -v i := by
  simp [shearMatrix_def, Fin.castSucc_ne_last, i.isLt]

@[simp, grind =]
theorem shearMatrix_apply_last_castSucc {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    (shearMatrix v).1 (Fin.last d) j.castSucc = 0 := by
  simp [shearMatrix_def, (Fin.castSucc_ne_last j).symm]

@[simp, grind =]
theorem shearMatrix_apply_last_last {d : ℕ} (v : Fin d → ℝ) :
    (shearMatrix v).1 (Fin.last d) (Fin.last d) = 1 := by
  simp [shearMatrix_def]

/-- First `d` coordinates of `(shearMatrix v).1.mulVec w`. -/
theorem shearMatrix_mulVec_castSucc {d : ℕ} (v : Fin d → ℝ) (w : Fin (d + 1) → ℝ) (i : Fin d) :
    ((shearMatrix v).1.mulVec w) i.castSucc = w i.castSucc - v i * w (Fin.last d) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, shearMatrix_apply_castSucc_last]
  simp [sub_eq_add_neg]

/-- Last coordinate of `(shearMatrix v).1.mulVec w`. -/
theorem shearMatrix_mulVec_last {d : ℕ} (v : Fin d → ℝ) (w : Fin (d + 1) → ℝ) :
    ((shearMatrix v).1.mulVec w) (Fin.last d) = w (Fin.last d) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, shearMatrix_apply_last_last]
  simp

/-- At `v = 0`, `shearMatrix 0 = 1`. -/
@[simp]
theorem shearMatrix_zero {d : ℕ} : shearMatrix (0 : Fin d → ℝ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simp
  · simp [(Fin.castSucc_ne_last j₀).symm]
  · simp [Fin.castSucc_ne_last i₀]
  · simp [Matrix.one_apply, Fin.castSucc_inj]

/-- Multiplication law `shearMatrix (v + w) = shearMatrix v * shearMatrix w`. -/
theorem shearMatrix_add {d : ℕ} (v w : Fin d → ℝ) :
    shearMatrix (v + w) = shearMatrix v * shearMatrix w := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simp
  · simp
  · simp [add_comm]
  · simp

/-- Inverse formula `(shearMatrix v)⁻¹ = shearMatrix (-v)`. -/
@[simp]
theorem shearMatrix_inv {d : ℕ} (v : Fin d → ℝ) : (shearMatrix v)⁻¹ = shearMatrix (-v) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← shearMatrix_add, add_neg_cancel, shearMatrix_zero]

/-- Quotient difference formula `(shearMatrix v)⁻¹ * shearMatrix w = shearMatrix (w - v)`. -/
theorem shearMatrix_inv_mul_shearMatrix {d : ℕ} (v w : Fin d → ℝ) :
    (shearMatrix v)⁻¹ * shearMatrix w = shearMatrix (w - v) := by
  rw [shearMatrix_inv, ← shearMatrix_add, neg_add_eq_sub]

/-- The unimodular lattice $L_v = l_v \mathbb{Z}^{d+1} \in
\mathrm{SL}(d + 1, \mathbb{R}) / \mathrm{SL}(d + 1, \mathbb{Z})$ attached to $v \in \mathbb{R}^d$.
-/
noncomputable def unimodularLatticeOfVec {d : ℕ} (v : Fin d → ℝ) :
    SL(d + 1, ℝ) ⧸ Dynamics.specialLinearIntSubgroup (d + 1) :=
  QuotientGroup.mk (shearMatrix v)

/-- Definitional unfolding of `unimodularLatticeOfVec`. -/
theorem unimodularLatticeOfVec_def {d : ℕ} (v : Fin d → ℝ) :
    unimodularLatticeOfVec v = QuotientGroup.mk (shearMatrix v) := rfl

/-- Two vectors `v, w : Fin d → ℝ` define the same lattice `unimodularLatticeOfVec` if and only
if `w - v` is integer-valued. -/
theorem unimodularLatticeOfVec_eq_iff {d : ℕ} (v w : Fin d → ℝ) :
    unimodularLatticeOfVec v = unimodularLatticeOfVec w ↔
      ∃ m : Fin d → ℤ, w - v = fun i ↦ (m i : ℝ) := by
  rw [unimodularLatticeOfVec_def, unimodularLatticeOfVec_def, QuotientGroup.eq]
  change (shearMatrix v)⁻¹ * shearMatrix w ∈ Dynamics.specialLinearIntSubgroup (d + 1) ↔ _
  rw [shearMatrix_inv_mul_shearMatrix, Dynamics.mem_specialLinearIntSubgroup_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨fun i ↦ -γ.1 i.castSucc (Fin.last d), ?_⟩
    ext i
    have hi := congrFun (congrFun (congrArg Subtype.val hγ) i.castSucc) (Fin.last d)
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Int.coe_castRingHom,
      shearMatrix_apply_castSucc_last, Pi.sub_apply] at hi
    simp only [Pi.sub_apply, Int.cast_neg]
    linarith
  · rintro ⟨m, hm⟩
    have hut : (Matrix.of (fun i j : Fin (d + 1) ↦
        (if i = j then (1 : ℤ) else 0) +
          if h : i.val < d ∧ j = Fin.last d then -m ⟨i.val, h.1⟩ else 0)).IsUpperTriangular := by
      intro i j hj
      have hij : i ≠ j := ne_of_gt hj
      have hjlast : j ≠ Fin.last d := fun h0 ↦ by
        have : j.val < i.val := hj
        have hle : i.val ≤ d := Nat.le_of_lt_succ i.isLt
        rw [h0] at this; simp at this; omega
      simp [hij, hjlast]
    have hdet : (Matrix.of (fun i j : Fin (d + 1) ↦
        (if i = j then (1 : ℤ) else 0) +
          if h : i.val < d ∧ j = Fin.last d then -m ⟨i.val, h.1⟩ else 0)).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hut]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hnot : ¬ (i.val < d ∧ i = Fin.last d) := fun ⟨h1, h2⟩ ↦ by
        rw [h2] at h1; simp at h1
      simp [hnot]
    let γ : SL(d + 1, ℤ) :=
      ⟨Matrix.of (fun i j : Fin (d + 1) ↦
        (if i = j then (1 : ℤ) else 0) +
          if h : i.val < d ∧ j = Fin.last d then -m ⟨i.val, h.1⟩ else 0), hdet⟩
    refine ⟨γ, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    change ((γ.1 i j : ℤ) : ℝ) = (shearMatrix (w - v)).1 i j
    dsimp only [γ]
    rw [shearMatrix_def, Matrix.of_apply, Matrix.of_apply]
    push_cast
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ (i.val < d ∧ i = Fin.last d) := fun ⟨h1, h2⟩ ↦ by
        rw [h2] at h1; simp at h1
      simp [hnot]
    · by_cases h : i.val < d ∧ j = Fin.last d
      · have hval : w ⟨i.val, h.1⟩ - v ⟨i.val, h.1⟩ = (m ⟨i.val, h.1⟩ : ℝ) :=
          congrFun hm ⟨i.val, h.1⟩
        simp [h, hval]
      · simp [hij, h]

/-- Mapping a subset `S ⊆ (Fin d → ℝ)` of cardinality `𝔠` under `unimodularLatticeOfVec`
yields a subset of cardinality `𝔠` in
$\mathrm{SL}(d + 1, \mathbb{R}) / \mathrm{SL}(d + 1, \mathbb{Z})$. -/
theorem cardinal_image_unimodularLatticeOfVec {d : ℕ} {S : Set (Fin d → ℝ)} (hS : #S = 𝔠) :
    #(unimodularLatticeOfVec '' S) = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_image_le).trans_eq hS) ?_
  let f : S → (unimodularLatticeOfVec '' S) :=
    fun v ↦ ⟨unimodularLatticeOfVec v.1, v.1, v.2, rfl⟩
  have hfiber : ∀ y : (unimodularLatticeOfVec '' S), #{x : S // f x = y} ≤ ℵ₀ := fun y ↦ by
    obtain ⟨v₀, _, hv₀⟩ := y.2
    have hinj : Function.Injective (fun x : {x : S // f x = y} ↦
        fun i : Fin d ↦ ⌊x.1.1 i - v₀ i⌋) := by
      intro x₁ x₂ heq
      have hsub (x : {x : S // f x = y}) :
          ∃ m : Fin d → ℤ, x.1.1 - v₀ = fun i ↦ (m i : ℝ) := by
        have hfx : unimodularLatticeOfVec v₀ = unimodularLatticeOfVec x.1.1 := by
          have := congrArg Subtype.val x.2
          dsimp [f] at this
          rw [hv₀, this]
        exact (unimodularLatticeOfVec_eq_iff v₀ x.1.1).mp hfx
      obtain ⟨m₁, hm₁⟩ := hsub x₁
      obtain ⟨m₂, hm₂⟩ := hsub x₂
      have hm_eq : m₁ = m₂ := by
        ext i
        have h1 : x₁.1.1 i - v₀ i = (m₁ i : ℝ) := congrFun hm₁ i
        have h2 : x₂.1.1 i - v₀ i = (m₂ i : ℝ) := congrFun hm₂ i
        have hf := congrFun heq i
        dsimp only at hf
        rwa [h1, h2, Int.floor_intCast, Int.floor_intCast] at hf
      apply Subtype.ext
      apply Subtype.ext
      ext i
      have h1 : x₁.1.1 i - v₀ i = (m₁ i : ℝ) := congrFun hm₁ i
      have h2 : x₂.1.1 i - v₀ i = (m₂ i : ℝ) := congrFun hm₂ i
      rw [hm_eq] at h1
      linarith
    exact (Cardinal.mk_le_of_injective hinj).trans Cardinal.mk_le_aleph0
  have hsum : 𝔠 ≤ #(unimodularLatticeOfVec '' S) * ℵ₀ := by
    calc 𝔠 = #S := hS.symm
      _ = #(Σ y : (unimodularLatticeOfVec '' S), {x : S // f x = y}) :=
          (Equiv.sigmaFiberEquiv f).cardinal_eq.symm
      _ = Cardinal.sum (fun y : (unimodularLatticeOfVec '' S) ↦ #{x : S // f x = y}) :=
          Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : (unimodularLatticeOfVec '' S) ↦ (ℵ₀ : Cardinal)) :=
          Cardinal.sum_le_sum _ _ hfiber
      _ = #(unimodularLatticeOfVec '' S) * ℵ₀ := by
          simp [Cardinal.sum_const, mul_comm]
  rcases le_or_gt #(unimodularLatticeOfVec '' S) ℵ₀ with hle | hgt
  · have hle' : 𝔠 ≤ ℵ₀ := hsum.trans ((mul_le_mul' hle le_rfl).trans_eq Cardinal.aleph0_mul_aleph0)
    exact absurd hle' (not_le.mpr Cardinal.aleph0_lt_continuum)
  · rwa [Cardinal.mul_eq_left hgt.le hgt.le Cardinal.aleph0_ne_zero] at hsum

end FlowAndShear

/-! ### Section 3: Switch Times, Trajectory Minima, and Escape Thresholds -/

section EscapeCharacterization

/-- Switch time $T_n = \frac{1}{d + 1} \log \frac{q_{n+1}}{\langle q_n v \rangle_N}$ where
the height of `(p_n, q_n)` equals the approximation error under `diagFlow d t`. -/
noncomputable def switchTime {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (n : ℕ) : ℝ :=
  (1 / ((d : ℝ) + 1)) * Real.log ((q (n + 1) : ℝ) / TauCeti.latticeDist N ((q n : ℝ) • v))

/-- Definitional unfolding of `switchTime`. -/
theorem switchTime_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (n : ℕ) :
    switchTime N v q n =
      (1 / ((d : ℝ) + 1)) *
        Real.log ((q (n + 1) : ℝ) / TauCeti.latticeDist N ((q n : ℝ) • v)) := rfl

/-- Along any best approximation sequence, `switchTime N v q` is strictly increasing. -/
theorem strictMono_switchTime {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ}
    {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ} (hqp : TauCeti.IsBestApproxSeq N v q p) :
    StrictMono (switchTime N v q) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hqn1_pos : (0 : ℝ) < (q (n + 1) : ℝ) := by exact_mod_cast hqp.one_le_den (n + 1)
  have hqn1_lt : (q (n + 1) : ℝ) < (q (n + 2) : ℝ) := by
    exact_mod_cast hqp.den_lt_succ (n + 1)
  have hd_n1_pos : 0 < TauCeti.latticeDist N ((q (n + 1) : ℝ) • v) := hqp.latticeDist_pos (n + 1)
  have hd_lt : TauCeti.latticeDist N ((q (n + 1) : ℝ) • v) <
      TauCeti.latticeDist N ((q n : ℝ) • v) := hqp.latticeDist_succ_lt n
  have hratio_pos :
      0 < (q (n + 1) : ℝ) / TauCeti.latticeDist N ((q n : ℝ) • v) :=
    div_pos hqn1_pos (hqp.latticeDist_pos n)
  have hratio_lt :
      (q (n + 1) : ℝ) / TauCeti.latticeDist N ((q n : ℝ) • v) <
        (q (n + 2) : ℝ) / TauCeti.latticeDist N ((q (n + 1) : ℝ) • v) :=
    (div_lt_div_of_pos_left hqn1_pos hd_n1_pos hd_lt).trans
      (div_lt_div_of_pos_right hqn1_lt hd_n1_pos)
  have hd1_pos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  rw [switchTime_def, switchTime_def]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hratio_pos hratio_lt) hd1_pos

/-- Along any best approximation sequence, `switchTime N v q` diverges to `+∞`. -/
theorem tendsto_switchTime_atTop {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ}
    {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ} (hqp : TauCeti.IsBestApproxSeq N v q p) :
    Tendsto (switchTime N v q) atTop atTop := by
  have hd0_pos : 0 < TauCeti.latticeDist N ((q 0 : ℝ) • v) := hqp.latticeDist_pos 0
  have hanti : Antitone (fun n : ℕ ↦ TauCeti.latticeDist N ((q n : ℝ) • v)) :=
    hqp.strictAnti_latticeDist.antitone
  have hratio_tend :
      Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) / TauCeti.latticeDist N ((q n : ℝ) • v))
        atTop atTop := by
    have hq_tend : Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) / TauCeti.latticeDist N ((q 0 : ℝ) • v))
        atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp
        (hqp.tendsto_den_atTop.comp (tendsto_add_atTop_nat 1))).atTop_div_const hd0_pos
    refine tendsto_atTop_mono (fun n ↦ ?_) hq_tend
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hqp.latticeDist_pos n)
      (hanti (Nat.zero_le n))
  have hlog_tend :
      Tendsto (fun n : ℕ ↦
        Real.log ((q (n + 1) : ℝ) / TauCeti.latticeDist N ((q n : ℝ) • v))) atTop atTop :=
    Real.tendsto_log_atTop.comp hratio_tend
  have hd1_pos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  change Tendsto (fun n : ℕ ↦ switchTime N v q n) atTop atTop
  simp_rw [switchTime_def]
  exact hlog_tend.const_mul_atTop hd1_pos

private lemma prodMaxSeminorm_diagFlow_mul_shearMatrix_mulVec {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) (t : ℝ) (w : Fin (d + 1) → ℤ) :
    prodMaxSeminorm N
        ((diagFlow d t * shearMatrix v).1.mulVec (fun k ↦ (w k : ℝ))) =
      max (Real.exp t * N ((w (Fin.last d) : ℝ) • v - fun i : Fin d ↦ (w i.castSucc : ℝ)))
        (Real.exp (-(d : ℝ) * t) * |(w (Fin.last d) : ℝ)|) := by
  rw [show (diagFlow d t * shearMatrix v).1 = (diagFlow d t).1 * (shearMatrix v).1 from rfl,
    ← Matrix.mulVec_mulVec, prodMaxSeminorm_apply]
  have hinit : (fun i : Fin d ↦
      ((diagFlow d t).1.mulVec ((shearMatrix v).1.mulVec (fun k ↦ (w k : ℝ)))) i.castSucc) =
      (-Real.exp t) • ((w (Fin.last d) : ℝ) • v - fun i : Fin d ↦ (w i.castSucc : ℝ)) := by
    ext i
    rw [diagFlow_mulVec_castSucc, shearMatrix_mulVec_castSucc]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, neg_mul]
    ring
  have hlast : ((diagFlow d t).1.mulVec ((shearMatrix v).1.mulVec (fun k ↦ (w k : ℝ))))
      (Fin.last d) = Real.exp (-(d : ℝ) * t) * (w (Fin.last d) : ℝ) := by
    rw [diagFlow_mulVec_last, shearMatrix_mulVec_last]
  rw [hinit, hlast, map_smul_eq_mul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (Real.exp_pos t), abs_mul, abs_of_pos (Real.exp_pos _)]

private lemma exp_switchTime_mul_latticeDist {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}
    (hqp : TauCeti.IsBestApproxSeq N v q p) (n : ℕ) :
    Real.exp (switchTime N v q n) * TauCeti.latticeDist N ((q n : ℝ) • v) =
      (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
  have hne : NeZero d := hqp.neZero_dim
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hQ_pos : (0 : ℝ) < (q (n + 1) : ℝ) := by exact_mod_cast hqp.one_le_den (n + 1)
  have hδ_pos : 0 < TauCeti.latticeDist N ((q n : ℝ) • v) := hqp.latticeDist_pos n
  have hexp_eq : Real.exp (switchTime N v q n) =
      ((q (n + 1) : ℝ) / TauCeti.latticeDist N ((q n : ℝ) • v)) ^ (1 / ((d : ℝ) + 1)) := by
    rw [Real.rpow_def_of_pos (div_pos hQ_pos hδ_pos), mul_comm, switchTime_def]
  rw [hexp_eq, Real.div_rpow hQ_pos.le hδ_pos.le, hqp.norm_longDisplacement_eq n,
    Real.mul_rpow (Real.rpow_nonneg hQ_pos.le _) hδ_pos.le, ← Real.rpow_mul hQ_pos.le,
    show (1 / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) = 1 / ((d : ℝ) + 1) by
      field_simp [hd_pos.ne']]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  rw [div_eq_iff (Real.rpow_pos_of_pos hδ_pos _).ne',
    ← Real.rpow_add hδ_pos,
    show (d : ℝ) / ((d : ℝ) + 1) + 1 / ((d : ℝ) + 1) = 1 by field_simp,
    Real.rpow_one]

private lemma exp_neg_mul_switchTime_mul_den {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}
    (hqp : TauCeti.IsBestApproxSeq N v q p) (n : ℕ) :
    Real.exp (-(d : ℝ) * switchTime N v q n) * (q (n + 1) : ℝ) =
      (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
  have hQ_pos : (0 : ℝ) < (q (n + 1) : ℝ) := by exact_mod_cast hqp.one_le_den (n + 1)
  have hδ_pos : 0 < TauCeti.latticeDist N ((q n : ℝ) • v) := hqp.latticeDist_pos n
  have hexp_mul : Real.exp (((d : ℝ) + 1) * switchTime N v q n) =
      (q (n + 1) : ℝ) / TauCeti.latticeDist N ((q n : ℝ) • v) := by
    rw [switchTime_def, ← mul_assoc, mul_one_div_cancel (by positivity : (d : ℝ) + 1 ≠ 0),
      one_mul, Real.exp_log (div_pos hQ_pos hδ_pos)]
  have hQ_eq : (q (n + 1) : ℝ) =
      Real.exp (((d : ℝ) + 1) * switchTime N v q n) * TauCeti.latticeDist N ((q n : ℝ) • v) := by
    rw [hexp_mul, div_mul_cancel₀ _ hδ_pos.ne']
  rw [hQ_eq, ← mul_assoc, ← Real.exp_add,
    show -(d : ℝ) * switchTime N v q n + ((d : ℝ) + 1) * switchTime N v q n =
      switchTime N v q n by ring]
  exact exp_switchTime_mul_latticeDist hqp n

private lemma exists_pos_lower_int_ne_zero {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Fin d → ℤ, z ≠ 0 → δ ≤ N (fun i ↦ (z i : ℝ)) := by
  obtain ⟨c, _, hc, _, hle⟩ := Seminorm.exists_pos_le_le
    (Seminorm.isDefinite_normSeminorm ℝ (Fin d → ℝ)) hN
  refine ⟨c, hc, fun z hz ↦ ?_⟩
  have hex : ∃ i : Fin d, z i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hnorm : (1 : ℝ) ≤ ‖fun j ↦ (z j : ℝ)‖ :=
    (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(z i : ℝ)|).trans
      (norm_le_pi_norm (fun j ↦ (z j : ℝ)) i)
  exact (mul_one c).symm.trans_le ((mul_le_mul_of_nonneg_left hnorm hc.le).trans (hle _).1)

/-- Along the switch-time sequence `switchTime N v q n`, the first successive minimum
`latticeFirstMin (diagFlow d (switchTime N v q n) • unimodularLatticeOfVec v) (prodMaxSeminorm N)`
eventually equals `N (longDisplacement d v q p n) ^ (d / (d + 1))`. -/
theorem eventually_latticeFirstMin_diagFlow_switchTime {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}
    (hqp : TauCeti.IsBestApproxSeq N v q p) :
    ∀ᶠ n : ℕ in atTop,
      latticeFirstMin (diagFlow d (switchTime N v q n) • unimodularLatticeOfVec v)
          (prodMaxSeminorm N) =
        (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_pos_lower_int_ne_zero hN
  refine ((hqp.tendsto_latticeDist_zero).eventually (gt_mem_nhds hδ₀_pos)).mono fun n hn ↦ ?_
  have hnle : TauCeti.latticeDist N ((q n : ℝ) • v) ≤ δ₀ := hn.le
  have hcoset : diagFlow d (switchTime N v q n) • unimodularLatticeOfVec v =
      QuotientGroup.mk (diagFlow d (switchTime N v q n) * shearMatrix v) := rfl
  rw [hcoset]
  refine le_antisymm ?_ ?_
  · let w₀ : Fin (d + 1) → ℤ := Fin.snoc (p n) (q n : ℤ)
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
      have hlast := congr_fun h0 (Fin.last d)
      simp only [w₀, Fin.snoc_last, Pi.zero_apply] at hlast
      have hq_pos : 0 < q n := hqp.one_le_den n
      omega
    have hw₀_val : prodMaxSeminorm N
        ((diagFlow d (switchTime N v q n) * shearMatrix v).1.mulVec (fun k ↦ (w₀ k : ℝ))) =
        (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
      rw [prodMaxSeminorm_diagFlow_mul_shearMatrix_mulVec]
      have hinit_eq : (fun i : Fin d ↦ (w₀ i.castSucc : ℝ)) = fun i ↦ (p n i : ℝ) := by
        ext i; simp [w₀]
      have hlast_eq : (w₀ (Fin.last d) : ℝ) = (q n : ℝ) := by simp [w₀]
      rw [hinit_eq, hlast_eq, hqp.norm_num_eq n, exp_switchTime_mul_latticeDist hqp n,
        abs_of_nonneg (Nat.cast_nonneg _)]
      refine max_eq_left ?_
      have hq_lt : (q n : ℝ) < (q (n + 1) : ℝ) := by exact_mod_cast hqp.den_lt_succ n
      calc Real.exp (-(d : ℝ) * switchTime N v q n) * (q n : ℝ)
          ≤ Real.exp (-(d : ℝ) * switchTime N v q n) * (q (n + 1) : ℝ) :=
            mul_le_mul_of_nonneg_left hq_lt.le (Real.exp_pos _).le
        _ = (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1)) :=
            exp_neg_mul_switchTime_mul_den hqp n
    exact (latticeFirstMin_mk_le_of_ne_zero _ (prodMaxSeminorm N) hw₀_ne).trans_eq hw₀_val
  · rw [latticeFirstMin_mk_eq_sInf_int]
    refine le_csInf ⟨_, ⟨Pi.single (Fin.last d) 1,
      fun h0 ↦ by simpa using congr_fun h0 (Fin.last d), rfl⟩⟩ ?_
    rintro _ ⟨w, hw_ne, rfl⟩
    dsimp only
    rw [prodMaxSeminorm_diagFlow_mul_shearMatrix_mulVec]
    let z : Fin d → ℤ := fun i ↦ w i.castSucc
    let Q : ℤ := w (Fin.last d)
    rcases eq_or_ne Q 0 with hQ0 | hQne
    · have hz_ne : z ≠ 0 := fun hz0 ↦ hw_ne <| by
        ext k
        exact Fin.lastCases hQ0 (fun i ↦ congr_fun hz0 i) k
      have hN_ge : δ₀ ≤ N ((Q : ℝ) • v - fun i ↦ (z i : ℝ)) := by
        rw [hQ0, Int.cast_zero, zero_smul, zero_sub, map_neg_eq_map]
        exact hδ₀ z hz_ne
      refine le_trans ?_ (le_max_left _ _)
      calc (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1))
          = Real.exp (switchTime N v q n) * TauCeti.latticeDist N ((q n : ℝ) • v) :=
            (exp_switchTime_mul_latticeDist hqp n).symm
        _ ≤ Real.exp (switchTime N v q n) * δ₀ :=
            mul_le_mul_of_nonneg_left hnle (Real.exp_pos _).le
        _ ≤ Real.exp (switchTime N v q n) * N ((Q : ℝ) • v - fun i ↦ (z i : ℝ)) :=
            mul_le_mul_of_nonneg_left hN_ge (Real.exp_pos _).le
    · rcases lt_or_ge Q.natAbs (q (n + 1)) with hQ_lt | hQ_ge
      · have hQ1 : 1 ≤ Q.natAbs := Int.natAbs_pos.mpr hQne
        have hdist_le : TauCeti.latticeDist N ((q n : ℝ) • v) ≤
            TauCeti.latticeDist N ((Q.natAbs : ℝ) • v) := by
          by_contra hlt
          exact hQ_lt.not_ge ((hqp.isLeast_den_succ n).2 ⟨hQ1, not_le.mp hlt⟩)
        have hdist_N : TauCeti.latticeDist N ((Q.natAbs : ℝ) • v) ≤
            N ((Q : ℝ) • v - fun i ↦ (z i : ℝ)) := by
          rcases le_or_gt 0 Q with hQ_nn | hQ_neg
          · have hQ_eq : (Q.natAbs : ℝ) = (Q : ℝ) := by
              rw [← Int.cast_natCast, Int.natAbs_of_nonneg hQ_nn]
            rw [hQ_eq]
            exact TauCeti.latticeDist_le N ((Q : ℝ) • v) z
          · have hQ_eq : (Q.natAbs : ℝ) = -(Q : ℝ) := by
              rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hQ_neg.le, Int.cast_neg]
            have hneg_eq : (Q : ℝ) • v - (fun i ↦ (z i : ℝ)) =
                -((Q.natAbs : ℝ) • v - fun i ↦ ((-z) i : ℝ)) := by
              ext i
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Int.cast_neg,
                hQ_eq]
              ring
            rw [hneg_eq, map_neg_eq_map]
            exact TauCeti.latticeDist_le N ((Q.natAbs : ℝ) • v) (-z)
        refine le_trans ?_ (le_max_left _ _)
        calc (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1))
            = Real.exp (switchTime N v q n) * TauCeti.latticeDist N ((q n : ℝ) • v) :=
              (exp_switchTime_mul_latticeDist hqp n).symm
          _ ≤ Real.exp (switchTime N v q n) * N ((Q : ℝ) • v - fun i ↦ (z i : ℝ)) :=
              mul_le_mul_of_nonneg_left (hdist_le.trans hdist_N) (Real.exp_pos _).le
      · have hQ_cast : (q (n + 1) : ℝ) ≤ |(Q : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.natCast_natAbs Q ▸ Int.ofNat_le.mpr hQ_ge
        refine le_trans ?_ (le_max_right _ _)
        calc (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1))
            = Real.exp (-(d : ℝ) * switchTime N v q n) * (q (n + 1) : ℝ) :=
              (exp_neg_mul_switchTime_mul_den hqp n).symm
          _ ≤ Real.exp (-(d : ℝ) * switchTime N v q n) * |(Q : ℝ)| :=
              mul_le_mul_of_nonneg_left hQ_cast (Real.exp_pos _).le

/-- On every switch-time interval `[switchTime N v q (n - 1), switchTime N v q n]` (`n ≥ 1`),
the first successive minimum along `diagFlow d t • unimodularLatticeOfVec v` is bounded above by
the maximum of the two endpoint values `N (β_{n-1}(v)) ^ (d / (d + 1))` and
`N (β_n(v)) ^ (d / (d + 1))`. -/
theorem latticeFirstMin_diagFlow_le_of_mem_Icc {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}
    (hqp : TauCeti.IsBestApproxSeq N v q p) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (switchTime N v q (n - 1)) (switchTime N v q n)) :
    latticeFirstMin (diagFlow d t • unimodularLatticeOfVec v) (prodMaxSeminorm N) ≤
      max ((N (TauCeti.longDisplacement d v q p (n - 1))) ^ ((d : ℝ) / ((d : ℝ) + 1)))
        ((N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1))) := by
  have hcoset : diagFlow d t • unimodularLatticeOfVec v =
      QuotientGroup.mk (diagFlow d t * shearMatrix v) := rfl
  rw [hcoset]
  let w₀ : Fin (d + 1) → ℤ := Fin.snoc (p n) (q n : ℤ)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have hlast := congr_fun h0 (Fin.last d)
    simp only [w₀, Fin.snoc_last, Pi.zero_apply] at hlast
    have hq_pos : 0 < q n := hqp.one_le_den n
    omega
  refine (latticeFirstMin_mk_le_of_ne_zero _ (prodMaxSeminorm N) hw₀_ne).trans ?_
  rw [prodMaxSeminorm_diagFlow_mul_shearMatrix_mulVec]
  have hinit_eq : (fun i : Fin d ↦ (w₀ i.castSucc : ℝ)) = fun i ↦ (p n i : ℝ) := by
    ext i; simp [w₀]
  have hlast_eq : (w₀ (Fin.last d) : ℝ) = (q n : ℝ) := by simp [w₀]
  rw [hinit_eq, hlast_eq, hqp.norm_num_eq n, abs_of_nonneg (Nat.cast_nonneg _)]
  refine max_le (le_trans ?_ (le_max_right _ _)) (le_trans ?_ (le_max_left _ _))
  · calc Real.exp t * TauCeti.latticeDist N ((q n : ℝ) • v)
        ≤ Real.exp (switchTime N v q n) * TauCeti.latticeDist N ((q n : ℝ) • v) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (TauCeti.latticeDist_nonneg N _)
      _ = (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1)) :=
          exp_switchTime_mul_latticeDist hqp n
  · have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hexp_le : Real.exp (-(d : ℝ) * t) ≤ Real.exp (-(d : ℝ) * switchTime N v q (n - 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr (Nat.cast_nonneg d)))
    calc Real.exp (-(d : ℝ) * t) * (q n : ℝ)
        ≤ Real.exp (-(d : ℝ) * switchTime N v q (n - 1)) * (q (n - 1 + 1) : ℝ) := by
          rw [hn1]; exact mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)
      _ = (N (TauCeti.longDisplacement d v q p (n - 1))) ^ ((d : ℝ) / ((d : ℝ) + 1)) :=
          exp_neg_mul_switchTime_mul_den hqp (n - 1)

private lemma eventually_not_mem_mahlerCompactSet_of_eventually_rpow_lt {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}
    (hqp : TauCeti.IsBestApproxSeq N v q p) {ε : ℝ}
    (hlt : ∀ᶠ n : ℕ in atTop,
      (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1)) < ε) :
    ∀ᶠ t : ℝ in atTop,
      diagFlow d t • unimodularLatticeOfVec v ∉ mahlerCompactSet (d + 1) (prodMaxSeminorm N) ε := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlt
  refine eventually_atTop.mpr ⟨switchTime N v q N₀, fun t ht ↦ ?_⟩
  rw [mem_mahlerCompactSet_iff, not_le]
  have hex : ∃ k : ℕ, t ≤ switchTime N v q k :=
    ((tendsto_switchTime_atTop hqp).eventually (eventually_ge_atTop t)).exists
  let k : ℕ := Nat.find hex
  have hk_le : t ≤ switchTime N v q k := Nat.find_spec hex
  rcases le_or_gt k N₀ with hkN₀ | hN₀k
  · have htk : switchTime N v q k ≤ switchTime N v q N₀ :=
      (strictMono_switchTime hqp).monotone hkN₀
    have hteq : t = switchTime N v q N₀ := le_antisymm (hk_le.trans htk) ht
    have ht_mem : t ∈ Set.Icc (switchTime N v q N₀) (switchTime N v q (N₀ + 1)) :=
      ⟨hteq.ge, hteq ▸ (strictMono_switchTime hqp (Nat.lt_succ_self N₀)).le⟩
    have hbd := latticeFirstMin_diagFlow_le_of_mem_Icc hqp (n := N₀ + 1) (Nat.le_add_left 1 N₀)
      ht_mem
    simpa only [Nat.add_sub_cancel] using hbd.trans_lt (max_lt (hN₀ N₀ le_rfl)
      (hN₀ (N₀ + 1) (Nat.le_add_right N₀ 1)))
  · have hk1 : 1 ≤ k := Nat.one_le_of_lt hN₀k
    have hprev_lt : switchTime N v q (k - 1) < t := by
      by_contra hle
      exact Nat.find_min hex (Nat.sub_lt hk1 zero_lt_one) (not_lt.mp hle)
    have hbd := latticeFirstMin_diagFlow_le_of_mem_Icc hqp hk1 ⟨hprev_lt.le, hk_le⟩
    exact hbd.trans_lt (max_lt (hN₀ (k - 1) (by omega)) (hN₀ k hN₀k.le))

/-- **Positive-threshold escape minimum**: if `r > 0` and the long displacement norms
`N (β_n(v))` approach `r ^ ((d + 1) / d)` from strictly below eventually, then `r` is the least
`ε > 0` such that `diagFlow d t • unimodularLatticeOfVec v` eventually leaves
`mahlerCompactSet (d + 1) (prodMaxSeminorm N) ε`. -/
theorem escapeMin_isLeast_of_tendsto_longDisplacement {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}
    (hqp : TauCeti.IsBestApproxSeq N v q p) {r : ℝ} (hr : 0 < r)
    (hlt : ∀ᶠ n : ℕ in atTop, N (TauCeti.longDisplacement d v q p n) < r ^ (((d : ℝ) + 1) / d))
    (htend : Tendsto (fun n : ℕ ↦ N (TauCeti.longDisplacement d v q p n)) atTop
      (𝓝 (r ^ (((d : ℝ) + 1) / d)))) :
    IsLeast {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
      diagFlow d t • unimodularLatticeOfVec v ∉
        mahlerCompactSet (d + 1) (prodMaxSeminorm N) ε} r := by
  have hne : NeZero d := hqp.neZero_dim
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hexp_pos : 0 < (d : ℝ) / ((d : ℝ) + 1) := div_pos hd_pos (by positivity)
  have hr_pow : (r ^ (((d : ℝ) + 1) / (d : ℝ))) ^ ((d : ℝ) / ((d : ℝ) + 1)) = r := by
    rw [← Real.rpow_mul hr.le, show (((d : ℝ) + 1) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) = 1 by
      field_simp [hd_pos.ne'], Real.rpow_one]
  refine ⟨⟨hr, eventually_not_mem_mahlerCompactSet_of_eventually_rpow_lt hqp ?_⟩, ?_⟩
  · refine hlt.mono fun n hn ↦ ?_
    calc (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1))
        < (r ^ (((d : ℝ) + 1) / (d : ℝ))) ^ ((d : ℝ) / ((d : ℝ) + 1)) :=
          Real.rpow_lt_rpow (apply_nonneg N _) hn hexp_pos
      _ = r := hr_pow
  · rintro ε ⟨_, hev⟩
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    have hT_ge : ∀ᶠ n : ℕ in atTop, T₀ ≤ switchTime N v q n :=
      (tendsto_switchTime_atTop hqp).eventually (eventually_ge_atTop T₀)
    have hrpow_lt : ∀ᶠ n : ℕ in atTop,
        (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1)) < ε := by
      filter_upwards [eventually_latticeFirstMin_diagFlow_switchTime hN hqp, hT_ge] with n hn hTn
      have hnot := hT₀ (switchTime N v q n) hTn
      rw [mem_mahlerCompactSet_iff, not_le, hn] at hnot
      exact hnot
    have hrpow_tend :
        Tendsto (fun n : ℕ ↦
          (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1))) atTop (𝓝 r) := by
      simpa [hr_pow] using htend.rpow_const (Or.inr hexp_pos.le)
    exact le_of_tendsto hrpow_tend (hrpow_lt.mono fun _ h ↦ h.le)

/-- Strict-positivity obstruction for cusp-escape minima: because the escape set restricts to
`0 < ε`, `0` never attains `IsLeast` for any lattice `L` and any seminorm `M`. -/
theorem not_isLeast_escape_zero (d : ℕ)
    (L : SL(d + 1, ℝ) ⧸ Dynamics.specialLinearIntSubgroup (d + 1))
    (M : Seminorm ℝ (Fin (d + 1) → ℝ)) :
    ¬ IsLeast {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
      diagFlow d t • L ∉ mahlerCompactSet (d + 1) M ε} 0 := fun h ↦
  lt_irrefl 0 h.1.1

/-- **Zero-threshold escape infimum**: if `N (longDisplacement d v q p n) → 0`, then `0` is the
greatest lower bound (`IsGLB`) of the escape set. -/
theorem isGLB_escape_zero_of_tendsto_zero {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}
    (hqp : TauCeti.IsBestApproxSeq N v q p)
    (htend : Tendsto (fun n : ℕ ↦ N (TauCeti.longDisplacement d v q p n)) atTop (𝓝 0)) :
    IsGLB {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
      diagFlow d t • unimodularLatticeOfVec v ∉
        mahlerCompactSet (d + 1) (prodMaxSeminorm N) ε} 0 := by
  have hne : NeZero d := hqp.neZero_dim
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hexp_pos : 0 < (d : ℝ) / ((d : ℝ) + 1) := div_pos hd_pos (by positivity)
  have hrpow_tend :
      Tendsto (fun n : ℕ ↦
        (N (TauCeti.longDisplacement d v q p n)) ^ ((d : ℝ) / ((d : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hexp_pos.ne'] using htend.rpow_const (Or.inr hexp_pos.le)
  refine ⟨fun _ hε ↦ hε.1.le, fun y hy ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hmem : y / 2 ∈ {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
      diagFlow d t • unimodularLatticeOfVec v ∉
        mahlerCompactSet (d + 1) (prodMaxSeminorm N) ε} :=
    ⟨half_pos hgt, eventually_not_mem_mahlerCompactSet_of_eventually_rpow_lt hqp
      (hrpow_tend.eventually (gt_mem_nhds (half_pos hgt)))⟩
  linarith [hy hmem]

end EscapeCharacterization

/-! ### Section 4: Concrete Benchmark Witnesses -/

section ConcreteWitnesses

/-- Compactness and membership/non-membership witness for `mahlerCompactSet 3` with
`prodMaxSeminorm (normSeminorm ℝ (Fin 2 → ℝ))`. -/
theorem mahlerCompactSet_finThree_witness :
    let M := prodMaxSeminorm (normSeminorm ℝ (Fin 2 → ℝ))
    IsCompact (mahlerCompactSet 3 M (1 / 2)) ∧
      (QuotientGroup.mk 1 : SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3) ∈
        mahlerCompactSet 3 M (1 / 2) ∧
      (QuotientGroup.mk (diagFlow 2 1) : SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3) ∉
        mahlerCompactSet 3 M (1 / 2) := by
  intro M
  have hM : M.IsDefinite := isDefinite_prodMaxSeminorm (Seminorm.isDefinite_normSeminorm ℝ _)
  refine ⟨isCompact_mahlerCompactSet hM (by norm_num), ?_, ?_⟩
  · rw [mem_mahlerCompactSet_iff]
    obtain ⟨u, hu_mem, hu0, hu_norm⟩ :=
      exists_norm_eq_latticeFirstMin
        (QuotientGroup.mk 1 : SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3) hM
    rw [Dynamics.unimodularLatticeOfCoset_mk] at hu_mem
    obtain ⟨z, rfl⟩ := Dynamics.mem_unimodularLatticeOfMatrix_iff.mp hu_mem
    have hz0 : z ≠ 0 := by rintro rfl; apply hu0; ext i; simp [Matrix.mulVec]
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, z k ≠ 0 := by
      by_contra hall; push Not at hall; exact hz0 (funext hall)
    have hzk : (1 : ℝ) ≤ |(z k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hM_ge : (1 : ℝ) ≤ M (fun i : Fin 3 ↦ (z i : ℝ)) := by
      rw [show M (fun i : Fin 3 ↦ (z i : ℝ)) =
          max ‖fun i : Fin 2 ↦ (z i.castSucc : ℝ)‖ |(z (Fin.last 2) : ℝ)| from
        prodMaxSeminorm_apply _ _]
      have h0 := norm_le_pi_norm (fun i : Fin 2 ↦ (z i.castSucc : ℝ)) 0
      have h1 := norm_le_pi_norm (fun i : Fin 2 ↦ (z i.castSucc : ℝ)) 1
      fin_cases k
      · exact (hzk.trans (by simpa [Real.norm_eq_abs] using h0)).trans (le_max_left _ _)
      · exact (hzk.trans (by simpa [Real.norm_eq_abs] using h1)).trans (le_max_left _ _)
      · exact hzk.trans (le_max_right _ _)
    rw [← hu_norm]
    have hmul : (1 : SL(3, ℝ)).1.mulVec (fun i : Fin 3 ↦ (z i : ℝ)) = fun i ↦ (z i : ℝ) := by
      simp [Matrix.one_mulVec]
    simpa [hmul] using (by norm_num : (1 / 2 : ℝ) ≤ 1).trans hM_ge
  · rw [mem_mahlerCompactSet_iff, not_le]
    let z₂ : Fin 3 → ℤ := ![0, 0, 1]
    have hz₂ : z₂ ≠ 0 := fun h0 ↦ by simpa [z₂] using congr_fun h0 2
    have hle := latticeFirstMin_mk_le_of_ne_zero (diagFlow 2 1) M hz₂
    have heval : M ((diagFlow 2 1).1.mulVec (fun i : Fin 3 ↦ (z₂ i : ℝ))) = Real.exp (-2) := by
      have hvec : (diagFlow 2 1).1.mulVec (fun i : Fin 3 ↦ (z₂ i : ℝ)) =
          ![0, 0, Real.exp (-2)] := by
        ext i; fin_cases i <;> simp [z₂, diagFlow_def, Matrix.mulVec_diagonal]
      rw [hvec, prodMaxSeminorm_apply]
      have h0 : (fun i : Fin 2 ↦ (![0, 0, Real.exp (-2)] : Fin 3 → ℝ) i.castSucc) = 0 := by
        ext i; fin_cases i <;> rfl
      rw [h0, map_zero]
      simp [(Real.exp_pos (-2)).le]
    have hexp_lt : Real.exp (-2) < 1 / 2 := by
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) hexp2).trans_lt (by norm_num)
    exact hle.trans_lt (heval ▸ hexp_lt)

/-- Concrete `r = 0` trajectory escape witness at `v = ![0, √2]` in `SL(3, ℝ) / SL(3, ℤ)`:
`0` is the `IsGLB` of the escape set, while `IsLeast` fails. -/
theorem escape_zero_witness_finTwo_sqrtTwo :
    let N := normSeminorm ℝ (Fin 2 → ℝ)
    let L := unimodularLatticeOfVec ![0, Real.sqrt 2]
    let S : Set ℝ := {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
      diagFlow 2 t • L ∉ mahlerCompactSet 3 (prodMaxSeminorm N) ε}
    IsGLB S 0 ∧ ¬ IsLeast S 0 := by
  intro N L S
  have hN : N.IsDefinite := Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)
  have hv : (![0, Real.sqrt 2] : Fin 2 → ℝ) ∉ TauCeti.ratVecSet 2 := fun h ↦ by
    obtain ⟨r, hr⟩ := h 1
    exact irrational_sqrt_two ⟨r, hr.symm⟩
  obtain ⟨q, p, hqp⟩ := TauCeti.exists_isBestApproxSeq hN hv
  exact ⟨isGLB_escape_zero_of_tendsto_zero hqp
      (TauCeti.tendsto_norm_longDisplacement_finTwo_zero_sqrtTwo hqp),
    not_isLeast_escape_zero 2 L (prodMaxSeminorm N)⟩

end ConcreteWitnesses

end Papers.arxiv_2308_03049
