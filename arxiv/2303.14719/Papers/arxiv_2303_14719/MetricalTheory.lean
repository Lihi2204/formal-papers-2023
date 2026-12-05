module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Shirandami, "Dense forests
   constructed from grids", arXiv:2303.14719 (arXiv:2303.14719v1),
   https://arxiv.org/abs/2303.14719, DOI: https://doi.org/10.1007/s00209-023-03331-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2303_14719.MetricalObstruction

/-!
# The Metrical Theory of Dense Forests Constructed from Grids

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the measure-theoretic
parts of Section 4 (The Metrical Theory) and Theorem `\label{metrical theorem}` of Victor
Shirandami, *Dense Forests Constructed from Grids* (`arXiv:2303.14719v1`,
`main.tex`, lines 126–144 and 513–595), building on the quantitative
visibility obstruction in `Papers.arxiv_2303_14719.MetricalObstruction`.

## Main declarations

- **Product Haar measure bound on bad rotations**: `badRotationSet`, `badRotationSet_def`,
  `mem_badRotationSet_iff`, `measure_badRotationSet_le`.
- **Integer shell sum estimate**: `intShellFinset`, `intShellFinset_def`, `mem_intShellFinset_iff`,
  `sum_inv_norm_pow_le`.
- **Metrical visibility theorem**: `sigmaD`, `sigmaD_def`, `sigmaD_pos`, `sigmaD_le`,
  `metrical_theorem`, `metrical_theorem_isBigO`, `exists_metricalTheory_witnesses`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.14719v1`, lines 126–144 and
513–595):
- Equation `\label{X}` & Lemma `\label{measure lemma}` (lines 513–552): `badRotationSet`,
  `measure_badRotationSet_le`.
- Shell sum estimate (line 575): `sum_inv_norm_pow_le`.
- Theorem `\label{metrical theorem}` (lines 130–143, 553–595): `sigmaD`, `metrical_theorem`,
  `metrical_theorem_isBigO`.

## Formalization Notes

See `Papers.arxiv_2303_14719.MetricalObstruction` and `README.md#formalization-notes` for
Erratum 3.
-/

@[expose] public section

open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2303_14719

/-! ### Product Haar Measure Estimate on Bad Rotation Tuples -/

section BadRotationMeasure

/-- The set `X(b; q_1, ..., q_k; η_1, ..., η_k) ⊆ SO(d + 1)^k` of rotation tuples `R` for which
every `R_i M_i q_i` is within projective sine distance `< η_i` of `b` (for `q_i ≠ 0`). -/
def badRotationSet {d k : ℕ}
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (q : Fin k → (Fin (d + 1) → ℤ)) (η : Fin k → ℝ) :
    Set (Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) :=
  {R | ∀ i : Fin k,
    ∃ hne : WithLp.toLp 2 (((R i).1 * (M i).1).mulVec (fun j ↦ (q i j : ℝ))) ≠ 0,
      Projectivization.sineDist
        (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
          (ne_zero_of_mem_unit_sphere b))
        (Projectivization.mk ℝ
          (WithLp.toLp 2 (((R i).1 * (M i).1).mulVec (fun j ↦ (q i j : ℝ)))) hne) < η i}

/-- Definitional unfolding of `badRotationSet`. -/
theorem badRotationSet_def {d k : ℕ}
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (q : Fin k → (Fin (d + 1) → ℤ)) (η : Fin k → ℝ) :
    badRotationSet b M q η =
      {R | ∀ i : Fin k,
        ∃ hne : WithLp.toLp 2 (((R i).1 * (M i).1).mulVec (fun j ↦ (q i j : ℝ))) ≠ 0,
          Projectivization.sineDist
            (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
              (ne_zero_of_mem_unit_sphere b))
            (Projectivization.mk ℝ
              (WithLp.toLp 2 (((R i).1 * (M i).1).mulVec (fun j ↦ (q i j : ℝ)))) hne) < η i} :=
  rfl

@[simp, grind =]
theorem mem_badRotationSet_iff {d k : ℕ}
    {b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ}
    {q : Fin k → (Fin (d + 1) → ℤ)} {η : Fin k → ℝ}
    {R : Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ} :
    R ∈ badRotationSet b M q η ↔
      ∀ i : Fin k,
        ∃ hne : WithLp.toLp 2 (((R i).1 * (M i).1).mulVec (fun j ↦ (q i j : ℝ))) ≠ 0,
          Projectivization.sineDist
            (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
              (ne_zero_of_mem_unit_sphere b))
            (Projectivization.mk ℝ
              (WithLp.toLp 2 (((R i).1 * (M i).1).mulVec (fun j ↦ (q i j : ℝ)))) hne) < η i :=
  Iff.rfl

/-- **Product Haar probability bound on `badRotationSet`**: for `1 ≤ d`, `b ∈ S^d`,
`M : Fin k → GL_{d+1}(ℝ)`, nonzero integer vectors `q i ≠ 0`, and nonnegative radii `0 ≤ η i`,
the product Haar measure of `badRotationSet b M q η` is at most `∏ i, ENNReal.ofReal (η i ^ d)`. -/
theorem measure_badRotationSet_le {d k : ℕ} (hd : 1 ≤ d)
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (q : Fin k → (Fin (d + 1) → ℤ)) (hq : ∀ i, q i ≠ 0)
    (η : Fin k → ℝ) (hη : ∀ i, 0 ≤ η i) :
    MeasureTheory.Measure.pi (fun _ : Fin k ↦ Matrix.SpecialOrthogonalGroup.haarProbMeasure (d + 1))
      (badRotationSet b M q η) ≤ ∏ i : Fin k, ENNReal.ofReal ((η i) ^ d) := by
  let v : Fin k → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun i ↦ WithLp.toLp 2 ((M i).1.mulVec (fun j ↦ (q i j : ℝ)))
  have hv_ne : ∀ i, v i ≠ 0 := fun i ↦ by
    simpa [v, rotMulGL_val] using toLp_rotMulGL_mulVec_ne_zero 1 (M i) (hq i)
  let c : Fin k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    fun i ↦ ⟨‖v i‖⁻¹ • v i, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne i))]⟩
  let S : Fin k → Set (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) :=
    fun i ↦ {R | Projectivization.sineDist
      (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1))) (ne_zero_of_mem_unit_sphere b))
      (Projectivization.mk ℝ
        (Matrix.SpecialOrthogonalGroup.actSphere R (c i) : EuclideanSpace ℝ (Fin (d + 1)))
        (ne_zero_of_mem_unit_sphere (Matrix.SpecialOrthogonalGroup.actSphere R (c i)))) < η i}
  have hbad_eq : badRotationSet b M q η = Set.univ.pi S := by
    ext R; simp only [mem_badRotationSet_iff, Set.mem_univ_pi, S, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hne : WithLp.toLp 2 (((R i).1 * (M i).1).mulVec (fun j ↦ (q i j : ℝ))) ≠ 0 :=
      toLp_rotMulGL_mulVec_ne_zero (R i) (M i) (hq i)
    have hact_eq :
        ‖v i‖⁻¹ • WithLp.toLp 2 (((R i).1 * (M i).1).mulVec (fun j ↦ (q i j : ℝ))) =
        (Matrix.SpecialOrthogonalGroup.actSphere (R i) (c i) : EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [Matrix.SpecialOrthogonalGroup.coe_actSphere]
      change _ = Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv (R i) (‖v i‖⁻¹ • v i)
      rw [map_smul, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply]
      congr 1; ext j; simp [v, Matrix.mulVec_mulVec]
    have hmk_eq : Projectivization.mk ℝ
          (Matrix.SpecialOrthogonalGroup.actSphere (R i) (c i) : EuclideanSpace ℝ (Fin (d + 1)))
          (ne_zero_of_mem_unit_sphere _) =
        Projectivization.mk ℝ
          (WithLp.toLp 2 (((R i).1 * (M i).1).mulVec (fun j ↦ (q i j : ℝ)))) hne :=
      (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖v i‖⁻¹, hact_eq⟩
    exact ⟨fun ⟨_, h⟩ ↦ by rwa [hmk_eq], fun h ↦ ⟨hne, by rwa [← hmk_eq]⟩⟩
  rw [hbad_eq, MeasureTheory.Measure.pi_pi]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  by_cases hle1 : η i ≤ 1
  · exact Matrix.SpecialOrthogonalGroup.haarProbMeasure_sineDist_actSphere_lt_le hd b (c i)
      (hη i) hle1
  · push Not at hle1
    calc Matrix.SpecialOrthogonalGroup.haarProbMeasure (d + 1) (S i)
        ≤ 1 := MeasureTheory.prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((η i) ^ d) := ENNReal.ofReal_le_ofReal (one_le_pow₀ hle1.le)

end BadRotationMeasure

/-! ### Integer Shell Sum Estimate -/

section IntegerShellSum

/-- Finite set of nonzero integer vectors `q : Fin (d + 1) → ℤ` with supremum norm `‖q‖_∞ < K`. -/
noncomputable def intShellFinset (d : ℕ) (K : ℝ) : Finset (Fin (d + 1) → ℤ) :=
  (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Icc (-(⌈K⌉₊ : ℤ)) (⌈K⌉₊ : ℤ)).filter
    fun q ↦ q ≠ 0 ∧ ‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖ < K

/-- Definitional unfolding of `intShellFinset`. -/
theorem intShellFinset_def (d : ℕ) (K : ℝ) :
    intShellFinset d K =
      (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Icc (-(⌈K⌉₊ : ℤ)) (⌈K⌉₊ : ℤ)).filter
        fun q ↦ q ≠ 0 ∧ ‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖ < K := rfl

@[simp, grind =]
theorem mem_intShellFinset_iff {d : ℕ} {K : ℝ} {q : Fin (d + 1) → ℤ} :
    q ∈ intShellFinset d K ↔ q ≠ 0 ∧ ‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖ < K := by
  simp only [intShellFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  rintro ⟨_, hnorm⟩ j
  have h1 : |(q j : ℝ)| < K := lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i : Fin (d + 1) ↦ (q i : ℝ)) j) hnorm
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h1.le.trans (Nat.le_ceil K))
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- **Integer shell sum estimate**: for every `1 ≤ d` and `0 ≤ K`,
`∑ q ∈ intShellFinset d K, ‖q‖_∞ ^ (-d) ≤ 2 * (d + 1) * 3 ^ d * K`. -/
theorem sum_inv_norm_pow_le {d : ℕ} (hd : 1 ≤ d) {K : ℝ} (hK : 0 ≤ K) :
    ∑ q ∈ intShellFinset d K, (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ)) ≤
      (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d) * K := by
  classical
  let N : ℕ := ⌈K⌉₊
  let box : ℕ → Finset (Fin (d + 1) → ℤ) := fun m ↦
    Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hbox_card : ∀ m : ℕ, (box m).card = (2 * m + 1) ^ (d + 1) := fun m ↦ by
    simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Int.card_Icc]; omega
  let shell : ℕ → Finset (Fin (d + 1) → ℤ) := fun m ↦ box m \ box (m - 1)
  have hshell_card : ∀ m : ℕ, 1 ≤ m →
      ((shell m).card : ℝ) ≤ 2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * (m : ℝ) ^ d := fun m hm ↦ by
    have hsub : box (m - 1) ⊆ box m := fun q hq ↦ by
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hq ⊢
      intro j; obtain ⟨h1, h2⟩ := hq j; omega
    have hcast : ((shell m).card : ℝ) =
        ((2 * m + 1 : ℕ) : ℝ) ^ (d + 1) - ((2 * (m - 1) + 1 : ℕ) : ℝ) ^ (d + 1) := by
      rw [Finset.card_sdiff_of_subset hsub, hbox_card m, hbox_card (m - 1),
        Nat.cast_sub (Nat.pow_le_pow_left (by omega) _), Nat.cast_pow, Nat.cast_pow]
    have h2m : ((2 * (m - 1) + 1 : ℕ) : ℝ) = (2 * (m : ℝ) + 1) - 2 := by
      have h' : ((2 * (m - 1) + 1 : ℕ) : ℝ) + 2 = 2 * (m : ℝ) + 1 := by
        exact_mod_cast (show 2 * (m - 1) + 1 + 2 = 2 * m + 1 by omega)
      linarith
    have hgeom : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
        a ^ (d + 1) - b ^ (d + 1) ≤ (a - b) * ((d : ℝ) + 1) * a ^ d := fun a b hb hba ↦ by
      have hmul : (∑ i ∈ Finset.range (d + 1), a ^ i * b ^ (d - i)) * (a - b) =
          a ^ (d + 1) - b ^ (d + 1) := by
        simpa [Nat.add_sub_cancel] using geom_sum₂_mul a b (d + 1)
      have hsum : ∑ i ∈ Finset.range (d + 1), a ^ i * b ^ (d - i) ≤
          ∑ _i ∈ Finset.range (d + 1), a ^ d := Finset.sum_le_sum fun i hi ↦ by
        have hi' : i < d + 1 := Finset.mem_range.mp hi
        have h1 : a ^ i * b ^ (d - i) ≤ a ^ i * a ^ (d - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba _) (pow_nonneg (hb.trans hba) _)
        rwa [← pow_add, show i + (d - i) = d by omega] at h1
      calc a ^ (d + 1) - b ^ (d + 1)
          = (∑ i ∈ Finset.range (d + 1), a ^ i * b ^ (d - i)) * (a - b) := hmul.symm
        _ ≤ (∑ _i ∈ Finset.range (d + 1), a ^ d) * (a - b) :=
            mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hba)
        _ = (a - b) * ((d : ℝ) + 1) * a ^ d := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]; ring
    have ha_le : (2 * (m : ℝ) + 1) ≤ 3 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [hcast, show ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 by push_cast; ring]
    calc (2 * (m : ℝ) + 1) ^ (d + 1) - ((2 * (m - 1) + 1 : ℕ) : ℝ) ^ (d + 1)
        ≤ (2 * (m : ℝ) + 1 - ((2 * (m - 1) + 1 : ℕ) : ℝ)) * ((d : ℝ) + 1) *
            (2 * (m : ℝ) + 1) ^ d := hgeom _ _ (by positivity) (by linarith)
      _ = 2 * ((d : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ d := by rw [h2m]; ring
      _ ≤ 2 * ((d : ℝ) + 1) * (3 * (m : ℝ)) ^ d := by gcongr
      _ = 2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * (m : ℝ) ^ d := by rw [mul_pow]; ring
  have hnorm_shell : ∀ m : ℕ, 1 ≤ m → ∀ q ∈ shell m,
      ‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖ = (m : ℝ) := fun m hm q hq ↦ by
    simp only [shell, Finset.mem_sdiff, box, Fintype.mem_piFinset, Finset.mem_Icc] at hq
    obtain ⟨hin, hout⟩ := hq
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg m)).mpr fun j ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by exact_mod_cast (hin j).1, by exact_mod_cast (hin j).2⟩
    · push Not at hout; obtain ⟨j, hj⟩ := hout
      have hge : (m : ℤ) ≤ |q j| := by
        have h1 := hin j
        by_cases hneg : q j < -((m - 1 : ℕ) : ℤ)
        · have : q j = -(m : ℤ) := by omega
          rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
        · push Not at hneg
          have : q j = (m : ℤ) := by have := hj hneg; omega
          rw [this, abs_of_nonneg (Nat.cast_nonneg m)]
      exact (show (m : ℝ) ≤ |(q j : ℝ)| by exact_mod_cast hge).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i : Fin (d + 1) ↦ (q i : ℝ)) j)
  let M_set : Finset ℕ := Finset.Icc 1 (N - 1)
  have hsub_biUnion : intShellFinset d K ⊆ M_set.biUnion shell := by
    intro q hq
    obtain ⟨hq0, hqK⟩ := mem_intShellFinset_iff.mp hq
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
      (fun j ↦ |q j|) Finset.univ_nonempty
    let m : ℕ := (q j₀).natAbs
    have hm_int : (m : ℤ) = |q j₀| := Int.natCast_natAbs (q j₀)
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      apply hq0; ext j
      have h1 : |q j| ≤ |q j₀| := hj₀ j (Finset.mem_univ j)
      have h2 : |q j₀| = 0 := by omega
      exact abs_eq_zero.mp (le_antisymm (h1.trans h2.le) (abs_nonneg (q j)))
    have hm_lt : (m : ℝ) < K := by
      have hm_eq : (m : ℝ) = |(q j₀ : ℝ)| := by exact_mod_cast hm_int
      have hle : |(q j₀ : ℝ)| ≤ ‖fun i : Fin (d + 1) ↦ (q i : ℝ)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i : Fin (d + 1) ↦ (q i : ℝ)) j₀
      linarith
    have hm_le_N1 : m ≤ N - 1 := by have : m < N := Nat.lt_ceil.mpr hm_lt; omega
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le_N1⟩, ?_⟩
    simp only [shell, Finset.mem_sdiff, box, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun j ↦ abs_le.mp (by have := hj₀ j (Finset.mem_univ j); omega), ?_⟩
    push Not; exact ⟨j₀, fun hlo ↦ by omega⟩
  have hM_card : (M_set.card : ℝ) ≤ K := by
    by_cases hN0 : N = 0
    · simp [M_set, hN0, hK]
    · rw [show M_set.card = N - 1 by simp [M_set]]
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
      linarith [Nat.ceil_lt_add_one hK]
  have hbiUnion_le : ∀ (s : Finset ℕ),
      ∑ q ∈ s.biUnion shell, (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ)) ≤
        ∑ m ∈ s, ∑ q ∈ shell m, (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ)) := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion :
          ∑ q ∈ shell a ∪ s.biUnion shell, (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ)) ≤
            ∑ q ∈ shell a, (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ)) +
              ∑ q ∈ s.biUnion shell, (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ)) := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg (s := shell a ∩ s.biUnion shell)
          (f := fun q ↦ (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ))) fun _ _ ↦ by positivity]
      exact hunion.trans (add_le_add le_rfl ih)
  calc ∑ q ∈ intShellFinset d K, (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ))
      ≤ ∑ q ∈ M_set.biUnion shell, (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_biUnion fun _ _ _ ↦ by positivity
    _ ≤ ∑ m ∈ M_set, ∑ q ∈ shell m, (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ)) :=
        hbiUnion_le M_set
    _ ≤ ∑ _m ∈ M_set, (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d) := Finset.sum_le_sum fun m hm ↦ by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hsum_eq : ∑ q ∈ shell m, (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ)) =
            ((shell m).card : ℝ) * ((m : ℝ) ^ d)⁻¹ := by
          trans ∑ _q ∈ shell m, ((m : ℝ) ^ d)⁻¹
          · refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [hnorm_shell m hm1 q hq, Real.rpow_neg hm_pos.le, Real.rpow_natCast]
          · simp [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        calc ((shell m).card : ℝ) * ((m : ℝ) ^ d)⁻¹
            ≤ (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * (m : ℝ) ^ d) * ((m : ℝ) ^ d)⁻¹ :=
              mul_le_mul_of_nonneg_right (hshell_card m hm1) (by positivity)
          _ = 2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d := by
              rw [mul_assoc, mul_inv_cancel₀ (pow_pos hm_pos d).ne', mul_one]
    _ = (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d) * (M_set.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d) * K := by gcongr

end IntegerShellSum

/-! ### Metrical Visibility Theorem -/

section MetricalTheorem

/-- The visibility exponent excess `σ_d(k) := d ^ 2 * (d + 1) / (k - d ^ 2)` for `k` grids in
`ℝ^{d+1}`. -/
noncomputable def sigmaD (d k : ℕ) : ℝ :=
  (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2)

/-- Definitional unfolding of `sigmaD`. -/
theorem sigmaD_def (d k : ℕ) :
    sigmaD d k = (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2) := rfl

/-- For `1 ≤ d` and `d ^ 2 < k`, `0 < sigmaD d k`. -/
theorem sigmaD_pos {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 < k) : 0 < sigmaD d k := by
  rw [sigmaD_def]
  have hk' : (d : ℝ) ^ 2 < (k : ℝ) := by exact_mod_cast hk
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  exact div_pos (by positivity) (sub_pos.mpr hk')

/-- For `1 ≤ d` and `d ^ 2 < k`, `sigmaD d k ≤ d ^ 2 * (d + 1)`. -/
theorem sigmaD_le {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 < k) :
    sigmaD d k ≤ (d : ℝ) ^ 2 * ((d : ℝ) + 1) := by
  rw [sigmaD_def]
  have h1 : (1 : ℝ) ≤ (k : ℝ) - (d : ℝ) ^ 2 := by
    have h' : (d : ℝ) ^ 2 + 1 ≤ (k : ℝ) := by exact_mod_cast (show d ^ 2 + 1 ≤ k by omega)
    linarith
  exact div_le_self (by positivity) h1

private lemma sum_piFinset_prod_eq_pow {α : Type*} (k : ℕ) (s : Finset α) (g : α → ℝ) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin k ↦ s), ∏ i : Fin k, g (q i) = (∑ x ∈ s, g x) ^ k := by
  have h := Finset.prod_univ_sum (t := fun _ : Fin k ↦ s) (f := fun (_ : Fin k) (x : α) ↦ g x)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h; exact h.symm

private noncomputable def dyadicBadCutoff (d : ℕ) (U₁ : ℝ) (f : ℝ → ℝ) (l : ℕ) : ℝ :=
  U₁ * (2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (d : ℝ))

private noncomputable def dyadicBadRadius (d : ℕ) (U₂ : ℝ) (f : ℝ → ℝ) (l : ℕ)
    (q : Fin (d + 1) → ℤ) : ℝ :=
  U₂ / (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖ * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ ((1 : ℝ) / (d : ℝ)))

private noncomputable def dyadicBadSet {d k : ℕ}
    (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (D : ℕ → Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (U₁ U₂ : ℝ) (f : ℝ → ℝ) (l : ℕ) :
    Set (Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) :=
  ⋃ b ∈ D l, ⋃ q ∈ (Fintype.piFinset fun _ : Fin k ↦
      intShellFinset d (dyadicBadCutoff d U₁ f l)),
    badRotationSet b M q (fun i ↦ dyadicBadRadius d U₂ f l (q i))

private lemma metrical_badSet_measure_le {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 < k)
    {δ C_cov U₁ U₂ : ℝ} (hδ : 0 < δ) (hCcov_pos : 0 < C_cov) (hU₁_pos : 0 < U₁)
    (hU₂_pos : 0 < U₂) (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    {D : ℕ → Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    (hD_card : ∀ l : ℕ, (2 : ℝ) ^ (-(l : ℤ)) /
        ((2 : ℝ) ^ (-(l : ℤ))) ^ (-(d : ℝ) - (sigmaD d k + δ)) < 1 →
      ((D l).card : ℝ) ≤ C_cov * ((2 : ℝ) ^ (-(l : ℤ)) /
        ((2 : ℝ) ^ (-(l : ℤ))) ^ (-(d : ℝ) - (sigmaD d k + δ))) ^ (-(d : ℝ))) :
    let lam : ℝ := sigmaD d k + δ
    let f : ℝ → ℝ := fun ε ↦ ε ^ (-(d : ℝ) - lam)
    let e : ℝ := (d : ℝ) * (1 + lam + (d : ℝ)) - (k : ℝ) * lam / (d : ℝ)
    let C_tot : ℝ := C_cov * (U₂ ^ d * (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d) * U₁) ^ k
    ∀ l : ℕ, 1 ≤ l →
      MeasureTheory.Measure.pi
          (fun _ : Fin k ↦ Matrix.SpecialOrthogonalGroup.haarProbMeasure (d + 1))
          (dyadicBadSet M D U₁ U₂ f l) ≤
        ENNReal.ofReal (C_tot * (2 : ℝ) ^ ((l : ℝ) * e)) := by
  intro lam f e C_tot l hl
  let K : ℕ → ℝ := dyadicBadCutoff d U₁ f
  let η : ℕ → (Fin (d + 1) → ℤ) → ℝ := dyadicBadRadius d U₂ f
  let A : ℕ → Set (Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) :=
    dyadicBadSet M D U₁ U₂ f
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlam_pos : 0 < lam := add_pos (sigmaD_pos hd hk) hδ
  have hfl_pos : 0 < f ((2 : ℝ) ^ (-(l : ℤ))) := Real.rpow_pos_of_pos (by positivity) _
  have hf_dyadic : f ((2 : ℝ) ^ (-(l : ℤ))) = (2 : ℝ) ^ ((l : ℝ) * ((d : ℝ) + lam)) := by
    dsimp only [f]; rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
  have hrad_lt1 : (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))) < 1 := by
    rw [hf_dyadic, div_lt_one (by positivity), ← Real.rpow_intCast]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have : (0 : ℝ) < (l : ℝ) * ((d : ℝ) + lam) := mul_pos (by linarith) (by linarith)
      push_cast; linarith)
  let Qtuple := Fintype.piFinset fun _ : Fin k ↦ intShellFinset d (K l)
  let μk := MeasureTheory.Measure.pi
    (fun _ : Fin k ↦ Matrix.SpecialOrthogonalGroup.haarProbMeasure (d + 1))
  let C_shell : ℝ := 2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d
  have hsub1 : μk (A l) ≤ ∑ b ∈ D l, ∑ q ∈ Qtuple, μk (badRotationSet b M q (fun i ↦ η l (q i))) :=
    (MeasureTheory.measure_biUnion_finset_le (D l) _).trans
      (Finset.sum_le_sum fun _ _ ↦ MeasureTheory.measure_biUnion_finset_le Qtuple _)
  have hterm : ∀ b ∈ D l, ∀ q ∈ Qtuple,
      μk (badRotationSet b M q (fun i ↦ η l (q i))) ≤
        ENNReal.ofReal (∏ i : Fin k, (η l (q i)) ^ d) := fun b _ q hq ↦ by
    have hq_mem : ∀ i, q i ≠ 0 := fun i ↦
      (mem_intShellFinset_iff.mp (Fintype.mem_piFinset.mp hq i)).1
    have hη_nonneg : ∀ i, 0 ≤ η l (q i) := fun i ↦ by dsimp only [η, dyadicBadRadius]; positivity
    refine (measure_badRotationSet_le hd b M q hq_mem (fun i ↦ η l (q i)) hη_nonneg).trans_eq ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ pow_nonneg (hη_nonneg i) d]
  have hsum_q : ∑ q ∈ Qtuple, ∏ i : Fin k, (η l (q i)) ^ d =
      (∑ q ∈ intShellFinset d (K l), (η l q) ^ d) ^ k :=
    sum_piFinset_prod_eq_pow k (intShellFinset d (K l)) (fun q ↦ (η l q) ^ d)
  have hsingle_sum : ∑ q ∈ intShellFinset d (K l), (η l q) ^ d ≤
      U₂ ^ d * (f ((2 : ℝ) ^ (-(l : ℤ))))⁻¹ * (C_shell * K l) := by
    have heq : ∑ q ∈ intShellFinset d (K l), (η l q) ^ d =
        U₂ ^ d * (f ((2 : ℝ) ^ (-(l : ℤ))))⁻¹ *
          ∑ q ∈ intShellFinset d (K l), (‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖) ^ (-(d : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_ne : q ≠ 0 := (mem_intShellFinset_iff.mp hq).1
      have hqn_pos : 0 < ‖fun j : Fin (d + 1) ↦ (q j : ℝ)‖ := by
        obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
          by_contra hall; push Not at hall; exact hq_ne (funext hall)
        exact lt_of_lt_of_le zero_lt_one ((show (1 : ℝ) ≤ |(q j : ℝ)| by
          exact_mod_cast Int.one_le_abs hj).trans (by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun r ↦ (q r : ℝ)) j))
      dsimp only [η, dyadicBadRadius]
      rw [div_pow, mul_pow, ← Real.rpow_natCast ((f _) ^ _), ← Real.rpow_mul hfl_pos.le,
        one_div_mul_cancel hd_pos.ne', Real.rpow_one, Real.rpow_neg hqn_pos.le,
        Real.rpow_natCast]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (sum_inv_norm_pow_le hd (by dsimp only [K, dyadicBadCutoff]; positivity)) (by positivity)
  have hD_bound : ((D l).card : ℝ) ≤ C_cov * ((2 : ℝ) ^ l * f ((2 : ℝ) ^ (-(l : ℤ)))) ^ d := by
    refine (hD_card l hrad_lt1).trans_eq ?_
    rw [Real.rpow_neg (div_pos (by positivity) hfl_pos).le, Real.rpow_natCast, ← inv_pow,
      inv_div, zpow_neg, zpow_natCast, div_inv_eq_mul]; ring
  have hη_nonneg_q : ∀ q, 0 ≤ η l q := fun q ↦ by dsimp only [η, dyadicBadRadius]; positivity
  have hreal_bound : ((D l).card : ℝ) * (∑ q ∈ intShellFinset d (K l), (η l q) ^ d) ^ k ≤
      C_tot * (2 : ℝ) ^ ((l : ℝ) * e) := by
    have h1 : ((D l).card : ℝ) * (∑ q ∈ intShellFinset d (K l), (η l q) ^ d) ^ k ≤
        (C_cov * ((2 : ℝ) ^ l * f ((2 : ℝ) ^ (-(l : ℤ)))) ^ d) *
          (U₂ ^ d * (f ((2 : ℝ) ^ (-(l : ℤ))))⁻¹ * (C_shell * K l)) ^ k :=
      mul_le_mul hD_bound (pow_le_pow_left₀
        (Finset.sum_nonneg fun q _ ↦ pow_nonneg (hη_nonneg_q q) d) hsingle_sum k)
        (pow_nonneg (Finset.sum_nonneg fun q _ ↦ pow_nonneg (hη_nonneg_q q) d) k) (by positivity)
    refine h1.trans_eq ?_
    have hf_exp : (f ((2 : ℝ) ^ (-(l : ℤ))))⁻¹ * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (d : ℝ)) =
        (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (-(1 : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hfl_pos]; congr 1; ring
    have hfactor : U₂ ^ d * (f ((2 : ℝ) ^ (-(l : ℤ))))⁻¹ * (C_shell * K l) =
        (U₂ ^ d * C_shell * U₁) *
          ((2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (-(1 : ℝ) / (d : ℝ))) := by
      dsimp only [K, dyadicBadCutoff]
      rw [show U₂ ^ d * (f ((2 : ℝ) ^ (-(l : ℤ))))⁻¹ * (C_shell * (U₁ * (2 : ℝ) ^ l *
        (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (d : ℝ)))) = (U₂ ^ d * C_shell * U₁) *
          ((2 : ℝ) ^ l * ((f ((2 : ℝ) ^ (-(l : ℤ))))⁻¹ *
            (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (d : ℝ)))) by ring, hf_exp]
    have hpow_comb : ((2 : ℝ) ^ l) ^ d * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ d *
          (((2 : ℝ) ^ l) ^ k * ((f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (-(1 : ℝ) / (d : ℝ))) ^ k) =
        (2 : ℝ) ^ ((l : ℝ) * e) := by
      rw [hf_dyadic]; simp only [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1; dsimp only [e]; field_simp [hd_pos.ne']; ring
    rw [hfactor]
    calc C_cov * ((2 : ℝ) ^ l * f ((2 : ℝ) ^ (-(l : ℤ)))) ^ d *
          ((U₂ ^ d * C_shell * U₁) *
            ((2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (-(1 : ℝ) / (d : ℝ)))) ^ k
        = C_cov * (U₂ ^ d * C_shell * U₁) ^ k *
            (((2 : ℝ) ^ l) ^ d * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ d *
              (((2 : ℝ) ^ l) ^ k * ((f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (-(1 : ℝ) / (d : ℝ))) ^ k)) := by
          simp only [mul_pow]; ring
      _ = C_tot * (2 : ℝ) ^ ((l : ℝ) * e) := by dsimp only [C_tot]; rw [hpow_comb]
  have hsum_ofReal : ∑ _b ∈ D l, ∑ q ∈ Qtuple, ENNReal.ofReal (∏ i : Fin k, (η l (q i)) ^ d) =
      ENNReal.ofReal (((D l).card : ℝ) * (∑ q ∈ intShellFinset d (K l), (η l q) ^ d) ^ k) := by
    have hinner : ∑ q ∈ Qtuple, ENNReal.ofReal (∏ i : Fin k, (η l (q i)) ^ d) =
        ENNReal.ofReal ((∑ q ∈ intShellFinset d (K l), (η l q) ^ d) ^ k) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦
        Finset.prod_nonneg fun i _ ↦ pow_nonneg (hη_nonneg_q (q i)) d), hsum_q]
    simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  calc μk (A l)
      ≤ ∑ b ∈ D l, ∑ q ∈ Qtuple, μk (badRotationSet b M q (fun i ↦ η l (q i))) := hsub1
    _ ≤ ∑ _b ∈ D l, ∑ q ∈ Qtuple, ENNReal.ofReal (∏ i : Fin k, (η l (q i)) ^ d) :=
        Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun q hq ↦ hterm b hb q hq
    _ = ENNReal.ofReal (((D l).card : ℝ) * (∑ q ∈ intShellFinset d (K l), (η l q) ^ d) ^ k) :=
        hsum_ofReal
    _ ≤ ENNReal.ofReal (C_tot * (2 : ℝ) ^ ((l : ℝ) * e)) := ENNReal.ofReal_le_ofReal hreal_bound

private lemma metrical_badSet_summable {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 < k)
    {δ C_cov U₁ U₂ : ℝ} (hδ : 0 < δ) (hCcov_pos : 0 < C_cov) (hU₁_pos : 0 < U₁)
    (hU₂_pos : 0 < U₂) (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    {D : ℕ → Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    (hD_card : ∀ l : ℕ, (2 : ℝ) ^ (-(l : ℤ)) /
        ((2 : ℝ) ^ (-(l : ℤ))) ^ (-(d : ℝ) - (sigmaD d k + δ)) < 1 →
      ((D l).card : ℝ) ≤ C_cov * ((2 : ℝ) ^ (-(l : ℤ)) /
        ((2 : ℝ) ^ (-(l : ℤ))) ^ (-(d : ℝ) - (sigmaD d k + δ))) ^ (-(d : ℝ))) :
    let lam : ℝ := sigmaD d k + δ
    let f : ℝ → ℝ := fun ε ↦ ε ^ (-(d : ℝ) - lam)
    ∑' l : ℕ, MeasureTheory.Measure.pi
      (fun _ : Fin k ↦ Matrix.SpecialOrthogonalGroup.haarProbMeasure (d + 1))
      (dyadicBadSet M D U₁ U₂ f l) ≠ ⊤ := by
  intro lam f
  let A : ℕ → Set (Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) :=
    dyadicBadSet M D U₁ U₂ f
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let e : ℝ := (d : ℝ) * (1 + lam + (d : ℝ)) - (k : ℝ) * lam / (d : ℝ)
  have he_neg : e < 0 := by
    dsimp only [e, lam]
    have hkd : (0 : ℝ) < (k : ℝ) - (d : ℝ) ^ 2 := by
      have hk' : (d : ℝ) ^ 2 < (k : ℝ) := by exact_mod_cast hk
      linarith
    have hmul : (d : ℝ) ^ 2 * ((d : ℝ) + 1) < (sigmaD d k + δ) * ((k : ℝ) - (d : ℝ) ^ 2) := by
      rw [sigmaD_def, add_mul, div_mul_cancel₀ _ hkd.ne']; linarith [mul_pos hδ hkd]
    have hlt := (lt_div_iff₀ hd_pos).mpr
      (show (d : ℝ) * (1 + (sigmaD d k + δ) + (d : ℝ)) * (d : ℝ) < (k : ℝ) * (sigmaD d k + δ) by
        nlinarith)
    linarith
  let C_tot : ℝ := C_cov * (U₂ ^ d * (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d) * U₁) ^ k
  have hmeas_le := metrical_badSet_measure_le hd hk hδ hCcov_pos hU₁_pos hU₂_pos M hD_card
  let r : ℝ := (2 : ℝ) ^ e
  have hgeom : Summable (fun l : ℕ ↦ (1 + C_tot) * r ^ l) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two he_neg)).mul_left (1 + C_tot)
  have hle_all : ∀ l : ℕ, MeasureTheory.Measure.pi
      (fun _ : Fin k ↦ Matrix.SpecialOrthogonalGroup.haarProbMeasure (d + 1)) (A l) ≤
      ENNReal.ofReal ((1 + C_tot) * r ^ l) := fun l ↦ by
    by_cases hl : 1 ≤ l
    · refine (hmeas_le l hl).trans (ENNReal.ofReal_le_ofReal ?_)
      have hr_pow : r ^ l = (2 : ℝ) ^ ((l : ℝ) * e) := by
        dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
      rw [hr_pow]; nlinarith [Real.rpow_pos_of_pos zero_lt_two ((l : ℝ) * e)]
    · have hl0 : l = 0 := by omega
      subst hl0
      calc MeasureTheory.Measure.pi
            (fun _ : Fin k ↦ Matrix.SpecialOrthogonalGroup.haarProbMeasure (d + 1)) (A 0) ≤ 1 :=
            MeasureTheory.prob_le_one
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal ((1 + C_tot) * r ^ 0) :=
            ENNReal.ofReal_le_ofReal (by
              simp only [pow_zero, mul_one, le_add_iff_nonneg_right]; positivity)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_all)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
  exact ENNReal.ofReal_ne_top

/-- **Metrical Visibility Theorem (uniform `(d, δ)`-constant form)**: for `1 ≤ d` and `0 < δ`,
there exists a positive constant `C` depending ONLY on `d` and `δ` such that for every `d ^ 2 < k`
and `M : Fin k → GL_{d+1}(ℝ)`, with `μ_k` the `k`-fold product of normalized Haar measure on
`SO(d + 1)`, for `μ_k`-almost every `R : Fin k → SO(d + 1)` and EVERY translation tuple
`g : Fin k → ℝ^{d+1}`, the grid union `⋃ i, (R_i M_i · ℤ^{d+1} + g_i)` admits a visibility
function `V` with `V ε ≤ C * ε ^ (-d - sigmaD d k - δ)` for all sufficiently small `ε > 0`. -/
theorem metrical_theorem {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ}, d ^ 2 < k →
        ∀ (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ),
          ∀ᵐ R ∂(MeasureTheory.Measure.pi
              (fun _ : Fin k ↦ Matrix.SpecialOrthogonalGroup.haarProbMeasure (d + 1))),
            ∀ g : Fin k → EuclideanSpace ℝ (Fin (d + 1)),
              ∃ V : ℝ → ℝ, IsVisibilityFunction (gridUnion (fun i ↦ rotMulGL (R i) (M i)) g) V ∧
                ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, V ε ≤ C * ε ^ (-(d : ℝ) - sigmaD d k - δ) := by
  classical
  let C_unif : ℝ := (2 : ℝ) ^ (1 + (d : ℝ) + (d : ℝ) ^ 2 * ((d : ℝ) + 1) + δ)
  refine ⟨C_unif, by positivity, fun {k} hk M ↦ ?_⟩
  have hk_pos : 1 ≤ k := by have := Nat.one_le_pow 2 d hd; omega
  let lam : ℝ := sigmaD d k + δ
  have hlam_pos : 0 < lam := add_pos (sigmaD_pos hd hk) hδ
  let f : ℝ → ℝ := fun ε ↦ ε ^ (-(d : ℝ) - lam)
  let C_f : ℝ := (2 : ℝ) ^ ((d : ℝ) + lam)
  have h2Cf_le : 2 * C_f ≤ C_unif := by
    dsimp only [C_f, C_unif, lam]
    calc (2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) + (sigmaD d k + δ))
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((d : ℝ) + (sigmaD d k + δ)) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + ((d : ℝ) + (sigmaD d k + δ))) := (Real.rpow_add zero_lt_two _ _).symm
      _ ≤ (2 : ℝ) ^ (1 + (d : ℝ) + (d : ℝ) ^ 2 * ((d : ℝ) + 1) + δ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [sigmaD_le hd hk])
  have hf_pos : ∀ ε > 0, 0 < f ε := fun ε hε ↦ Real.rpow_pos_of_pos hε _
  have hf_anti : AntitoneOn f (Set.Ioi 0) := fun x hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith [show (0 : ℝ) < (d : ℝ) by positivity])
  have hf_double : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, f (ε / 2) ≤ C_f * f ε := fun ε hε ↦ by
    dsimp only [f, C_f]
    rw [Real.div_rpow hε.1.le zero_le_two, show -(d : ℝ) - lam = -((d : ℝ) + lam) by ring,
      Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  obtain ⟨U₁, U₂, hU₁_pos, hU₂_pos, hprop⟩ := complicated_proposition_uniform hd hk_pos M
  obtain ⟨C_cov, hCcov_pos, hcov_all⟩ := exists_biSphericalCap_cover_le hd
  let rad : ℕ → ℝ := fun l ↦ (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ)))
  have hD_exists : ∀ l : ℕ, ∃ D : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      (rad l < 1 →
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ⊆
          ⋃ b ∈ D, Metric.biSphericalCap b (rad l)) ∧
      (rad l < 1 → (D.card : ℝ) ≤ C_cov * (rad l) ^ (-(d : ℝ))) := fun l ↦ by
    by_cases hlt : rad l < 1
    · obtain ⟨D, hc, hcard⟩ :=
        hcov_all (rad l) ⟨div_pos (by positivity) (hf_pos _ (by positivity)), hlt⟩
      exact ⟨D, fun _ ↦ hc, fun _ ↦ hcard⟩
    · exact ⟨∅, fun h ↦ absurd h hlt, fun h ↦ absurd h hlt⟩
  choose D hD_cov hD_card using hD_exists
  let A : ℕ → Set (Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) :=
    dyadicBadSet M D U₁ U₂ f
  have htsum_ne_top := metrical_badSet_summable hd hk hδ hCcov_pos hU₁_pos hU₂_pos M hD_card
  have hae : ∀ᵐ R ∂(MeasureTheory.Measure.pi
        (fun _ : Fin k ↦ Matrix.SpecialOrthogonalGroup.haarProbMeasure (d + 1))),
      R ∉ Filter.limsup A Filter.atTop :=
    MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne_top)
  filter_upwards [hae] with R hR g
  by_contra hno
  have hnot_cf : ¬ ∃ V : ℝ → ℝ,
      IsVisibilityFunction (gridUnion (fun i ↦ rotMulGL (R i) (M i)) g) V ∧
        ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo 0 ε₁, V ε ≤ 2 * C_f * f ε := fun ⟨V, hV, ε₁, hε₁, hbd⟩ ↦
    hno ⟨V, hV, ε₁, hε₁, fun ε hε ↦ (hbd ε hε).trans
      ((mul_le_mul_of_nonneg_right h2Cf_le (hf_pos ε hε.1).le).trans_eq (by
        dsimp only [f, lam]; congr 2; ring))⟩
  have hinf := hprop hf_pos hf_anti (by positivity) zero_lt_one hf_double
    (fun l ↦ (D l : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))
    (fun l hlt ↦ by simpa only [Finset.mem_coe] using hD_cov l hlt) R g hnot_cf
  apply hR; rw [Filter.limsup_eq_iInf_iSup_of_nat]
  refine Set.mem_iInter.mpr fun N ↦ ?_
  obtain ⟨l, ⟨b, hbD, q, hq_ne, hq_norm, hq_dist⟩, hlgt⟩ := hinf.exists_gt N
  refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hlgt.le,
    Set.mem_iUnion₂.mpr ⟨b, Finset.mem_coe.mp hbD, Set.mem_iUnion₂.mpr ⟨q,
      Fintype.mem_piFinset.mpr fun i ↦ mem_intShellFinset_iff.mpr ⟨hq_ne i, hq_norm i⟩,
      fun i ↦ ⟨toLp_rotMulGL_mulVec_ne_zero (R i) (M i) (hq_ne i), hq_dist i (hq_ne i)⟩⟩⟩⟩⟩

/-- **Metrical Visibility Theorem (`IsBigO` and `IsDenseForest` form)**: for `1 ≤ d`, `d ^ 2 < k`,
`M : Fin k → GL_{d+1}(ℝ)`, and `0 < δ`, for `μ_k`-almost every `R : Fin k → SO(d + 1)` and every
`g : Fin k → ℝ^{d+1}`, the union of grids `⋃ i, (R_i M_i · ℤ^{d+1} + g_i)` is a dense forest
admitting a visibility function `V =O[𝓝[>] 0] (fun ε ↦ ε ^ (-d - sigmaD d k - δ))`. -/
theorem metrical_theorem_isBigO {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 < k)
    (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ R ∂(MeasureTheory.Measure.pi
        (fun _ : Fin k ↦ Matrix.SpecialOrthogonalGroup.haarProbMeasure (d + 1))),
      ∀ g : Fin k → EuclideanSpace ℝ (Fin (d + 1)),
        IsDenseForest (gridUnion (fun i ↦ rotMulGL (R i) (M i)) g) ∧
        ∃ V : ℝ → ℝ, IsVisibilityFunction (gridUnion (fun i ↦ rotMulGL (R i) (M i)) g) V ∧
          V =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-(d : ℝ) - sigmaD d k - δ)) := by
  obtain ⟨C, _, hae⟩ := metrical_theorem hd hδ
  filter_upwards [hae hk M] with R hR g
  obtain ⟨V, hV, ε₀, hε₀, hbd⟩ := hR g
  refine ⟨⟨V, hV⟩, V, hV, ?_⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩; rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hε₀] with ε hε_lt hε_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hV ε hε_pos).1,
    abs_of_pos (Real.rpow_pos_of_pos hε_pos _)]
  exact hbd ε ⟨hε_pos, hε_lt⟩

end MetricalTheorem

/-! ### Non-Vacuity Witnesses -/

/-- Domain-authentic positive and negative witnesses for `badRotationSet`, `intShellFinset`, and
`sigmaD`: on `ℝ²` (`d = 1`, `k = 2`), `sigmaD 1 2 = 2`, the identity rotation lies in
`badRotationSet e₀ 1 e₀ (1/2)` whereas a quarter-turn rotation does not, and `intShellFinset 1 2`
contains `(1, 0)` while excluding `0` and `(2, 0)`. -/
theorem exists_metricalTheory_witnesses :
    sigmaD 1 2 = 2 ∧
    (∃ (R₁ R₂ : Fin 2 → Matrix.specialOrthogonalGroup (Fin 2) ℝ),
      R₁ ∈ badRotationSet ⟨EuclideanSpace.single 0 1, by simp⟩
        (fun _ : Fin 2 ↦ (1 : Matrix.GeneralLinearGroup (Fin 2) ℝ))
        (fun _ : Fin 2 ↦ ![1, 0]) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∧
      R₂ ∉ badRotationSet ⟨EuclideanSpace.single 0 1, by simp⟩
        (fun _ : Fin 2 ↦ (1 : Matrix.GeneralLinearGroup (Fin 2) ℝ))
        (fun _ : Fin 2 ↦ ![1, 0]) (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) ∧
    ((![1, 0] : Fin 2 → ℤ) ∈ intShellFinset 1 2 ∧
      (0 : Fin 2 → ℤ) ∉ intShellFinset 1 2 ∧
      (![2, 0] : Fin 2 → ℤ) ∉ intShellFinset 1 2) := by
  let R90 : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0,
      by rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; simp⟩
  have h10_ne : (![1, 0] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by
    have := congrFun h 0; norm_num at this
  refine ⟨by norm_num [sigmaD_def], ⟨fun _ ↦ 1, fun _ ↦ R90, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    have hvec : WithLp.toLp 2 (((1 : Matrix.specialOrthogonalGroup (Fin 2) ℝ).1 *
        (1 : Matrix.GeneralLinearGroup (Fin 2) ℝ).1).mulVec
        (fun j ↦ ((![1, 0] : Fin 2 → ℤ) j : ℝ))) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    have hne : WithLp.toLp 2 (((1 : Matrix.specialOrthogonalGroup (Fin 2) ℝ).1 *
        (1 : Matrix.GeneralLinearGroup (Fin 2) ℝ).1).mulVec
        (fun j ↦ ((![1, 0] : Fin 2 → ℤ) j : ℝ))) ≠ 0 := by rw [hvec]; simp
    refine ⟨hne, ?_⟩
    have hmk : Projectivization.mk ℝ
        (WithLp.toLp 2 (((1 : Matrix.specialOrthogonalGroup (Fin 2) ℝ).1 *
          (1 : Matrix.GeneralLinearGroup (Fin 2) ℝ).1).mulVec
          (fun j ↦ ((![1, 0] : Fin 2 → ℤ) j : ℝ)))) hne =
        Projectivization.mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp) :=
      (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul]; exact hvec.symm⟩
    rw [hmk]; simp [Projectivization.sineDist_self]
  · intro hmem
    obtain ⟨hne, hlt⟩ := hmem 0
    have hvec : WithLp.toLp 2 ((R90.1 * (1 : Matrix.GeneralLinearGroup (Fin 2) ℝ).1).mulVec
        (fun j ↦ ((![1, 0] : Fin 2 → ℤ) j : ℝ))) = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext j; fin_cases j <;> simp [R90, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hmk : Projectivization.mk ℝ
        (WithLp.toLp 2 ((R90.1 * (1 : Matrix.GeneralLinearGroup (Fin 2) ℝ).1).mulVec
          (fun j ↦ ((![1, 0] : Fin 2 → ℤ) j : ℝ)))) hne =
        Projectivization.mk ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp) :=
      (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul]; exact hvec.symm⟩
    rw [hmk, show Projectivization.mk ℝ (⟨EuclideanSpace.single 0 1, by simp⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).1 _ =
        Projectivization.mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp) from rfl,
      Projectivization.sineDist_euclidean_basis_zero_one] at hlt
    norm_num at hlt
  · rw [mem_intShellFinset_iff]
    refine ⟨h10_ne, (pi_norm_lt_iff zero_lt_two).mpr fun j ↦ ?_⟩
    fin_cases j <;> norm_num
  · simp [mem_intShellFinset_iff]
  · rw [mem_intShellFinset_iff]; rintro ⟨_, hlt⟩
    have h0 := lt_of_le_of_lt
      (norm_le_pi_norm (fun j : Fin 2 ↦ ((![2, 0] : Fin 2 → ℤ) j : ℝ)) 0) hlt
    norm_num at h0

end Papers.arxiv_2303_14719

end
