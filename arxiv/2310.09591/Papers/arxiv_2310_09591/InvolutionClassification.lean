module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Dimitrov, Charles Paquette, David
   Wehlau, Tianyuan Xu, "Idempotents in the group algebra of the infinite dihedral group",
   arXiv:2310.09591, https://arxiv.org/abs/2310.09591. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2310_09591.LaurentFactorization
public import Papers.arxiv_2310_09591.MatrixEmbedding
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Classification of Involutions and Idempotents in the Infinite Dihedral Group Algebra

Classifies conjugacy classes of involutions, idempotents, and primitive idempotents in
$R = K[D_\infty]$ (`MonoidAlgebra K (DihedralGroup 0)`) over any field $K$ with $(2 : K) \neq 0$,
linking `MonoidAlgebra.dihedMatrixEmbed` to `Papers.arxiv_2310_09591.LaurentFactorization`.

## Main declarations

* **Bridge, units, and rational conjugator**: `dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix`,
  `dihedMatrixEmbed_eq_twistingMatrix`, `mem_range_dihedMatrixEmbed_iff_isTwistedBlock`,
  `dihedStdInvolution`, `isUnit_dihedMatrixEmbed_iff`,
  `exists_conjMatrixFrac_mem_range_dihedMatrixEmbed`.
* **Involutions**: `dihedInvolutionRep`, `isConj_dihedInvolutionRep_iff`,
  `existsUnique_dihedInvolutionRep_isConj`, `dihedInvolutionConjClassesEquiv`,
  `card_involution_conjClasses`, `setOf_involution_conjClasses_eq`.
* **Source erratum disproofs & idempotents**: `dihedIdemE_sq_ne_one`,
  `one_sub_dihedIdemE_sq_ne_one`, `dihedIdemE'_sq_ne_one`, `one_sub_dihedIdemE'_sq_ne_one`,
  `not_exists_sq_eq_one_isConj_dihedIdemE`, `not_setOf_involution_conjClasses_eq_literal_main`,
  `not_setOf_involution_conjClasses_eq_literal_main_algClosureRat`,
  `not_forall_isAlgClosed_involution_conjClasses_eq_literal_main`, `not_isIdempotentElem_neg_one`,
  `dihedIdempotentRep`, `isConj_dihedIdempotentRep_iff`, `existsUnique_dihedIdempotentRep_isConj`,
  `dihedIdempotentConjClassesEquiv`, `card_idempotent_conjClasses`,
  `setOf_idempotent_conjClasses_eq`.
* **Primitive idempotents & witnesses**: `trace_dihedMatrixEmbed_of_isIdempotentElem`,
  `isPrimitiveIdempotent_iff_ne_zero_and_ne_one`, `dihedPrimIdem`,
  `isPrimitiveIdempotent_dihedPrimIdem`, `isConj_dihedPrimIdem_iff`,
  `existsUnique_dihedPrimIdem_isConj`, `dihedPrimIdemConjClassesEquiv`,
  `card_primitiveIdempotent_conjClasses`, `setOf_primitiveIdempotent_conjClasses_eq`,
  `dihedNontrivialInvolution`, `dihedNontrivialPrimIdem`,
  `dihedNontrivialInvolution_algClosureRat_spec`.

## Source correspondence

* `\label{thm:main}` (`inv.tex` lines 152–155), `\label{th2.44}` (lines 216–238, 471–474),
  primitive idempotent corollary (lines 247–249, 472–474), `\label{u eps theta}` (lines 280–293),
  and `\label{PropositionInvolutions}` (lines 380–469).
-/

public section

namespace Papers.arxiv_2310_09591

namespace MonoidAlgebra

/-! ### Bridge to `LaurentPolynomial.twistingMatrix` and unit reflection -/

section MatrixBridge

variable {K : Type*} [CommSemiring K]

/-- On `dihedOfLaurent K f g`, `dihedMatrixEmbed K` agrees with
`LaurentPolynomial.twistingMatrix f g`. -/
theorem dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix (f g : LaurentPolynomial K) :
    dihedMatrixEmbed K (dihedOfLaurent K f g) = LaurentPolynomial.twistingMatrix f g := by
  rw [dihedMatrixEmbed_dihedOfLaurent, LaurentPolynomial.twistingMatrix_def]

/-- Every `u` in $K[D_\infty]$ embeds via `dihedMatrixEmbed K` as the `twistingMatrix` of
`dihedLaurentDecomp K u`. -/
theorem dihedMatrixEmbed_eq_twistingMatrix (u : MonoidAlgebra K (DihedralGroup 0)) :
    dihedMatrixEmbed K u =
      LaurentPolynomial.twistingMatrix (dihedLaurentDecomp K u).1 (dihedLaurentDecomp K u).2 := by
  conv_lhs => rw [← dihedOfLaurent_dihedLaurentDecomp u]
  exact dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix _ _

/-- A $2 \times 2$ Laurent matrix lies in `(dihedMatrixEmbed K).range` iff it satisfies
`LaurentPolynomial.IsTwistedBlock`. -/
theorem mem_range_dihedMatrixEmbed_iff_isTwistedBlock
    {M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial K)} :
    M ∈ (dihedMatrixEmbed K).range ↔ LaurentPolynomial.IsTwistedBlock M := by
  rw [mem_range_dihedMatrixEmbed_iff, LaurentPolynomial.isTwistedBlock_iff]

end MatrixBridge

section StdInvolutionAndUnits

variable {K : Type*} [CommRing K]

variable (K) in
/-- Model off-diagonal group-algebra element $\varepsilon s t^\theta$ in $K[D_\infty]$. -/
noncomputable def dihedStdInvolution (ε : K) (θ : ℤ) : MonoidAlgebra K (DihedralGroup 0) :=
  dihedOfLaurent K 0 (_root_.LaurentPolynomial.C ε * _root_.LaurentPolynomial.T θ)

variable (K) in
/-- Explicit formula for `dihedStdInvolution K ε θ` via `dihedOfLaurent`. -/
theorem dihedStdInvolution_def (ε : K) (θ : ℤ) :
    dihedStdInvolution K ε θ =
      dihedOfLaurent K 0 (_root_.LaurentPolynomial.C ε * _root_.LaurentPolynomial.T θ) := (rfl)

@[simp, grind =]
theorem dihedMatrixEmbed_dihedStdInvolution (ε : K) (θ : ℤ) :
    dihedMatrixEmbed K (dihedStdInvolution K ε θ) =
      LaurentPolynomial.stdInvolutionMatrix K ε θ := by
  rw [dihedStdInvolution_def, dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix,
    LaurentPolynomial.stdInvolutionMatrix_eq_twistingMatrix]

variable (K) in
/-- `dihedStdInvolution K 1 0` equals `dihedA K`. -/
theorem dihedStdInvolution_one_zero : dihedStdInvolution K 1 0 = dihedA K :=
  dihedMatrixEmbed_injective K <| by
    rw [dihedMatrixEmbed_dihedStdInvolution, LaurentPolynomial.stdInvolutionMatrix_one_zero,
      ← dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix, dihedOfLaurent_zero_one]

variable (K) in
/-- `dihedStdInvolution K (-1) 0` equals `-dihedA K`. -/
theorem dihedStdInvolution_neg_one_zero : dihedStdInvolution K (-1) 0 = -dihedA K :=
  dihedMatrixEmbed_injective K <| by
    rw [dihedMatrixEmbed_dihedStdInvolution, LaurentPolynomial.stdInvolutionMatrix_neg_one_zero,
      map_neg, ← dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix, dihedOfLaurent_zero_one]

variable (K) in
/-- `dihedStdInvolution K 1 1` equals `dihedB K`. -/
theorem dihedStdInvolution_one_one : dihedStdInvolution K 1 1 = dihedB K :=
  dihedMatrixEmbed_injective K <| by
    rw [dihedMatrixEmbed_dihedStdInvolution, LaurentPolynomial.stdInvolutionMatrix_one_one,
      ← dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix, dihedOfLaurent_zero_T_one]

variable (K) in
/-- `dihedStdInvolution K (-1) 1` equals `-dihedB K`. -/
theorem dihedStdInvolution_neg_one_one : dihedStdInvolution K (-1) 1 = -dihedB K :=
  dihedMatrixEmbed_injective K <| by
    rw [dihedMatrixEmbed_dihedStdInvolution, LaurentPolynomial.stdInvolutionMatrix_neg_one_one,
      map_neg, ← dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix, dihedOfLaurent_zero_T_one]

/-- Whenever `ε = 1` or `ε = -1`, `dihedStdInvolution K ε θ` squares to `1`. -/
theorem dihedStdInvolution_sq_eq_one {ε : K} (hε : ε = 1 ∨ ε = -1) (θ : ℤ) :
    dihedStdInvolution K ε θ ^ 2 = 1 :=
  dihedMatrixEmbed_injective K <| by
    rw [map_pow, dihedMatrixEmbed_dihedStdInvolution,
      LaurentPolynomial.stdInvolutionMatrix_sq_eq_one hε θ, map_one]

variable (K) in
/-- As `ε ∈ {1, -1}` and `θ ∈ {0, 1}`, `dihedStdInvolution K ε θ` traces out `{±a, ±b}`. -/
theorem setOf_dihedStdInvolution_eq :
    {u : MonoidAlgebra K (DihedralGroup 0) |
      ∃ ε θ, (ε = 1 ∨ ε = -1) ∧ (θ = 0 ∨ θ = 1) ∧ u = dihedStdInvolution K ε θ} =
    {dihedA K, -dihedA K, dihedB K, -dihedB K} := by
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ε, θ, rfl | rfl, rfl | rfl, rfl⟩
    · exact Or.inl (dihedStdInvolution_one_zero K)
    · exact Or.inr (Or.inr (Or.inl (dihedStdInvolution_one_one K)))
    · exact Or.inr (Or.inl (dihedStdInvolution_neg_one_zero K))
    · exact Or.inr (Or.inr (Or.inr (dihedStdInvolution_neg_one_one K)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, 0, Or.inl rfl, Or.inl rfl, (dihedStdInvolution_one_zero K).symm⟩
    · exact ⟨-1, 0, Or.inr rfl, Or.inl rfl, (dihedStdInvolution_neg_one_zero K).symm⟩
    · exact ⟨1, 1, Or.inl rfl, Or.inr rfl, (dihedStdInvolution_one_one K).symm⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inr rfl, (dihedStdInvolution_neg_one_one K).symm⟩

/-- Over any commutative ring `K`, `dihedMatrixEmbed K u` is a unit iff `u` is a unit. -/
@[simp, grind =]
theorem isUnit_dihedMatrixEmbed_iff {u : MonoidAlgebra K (DihedralGroup 0)} :
    IsUnit (dihedMatrixEmbed K u) ↔ IsUnit u where
  mp hM := by
    let f := (dihedLaurentDecomp K u).1; let g := (dihedLaurentDecomp K u).2
    have hMu := dihedMatrixEmbed_eq_twistingMatrix (K := K) u
    have hd_unit : IsUnit (f * f.invert - g * g.invert) := by
      rw [← LaurentPolynomial.det_twistingMatrix, ← hMu]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hM
    let du : (LaurentPolynomial K)ˣ := hd_unit.unit
    let d := f * f.invert - g * g.invert; let d' : LaurentPolynomial K := ↑du⁻¹
    have hdd' : d * d' = 1 := du.mul_inv; have hd'd : d' * d = 1 := du.inv_mul
    have hd_inv : d.invert = d := by
      simp only [d, map_sub, map_mul, _root_.LaurentPolynomial.involutive_invert _]; ring
    have hd'_inv : d'.invert = d' := by
      have h1 : d * d'.invert = 1 := by rw [← hd_inv, ← map_mul, hdd', map_one]
      calc d'.invert = (d' * d) * d'.invert := by rw [hd'd, one_mul]
        _ = d' := by rw [mul_assoc, h1, mul_one]
    let v := dihedOfLaurent K (d' * f.invert) (-(d' * g))
    have hMv := dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix (K := K)
      (d' * f.invert) (-(d' * g))
    have huv : u * v = 1 := dihedMatrixEmbed_injective K <| by
      rw [map_mul, map_one, hMu, hMv, LaurentPolynomial.twistingMatrix_mul,
        ← LaurentPolynomial.twistingMatrix_one_zero]
      congr 1
      · linear_combination hd'd
      · ring
    have hvu : v * u = 1 := dihedMatrixEmbed_injective K <| by
      rw [map_mul, map_one, hMv, hMu, LaurentPolynomial.twistingMatrix_mul,
        ← LaurentPolynomial.twistingMatrix_one_zero]
      congr 1
      · simp only [map_neg, map_mul, hd'_inv]; linear_combination hd'd
      · rw [map_mul, hd'_inv, _root_.LaurentPolynomial.involutive_invert f]; ring
    exact ⟨⟨u, v, huv, hvu⟩, rfl⟩
  mpr hu := hu.map (dihedMatrixEmbed K)

end StdInvolutionAndUnits

/-! ### Explicit fraction-field conjugator in the image of `dihedMatrixEmbed` -/

/-- For every non-scalar involution `u` in $K[D_\infty]$ (`u ^ 2 = 1`, `u ≠ 1`, `u ≠ -1`) over a
field `K` with `(2 : K) ≠ 0` and `(f, g) = dihedLaurentDecomp K u`, there exist `ε ∈ {1, -1}`,
`θ ∈ {0, 1}`, and `g₁ * g₂ = g` such that `ν = LaurentPolynomial.conjMatrixFrac f ε θ g g₁ g₂` and
its inverse `ν⁻¹` both lie in `(dihedMatrixEmbed K).range` and conjugate `u` to
`dihedStdInvolution K ε θ` in $K[D_\infty]^\times$. -/
theorem exists_conjMatrixFrac_mem_range_dihedMatrixEmbed {K : Type*} [Field K] [NeZero (2 : K)]
    {u : MonoidAlgebra K (DihedralGroup 0)} (hu : u ^ 2 = 1) (hu1 : u ≠ 1) (hun1 : u ≠ -1) :
    let f := (dihedLaurentDecomp K u).1; let g := (dihedLaurentDecomp K u).2
    ∃ (ε : K) (θ : ℤ) (g₁ g₂ : LaurentPolynomial K),
      (ε = 1 ∨ ε = -1) ∧ (θ = 0 ∨ θ = 1) ∧ g₁ * g₂ = g ∧
      let ν := LaurentPolynomial.conjMatrixFrac f ε θ g g₁ g₂
      (∃ r : MonoidAlgebra K (DihedralGroup 0),
        ν = (dihedMatrixEmbed K r).map
          (algebraMap (LaurentPolynomial K) (FractionRing (LaurentPolynomial K)))) ∧
      (IsUnit ν ∧ ∃ r_inv : MonoidAlgebra K (DihedralGroup 0),
        ν⁻¹ = (dihedMatrixEmbed K r_inv).map
          (algebraMap (LaurentPolynomial K) (FractionRing (LaurentPolynomial K)))) ∧
      ν⁻¹ * (dihedMatrixEmbed K u).map
          (algebraMap (LaurentPolynomial K) (FractionRing (LaurentPolynomial K))) * ν =
        (dihedMatrixEmbed K (dihedStdInvolution K ε θ)).map
          (algebraMap (LaurentPolynomial K) (FractionRing (LaurentPolynomial K))) ∧
      ∃ c : (MonoidAlgebra K (DihedralGroup 0))ˣ,
        (↑c⁻¹ : MonoidAlgebra K (DihedralGroup 0)) * u * c = dihedStdInvolution K ε θ := by
  dsimp only; set f := (dihedLaurentDecomp K u).1; set g := (dihedLaurentDecomp K u).2
  have hMu := dihedMatrixEmbed_eq_twistingMatrix (K := K) u
  have hM_sq : LaurentPolynomial.twistingMatrix f g ^ 2 = 1 := by
    rw [← hMu, ← map_pow, hu, map_one]
  have hM1 : LaurentPolynomial.twistingMatrix f g ≠ 1 := fun h1 ↦
    hu1 (dihedMatrixEmbed_injective K (by rw [hMu, h1, map_one]))
  have hMn1 : LaurentPolynomial.twistingMatrix f g ≠ -1 := fun hn1 ↦
    hun1 (dihedMatrixEmbed_injective K (by rw [hMu, hn1, map_neg, map_one]))
  have hg := LaurentPolynomial.twistingMatrix_g_ne_zero_of_sq_eq_one hM_sq hM1 hMn1
  have hinv := LaurentPolynomial.invert_eq_neg_of_twistingMatrix_sq_eq_one hM_sq hM1 hMn1
  obtain ⟨n, δ, m, p, I, γ, l, ε, θ, -, -, -, eq_1plusf, eq_1minusf, -, eq_g, -, -,
    hε, hγ_eq, -, hθ, ⟨k₁, k₂, hk₁, hk₂⟩⟩ :=
    LaurentPolynomial.exists_prime_factorization_of_twistingMatrix_sq_eq_one hM_sq hM1 hMn1
  let g₁ := LaurentPolynomial.leftSplitFactor ε k₁ p I
  let g₂ := LaurentPolynomial.rightSplitFactor δ k₂ p I
  have hg_eq : g₁ * g₂ = g :=
    LaurentPolynomial.leftSplitFactor_mul_rightSplitFactor hγ_eq (by omega) eq_g
  have hq1 := LaurentPolynomial.one_add_eq_leftSplitFactor_mul (I := I) hε hk₁ hk₂ eq_1plusf
  have hq2 := LaurentPolynomial.one_sub_eq_rightSplitFactor_mul (I := I) hε hk₁ hk₂ eq_1minusf
  let ν₀ := LaurentPolynomial.conjMatrixLaurent ε θ g₁ g₂
  let ν₀_inv := LaurentPolynomial.conjMatrixLaurentInv ε θ g₁ g₂
  let r := dihedOfLaurent K (ν₀ 0 0) (ν₀ 1 0)
  let r_inv := dihedOfLaurent K (ν₀_inv 0 0) (ν₀_inv 1 0)
  have hr : dihedMatrixEmbed K r = ν₀ :=
    (dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix _ _).trans
      (LaurentPolynomial.eq_twistingMatrix_of_isTwistedBlock
        (LaurentPolynomial.isTwistedBlock_conjMatrixLaurent ε θ g₁ g₂)).symm
  have hr_inv : dihedMatrixEmbed K r_inv = ν₀_inv :=
    (dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix _ _).trans
      (LaurentPolynomial.eq_twistingMatrix_of_isTwistedBlock
        (LaurentPolynomial.isTwistedBlock_conjMatrixLaurentInv ε θ g₁ g₂)).symm
  have hr_mul : r * r_inv = 1 := dihedMatrixEmbed_injective K (by
    rw [map_mul, hr, hr_inv,
      LaurentPolynomial.conjMatrixLaurent_mul_conjMatrixLaurentInv hε hq1 hq2, map_one])
  have hrinv_mul : r_inv * r = 1 := dihedMatrixEmbed_injective K (by
    rw [map_mul, hr_inv, hr,
      LaurentPolynomial.conjMatrixLaurentInv_mul_conjMatrixLaurent hε hq1 hq2, map_one])
  let c : (MonoidAlgebra K (DihedralGroup 0))ˣ := ⟨r, r_inv, hr_mul, hrinv_mul⟩
  have hc_conj : (↑c⁻¹ : MonoidAlgebra K (DihedralGroup 0)) * u * c =
      dihedStdInvolution K ε θ := dihedMatrixEmbed_injective K (by
    change dihedMatrixEmbed K (r_inv * u * r) = dihedMatrixEmbed K (dihedStdInvolution K ε θ)
    rw [map_mul, map_mul, hr_inv, hMu, hr, dihedMatrixEmbed_dihedStdInvolution,
      LaurentPolynomial.conjMatrixLaurentInv_mul_twistingMatrix_mul_conjMatrixLaurent
        hinv hε hg_eq hq1 hq2])
  refine ⟨ε, θ, g₁, g₂, hε, hθ, hg_eq, ⟨r, ?_⟩,
    ⟨LaurentPolynomial.isUnit_conjMatrixFrac hε hg hg_eq hq1 hq2, r_inv, ?_⟩, ?_, c, hc_conj⟩
  · rw [hr, LaurentPolynomial.conjMatrixFrac_eq_map_conjMatrixLaurent hε hg hg_eq hq1 hq2]
  · rw [hr_inv, LaurentPolynomial.inv_conjMatrixFrac_eq_map_conjMatrixLaurentInv
      hε hg hg_eq hq1 hq2]
  · rw [hMu, dihedMatrixEmbed_dihedStdInvolution]
    exact LaurentPolynomial.inv_conjMatrixFrac_mul_map_twistingMatrix_mul_conjMatrixFrac
      hinv hε hg hg_eq hq1 hq2

/-! ### Shared conjugacy-class helpers -/

section ConjHelpers

private theorem eq_of_isConj_of_commute {R : Type*} [Monoid R] {z x : R}
    (hcomm : ∀ c : R, c * z = z * c) (h : IsConj z x) : x = z := by
  rcases h with ⟨c, hc⟩
  calc
    x = (x * c) * ↑c⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = z := by rw [← hc.eq, hcomm c, mul_assoc, Units.mul_inv, mul_one]

private theorem eq_one_of_isConj_one {R : Type*} [Monoid R] {x : R} (h : IsConj 1 x) : x = 1 :=
  eq_of_isConj_of_commute (by simp) h

private theorem eq_zero_of_isConj_zero {R : Type*} [Ring R] {x : R} (h : IsConj 0 x) : x = 0 :=
  eq_of_isConj_of_commute (by simp) h

private theorem eq_neg_one_of_isConj_neg_one {R : Type*} [Ring R] {x : R}
    (h : IsConj (-1 : R) x) : x = -1 :=
  eq_of_isConj_of_commute (by simp) h

private noncomputable def conjClassesSubEquiv {R : Type*} [Monoid R] {n : ℕ} {P : R → Prop}
    (rep : Fin n → R) (hP : ∀ i, P (rep i))
    (hinj : ∀ {i j}, IsConj (rep i) (rep j) ↔ i = j)
    (hex : ∀ {x}, P x → ∃! i, IsConj x (rep i)) :
    Fin n ≃ {c : ConjClasses R // ∃ x : R, P x ∧ ConjClasses.mk x = c} :=
  Equiv.ofBijective (fun i ↦ ⟨ConjClasses.mk (rep i), rep i, hP i, rfl⟩)
    ⟨fun _ _ hij ↦ hinj.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val hij)),
     fun ⟨_, _, hx, rfl⟩ ↦
       let ⟨i, hi, _⟩ := hex hx
       ⟨i, Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr hi.symm)⟩⟩

private theorem mem_setOf_conjClasses_iff {R : Type*} [Monoid R] {n : ℕ} {P : R → Prop}
    (rep : Fin n → R) (hP : ∀ i, P (rep i)) (hex : ∀ {x}, P x → ∃! i, IsConj x (rep i))
    (c : ConjClasses R) :
    (∃ x : R, P x ∧ ConjClasses.mk x = c) ↔ ∃ i : Fin n, c = ConjClasses.mk (rep i) where
  mp := by
    rintro ⟨_, hx, rfl⟩
    obtain ⟨i, hi, -⟩ := hex hx
    exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr hi⟩
  mpr := fun ⟨i, hc⟩ ↦ ⟨rep i, hP i, hc.symm⟩

end ConjHelpers

/-! ### Six conjugacy classes of involutions -/

section InvolutionReps

variable (K : Type*) [Ring K]

/-- The six canonical involution representatives `![1, -1, a, -a, b, -b]` in $K[D_\infty]$. -/
noncomputable def dihedInvolutionRep : Fin 6 → MonoidAlgebra K (DihedralGroup 0) :=
  ![1, -1, dihedA K, -dihedA K, dihedB K, -dihedB K]

/-- Explicit definition of `dihedInvolutionRep K`. -/
theorem dihedInvolutionRep_def :
    dihedInvolutionRep K = ![1, -1, dihedA K, -dihedA K, dihedB K, -dihedB K] := (rfl)

@[simp, grind =] theorem dihedInvolutionRep_zero : dihedInvolutionRep K 0 = 1 := (rfl)
@[simp, grind =] theorem dihedInvolutionRep_one : dihedInvolutionRep K 1 = -1 := (rfl)
@[simp, grind =] theorem dihedInvolutionRep_two : dihedInvolutionRep K 2 = dihedA K := (rfl)
@[simp, grind =] theorem dihedInvolutionRep_three : dihedInvolutionRep K 3 = -dihedA K := (rfl)
@[simp, grind =] theorem dihedInvolutionRep_four : dihedInvolutionRep K 4 = dihedB K := (rfl)
@[simp, grind =] theorem dihedInvolutionRep_five : dihedInvolutionRep K 5 = -dihedB K := (rfl)

variable {K} in
/-- Every canonical representative `dihedInvolutionRep K i` squares to `1`. -/
theorem dihedInvolutionRep_sq (i : Fin 6) : dihedInvolutionRep K i ^ 2 = 1 := by
  fin_cases i <;> simp

end InvolutionReps

section InvolutionClassification

private def stdParam (K : Type*) [Ring K] : Fin 4 → K × ℤ := ![(1, 0), (-1, 0), (1, 1), (-1, 1)]

private theorem dihedStdInvolution_stdParam {K : Type*} [CommRing K] (a : Fin 4) :
    dihedStdInvolution K (stdParam K a).1 (stdParam K a).2 =
      ![dihedA K, -dihedA K, dihedB K, -dihedB K] a := by
  fin_cases a
  · exact dihedStdInvolution_one_zero K
  · exact dihedStdInvolution_neg_one_zero K
  · exact dihedStdInvolution_one_one K
  · exact dihedStdInvolution_neg_one_one K

private theorem dihedStdInvolution_ne_one {K : Type*} [CommRing K] [Nontrivial K] (ε : K) (θ : ℤ) :
    dihedStdInvolution K ε θ ≠ 1 := fun h ↦ zero_ne_one <| by
  simpa only [dihedMatrixEmbed_dihedStdInvolution,
    LaurentPolynomial.stdInvolutionMatrix_apply_zero_zero, map_one, Matrix.one_apply_eq] using
    congrArg (fun u ↦ dihedMatrixEmbed K u 0 0) h

variable {K : Type*} [Field K] [NeZero (2 : K)]

private theorem dihedOne_ne_neg_one : (1 : MonoidAlgebra K (DihedralGroup 0)) ≠ -1 := fun h ↦ by
  have hm := congrArg
    (fun u ↦ _root_.LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (dihedMatrixEmbed K u 0 0)) h
  simp only [map_one, map_neg, Matrix.one_apply_eq, Matrix.neg_apply] at hm
  exact (two_ne_zero : (2 : K) ≠ 0) (by linear_combination hm)

private theorem stdParam_inj_of_isConj {a b : Fin 4}
    (h : IsConj (![dihedA K, -dihedA K, dihedB K, -dihedB K] a)
      (![dihedA K, -dihedA K, dihedB K, -dihedB K] b)) : a = b := by
  rw [← dihedStdInvolution_stdParam a, ← dihedStdInvolution_stdParam b] at h
  rcases h.symm with ⟨c, hc⟩
  have hε : (stdParam K a).1 = 1 ∨ (stdParam K a).1 = -1 := by fin_cases a <;> simp [stdParam]
  have hθa : (stdParam K a).2 = 0 ∨ (stdParam K a).2 = 1 := by fin_cases a <;> simp [stdParam]
  have hθb : (stdParam K b).2 = 0 ∨ (stdParam K b).2 = 1 := by fin_cases b <;> simp [stdParam]
  have hmat : LaurentPolynomial.stdInvolutionMatrix K (stdParam K a).1 (stdParam K a).2 *
      dihedMatrixEmbed K (c : MonoidAlgebra K _) =
      dihedMatrixEmbed K (c : MonoidAlgebra K _) *
        LaurentPolynomial.stdInvolutionMatrix K (stdParam K b).1 (stdParam K b).2 := by
    rw [← dihedMatrixEmbed_dihedStdInvolution, ← dihedMatrixEmbed_dihedStdInvolution,
      ← map_mul, ← map_mul, hc.eq]
  obtain ⟨he1, he2⟩ := LaurentPolynomial.eq_and_eq_of_stdInvolutionMatrix_conj hε hθa hθb
    (mem_range_dihedMatrixEmbed_iff_isTwistedBlock.mp ⟨c, rfl⟩)
    (c.isUnit.map (dihedMatrixEmbed K)) hmat
  have h1n1 : (1 : K) ≠ -1 := fun e ↦ (two_ne_zero : (2 : K) ≠ 0) (by linear_combination e)
  fin_cases a <;> fin_cases b <;> simp_all [stdParam, h1n1.symm]

private theorem dihedInvolutionRep_eq_zero_of_one {k : Fin 6}
    (h : dihedInvolutionRep K k = 1) : k = 0 := by
  have hm := congrArg (fun u ↦ dihedMatrixEmbed K u 0 0) h
  fin_cases k
  · rfl
  · exact absurd h.symm dihedOne_ne_neg_one
  all_goals simp at hm

private theorem dihedInvolutionRep_eq_one_of_neg_one {k : Fin 6}
    (h : dihedInvolutionRep K k = -1) : k = 1 := by
  have hm := congrArg (fun u ↦ dihedMatrixEmbed K u 0 0) h
  fin_cases k
  · exact absurd h dihedOne_ne_neg_one
  · rfl
  all_goals simp at hm

/-- Over a field `K` of characteristic not `2`, the six canonical involutions
`dihedInvolutionRep K i` (`1, -1, a, -a, b, -b`) are pairwise non-conjugate in $K[D_\infty]$. -/
theorem isConj_dihedInvolutionRep_iff {i j : Fin 6} :
    IsConj (dihedInvolutionRep K i) (dihedInvolutionRep K j) ↔ i = j where
  mp h := by
    by_cases hi0 : i = 0
    · exact hi0.trans (dihedInvolutionRep_eq_zero_of_one (eq_one_of_isConj_one (hi0 ▸ h))).symm
    by_cases hj0 : j = 0
    · exact (dihedInvolutionRep_eq_zero_of_one (eq_one_of_isConj_one (hj0 ▸ h.symm))).trans
        hj0.symm
    by_cases hi1 : i = 1
    · exact hi1.trans (dihedInvolutionRep_eq_one_of_neg_one
        (eq_neg_one_of_isConj_neg_one (hi1 ▸ h))).symm
    by_cases hj1 : j = 1
    · exact (dihedInvolutionRep_eq_one_of_neg_one
        (eq_neg_one_of_isConj_neg_one (hj1 ▸ h.symm))).trans hj1.symm
    have hshift : ∀ k : Fin 6, k ≠ 0 → k ≠ 1 →
        ∃ a : Fin 4, dihedInvolutionRep K k = ![dihedA K, -dihedA K, dihedB K, -dihedB K] a ∧
          k.1 = a.1 + 2 := by
      intro k hk0 hk1; fin_cases k <;> try contradiction
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
      · exact ⟨3, rfl, rfl⟩
    obtain ⟨a, ha, hai⟩ := hshift i hi0 hi1
    obtain ⟨b, hb, hbj⟩ := hshift j hj0 hj1
    have hab : a = b := stdParam_inj_of_isConj (ha ▸ hb ▸ h)
    exact Fin.ext (by omega)
  mpr := fun h ↦ h ▸ IsConj.refl _

/-- Over a field `K` of characteristic not `2`, every involution `u` in $K[D_\infty]$ (`u ^ 2 = 1`)
is conjugate to `dihedInvolutionRep K i` for a unique index `i : Fin 6`. -/
theorem existsUnique_dihedInvolutionRep_isConj
    {u : MonoidAlgebra K (DihedralGroup 0)} (hu : u ^ 2 = 1) :
    ∃! i : Fin 6, IsConj u (dihedInvolutionRep K i) := by
  have hex : ∃ i : Fin 6, IsConj u (dihedInvolutionRep K i) := by
    by_cases hu1 : u = 1
    · exact ⟨0, hu1 ▸ IsConj.refl _⟩
    by_cases hun1 : u = -1
    · exact ⟨1, hun1 ▸ IsConj.refl _⟩
    obtain ⟨ε, θ, -, -, hε, hθ, -, -, -, -, c, hc⟩ :=
      exists_conjMatrixFrac_mem_range_dihedMatrixEmbed hu hu1 hun1
    have hconj : IsConj u (dihedStdInvolution K ε θ) :=
      ⟨c⁻¹, by rw [SemiconjBy, ← hc, mul_assoc, Units.mul_inv, mul_one]⟩
    rcases hε with rfl | rfl <;> rcases hθ with rfl | rfl
    · exact ⟨2, by rwa [dihedStdInvolution_one_zero] at hconj⟩
    · exact ⟨4, by rwa [dihedStdInvolution_one_one] at hconj⟩
    · exact ⟨3, by rwa [dihedStdInvolution_neg_one_zero] at hconj⟩
    · exact ⟨5, by rwa [dihedStdInvolution_neg_one_one] at hconj⟩
  rcases hex with ⟨i, hi⟩
  exact ⟨i, hi, fun j hj ↦ isConj_dihedInvolutionRep_iff.mp (hj.symm.trans hi)⟩

variable (K) in
/-- Bijection between `Fin 6` and the conjugacy classes of involutions in $K[D_\infty]$. -/
noncomputable def dihedInvolutionConjClassesEquiv :
    Fin 6 ≃ {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) //
      ∃ u : MonoidAlgebra K (DihedralGroup 0), u ^ 2 = 1 ∧ ConjClasses.mk u = c} :=
  conjClassesSubEquiv (dihedInvolutionRep K) dihedInvolutionRep_sq
    isConj_dihedInvolutionRep_iff existsUnique_dihedInvolutionRep_isConj

@[simp, grind =]
theorem dihedInvolutionConjClassesEquiv_apply_coe (i : Fin 6) :
    (dihedInvolutionConjClassesEquiv K i : ConjClasses (MonoidAlgebra K (DihedralGroup 0))) =
      ConjClasses.mk (dihedInvolutionRep K i) := (rfl)

variable (K) in
/-- Over any field `K` of characteristic not `2`, $K[D_\infty]$ has `6` conjugacy classes of
involutions. -/
theorem card_involution_conjClasses :
    Nat.card {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) //
      ∃ u : MonoidAlgebra K (DihedralGroup 0), u ^ 2 = 1 ∧ ConjClasses.mk u = c} = 6 := by
  rw [Nat.card_congr (dihedInvolutionConjClassesEquiv K).symm, Nat.card_fin]

variable (K) in
/-- Over any field `K` of characteristic not `2`, the set of involution conjugacy classes in
$K[D_\infty]$ is `{[1], [-1], [a], [-a], [b], [-b]}`. -/
theorem setOf_involution_conjClasses_eq :
    {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) |
      ∃ u, u ^ 2 = 1 ∧ ConjClasses.mk u = c} =
    {ConjClasses.mk 1, ConjClasses.mk (-1), ConjClasses.mk (dihedA K),
      ConjClasses.mk (-dihedA K), ConjClasses.mk (dihedB K), ConjClasses.mk (-dihedB K)} := by
  ext c
  rw [Set.mem_ofPred_eq, mem_setOf_conjClasses_iff (dihedInvolutionRep K) dihedInvolutionRep_sq
    existsUnique_dihedInvolutionRep_isConj]
  simp [Fin.exists_fin_succ]

end InvolutionClassification

/-! ### Source erratum disproofs and six conjugacy classes of idempotents -/

section ErrataDisproofs

private theorem not_exists_sq_eq_one_isConj_of_isIdempotentElem {R : Type*} [Ring R] {x : R}
    (hx : IsIdempotentElem x) (hx1 : x ≠ 1) : ¬ ∃ u : R, u ^ 2 = 1 ∧ IsConj u x := by
  rintro ⟨u, hu_sq, c, hc⟩
  have hu_eq : u = ↑c⁻¹ * x * c := by
    calc u = ↑c⁻¹ * (c * u) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑c⁻¹ * x * c := by rw [hc.eq, mul_assoc]
  have hu_idem : u * u = u := by
    calc u * u = ↑c⁻¹ * (x * (c * ↑c⁻¹) * x) * c := by rw [hu_eq]; simp only [mul_assoc]
      _ = u := by rw [Units.mul_inv, mul_one, hx.eq, ← hu_eq]
  exact hx1 (eq_one_of_isConj_one ((by rw [← hu_idem, ← sq, hu_sq] : u = 1) ▸ ⟨c, hc⟩))

private theorem ne_zero_and_ne_one_of_two_mul_sub_one_eq {K : Type*} [CommRing K] [Nontrivial K]
    {x : MonoidAlgebra K (DihedralGroup 0)} {ε : K} {θ : ℤ}
    (h : 2 * x - 1 = dihedStdInvolution K ε θ) : x ≠ 0 ∧ x ≠ 1 :=
  ⟨fun h0 ↦ one_ne_zero <| neg_eq_zero.mp <| by
    rw [h0, mul_zero, zero_sub] at h
    simpa only [dihedMatrixEmbed_dihedStdInvolution,
      LaurentPolynomial.stdInvolutionMatrix_apply_zero_zero, map_neg, map_one,
      Matrix.neg_apply, Matrix.one_apply_eq] using congrArg (fun u ↦ dihedMatrixEmbed K u 0 0) h,
   fun h1 ↦ dihedStdInvolution_ne_one ε θ <| by
    rw [h1, mul_one, ← one_add_one_eq_two, add_sub_cancel_right] at h; exact h.symm⟩

section CharNeTwo

variable {K : Type*} [Field K] [NeZero (2 : K)]

private theorem dihedIdemE_ne : dihedIdemE K ≠ 0 ∧ dihedIdemE K ≠ 1 :=
  ne_zero_and_ne_one_of_two_mul_sub_one_eq
    (two_mul_dihedIdemE_sub_one.trans (dihedStdInvolution_neg_one_zero K).symm)
private theorem one_sub_dihedIdemE_ne : 1 - dihedIdemE K ≠ 0 ∧ 1 - dihedIdemE K ≠ 1 :=
  ne_zero_and_ne_one_of_two_mul_sub_one_eq
    (two_mul_one_sub_dihedIdemE_sub_one.trans (dihedStdInvolution_one_zero K).symm)
private theorem dihedIdemE'_ne : dihedIdemE' K ≠ 0 ∧ dihedIdemE' K ≠ 1 :=
  ne_zero_and_ne_one_of_two_mul_sub_one_eq
    (two_mul_dihedIdemE'_sub_one.trans (dihedStdInvolution_neg_one_one K).symm)
private theorem one_sub_dihedIdemE'_ne : 1 - dihedIdemE' K ≠ 0 ∧ 1 - dihedIdemE' K ≠ 1 :=
  ne_zero_and_ne_one_of_two_mul_sub_one_eq
    (two_mul_one_sub_dihedIdemE'_sub_one.trans (dihedStdInvolution_one_one K).symm)

/-- Over any field `K` of characteristic not `2`, `dihedIdemE K ^ 2 ≠ 1`. -/
theorem dihedIdemE_sq_ne_one : dihedIdemE K ^ 2 ≠ 1 := by
  rw [sq, isIdempotentElem_dihedIdemE.eq]; exact dihedIdemE_ne.2

/-- Over any field `K` of characteristic not `2`, `(1 - dihedIdemE K) ^ 2 ≠ 1`. -/
theorem one_sub_dihedIdemE_sq_ne_one : (1 - dihedIdemE K) ^ 2 ≠ 1 := by
  rw [sq, isIdempotentElem_one_sub_dihedIdemE.eq]; exact one_sub_dihedIdemE_ne.2

/-- Over any field `K` of characteristic not `2`, `dihedIdemE' K ^ 2 ≠ 1`. -/
theorem dihedIdemE'_sq_ne_one : dihedIdemE' K ^ 2 ≠ 1 := by
  rw [sq, isIdempotentElem_dihedIdemE'.eq]; exact dihedIdemE'_ne.2

/-- Over any field `K` of characteristic not `2`, `(1 - dihedIdemE' K) ^ 2 ≠ 1`. -/
theorem one_sub_dihedIdemE'_sq_ne_one : (1 - dihedIdemE' K) ^ 2 ≠ 1 := by
  rw [sq, isIdempotentElem_one_sub_dihedIdemE'.eq]; exact one_sub_dihedIdemE'_ne.2

/-- Over any field `K` of characteristic not `2`, none of `dihedIdemE K`, `1 - dihedIdemE K`,
`dihedIdemE' K`, `1 - dihedIdemE' K` is conjugate to any involution in $K[D_\infty]$. -/
theorem not_exists_sq_eq_one_isConj_dihedIdemE :
    (¬ ∃ u : MonoidAlgebra K (DihedralGroup 0), u ^ 2 = 1 ∧ IsConj u (dihedIdemE K)) ∧
    (¬ ∃ u : MonoidAlgebra K (DihedralGroup 0), u ^ 2 = 1 ∧ IsConj u (1 - dihedIdemE K)) ∧
    (¬ ∃ u : MonoidAlgebra K (DihedralGroup 0), u ^ 2 = 1 ∧ IsConj u (dihedIdemE' K)) ∧
    (¬ ∃ u : MonoidAlgebra K (DihedralGroup 0), u ^ 2 = 1 ∧ IsConj u (1 - dihedIdemE' K)) :=
  ⟨not_exists_sq_eq_one_isConj_of_isIdempotentElem isIdempotentElem_dihedIdemE dihedIdemE_ne.2,
   not_exists_sq_eq_one_isConj_of_isIdempotentElem
     isIdempotentElem_one_sub_dihedIdemE one_sub_dihedIdemE_ne.2,
   not_exists_sq_eq_one_isConj_of_isIdempotentElem isIdempotentElem_dihedIdemE' dihedIdemE'_ne.2,
   not_exists_sq_eq_one_isConj_of_isIdempotentElem
     isIdempotentElem_one_sub_dihedIdemE' one_sub_dihedIdemE'_ne.2⟩

/-- Over any field `K` of characteristic not `2`, `-1` is not an idempotent of $K[D_\infty]$. -/
theorem not_isIdempotentElem_neg_one :
    ¬ IsIdempotentElem (-1 : MonoidAlgebra K (DihedralGroup 0)) :=
  fun h ↦ dihedOne_ne_neg_one (by simpa [IsIdempotentElem] using h)

end CharNeTwo

/-- Over any field `K` of characteristic not `2`, the set of involution conjugacy classes in
$K[D_\infty]$ is not equal to the literal mixed list
`{[1], [-1], [(1 + a) / 2], [(1 - a) / 2], [(1 + b) / 2], [(1 - b) / 2]}`. -/
theorem not_setOf_involution_conjClasses_eq_literal_main (K : Type*) [Field K] [NeZero (2 : K)] :
    ¬ ({c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) |
          ∃ u, u ^ 2 = 1 ∧ ConjClasses.mk u = c} =
        {ConjClasses.mk 1, ConjClasses.mk (-1),
          ConjClasses.mk ((2 : K)⁻¹ • (1 + dihedA K)), ConjClasses.mk ((2 : K)⁻¹ • (1 - dihedA K)),
          ConjClasses.mk ((2 : K)⁻¹ • (1 + dihedB K)),
          ConjClasses.mk ((2 : K)⁻¹ • (1 - dihedB K))}) := fun heq ↦ by
  have hmem : ConjClasses.mk (dihedIdemE K) ∈
      {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) |
        ∃ u, u ^ 2 = 1 ∧ ConjClasses.mk u = c} := by rw [heq, dihedIdemE_def]; simp
  rcases hmem with ⟨u, hu_sq, hmk⟩
  exact not_exists_sq_eq_one_isConj_dihedIdemE.1
    ⟨u, hu_sq, ConjClasses.mk_eq_mk_iff_isConj.mp hmk⟩

/-- Unconditional concrete disproof over `AlgebraicClosure ℚ` refuting the literal mixed list. -/
theorem not_setOf_involution_conjClasses_eq_literal_main_algClosureRat :
    ¬ ({c : ConjClasses (MonoidAlgebra (AlgebraicClosure ℚ) (DihedralGroup 0)) |
          ∃ u, u ^ 2 = 1 ∧ ConjClasses.mk u = c} =
        {ConjClasses.mk 1, ConjClasses.mk (-1),
          ConjClasses.mk ((2 : AlgebraicClosure ℚ)⁻¹ • (1 + dihedA (AlgebraicClosure ℚ))),
          ConjClasses.mk ((2 : AlgebraicClosure ℚ)⁻¹ • (1 - dihedA (AlgebraicClosure ℚ))),
          ConjClasses.mk ((2 : AlgebraicClosure ℚ)⁻¹ • (1 + dihedB (AlgebraicClosure ℚ))),
          ConjClasses.mk ((2 : AlgebraicClosure ℚ)⁻¹ • (1 - dihedB (AlgebraicClosure ℚ)))}) :=
  not_setOf_involution_conjClasses_eq_literal_main (AlgebraicClosure ℚ)

/-- Refutation of the universally quantified literal mixed list across algebraically closed fields
`K` of characteristic not `2` (`Field K`, `IsAlgClosed K`, `NeZero (2 : K)`). -/
theorem not_forall_isAlgClosed_involution_conjClasses_eq_literal_main :
    ¬ ∀ (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)],
      {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) |
          ∃ u, u ^ 2 = 1 ∧ ConjClasses.mk u = c} =
        {ConjClasses.mk 1, ConjClasses.mk (-1),
          ConjClasses.mk ((2 : K)⁻¹ • (1 + dihedA K)), ConjClasses.mk ((2 : K)⁻¹ • (1 - dihedA K)),
          ConjClasses.mk ((2 : K)⁻¹ • (1 + dihedB K)),
          ConjClasses.mk ((2 : K)⁻¹ • (1 - dihedB K))} :=
  fun h ↦ not_setOf_involution_conjClasses_eq_literal_main_algClosureRat (h (AlgebraicClosure ℚ))

end ErrataDisproofs

section IdempotentReps

variable (K : Type*) [Field K]

/-- The six canonical idempotent representatives
`![1, 0, 1 - dihedIdemE K, dihedIdemE K, 1 - dihedIdemE' K, dihedIdemE' K]` in $K[D_\infty]$. -/
noncomputable def dihedIdempotentRep : Fin 6 → MonoidAlgebra K (DihedralGroup 0) :=
  ![1, 0, 1 - dihedIdemE K, dihedIdemE K, 1 - dihedIdemE' K, dihedIdemE' K]

/-- Explicit definition of `dihedIdempotentRep K`. -/
theorem dihedIdempotentRep_def :
    dihedIdempotentRep K =
      ![1, 0, 1 - dihedIdemE K, dihedIdemE K, 1 - dihedIdemE' K, dihedIdemE' K] := (rfl)

@[simp, grind =] theorem dihedIdempotentRep_zero : dihedIdempotentRep K 0 = 1 := (rfl)
@[simp, grind =] theorem dihedIdempotentRep_one : dihedIdempotentRep K 1 = 0 := (rfl)
@[simp, grind =]
theorem dihedIdempotentRep_two : dihedIdempotentRep K 2 = 1 - dihedIdemE K := (rfl)
@[simp, grind =] theorem dihedIdempotentRep_three : dihedIdempotentRep K 3 = dihedIdemE K := (rfl)
@[simp, grind =]
theorem dihedIdempotentRep_four : dihedIdempotentRep K 4 = 1 - dihedIdemE' K := (rfl)
@[simp, grind =] theorem dihedIdempotentRep_five : dihedIdempotentRep K 5 = dihedIdemE' K := (rfl)

/-- The four canonical primitive idempotents
`![dihedIdemE K, 1 - dihedIdemE K, dihedIdemE' K, 1 - dihedIdemE' K]` in $K[D_\infty]$. -/
noncomputable def dihedPrimIdem : Fin 4 → MonoidAlgebra K (DihedralGroup 0) :=
  ![dihedIdemE K, 1 - dihedIdemE K, dihedIdemE' K, 1 - dihedIdemE' K]

/-- Explicit definition of `dihedPrimIdem K`. -/
theorem dihedPrimIdem_def :
    dihedPrimIdem K = ![dihedIdemE K, 1 - dihedIdemE K, dihedIdemE' K, 1 - dihedIdemE' K] := (rfl)

@[simp, grind =] theorem dihedPrimIdem_zero : dihedPrimIdem K 0 = dihedIdemE K := (rfl)
@[simp, grind =] theorem dihedPrimIdem_one : dihedPrimIdem K 1 = 1 - dihedIdemE K := (rfl)
@[simp, grind =] theorem dihedPrimIdem_two : dihedPrimIdem K 2 = dihedIdemE' K := (rfl)
@[simp, grind =] theorem dihedPrimIdem_three : dihedPrimIdem K 3 = 1 - dihedIdemE' K := (rfl)

private def primToIdemIdx : Fin 4 → Fin 6 := ![3, 2, 5, 4]

variable {K} in
private theorem dihedPrimIdem_eq_dihedIdempotentRep (i : Fin 4) :
    dihedPrimIdem K i = dihedIdempotentRep K (primToIdemIdx i) := by
  fin_cases i <;> rfl

end IdempotentReps

section IdempotentAndPrimClassification

variable {K : Type*} [Field K] [NeZero (2 : K)]

private theorem two_mul_dihedIdempotentRep_sub_one (i : Fin 6) :
    2 * dihedIdempotentRep K i - 1 = dihedInvolutionRep K i := by
  fin_cases i
  · change 2 * (1 : MonoidAlgebra K (DihedralGroup 0)) - 1 = 1
    rw [mul_one, ← one_add_one_eq_two, add_sub_cancel_right]
  all_goals simp

/-- Over a field `K` of characteristic not `2`, every `dihedIdempotentRep K i` is an idempotent. -/
theorem isIdempotentElem_dihedIdempotentRep (i : Fin 6) :
    IsIdempotentElem (dihedIdempotentRep K i) := by
  rw [IsIdempotentElem.isIdempotentElem_iff_two_mul_sub_one_sq_eq_one (K := K),
    two_mul_dihedIdempotentRep_sub_one]
  exact dihedInvolutionRep_sq i

/-- Over a field `K` of characteristic not `2`, the six idempotents `dihedIdempotentRep K i` are
pairwise non-conjugate. -/
theorem isConj_dihedIdempotentRep_iff {i j : Fin 6} :
    IsConj (dihedIdempotentRep K i) (dihedIdempotentRep K j) ↔ i = j := by
  rw [← IsIdempotentElem.isConj_two_mul_sub_one_iff (K := K),
    two_mul_dihedIdempotentRep_sub_one, two_mul_dihedIdempotentRep_sub_one,
    isConj_dihedInvolutionRep_iff]

/-- Over a field `K` of characteristic not `2`, every idempotent `x` of $K[D_\infty]$ is conjugate
to `dihedIdempotentRep K i` for a unique `i : Fin 6`. -/
theorem existsUnique_dihedIdempotentRep_isConj
    {x : MonoidAlgebra K (DihedralGroup 0)} (hx : IsIdempotentElem x) :
    ∃! i : Fin 6, IsConj x (dihedIdempotentRep K i) := by
  obtain ⟨i, hi, huniq⟩ := existsUnique_dihedInvolutionRep_isConj
    ((IsIdempotentElem.isIdempotentElem_iff_two_mul_sub_one_sq_eq_one (K := K)).mp hx)
  refine ⟨i, ?_, fun j hj ↦ huniq j ?_⟩
  · dsimp only
    rwa [← IsIdempotentElem.isConj_two_mul_sub_one_iff (K := K),
      two_mul_dihedIdempotentRep_sub_one]
  · dsimp only at hj ⊢
    rwa [← two_mul_dihedIdempotentRep_sub_one,
      IsIdempotentElem.isConj_two_mul_sub_one_iff (K := K)]

variable (K) in
/-- Bijection between `Fin 6` and the conjugacy classes of idempotents in $K[D_\infty]$. -/
noncomputable def dihedIdempotentConjClassesEquiv :
    Fin 6 ≃ {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) //
      ∃ x : MonoidAlgebra K (DihedralGroup 0), IsIdempotentElem x ∧ ConjClasses.mk x = c} :=
  conjClassesSubEquiv (dihedIdempotentRep K) isIdempotentElem_dihedIdempotentRep
    isConj_dihedIdempotentRep_iff existsUnique_dihedIdempotentRep_isConj

@[simp, grind =]
theorem dihedIdempotentConjClassesEquiv_apply_coe (i : Fin 6) :
    (dihedIdempotentConjClassesEquiv K i : ConjClasses (MonoidAlgebra K (DihedralGroup 0))) =
      ConjClasses.mk (dihedIdempotentRep K i) := (rfl)

variable (K) in
/-- Over any field `K` of characteristic not `2`, $K[D_\infty]$ has `6` conjugacy classes of
idempotents. -/
theorem card_idempotent_conjClasses :
    Nat.card {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) //
      ∃ x : MonoidAlgebra K (DihedralGroup 0), IsIdempotentElem x ∧ ConjClasses.mk x = c} = 6 := by
  rw [Nat.card_congr (dihedIdempotentConjClassesEquiv K).symm, Nat.card_fin]

variable (K) in
/-- Over any field `K` of characteristic not `2`, the set of idempotent conjugacy classes in
$K[D_\infty]$ is `{[1], [0], [1 - e], [e], [1 - e'], [e']}`. -/
theorem setOf_idempotent_conjClasses_eq :
    {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) |
      ∃ x, IsIdempotentElem x ∧ ConjClasses.mk x = c} =
    {ConjClasses.mk 1, ConjClasses.mk 0, ConjClasses.mk (1 - dihedIdemE K),
      ConjClasses.mk (dihedIdemE K), ConjClasses.mk (1 - dihedIdemE' K),
      ConjClasses.mk (dihedIdemE' K)} := by
  ext c
  rw [Set.mem_ofPred_eq, mem_setOf_conjClasses_iff (dihedIdempotentRep K)
    isIdempotentElem_dihedIdempotentRep existsUnique_dihedIdempotentRep_isConj]
  simp [Fin.exists_fin_succ]

/-! ### Four conjugacy classes of primitive idempotents -/

private theorem two_mul_eq_zero_iff_dihed {z : MonoidAlgebra K (DihedralGroup 0)} :
    2 * z = 0 ↔ z = 0 := by
  have hsmul : (2 : K) • z = 2 * z := by rw [Algebra.smul_def, map_ofNat]
  rw [← hsmul, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (NeZero.ne (2 : K)), fun h ↦ Or.inr h⟩

/-- Every non-trivial idempotent `x` (`x ≠ 0`, `x ≠ 1`) in $K[D_\infty]$ over a field `K` of
characteristic not `2` has embedded $2 \times 2$ Laurent matrix trace equal to `1`. -/
theorem trace_dihedMatrixEmbed_of_isIdempotentElem {x : MonoidAlgebra K (DihedralGroup 0)}
    (hx : IsIdempotentElem x) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (dihedMatrixEmbed K x).trace = 1 := by
  set u := 2 * x - 1 with hu_def
  have hu_sq : u ^ 2 = 1 :=
    (IsIdempotentElem.isIdempotentElem_iff_two_mul_sub_one_sq_eq_one (K := K)).mp hx
  have hu1 : u ≠ 1 := fun h1 ↦ hx1 <| sub_eq_zero.mp <| two_mul_eq_zero_iff_dihed.mp <| by
    calc
      2 * (x - 1) = u - 1 := by rw [hu_def, mul_sub, mul_one, ← one_add_one_eq_two]; abel
      _ = 0 := sub_eq_zero.mpr h1
  have hun1 : u ≠ -1 := fun hn1 ↦ hx0 <| two_mul_eq_zero_iff_dihed.mp <| by
    calc
      2 * x = u + 1 := by rw [hu_def]; abel
      _ = 0 := by rw [hn1, neg_add_cancel]
  have hMu := dihedMatrixEmbed_eq_twistingMatrix (K := K) u
  have htr0 : (dihedMatrixEmbed K u).trace = 0 := by
    rw [hMu]
    refine LaurentPolynomial.trace_eq_zero_of_twistingMatrix_sq_eq_one ?_ ?_ ?_
    · rw [← hMu, ← map_pow, hu_sq, map_one]
    · exact fun h ↦ hu1 (dihedMatrixEmbed_injective K (by rw [hMu, h, map_one]))
    · exact fun h ↦ hun1 (dihedMatrixEmbed_injective K (by rw [hMu, h, map_neg, map_one]))
  have htr_expand : (dihedMatrixEmbed K u).trace = 2 * (dihedMatrixEmbed K x).trace - 2 := by
    rw [hu_def, map_sub, map_mul, map_ofNat, map_one, two_mul (dihedMatrixEmbed K x),
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
      two_mul]
  have h2_inv : (2 : LaurentPolynomial K) * _root_.LaurentPolynomial.C (2 : K)⁻¹ = 1 := by
    rw [← map_ofNat _root_.LaurentPolynomial.C 2, ← map_mul,
      mul_inv_cancel₀ (NeZero.ne (2 : K)), map_one]
  rw [htr_expand] at htr0
  linear_combination (_root_.LaurentPolynomial.C (2 : K)⁻¹) * htr0 -
    ((dihedMatrixEmbed K x).trace - 1) * h2_inv

/-- Over a field `K` of characteristic not `2`, `x` in $K[D_\infty]$ is a primitive idempotent iff
`x` is an idempotent distinct from `0` and `1`. -/
theorem isPrimitiveIdempotent_iff_ne_zero_and_ne_one {x : MonoidAlgebra K (DihedralGroup 0)} :
    TauCeti.IsPrimitiveIdempotent x ↔ IsIdempotentElem x ∧ x ≠ 0 ∧ x ≠ 1 where
  mp hx := by
    obtain ⟨hx_idem, hx0, -⟩ := TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq.mp hx
    refine ⟨hx_idem, hx0, ?_⟩
    rintro rfl
    rcases TauCeti.isPrimitiveIdempotent_one_iff.mp hx (dihedIdemE K)
        isIdempotentElem_dihedIdemE with h0 | h1
    · exact dihedIdemE_ne.1 h0
    · exact dihedIdemE_ne.2 h1
  mpr := by
    rintro ⟨hx_idem, hx0, hx1⟩
    refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq hx_idem hx0 fun f hf hxf hfx ↦ ?_
    by_contra! hne
    rcases hne with ⟨hf0, hfx_ne⟩
    let e₂ := x - f
    have he₂_idem : IsIdempotentElem e₂ := hf.sub hx_idem hfx hxf
    have he₂0 : e₂ ≠ 0 := sub_ne_zero.mpr hfx_ne.symm
    have hf1 : f ≠ 1 := fun h1 ↦ hx1 (by rw [← mul_one x, ← h1, hxf, h1])
    have he₂1 : e₂ ≠ 1 := fun he1 ↦ by
      have hxe₂ : x * e₂ = e₂ := by change x * (x - f) = x - f; rw [mul_sub, hx_idem.eq, hxf]
      exact hx1 (by rw [← mul_one x, ← he1, hxe₂, he1])
    have htr_sum : (dihedMatrixEmbed K x).trace =
        (dihedMatrixEmbed K f).trace + (dihedMatrixEmbed K e₂).trace := by
      rw [← add_sub_cancel f x, map_add, Matrix.trace_add]
    rw [trace_dihedMatrixEmbed_of_isIdempotentElem hx_idem hx0 hx1,
      trace_dihedMatrixEmbed_of_isIdempotentElem hf hf0 hf1,
      trace_dihedMatrixEmbed_of_isIdempotentElem he₂_idem he₂0 he₂1] at htr_sum
    exact zero_ne_one (by linear_combination htr_sum : (0 : LaurentPolynomial K) = 1)

/-- Over a field `K` of characteristic not `2`, every `dihedPrimIdem K i` is an idempotent. -/
theorem isIdempotentElem_dihedPrimIdem (i : Fin 4) : IsIdempotentElem (dihedPrimIdem K i) := by
  rw [dihedPrimIdem_eq_dihedIdempotentRep]; exact isIdempotentElem_dihedIdempotentRep _

/-- Over a field `K` of characteristic not `2`, every `dihedPrimIdem K i` is a primitive
idempotent. -/
theorem isPrimitiveIdempotent_dihedPrimIdem (i : Fin 4) :
    TauCeti.IsPrimitiveIdempotent (dihedPrimIdem K i) := by
  rw [isPrimitiveIdempotent_iff_ne_zero_and_ne_one]
  refine ⟨isIdempotentElem_dihedPrimIdem i, ?_⟩
  fin_cases i
  · exact dihedIdemE_ne
  · exact one_sub_dihedIdemE_ne
  · exact dihedIdemE'_ne
  · exact one_sub_dihedIdemE'_ne

/-- Over a field `K` of characteristic not `2`, the four primitive idempotents `dihedPrimIdem K i`
are pairwise non-conjugate. -/
theorem isConj_dihedPrimIdem_iff {i j : Fin 4} :
    IsConj (dihedPrimIdem K i) (dihedPrimIdem K j) ↔ i = j := by
  rw [dihedPrimIdem_eq_dihedIdempotentRep i, dihedPrimIdem_eq_dihedIdempotentRep j,
    isConj_dihedIdempotentRep_iff]
  fin_cases i <;> fin_cases j <;> decide

/-- Over a field `K` of characteristic not `2`, every primitive idempotent `x` of $K[D_\infty]$ is
conjugate to `dihedPrimIdem K i` for a unique `i : Fin 4`. -/
theorem existsUnique_dihedPrimIdem_isConj {x : MonoidAlgebra K (DihedralGroup 0)}
    (hx : TauCeti.IsPrimitiveIdempotent x) :
    ∃! i : Fin 4, IsConj x (dihedPrimIdem K i) := by
  obtain ⟨hx_idem, hx0, hx1⟩ := isPrimitiveIdempotent_iff_ne_zero_and_ne_one.mp hx
  obtain ⟨j, hj, -⟩ := existsUnique_dihedIdempotentRep_isConj hx_idem
  have hex : ∃ i : Fin 4, IsConj x (dihedPrimIdem K i) := by
    fin_cases j
    · exact absurd (eq_one_of_isConj_one hj.symm) hx1
    · exact absurd (eq_zero_of_isConj_zero hj.symm) hx0
    · exact ⟨1, hj⟩
    · exact ⟨0, hj⟩
    · exact ⟨3, hj⟩
    · exact ⟨2, hj⟩
  rcases hex with ⟨i, hi⟩
  exact ⟨i, hi, fun k hk ↦ isConj_dihedPrimIdem_iff.mp (hk.symm.trans hi)⟩

variable (K) in
/-- Bijection between `Fin 4` and the conjugacy classes of primitive idempotents in
$K[D_\infty]$. -/
noncomputable def dihedPrimIdemConjClassesEquiv :
    Fin 4 ≃ {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) //
      ∃ x : MonoidAlgebra K (DihedralGroup 0),
        TauCeti.IsPrimitiveIdempotent x ∧ ConjClasses.mk x = c} :=
  conjClassesSubEquiv (dihedPrimIdem K) isPrimitiveIdempotent_dihedPrimIdem
    isConj_dihedPrimIdem_iff existsUnique_dihedPrimIdem_isConj

@[simp, grind =]
theorem dihedPrimIdemConjClassesEquiv_apply_coe (i : Fin 4) :
    (dihedPrimIdemConjClassesEquiv K i : ConjClasses (MonoidAlgebra K (DihedralGroup 0))) =
      ConjClasses.mk (dihedPrimIdem K i) := (rfl)

variable (K) in
/-- Over any field `K` of characteristic not `2`, $K[D_\infty]$ has `4` conjugacy classes of
primitive idempotents. -/
theorem card_primitiveIdempotent_conjClasses :
    Nat.card {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) //
      ∃ x : MonoidAlgebra K (DihedralGroup 0),
        TauCeti.IsPrimitiveIdempotent x ∧ ConjClasses.mk x = c} = 4 := by
  rw [Nat.card_congr (dihedPrimIdemConjClassesEquiv K).symm, Nat.card_fin]

variable (K) in
/-- Over any field `K` of characteristic not `2`, the set of primitive idempotent conjugacy classes
in $K[D_\infty]$ is `{[e], [1 - e], [e'], [1 - e']}`. -/
theorem setOf_primitiveIdempotent_conjClasses_eq :
    {c : ConjClasses (MonoidAlgebra K (DihedralGroup 0)) |
      ∃ x, TauCeti.IsPrimitiveIdempotent x ∧ ConjClasses.mk x = c} =
    {ConjClasses.mk (dihedIdemE K), ConjClasses.mk (1 - dihedIdemE K),
      ConjClasses.mk (dihedIdemE' K), ConjClasses.mk (1 - dihedIdemE' K)} := by
  ext c
  rw [Set.mem_ofPred_eq, mem_setOf_conjClasses_iff (dihedPrimIdem K)
    isPrimitiveIdempotent_dihedPrimIdem existsUnique_dihedPrimIdem_isConj]
  simp [Fin.exists_fin_succ]

end IdempotentAndPrimClassification

/-! ### Non-monomial intended-domain witnesses -/

section NonvacuityWitnesses

/-- Explicit non-monomial involution $(t - t^{-1}) + s(1 + t - t^{-1})$ in $K[D_\infty]$. -/
noncomputable def dihedNontrivialInvolution (K : Type*) [CommRing K] :
    MonoidAlgebra K (DihedralGroup 0) :=
  dihedOfLaurent K (_root_.LaurentPolynomial.T 1 - _root_.LaurentPolynomial.T (-1))
    (1 + _root_.LaurentPolynomial.T 1 - _root_.LaurentPolynomial.T (-1))

/-- Explicit definition of `dihedNontrivialInvolution K` via `dihedOfLaurent`. -/
theorem dihedNontrivialInvolution_def (K : Type*) [CommRing K] :
    dihedNontrivialInvolution K =
      dihedOfLaurent K (_root_.LaurentPolynomial.T 1 - _root_.LaurentPolynomial.T (-1))
        (1 + _root_.LaurentPolynomial.T 1 - _root_.LaurentPolynomial.T (-1)) := (rfl)

@[simp, grind =]
theorem dihedMatrixEmbed_dihedNontrivialInvolution {K : Type*} [CommRing K] :
    dihedMatrixEmbed K (dihedNontrivialInvolution K) =
      LaurentPolynomial.twistingMatrix
        (_root_.LaurentPolynomial.T 1 - _root_.LaurentPolynomial.T (-1))
        (1 + _root_.LaurentPolynomial.T 1 - _root_.LaurentPolynomial.T (-1)) := by
  rw [dihedNontrivialInvolution_def, dihedMatrixEmbed_dihedOfLaurent_eq_twistingMatrix]

/-- Explicit non-monomial primitive idempotent $\frac{1}{2}(1 + \text{dihedNontrivialInvolution})$
in $K[D_\infty]$. -/
noncomputable def dihedNontrivialPrimIdem (K : Type*) [Field K] :
    MonoidAlgebra K (DihedralGroup 0) :=
  (2 : K)⁻¹ • (1 + dihedNontrivialInvolution K)

/-- Explicit definition of `dihedNontrivialPrimIdem K`. -/
theorem dihedNontrivialPrimIdem_def (K : Type*) [Field K] :
    dihedNontrivialPrimIdem K = (2 : K)⁻¹ • (1 + dihedNontrivialInvolution K) := (rfl)

/-- Over any field `K`, `dihedNontrivialInvolution K` squares to `1`. -/
theorem dihedNontrivialInvolution_sq {K : Type*} [Field K] :
    (dihedNontrivialInvolution K) ^ 2 = 1 :=
  dihedMatrixEmbed_injective K <| by
    rw [map_pow, dihedMatrixEmbed_dihedNontrivialInvolution,
      (LaurentPolynomial.twistingMatrix_T_sub_inv_sq_eq_one (K := K)).1, map_one]

/-- Over any field `K`, `dihedNontrivialInvolution K` is distinct from all six canonical involution
representatives `dihedInvolutionRep K i`. -/
theorem dihedNontrivialInvolution_ne_dihedInvolutionRep {K : Type*} [Field K] (i : Fin 6) :
    dihedNontrivialInvolution K ≠ dihedInvolutionRep K i := fun h ↦ by
  have hc := congrArg (fun u ↦ (dihedMatrixEmbed K u 0 0).coeff 1) h
  have hlhs : (dihedMatrixEmbed K (dihedNontrivialInvolution K) 0 0).coeff 1 = 1 := by
    simp [dihedMatrixEmbed_dihedNontrivialInvolution]
  rw [hlhs] at hc
  fin_cases i <;> simp [← _root_.LaurentPolynomial.T_zero] at hc

section CharNeTwo

variable {K : Type*} [Field K] [NeZero (2 : K)]

private theorem two_mul_dihedNontrivialPrimIdem_sub_one :
    2 * dihedNontrivialPrimIdem K - 1 = dihedNontrivialInvolution K := by
  have hsmul : (2 : K) • ((2 : K)⁻¹ • (1 + dihedNontrivialInvolution K)) =
      2 * dihedNontrivialPrimIdem K := by
    rw [dihedNontrivialPrimIdem_def, Algebra.smul_def, map_ofNat]
  have hcancel : (2 : K) • ((2 : K)⁻¹ • (1 + dihedNontrivialInvolution K)) =
      1 + dihedNontrivialInvolution K := by
    rw [smul_smul, mul_inv_cancel₀ (NeZero.ne (2 : K)), one_smul]
  rw [← hsmul, hcancel, add_sub_cancel_left]

/-- Over any field `K` of characteristic not `2`, `dihedNontrivialPrimIdem K` is a primitive
idempotent of $K[D_\infty]$. -/
theorem isPrimitiveIdempotent_dihedNontrivialPrimIdem :
    TauCeti.IsPrimitiveIdempotent (dihedNontrivialPrimIdem K) := by
  rw [isPrimitiveIdempotent_iff_ne_zero_and_ne_one]
  refine ⟨?_, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [dihedNontrivialPrimIdem_def, IsIdempotentElem.isIdempotentElem_half_one_add_iff,
      dihedNontrivialInvolution_sq]
  · have h := two_mul_dihedNontrivialPrimIdem_sub_one (K := K)
    rw [h0, mul_zero, zero_sub] at h
    exact dihedNontrivialInvolution_ne_dihedInvolutionRep 1 h.symm
  · have h := two_mul_dihedNontrivialPrimIdem_sub_one (K := K)
    rw [h1, mul_one, ← one_add_one_eq_two, add_sub_cancel_right] at h
    exact dihedNontrivialInvolution_ne_dihedInvolutionRep 0 h.symm

/-- Over any field `K` of characteristic not `2`, `dihedNontrivialPrimIdem K` is distinct from all
four canonical primitive idempotents `dihedPrimIdem K i`. -/
theorem dihedNontrivialPrimIdem_ne_dihedPrimIdem (i : Fin 4) :
    dihedNontrivialPrimIdem K ≠ dihedPrimIdem K i := fun h ↦ by
  have h2 := congrArg (fun x ↦ 2 * x - 1) h
  rw [two_mul_dihedNontrivialPrimIdem_sub_one, dihedPrimIdem_eq_dihedIdempotentRep,
    two_mul_dihedIdempotentRep_sub_one] at h2
  exact dihedNontrivialInvolution_ne_dihedInvolutionRep (primToIdemIdx i) h2

end CharNeTwo

/-- Unconditional intended-domain verification over `AlgebraicClosure ℚ`. -/
theorem dihedNontrivialInvolution_algClosureRat_spec :
    (dihedNontrivialInvolution (AlgebraicClosure ℚ)) ^ 2 = 1 ∧
    (∀ i : Fin 6,
      dihedNontrivialInvolution (AlgebraicClosure ℚ) ≠ dihedInvolutionRep (AlgebraicClosure ℚ) i) ∧
    TauCeti.IsPrimitiveIdempotent (dihedNontrivialPrimIdem (AlgebraicClosure ℚ)) ∧
    (∀ i : Fin 4,
      dihedNontrivialPrimIdem (AlgebraicClosure ℚ) ≠ dihedPrimIdem (AlgebraicClosure ℚ) i) :=
  ⟨dihedNontrivialInvolution_sq, dihedNontrivialInvolution_ne_dihedInvolutionRep,
   isPrimitiveIdempotent_dihedNontrivialPrimIdem, dihedNontrivialPrimIdem_ne_dihedPrimIdem⟩

end NonvacuityWitnesses

end MonoidAlgebra

end Papers.arxiv_2310_09591

end
