module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Athaide, Emma Cardwell, Christina
   Thompson, "Class Number Formulas for Certain Biquadratic Fields", arXiv:2309.04066,
   https://arxiv.org/abs/2309.04066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04066.RationalGenerating
public import Papers.arxiv_2309_04066.ShintaniCycles
public import Papers.arxiv_2309_04066.ShintaniFormula

/-!
# Main Class Number Formulas (Theorems 1.1 and 1.2)

Formalization of the two main class number formulas (Theorem 1.1, Section 3; Theorem 1.2,
Section 4.3) of Elizabeth Athaide, Emma Cardwell, and Christina Thompson,
*Class Number Formulas for Certain Biquadratic Fields* (arXiv:2309.04066v1).

## Main declarations

- `unitSignIndex_mul_classNumber_eq_alternatingSum`, `classNumber_eq_alternatingSum`:
  Theorem 1.1 in both general form (including the unit sign index `[𝒪_Fˣ : 𝒪_F^{×,+}] ∈ {2, 4}`)
  and the paper's form when `F` has no unit of norm `-1`.
- `quadFormShintani`, `quadFormShintani_def`: the quadratic form `Q_F(r₁ + r₂ ε_F) = Q_F(r₁, r₂)`
  on `shintaniSet`.
- `IsShintaniCycleReps`, `exists_isShintaniCycleReps`: complete reduced sets of Shintani cycle
  representatives `ℒ ⊆ R_{F,p}`.
- `unitSignIndex_mul_classNumber_eq_orbitSum`, `classNumber_eq_orbitSum`: unconditional
  orbit-sum form of Theorem 1.2 valid for all `t ≥ 1` (summing each orbit `r ∈ ℒ` over
  `1 ≤ i ≤ |C_r|`).
- `unitSignIndex_mul_classNumber_eq_cyclePeriodSum_of_uniform`,
  `classNumber_eq_cyclePeriodSum_of_pow_sub_one_mem_span_tp`,
  `classNumber_eq_cyclePeriodSum_of_coordT_natAbs_eq_one`,
  `classNumber_eq_cyclePeriodSum_of_coordT_eq_one`,
  `classNumber_eq_cyclePeriodSum_filter_notMem_ker`: Theorem 1.2 with uniform inner summation range
  `1 ≤ i ≤ ℓ_{F,p}` under the sharp uniform cycle-length criterion `ε_F^M - 1 ∈ t p 𝒪_F` (and in
  particular when `|t| = 1`, as in all Section 5 examples).

## Source correspondence

- Theorem `thm:1.1` (lines 97–103) and Section 3 (`section_1.1_proof`, lines 483–538).
- Theorem `thm 1.2` (lines 149–155) and Section 4.3 (`thm1.2proof_subsection`, lines 835–899).
-/

public section

namespace Papers.arxiv_2309_04066

open NumberField

/-! ### 1. Theorem 1.1: Alternating sum from rational generating series -/

section TheoremOnePointOne

private lemma quadFormF_scale {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (c Y₁ Y₂ : ℚ) :
    quadFormF F hd1 hdsf hθd hFgen ι (c * Y₁) (c * Y₂) =
      c ^ 2 * quadFormF F hd1 hdsf hθd hFgen ι Y₁ Y₂ := by
  rw [quadFormF_def, quadFormF_def]; ring

private lemma bernoulliShintaniTerm_cosetElem_eq {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) {p : ℕ} (hp : 0 < p) (a b : ℤ)
    (i m : ℕ) :
    bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
        (shintaniCoord₁ (cosetElem hd1 hdsf hθd hFgen ι hp a b i m))
        (shintaniCoord₂ (cosetElem hd1 hdsf hθd hFgen ι hp a b i m)) =
      (1 / (8 * (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) ^ 2 * (p : ℚ) ^ 2)) *
        quadFormF F hd1 hdsf hθd hFgen ι
          (subSeqX hd1 hdsf hθd hFgen ι p a b i m)
          (subSeqY hd1 hdsf hθd hFgen ι p a b i m) -
        Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) / 12 := by
  have ht0 : (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (fundPosUnitCoordT_ne_zero hd1 hdsf hθd hFgen ι)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [shintaniCoord₁_cosetElem, shintaniCoord₂_cosetElem, bernoulliShintaniTerm_eq_quadForm,
    subSeqX_def, subSeqY_def, quadFormF_scale]
  field_simp

/-- **Theorem 1.1 (general form)**: for any real quadratic field `F = ℚ(√d)` with `h_F = 1`,
`K = F(√(-p))` (`7 ≤ p`, `p ≡ 3 (mod 4)`, `(d/p) = -1`), and generator `ρ = a + b θ_F` of
`(𝒪_F / p 𝒪_F)ˣ`, the product `[𝒪_Fˣ : 𝒪_F^{×,+}] · h_K` equals twice the paper's alternating
sum over `1 ≤ m ≤ p^2 - 1` and `1 ≤ i ≤ |t|`. -/
theorem unitSignIndex_mul_classNumber_eq_alternatingSum (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (ι : F →+* ℝ) (hι : 0 < ι (θd : F)) (hFclass : NumberField.classNumber F = 1)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {a b : ℤ}
    (hgen : IsMulGenQuotSpanP hd1 hdsf hθd p a b) :
    (unitSignIndex F : ℚ) * (NumberField.classNumber K : ℚ) =
      (1 / (8 * (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) ^ 2 * (p : ℚ) ^ 2)) *
        ∑ m ∈ Finset.Icc 1 (p ^ 2 - 1),
          ∑ i ∈ Finset.Icc 1 (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs,
            (-1 : ℚ) ^ m *
              quadFormF F hd1 hdsf hθd hFgen ι
                (subSeqX hd1 hdsf hθd hFgen ι p a b i m)
                (subSeqY hd1 hdsf hθd hFgen ι p a b i m) := by
  classical
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  let tAbs := (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs
  let trE : ℚ := Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  let c : ℚ := 1 / (8 * (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) ^ 2 * (p : ℚ) ^ 2)
  have hC := unitSignIndex_mul_classNumber_eq_shintaniSum F K hd1 hdsf hθd hFgen ι hFclass hp7 hp3
    hpinert hyK hFK
  have hsplit : ∑ r : shintaniSet F hd1 hdsf hθd hFgen ι p,
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r}) *
          (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ) =
      ∑ r : {r : shintaniSet F hd1 hdsf hθd hFgen ι p //
          r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)},
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r.1}) *
          (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ r.1) (shintaniCoord₂ r.1) : ℂ) := by
    symm
    let f : shintaniSet F hd1 hdsf hθd hFgen ι p → ℂ := fun r ↦
      heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
          (Ideal.span {shintaniMulP hp.out.pos r}) *
        (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
          (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ)
    change ∑ r : {r : shintaniSet F hd1 hdsf hθd hFgen ι p //
        r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)}, f r.1 =
      ∑ r : shintaniSet F hd1 hdsf hθd hFgen ι p, f r
    have hsub : ∑ r : {r : shintaniSet F hd1 hdsf hθd hFgen ι p //
          r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)}, f r.1 =
        ∑ r ∈ Finset.univ.filter (fun r ↦
          r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)), f r :=
      Finset.sum_bij (fun r _ ↦ r.1)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
    have hker : r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) := by simpa using hr
    simp only [f, heckeCharKF_shintaniMulP_eq_zero_of_mem_ker F K hd1 hdsf hθd hFgen ι hp7 hp3
      hpinert hyK hFK hker, zero_mul]
  let e := cosetElemEquivNonKer hd1 hdsf hθd hFgen ι hι hp7 hpinert hgen
  have hbij : ∑ r : {r : shintaniSet F hd1 hdsf hθd hFgen ι p //
          r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)},
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r.1}) *
          (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ r.1) (shintaniCoord₂ r.1) : ℂ) =
      ((∑ x ∈ Finset.Icc 1 (p ^ 2 - 1) ×ˢ Finset.Icc 1 tAbs,
        (-1 : ℚ) ^ x.1 *
          bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ (cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b x.2 x.1))
            (shintaniCoord₂ (cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b x.2 x.1)) : ℚ) : ℂ) := by
    rw [← Fintype.sum_equiv e (fun x ↦
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos (e x).1}) *
          (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ (e x).1) (shintaniCoord₂ (e x).1) : ℂ)) _
      (fun _ ↦ rfl), Rat.cast_sum]
    change ∑ x ∈ (Finset.Icc 1 (p ^ 2 - 1) ×ˢ Finset.Icc 1 tAbs).attach, _ = _
    rw [← Finset.sum_attach (Finset.Icc 1 (p ^ 2 - 1) ×ˢ Finset.Icc 1 tAbs)
      (fun x ↦ (((-1 : ℚ) ^ x.1 *
        bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
          (shintaniCoord₁ (cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b x.2 x.1))
          (shintaniCoord₂ (cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b x.2 x.1)) : ℚ) : ℂ))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heval : (e x).1 = cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b x.1.2 x.1.1 := by
      simp [e]
    have hm1 : 1 ≤ x.1.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp x.2).1).1
    rw [heval, heckeCharKF_span_mul_cosetElem F K hd1 hdsf hθd hFgen ι hp7 hp3 hpinert hyK hFK
      hgen x.1.2 hm1 (coe_shintaniMulP hp.out.pos _), Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one]
  have hQ_eq : ∑ x ∈ Finset.Icc 1 (p ^ 2 - 1) ×ˢ Finset.Icc 1 tAbs,
        (-1 : ℚ) ^ x.1 *
          bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ (cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b x.2 x.1))
            (shintaniCoord₂ (cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b x.2 x.1)) =
      c * ∑ m ∈ Finset.Icc 1 (p ^ 2 - 1), ∑ i ∈ Finset.Icc 1 tAbs,
        (-1 : ℚ) ^ m *
          quadFormF F hd1 hdsf hθd hFgen ι
            (subSeqX hd1 hdsf hθd hFgen ι p a b i m)
            (subSeqY hd1 hdsf hθd hFgen ι p a b i m) := by
    rw [Finset.sum_product]
    have hrewrite : ∀ m ∈ Finset.Icc 1 (p ^ 2 - 1),
        ∑ i ∈ Finset.Icc 1 tAbs,
          (-1 : ℚ) ^ m *
            bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
              (shintaniCoord₁ (cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b i m))
              (shintaniCoord₂ (cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b i m)) =
        c * (∑ i ∈ Finset.Icc 1 tAbs, (-1 : ℚ) ^ m *
            quadFormF F hd1 hdsf hθd hFgen ι
              (subSeqX hd1 hdsf hθd hFgen ι p a b i m)
              (subSeqY hd1 hdsf hθd hFgen ι p a b i m)) -
          (-1 : ℚ) ^ m * ((Finset.Icc 1 tAbs).card : ℚ) * (trE / 12) := fun m _ ↦ by
      simp_rw [bernoulliShintaniTerm_cosetElem_eq hd1 hdsf hθd hFgen ι hp.out.pos a b, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [c]; ring
      · dsimp only [trE]; ring
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.sum_mul, sum_neg_one_pow_Icc_sq_sub_one hp_odd, zero_mul,
      zero_mul, sub_zero]
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, hC, hsplit, hbij, hQ_eq]

/-- **Theorem 1.1 (`thm:1.1`)**: when `F = ℚ(√d)` has class number `1` and no unit of norm `-1`,
and `K = F(√(-p))` (`7 ≤ p`, `p ≡ 3 (mod 4)`, `(d/p) = -1`),
`h_K = (1 / (16 t^2 p^2)) ∑_{1 ≤ m ≤ p^2 - 1} ∑_{1 ≤ i ≤ |t|} (-1)^m Q_F(x_i(m), y_i(m))`. -/
theorem classNumber_eq_alternatingSum (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ)
    (hι : 0 < ι (θd : F)) (hFclass : NumberField.classNumber F = 1)
    (hnoNeg : ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) {a b : ℤ}
    (hgen : IsMulGenQuotSpanP hd1 hdsf hθd p a b) :
    (NumberField.classNumber K : ℚ) =
      (1 / (16 * (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) ^ 2 * (p : ℚ) ^ 2)) *
        ∑ m ∈ Finset.Icc 1 (p ^ 2 - 1),
          ∑ i ∈ Finset.Icc 1 (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs,
            (-1 : ℚ) ^ m *
              quadFormF F hd1 hdsf hθd hFgen ι
                (subSeqX hd1 hdsf hθd hFgen ι p a b i m)
                (subSeqY hd1 hdsf hθd hFgen ι p a b i m) := by
  have hgen_eq := unitSignIndex_mul_classNumber_eq_alternatingSum F K hd1 hdsf hθd hFgen ι hι
    hFclass hp7 hp3 hpinert hyK hFK hgen
  rw [(unitSignIndex_eq_two_iff_not_exists_norm_neg_one hd1 hdsf hθd hFgen ι).mpr hnoNeg,
    Nat.cast_ofNat] at hgen_eq
  linear_combination (1 / 2 : ℚ) * hgen_eq

end TheoremOnePointOne

/-! ### 2. Theorem 1.2: Shintani cycle decomposition and base-`ε_F` period sum -/

section TheoremOnePointTwo

section OrbitSetup

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)

/-- Quadratic form evaluated on a Shintani element: `Q_F(r₁ + r₂ ε_F) = Q_F(r₁, r₂)`. -/
noncomputable def quadFormShintani {p : ℕ} (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : ℚ :=
  quadFormF F hd1 hdsf hθd hFgen ι (shintaniCoord₁ r) (shintaniCoord₂ r)

/-- Definitional unfolding of `quadFormShintani`. -/
theorem quadFormShintani_def {p : ℕ} (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    quadFormShintani hd1 hdsf hθd hFgen ι r =
      quadFormF F hd1 hdsf hθd hFgen ι (shintaniCoord₁ r) (shintaniCoord₂ r) := (rfl)

/-- `L ⊆ R_{F,p}` is a complete reduced set of Shintani cycle representatives (`ℒ` in
Section 4.3) if the cycles `shintaniCycleFinset r` (`r ∈ L`) are pairwise disjoint and cover
all of `R_{F,p}`. -/
def IsShintaniCycleReps (p : ℕ) [NeZero p]
    (L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p)) : Prop :=
  (L : Set (shintaniSet F hd1 hdsf hθd hFgen ι p)).PairwiseDisjoint
      (shintaniCycleFinset hd1 hdsf hθd hFgen ι p) ∧
    ∀ x : shintaniSet F hd1 hdsf hθd hFgen ι p,
      ∃ r ∈ L, x ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r

/-- Definitional unfolding of `IsShintaniCycleReps`. -/
theorem isShintaniCycleReps_def (p : ℕ) [NeZero p]
    (L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p)) :
    IsShintaniCycleReps hd1 hdsf hθd hFgen ι p L ↔
      (L : Set (shintaniSet F hd1 hdsf hθd hFgen ι p)).PairwiseDisjoint
          (shintaniCycleFinset hd1 hdsf hθd hFgen ι p) ∧
        ∀ x : shintaniSet F hd1 hdsf hθd hFgen ι p,
          ∃ r ∈ L, x ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r := Iff.rfl

/-- Partitioning a sum over `shintaniSet` into a double sum over cycle representatives `L` and
their Shintani cycles `shintaniCycleFinset r`. -/
theorem sum_shintaniSet_eq_sum_cycles {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p]
    {L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p)}
    (hL : IsShintaniCycleReps hd1 hdsf hθd hFgen ι p L)
    (f : shintaniSet F hd1 hdsf hθd hFgen ι p → M) :
    ∑ r : shintaniSet F hd1 hdsf hθd hFgen ι p, f r =
      ∑ r ∈ L, ∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r, f r' := by
  classical
  have hunion : L.biUnion (shintaniCycleFinset hd1 hdsf hθd hFgen ι p) = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]; exact hL.2 x
  rw [← hunion, Finset.sum_biUnion hL.1]

/-- A sum over `shintaniCycleFinset r` equals the sum over `1 ≤ i ≤ |C_r|` of `(ε_F^i) • r`. -/
theorem sum_shintaniCycleFinset_eq_sum_Icc {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p)
    (f : shintaniSet F hd1 hdsf hθd hFgen ι p → M) :
    ∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r, f r' =
      ∑ i ∈ Finset.Icc 1 (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card,
        f ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ i) • r) := by
  let L := (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card
  have hLpos : 0 < L := card_shintaniCycleFinset_pos hd1 hdsf hθd hFgen ι p r
  have hattach : ∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r, f r' =
      ∑ i : Fin L, f ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ (i : ℕ)) • r) := by
    rw [← Finset.sum_attach (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r)]
    exact (Fintype.sum_equiv (shintaniCycleEquivFin hd1 hdsf hθd hFgen ι p r)
      (fun i ↦ f ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ (i : ℕ)) • r))
      (fun x ↦ f x.1) (fun _ ↦ by rw [coe_shintaniCycleEquivFin])).symm
  rw [hattach]
  refine Finset.sum_bij (fun (i : Fin L) _ ↦ if (i : ℕ) = 0 then L else (i : ℕ))
    (fun i _ ↦ by
      simp only [Finset.mem_Icc]
      split_ifs with h0
      · exact ⟨hLpos, le_rfl⟩
      · exact ⟨Nat.pos_of_ne_zero h0, i.2.le⟩)
    (fun i _ j _ hij ↦ by
      apply Fin.ext
      by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
      · exact hi.trans hj.symm
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (Nat.ne_of_gt j.2)
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij.symm (Nat.ne_of_gt i.2)
      · simpa only [hi, hj, ↓reduceIte] using hij)
    (fun k hk ↦ by
      simp only [Finset.mem_Icc] at hk
      by_cases hkL : k = L
      · exact ⟨⟨0, hLpos⟩, Finset.mem_univ _, by simp [hkL]⟩
      · have hlt : k < L := lt_of_le_of_ne hk.2 hkL
        exact ⟨⟨k, hlt⟩, Finset.mem_univ _, by simp [Nat.ne_of_gt hk.1]⟩)
    (fun i _ ↦ by
      split_ifs with h0
      · rw [h0, pow_zero, one_smul, pow_card_shintaniCycle_smul]
      · rfl)

/-- Existence of a complete reduced set of Shintani cycle representatives (obtained by choosing
one representative from each orbit in `MulAction.orbitRel.Quotient`). -/
theorem exists_isShintaniCycleReps (p : ℕ) [NeZero p] :
    ∃ L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p),
      IsShintaniCycleReps hd1 hdsf hθd hFgen ι p L := by
  classical
  let Q := MulAction.orbitRel.Quotient (posUnitsSubgroup F)
    (shintaniSet F hd1 hdsf hθd hFgen ι p)
  have _ : Finite Q := Quotient.finite _
  let _ : Fintype Q := Fintype.ofFinite Q
  let rep : Q → shintaniSet F hd1 hdsf hθd hFgen ι p := fun q ↦ Quotient.out q
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    obtain ⟨qa, _, rfl⟩ := ha; obtain ⟨qb, _, rfl⟩ := hb
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have hmem_a : x ∈ MulAction.orbit (posUnitsSubgroup F) (rep qa) := by
      simpa [shintaniCycle_def] using hxa
    have hmem_b : x ∈ MulAction.orbit (posUnitsSubgroup F) (rep qb) := by
      simpa [shintaniCycle_def] using hxb
    have hrel : (MulAction.orbitRel (posUnitsSubgroup F)
        (shintaniSet F hd1 hdsf hθd hFgen ι p)) (rep qa) (rep qb) := by
      rw [MulAction.orbitRel_apply]
      obtain ⟨ua, hua⟩ := hmem_a; obtain ⟨ub, hub⟩ := hmem_b
      exact ⟨ua⁻¹ * ub, by dsimp only at hua hub ⊢; rw [mul_smul, hub, ← hua, inv_smul_smul]⟩
    have hq_eq : qa = qb := by
      rw [← Quotient.out_eq qa, ← Quotient.out_eq qb]
      exact Quotient.sound hrel
    exact hab (congrArg rep hq_eq)
  · intro x
    let q : Q := Quotient.mk _ x
    refine ⟨rep q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩, ?_⟩
    have hrel : (MulAction.orbitRel (posUnitsSubgroup F)
        (shintaniSet F hd1 hdsf hθd hFgen ι p)) x (rep q) :=
      Quotient.exact (Quotient.out_eq q).symm
    simpa [shintaniCycle_def] using (MulAction.orbitRel_apply).mp hrel

/-- Sum of `bernoulliShintaniTerm` over a single Shintani cycle `C_r` equals
`(1 / 2) ∑_{r' ∈ C_r} Q_F(r') - (Tr(ε_F) / 3 + 1 / 2) · |C_r|`. -/
theorem sum_bernoulliShintaniTerm_shintaniCycle (p : ℕ) [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    ∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r,
        bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι (shintaniCoord₁ r') (shintaniCoord₂ r') =
      (1 / 2 : ℚ) * (∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r,
          quadFormShintani hd1 hdsf hθd hFgen ι r') -
        (Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) / 3 + 1 / 2) *
          ((shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card : ℚ) := by
  let trE : ℚ := Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  have hpoint : ∀ r' : shintaniSet F hd1 hdsf hθd hFgen ι p,
      bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι (shintaniCoord₁ r') (shintaniCoord₂ r') =
        (1 / 2 : ℚ) * quadFormShintani hd1 hdsf hθd hFgen ι r' -
          (trE / 2 + 1) * (shintaniCoord₁ r' + shintaniCoord₂ r') + (trE / 6 + 1 / 2) := fun r' ↦ by
    rw [bernoulliShintaniTerm_eq, quadFormShintani_def, quadFormF_def]; dsimp only [trE]; ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, sum_coords_shintaniCycle_eq_card]
  dsimp only [trE]; ring

end OrbitSetup

/-- **Theorem 1.2 (unconditional orbit-sum form)**: for any real quadratic field `F = ℚ(√d)` with
`h_F = 1`, `K = F(√(-p))` (`7 ≤ p`, `p ≡ 3 (mod 4)`, `(d/p) = -1`), and any complete reduced set
`L` of Shintani cycle representatives,
`[𝒪_Fˣ : 𝒪_F^{×,+}] · h_K = (1 / 2) ∑_{r ∈ L} χ_{K/F}(p r 𝒪_F) ∑_{i = 1}^{|C_r|} Q_F(ε_F^i • r)`.
This identity holds unconditionally for every `t ≥ 1`, even when different cycles have different
lengths. -/
theorem unitSignIndex_mul_classNumber_eq_orbitSum (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (ι : F →+* ℝ) (hFclass : NumberField.classNumber F = 1) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤)
    {L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p)}
    (hL : IsShintaniCycleReps hd1 hdsf hθd hFgen ι p L) :
    (unitSignIndex F : ℂ) * (NumberField.classNumber K : ℂ) =
      (1 / 2 : ℂ) * ∑ r ∈ L,
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r}) *
          ∑ i ∈ Finset.Icc 1 (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card,
            (quadFormShintani hd1 hdsf hθd hFgen ι
              ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ i) • r) : ℂ) := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let trE : ℚ := Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  let κ : ℂ := ((trE / 3 + 1 / 2 : ℚ) : ℂ)
  have hχ_const : ∀ r : shintaniSet F hd1 hdsf hθd hFgen ι p,
      ∀ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r,
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r'}) =
          heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r}) := fun r r' hr' ↦ by
    have hmem : r' ∈ MulAction.orbit (posUnitsSubgroup F) r := by
      simpa [shintaniCycle_def] using hr'
    obtain ⟨u, rfl⟩ := hmem
    exact heckeCharKF_span_posUnit_smul F K hd1 hdsf hθd hFgen ι hp7 hp3 hpinert hyK hFK u r
      (coe_shintaniMulP hp.out.pos r) (coe_shintaniMulP hp.out.pos (u • r))
  have horth : ∑ r ∈ L,
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r}) *
          ((shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card : ℂ) = 0 := by
    have h0 := sum_heckeCharKF_shintaniSet_eq_zero F K hd1 hdsf hθd hFgen ι hp7 hp3 hpinert hyK
      hFK (shintaniMulP hp.out.pos) (coe_shintaniMulP hp.out.pos)
    rw [sum_shintaniSet_eq_sum_cycles hd1 hdsf hθd hFgen ι p hL] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_congr rfl (hχ_const r), Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [unitSignIndex_mul_classNumber_eq_shintaniSum F K hd1 hdsf hθd hFgen ι hFclass hp7 hp3
      hpinert hyK hFK,
    sum_shintaniSet_eq_sum_cycles hd1 hdsf hθd hFgen ι p hL]
  have hstep : ∑ r ∈ L, ∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r,
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r'}) *
          (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ r') (shintaniCoord₂ r') : ℂ) =
      ∑ r ∈ L,
        ((1 / 2 : ℂ) * (heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r}) *
          ∑ i ∈ Finset.Icc 1 (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card,
            (quadFormShintani hd1 hdsf hθd hFgen ι
              ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ i) • r) : ℂ)) -
          κ * (heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r}) *
          ((shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card : ℂ))) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinner : ∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r,
          heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
              (Ideal.span {shintaniMulP hp.out.pos r'}) *
            (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
              (shintaniCoord₁ r') (shintaniCoord₂ r') : ℂ) =
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r}) *
          ((∑ r' ∈ shintaniCycleFinset hd1 hdsf hθd hFgen ι p r,
            bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
              (shintaniCoord₁ r') (shintaniCoord₂ r') : ℚ) : ℂ) := by
      rw [Rat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r' hr' ↦ by rw [hχ_const r r' hr']
    rw [hinner, sum_bernoulliShintaniTerm_shintaniCycle, Rat.cast_sub, Rat.cast_mul, Rat.cast_mul,
      Rat.cast_sum, Rat.cast_natCast,
      sum_shintaniCycleFinset_eq_sum_Icc hd1 hdsf hθd hFgen ι p r]
    change _ = (1 / 2 : ℂ) * (_ * _) - κ * (_ * _)
    dsimp only [κ, trE]; push_cast; ring
  rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, horth, mul_zero, sub_zero]

/-- **Theorem 1.2 (repaired orbit-sum form, no unit of norm `-1`)**: valid for all `t ≥ 1`. -/
theorem classNumber_eq_orbitSum (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ)
    (hFclass : NumberField.classNumber F = 1)
    (hnoNeg : ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤)
    {L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p)}
    (hL : IsShintaniCycleReps hd1 hdsf hθd hFgen ι p L) :
    (NumberField.classNumber K : ℂ) =
      (1 / 4 : ℂ) * ∑ r ∈ L,
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r}) *
          ∑ i ∈ Finset.Icc 1 (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card,
            (quadFormShintani hd1 hdsf hθd hFgen ι
              ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ i) • r) : ℂ) := by
  have hgen := unitSignIndex_mul_classNumber_eq_orbitSum F K hd1 hdsf hθd hFgen ι hFclass hp7 hp3
    hpinert hyK hFK hL
  rw [(unitSignIndex_eq_two_iff_not_exists_norm_neg_one hd1 hdsf hθd hFgen ι).mpr hnoNeg,
    Nat.cast_ofNat] at hgen
  linear_combination (1 / 2 : ℂ) * hgen

/-- **Theorem 1.2 (general form with uniform cycle length `ℓ_{F,p}`)**: whenever every nontrivial
Shintani cycle has length equal to `invPBasePeriod p = ℓ_{F,p}`, the double sum exchanges to
`∑_{1 ≤ i ≤ ℓ_{F,p}} ∑_{r ∈ L} χ_{K/F}(p r 𝒪_F) Q_F(ε_F^i • r)`. -/
theorem unitSignIndex_mul_classNumber_eq_cyclePeriodSum_of_uniform (F K : Type) [Field F]
    [NumberField F] [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ)
    (hFclass : NumberField.classNumber F = 1) {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤)
    (hunif : ∀ r : shintaniSet F hd1 hdsf hθd hFgen ι p,
      r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) →
      (shintaniCycleFinset hd1 hdsf hθd hFgen ι p r).card =
        invPBasePeriod hd1 hdsf hθd hFgen ι p)
    {L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p)}
    (hL : IsShintaniCycleReps hd1 hdsf hθd hFgen ι p L) :
    (unitSignIndex F : ℂ) * (NumberField.classNumber K : ℂ) =
      (1 / 2 : ℂ) * ∑ i ∈ Finset.Icc 1 (invPBasePeriod hd1 hdsf hθd hFgen ι p),
        ∑ r ∈ L,
          heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
              (Ideal.span {shintaniMulP hp.out.pos r}) *
            (quadFormShintani hd1 hdsf hθd hFgen ι
              ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ i) • r) : ℂ) := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  rw [unitSignIndex_mul_classNumber_eq_orbitSum F K hd1 hdsf hθd hFgen ι hFclass hp7 hp3 hpinert
    hyK hFK hL]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hker : r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)
  · have hχ0 := heckeCharKF_shintaniMulP_eq_zero_of_mem_ker F K hd1 hdsf hθd hFgen ι hp7 hp3
      hpinert hyK hFK hker
    simp [hχ0]
  · rw [hunif r hker, Finset.mul_sum]

/-- **Theorem 1.2 (`thm 1.2`, sharp uniform criterion)**: when `F` has no unit of norm `-1` and
`ε_F ^ M - 1 ∈ t p 𝒪_F`, the paper's exact period-length formula holds. -/
theorem classNumber_eq_cyclePeriodSum_of_pow_sub_one_mem_span_tp (F K : Type) [Field F]
    [NumberField F] [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ)
    (hFclass : NumberField.classNumber F = 1)
    (hnoNeg : ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤)
    (hspan : (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) ^ (epsModOrder hd1 hdsf hθd hFgen ι p) - 1 ∈
      Ideal.span {((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : 𝓞 F) * (p : 𝓞 F))})
    {L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p)}
    (hL : IsShintaniCycleReps hd1 hdsf hθd hFgen ι p L) :
    (NumberField.classNumber K : ℂ) =
      (1 / 4 : ℂ) * ∑ i ∈ Finset.Icc 1 (invPBasePeriod hd1 hdsf hθd hFgen ι p),
        ∑ r ∈ L,
          heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
              (Ideal.span {shintaniMulP hp.out.pos r}) *
            (quadFormShintani hd1 hdsf hθd hFgen ι
              ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ i) • r) : ℂ) := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hinv_eq : invPBasePeriod hd1 hdsf hθd hFgen ι p = epsModOrder hd1 hdsf hθd hFgen ι p :=
    (card_cycle_shintaniInvP_eq_invPBasePeriod hd1 hdsf hθd hFgen ι (by omega)).symm.trans
      (card_cycle_eq_epsModOrder_of_pow_sub_one_mem_span_tp hd1 hdsf hθd hFgen ι hp7 hpinert hspan
        (shintaniInvP_notMem_ker hd1 hdsf hθd hFgen ι (by omega)))
  have hgen := unitSignIndex_mul_classNumber_eq_cyclePeriodSum_of_uniform F K hd1 hdsf hθd hFgen ι
    hFclass hp7 hp3 hpinert hyK hFK
    (fun r hr ↦ (card_cycle_eq_epsModOrder_of_pow_sub_one_mem_span_tp hd1 hdsf hθd hFgen ι hp7
      hpinert hspan hr).trans hinv_eq.symm) hL
  rw [(unitSignIndex_eq_two_iff_not_exists_norm_neg_one hd1 hdsf hθd hFgen ι).mpr hnoNeg,
    Nat.cast_ofNat] at hgen
  linear_combination (1 / 2 : ℂ) * hgen

/-- **Theorem 1.2 (`thm 1.2`, `|t| = 1`)**: when `F` has no unit of norm `-1` and `|t| = 1`,
the paper's exact period-length formula holds. -/
theorem classNumber_eq_cyclePeriodSum_of_coordT_natAbs_eq_one (F K : Type) [Field F]
    [NumberField F] [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ)
    (hFclass : NumberField.classNumber F = 1)
    (hnoNeg : ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤)
    (ht : (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs = 1)
    {L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p)}
    (hL : IsShintaniCycleReps hd1 hdsf hθd hFgen ι p L) :
    (NumberField.classNumber K : ℂ) =
      (1 / 4 : ℂ) * ∑ i ∈ Finset.Icc 1 (invPBasePeriod hd1 hdsf hθd hFgen ι p),
        ∑ r ∈ L,
          heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
              (Ideal.span {shintaniMulP hp.out.pos r}) *
            (quadFormShintani hd1 hdsf hθd hFgen ι
              ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ i) • r) : ℂ) := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hgen := unitSignIndex_mul_classNumber_eq_cyclePeriodSum_of_uniform F K hd1 hdsf hθd hFgen ι
    hFclass hp7 hp3 hpinert hyK hFK
    (fun r hr ↦
      (card_cycle_eq_epsModOrder_of_coordT_natAbs_eq_one hd1 hdsf hθd hFgen ι hp7 hpinert ht
        hr).trans
      (minimalBasePeriod_eq_epsModOrder_of_coordT_natAbs_eq_one hd1 hdsf hθd hFgen ι hp7 hpinert
        ht hr).2.symm) hL
  rw [(unitSignIndex_eq_two_iff_not_exists_norm_neg_one hd1 hdsf hθd hFgen ι).mpr hnoNeg,
    Nat.cast_ofNat] at hgen
  linear_combination (1 / 2 : ℂ) * hgen

/-- **Theorem 1.2 (`thm 1.2`, `t = 1`)**: specialization of
`classNumber_eq_cyclePeriodSum_of_coordT_natAbs_eq_one` when `fundPosUnitCoordT = 1`. -/
theorem classNumber_eq_cyclePeriodSum_of_coordT_eq_one (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (ι : F →+* ℝ) (hFclass : NumberField.classNumber F = 1)
    (hnoNeg : ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤)
    (ht : fundPosUnitCoordT hd1 hdsf hθd hFgen ι = 1)
    {L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p)}
    (hL : IsShintaniCycleReps hd1 hdsf hθd hFgen ι p L) :
    (NumberField.classNumber K : ℂ) =
      (1 / 4 : ℂ) * ∑ i ∈ Finset.Icc 1 (invPBasePeriod hd1 hdsf hθd hFgen ι p),
        ∑ r ∈ L,
          heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
              (Ideal.span {shintaniMulP hp.out.pos r}) *
            (quadFormShintani hd1 hdsf hθd hFgen ι
              ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ i) • r) : ℂ) :=
  classNumber_eq_cyclePeriodSum_of_coordT_natAbs_eq_one F K hd1 hdsf hθd hFgen ι hFclass hnoNeg
    hp7 hp3 hpinert hyK hFK (by rw [ht]; rfl) hL

/-- Variant of Theorem 1.2 restricting the inner sum to nontrivial orbit representatives
`L \ ker(shintaniProj)` (matching Remark `trivial_cycles` and equation line 898). -/
theorem classNumber_eq_cyclePeriodSum_filter_notMem_ker (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (ι : F →+* ℝ) (hFclass : NumberField.classNumber F = 1)
    (hnoNeg : ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤)
    (ht : (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs = 1)
    {L : Finset (shintaniSet F hd1 hdsf hθd hFgen ι p)}
    (hL : IsShintaniCycleReps hd1 hdsf hθd hFgen ι p L) :
    have _ : DecidablePred (fun r : shintaniSet F hd1 hdsf hθd hFgen ι p ↦
        r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) := Classical.decPred _
    (NumberField.classNumber K : ℂ) =
      (1 / 4 : ℂ) * ∑ i ∈ Finset.Icc 1 (invPBasePeriod hd1 hdsf hθd hFgen ι p),
        ∑ r ∈ L.filter (fun r ↦ r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)),
          heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
              (Ideal.span {shintaniMulP hp.out.pos r}) *
            (quadFormShintani hd1 hdsf hθd hFgen ι
              ((fundPosUnitPos hd1 hdsf hθd hFgen ι ^ i) • r) : ℂ) := by
  intro _
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  rw [classNumber_eq_cyclePeriodSum_of_coordT_natAbs_eq_one F K hd1 hdsf hθd hFgen ι hFclass
    hnoNeg hp7 hp3 hpinert hyK hFK ht hL]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_subset (Finset.filter_subset _ _)
    fun r hr hnot ↦ ?_).symm
  have hker : r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) := by
    by_contra hmem; exact hnot (Finset.mem_filter.mpr ⟨hr, hmem⟩)
  rw [heckeCharKF_shintaniMulP_eq_zero_of_mem_ker F K hd1 hdsf hθd hFgen ι hp7 hp3 hpinert hyK
    hFK hker, zero_mul]

end TheoremOnePointTwo

end Papers.arxiv_2309_04066
