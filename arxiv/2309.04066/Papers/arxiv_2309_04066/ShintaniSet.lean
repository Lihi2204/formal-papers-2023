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

public import Papers.arxiv_2309_04066.Units

import Papers.arxiv_2309_04066.Discriminant

/-!
# Shintani Sets, Ring-Module Structure, and Quotient Isomorphism

Formalization of the Shintani set $R_{F,p}$ and its algebraic properties in Section 2.2 of
Elizabeth Athaide, Emma Cardwell, and Christina Thompson, *Class Number Formulas for Certain
Biquadratic Fields* (arXiv:2309.04066v1).

## Main declarations

- `shintaniSet`, `shintaniSet_def`, `mem_shintaniSet_iff`, `shintaniCoord₁`, `shintaniCoord₁_def`,
  `shintaniCoord₂`, `shintaniCoord₂_def`, `coe_eq_coords`, `shintaniCoord₁_mem_Ioc`,
  `shintaniCoord₂_mem_Ico`, `one_mem_shintaniSet`, `inv_p_mem_shintaniSet`: the Shintani set
  $R_{F,p} \subset \frac{1}{p}\mathcal{O}_F$, unique rational coordinates $(r_1, r_2) \in
  (0, 1] \times [0, 1)$, and membership of $1$ and $1/p$.
- `mem_shintaniSet_iff_natCoords`, `shintaniSetEquivCoords`, `isEmpty_shintaniSet_zero`,
  `instFintypeShintaniSet`, `card_shintaniSet`: Lemma `shin_set_construction` expressing
  $R_{F,p}$ via integer coordinates $(A, B)$ with $t \mid A + s B$ and establishing
  $|R_{F,p}| = |t| p^2$.
- `instAddCommGroupShintaniSet`, `instModuleShintaniSet`, `invPSubmodule`, `adjoinSubmodule`,
  `shintaniSetEquivQuotient`, `shintaniProj`, `surjective_shintaniProj`, `fieldQuotientSpanP`,
  `card_quotient_span_p`, `shintaniProjQuotKerLinearEquiv`, `shintaniProjQuotKerAddEquiv`:
  Proposition `pi_prop` and Remark identifying $R_{F,p} \cong \frac{1}{p}\mathcal{O}_F /
  \mathbb{Z}[\varepsilon_F]$ as a $\mathbb{Z}[\varepsilon_F]$-module with a surjective
  projection onto the finite field $\mathcal{O}_F / p\mathcal{O}_F$ of size $p^2$.
- `mem_ker_shintaniProj_iff`: Lemma `kernel_of_phi_lemma`, characterizing $\ker(\pi) = R_{F,p}
  \cap \mathcal{O}_F$.
- `kappaElem`, `kappaElem_def`, `kappaElem_mem_ker`, `kerShintaniProjEquivFin`,
  `card_ker_shintaniProj`, `card_compl_ker_shintaniProj`: Lemma `explicit_kernel` giving the
  explicit $t$-element enumeration $\kappa_i$ of $\ker(\pi)$ and $|R_{F,p} \setminus \ker(\pi)|
  = |t| p^2 - |t|$.

## Source correspondence

- Section 2.2 (`shin_set_construction`, `pi_prop`, `kernel_of_phi_lemma`, `explicit_kernel`) of
  `ATHAIDE_CARDWELL_THOMPSON.tex` (lines 354–446).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_04066

open NumberField Module
open scoped NumberField nonZeroDivisors

/-! ### 1. Definition of `shintaniSet` and canonical coordinates -/

section ShintaniSet

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)
include hd1 hdsf hθd hFgen ι

/-- The second `basisThetaF`-coordinate `t` of `fundPosUnit` is nonzero. -/
theorem fundPosUnitCoordT_ne_zero : fundPosUnitCoordT hd1 hdsf hθd hFgen ι ≠ 0 := by
  intro ht
  have hε : (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) =
      (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : 𝓞 F) := by
    simpa [ht] using fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι
  have hnorm : Algebra.norm ℤ (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) =
      (fundPosUnitCoordS hd1 hdsf hθd hFgen ι) ^ 2 := by
    rw [hε, show (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : 𝓞 F) = algebraMap ℤ (𝓞 F) _ from rfl,
      Algebra.norm_algebraMap, RingOfIntegers.rank, finrank_rat_F_eq_two hd1 hdsf hθd hFgen]
  rw [norm_fundPosUnit_eq_one] at hnorm
  have hι_eq : ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℝ) := by
    have hF : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
        (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : F) := by
      simpa using congrArg (algebraMap (𝓞 F) F) hε
    rw [hF, map_intCast]
  have hgt := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
  rcases mul_eq_zero.mp (by linarith : (fundPosUnitCoordS hd1 hdsf hθd hFgen ι - 1) *
      (fundPosUnitCoordS hd1 hdsf hθd hFgen ι + 1) = 0) with _ | _
  · rw [show fundPosUnitCoordS hd1 hdsf hθd hFgen ι = 1 by omega, Int.cast_one] at hι_eq; linarith
  · rw [show fundPosUnitCoordS hd1 hdsf hθd hFgen ι = -1 by omega,
      Int.cast_neg, Int.cast_one] at hι_eq; linarith
/-- `{1, ε_F}` is `ℚ`-linearly independent in `F`. -/
theorem eq_of_rat_coords_eq {q₁ q₂ q₁' q₂' : ℚ}
    (h : algebraMap ℚ F q₁ + algebraMap ℚ F q₂ * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      algebraMap ℚ F q₁' + algebraMap ℚ F q₂' * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) :
    q₁ = q₁' ∧ q₂ = q₂' := by
  let εF : F := ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  let σ₂ := conjRealEmb hd1 hdsf hθd hFgen ι
  have hι1 : (q₁ : ℝ) + (q₂ : ℝ) * ι εF = (q₁' : ℝ) + (q₂' : ℝ) * ι εF := by
    simpa [εF, eq_ratCast] using congrArg ι h
  have hσ2 : (q₁ : ℝ) + (q₂ : ℝ) * σ₂ εF = (q₁' : ℝ) + (q₂' : ℝ) * σ₂ εF := by
    simpa [εF, eq_ratCast] using congrArg σ₂ h
  have hdiff : ((q₂ : ℝ) - (q₂' : ℝ)) * (ι εF - (ι εF)⁻¹) = 0 := by
    rw [conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι] at hσ2; linarith
  have hq2r : (q₂ : ℝ) = (q₂' : ℝ) := by
    have hgt := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
    have hinv : (ι εF)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (by linarith)))
  rw [hq2r] at hι1
  exact ⟨Rat.cast_injective (by linarith : (q₁ : ℝ) = (q₁' : ℝ)), Rat.cast_injective hq2r⟩
/-- `{1, θ_F}` is `ℚ`-linearly independent in `F`. -/
theorem eq_of_thetaF_rat_coords_eq {q₁ q₂ q₁' q₂' : ℚ}
    (h : algebraMap ℚ F q₁ + algebraMap ℚ F q₂ * (thetaF hd1 hdsf hθd : F) =
      algebraMap ℚ F q₁' + algebraMap ℚ F q₂' * (thetaF hd1 hdsf hθd : F)) :
    q₁ = q₁' ∧ q₂ = q₂' := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have hε : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (s : F) + (t : F) * (thetaF hd1 hdsf hθd : F) := by
    simpa [s, t] using congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
  have hmul : algebraMap ℚ F (t * q₁ - s * q₂) + algebraMap ℚ F q₂ *
        ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      algebraMap ℚ F (t * q₁' - s * q₂') + algebraMap ℚ F q₂' *
        ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by
    have htF := congrArg (fun x : F ↦ (t : F) * x) h
    simp only [map_sub, map_mul, eq_ratCast, Rat.cast_intCast] at htF ⊢
    rw [hε]; linear_combination htF
  obtain ⟨h1, h2⟩ := eq_of_rat_coords_eq hd1 hdsf hθd hFgen ι hmul; subst h2
  exact ⟨mul_left_cancel₀ (Int.cast_ne_zero.mpr (fundPosUnitCoordT_ne_zero hd1 hdsf hθd hFgen ι))
    (by linarith), rfl⟩
end ShintaniSet

/-- The Shintani set `R_{F,p}`: elements `r = r₁ + r₂ * ε_F ∈ (1/p) 𝒪_F` with `r₁ ∈ (0, 1]`
and `r₂ ∈ [0, 1)`. -/
def shintaniSet (F : Type*) [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (p : ℕ) : Set F :=
  {r : F | r ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹) ∧
    ∃ r₁ r₂ : ℚ, r₁ ∈ Set.Ioc 0 1 ∧ r₂ ∈ Set.Ico 0 1 ∧
      r = algebraMap ℚ F r₁ + algebraMap ℚ F r₂ * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}
/-- Definitional unfolding of `shintaniSet`. -/
theorem shintaniSet_def (F : Type*) [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (p : ℕ) :
    shintaniSet F hd1 hdsf hθd hFgen ι p =
      {r : F | r ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹) ∧
        ∃ r₁ r₂ : ℚ, r₁ ∈ Set.Ioc 0 1 ∧ r₂ ∈ Set.Ico 0 1 ∧
          r = algebraMap ℚ F r₁ + algebraMap ℚ F r₂ *
            ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} := (rfl)
/-- Membership characterization of `shintaniSet`. -/
theorem mem_shintaniSet_iff {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (p : ℕ) (r : F) :
    r ∈ shintaniSet F hd1 hdsf hθd hFgen ι p ↔
      r ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹) ∧
        ∃ r₁ r₂ : ℚ, r₁ ∈ Set.Ioc 0 1 ∧ r₂ ∈ Set.Ico 0 1 ∧
          r = algebraMap ℚ F r₁ + algebraMap ℚ F r₂ *
            ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := Iff.rfl

section CoordExtractors

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} {hd1 : 1 < d} {hdsf : Squarefree d}
  {θd : 𝓞 F} {hθd : (θd : F) ^ 2 = (d : F)} {hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤}
  {ι : F →+* ℝ} {p : ℕ}

/-- Canonical first coordinate `r₁ ∈ (0, 1]` of an element `r = r₁ + r₂ * ε_F` in `R_{F,p}`. -/
noncomputable def shintaniCoord₁ (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : ℚ :=
  Classical.choose ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).2
/-- Definitional unfolding of `shintaniCoord₁`. -/
theorem shintaniCoord₁_def (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : shintaniCoord₁ r =
    Classical.choose ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).2 := (rfl)
/-- Canonical second coordinate `r₂ ∈ [0, 1)` of an element `r = r₁ + r₂ * ε_F` in `R_{F,p}`. -/
noncomputable def shintaniCoord₂ (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : ℚ :=
  Classical.choose (Classical.choose_spec
    ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).2)
/-- Definitional unfolding of `shintaniCoord₂`. -/
theorem shintaniCoord₂_def (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : shintaniCoord₂ r =
    Classical.choose (Classical.choose_spec
      ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).2) := (rfl)
/-- The first Shintani coordinate lies in `(0, 1]`. -/
theorem shintaniCoord₁_mem_Ioc (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniCoord₁ r ∈ Set.Ioc 0 1 :=
  (Classical.choose_spec (Classical.choose_spec
    ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).2)).1
/-- The second Shintani coordinate lies in `[0, 1)`. -/
theorem shintaniCoord₂_mem_Ico (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniCoord₂ r ∈ Set.Ico 0 1 :=
  (Classical.choose_spec (Classical.choose_spec
    ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).2)).2.1
theorem shintaniCoord₁_pos (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : 0 < shintaniCoord₁ r :=
  (shintaniCoord₁_mem_Ioc r).1
theorem shintaniCoord₁_le_one (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : shintaniCoord₁ r ≤ 1 :=
  (shintaniCoord₁_mem_Ioc r).2
theorem shintaniCoord₂_nonneg (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : 0 ≤ shintaniCoord₂ r :=
  (shintaniCoord₂_mem_Ico r).1
theorem shintaniCoord₂_lt_one (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : shintaniCoord₂ r < 1 :=
  (shintaniCoord₂_mem_Ico r).2
/-- Coordinate expansion `(r : F) = shintaniCoord₁ r + shintaniCoord₂ r * ε_F`. -/
theorem coe_eq_coords (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    (r : F) = algebraMap ℚ F (shintaniCoord₁ r) +
      algebraMap ℚ F (shintaniCoord₂ r) * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) :=
  (Classical.choose_spec (Classical.choose_spec
    ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).2)).2.2
/-- Uniqueness of rational coordinates for elements of `shintaniSet`. -/
theorem shintaniCoords_unique (r : shintaniSet F hd1 hdsf hθd hFgen ι p) {q₁ q₂ : ℚ}
    (hq : (r : F) = algebraMap ℚ F q₁ +
      algebraMap ℚ F q₂ * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) :
    q₁ = shintaniCoord₁ r ∧ q₂ = shintaniCoord₂ r :=
  eq_of_rat_coords_eq hd1 hdsf hθd hFgen ι (hq.symm.trans (coe_eq_coords r))
/-- Extensionality for `shintaniSet` via `shintaniCoord₁` and `shintaniCoord₂`. -/
theorem ext_of_coords_eq {r r' : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (h₁ : shintaniCoord₁ r = shintaniCoord₁ r') (h₂ : shintaniCoord₂ r = shintaniCoord₂ r') :
    r = r' := by apply Subtype.ext; rw [coe_eq_coords r, coe_eq_coords r', h₁, h₂]

end CoordExtractors

private lemma mem_invP_of_mul_mem_range {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : 0 < p)
    {x : F} (hx : (p : F) * x ∈ Set.range (algebraMap (𝓞 F) F)) :
    x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹) := by
  obtain ⟨z, hz⟩ := hx; refine (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mpr ⟨z, ?_⟩
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'; rw [Algebra.smul_def, hz]; field_simp
private noncomputable def invPMulP {F : Type*} [Field F] [NumberField F] (p : ℕ) (x : F)
    (hx : x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹)) : 𝓞 F :=
  Classical.choose ((FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx)
private lemma coe_invPMulP {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : 0 < p) {x : F}
    (hx : x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹)) :
    (invPMulP p x hx : F) = (p : F) * x := by
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hspec := Classical.choose_spec ((FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx)
  rw [Algebra.smul_def] at hspec; apply mul_right_cancel₀ (inv_ne_zero hpF)
  dsimp [invPMulP]; rw [RingOfIntegers.coe_eq_algebraMap, hspec]; field_simp
private lemma int_sign_sq {t : ℤ} (ht : t ≠ 0) : t.sign * t.sign = 1 := by
  rcases Int.sign_trichotomy t with h | h | h
  · simp [h]
  · exact absurd (Int.sign_eq_zero_iff_zero.mp h) ht
  · simp [h]
private lemma mod_sub_emod_eq {m : ℤ} (hm : 0 < m) {s A₀ B₀ : ℤ} (hdvd : m ∣ A₀ + s * B₀) :
    m - (s * B₀) % m = (A₀ - 1) % m + 1 := by
  have hsum_mod : (A₀ + s * B₀) % m = 0 := Int.emod_eq_zero_of_dvd hdvd
  have hu_eq : (A₀ - 1) % m + 1 + (s * B₀) % m =
      A₀ + s * B₀ - m * ((A₀ - 1) / m + (s * B₀) / m) := by
    have h1 := Int.emod_add_mul_ediv (A₀ - 1) m; have h2 := Int.emod_add_mul_ediv (s * B₀) m
    linarith
  have hu_mod : ((A₀ - 1) % m + 1 + (s * B₀) % m) % m = 0 := by
    rw [hu_eq, Int.sub_emod, hsum_mod, Int.mul_emod_right, sub_zero, Int.zero_emod]
  have ha1_lt := Int.emod_lt_of_pos (A₀ - 1) hm; have ha1_nn := Int.emod_nonneg (A₀ - 1) hm.ne'
  have hb_lt := Int.emod_lt_of_pos (s * B₀) hm; have hb_nn := Int.emod_nonneg (s * B₀) hm.ne'
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hu_mod
  have hk1 : k = 1 := by
    have hpos : 0 < k := by nlinarith
    have hlt2 : k < 2 := by nlinarith
    omega
  rw [hk1, mul_one] at hk; linarith

section MemSpecial

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)
include hd1 hdsf hθd hFgen ι

/-- `1` lies in `shintaniSet` whenever `0 < p`. -/
theorem one_mem_shintaniSet {p : ℕ} (hp : 0 < p) :
    (1 : F) ∈ shintaniSet F hd1 hdsf hθd hFgen ι p :=
  ⟨mem_invP_of_mul_mem_range hp ⟨(p : 𝓞 F), by simp⟩, 1, 0, ⟨zero_lt_one, le_rfl⟩,
    ⟨le_rfl, zero_lt_one⟩, by simp⟩
/-- `(p : F)⁻¹` lies in `shintaniSet` whenever `0 < p`. -/
theorem inv_p_mem_shintaniSet {p : ℕ} (hp : 0 < p) :
    (p : F)⁻¹ ∈ shintaniSet F hd1 hdsf hθd hFgen ι p :=
  ⟨FractionalIdeal.mem_spanSingleton_self _ _, (p : ℚ)⁻¹, 0,
    ⟨inv_pos.mpr (Nat.cast_pos.mpr hp), inv_le_one_of_one_le₀ (by exact_mod_cast hp)⟩,
    ⟨le_rfl, zero_lt_one⟩, by simp [eq_ratCast]⟩
/-- The canonical element `1 ∈ R_{F,p}`. -/
noncomputable def shintaniOne {p : ℕ} (hp : 0 < p) : shintaniSet F hd1 hdsf hθd hFgen ι p :=
  ⟨1, one_mem_shintaniSet hd1 hdsf hθd hFgen ι hp⟩
/-- The canonical element `1/p ∈ R_{F,p}`. -/
noncomputable def shintaniInvP {p : ℕ} (hp : 0 < p) : shintaniSet F hd1 hdsf hθd hFgen ι p :=
  ⟨(p : F)⁻¹, inv_p_mem_shintaniSet hd1 hdsf hθd hFgen ι hp⟩
@[simp] theorem coe_shintaniOne {p : ℕ} (hp : 0 < p) :
    ((shintaniOne hd1 hdsf hθd hFgen ι hp : shintaniSet F hd1 hdsf hθd hFgen ι p) : F) = 1 :=
  (rfl)
@[simp] theorem coe_shintaniInvP {p : ℕ} (hp : 0 < p) :
    ((shintaniInvP hd1 hdsf hθd hFgen ι hp : shintaniSet F hd1 hdsf hθd hFgen ι p) : F) =
      (p : F)⁻¹ := (rfl)
@[simp] theorem shintaniCoord₁_shintaniOne {p : ℕ} (hp : 0 < p) :
    shintaniCoord₁ (shintaniOne hd1 hdsf hθd hFgen ι hp) = 1 :=
  (shintaniCoords_unique _ (q₁ := 1) (q₂ := 0) (by rw [coe_shintaniOne]; simp)).1.symm
@[simp] theorem shintaniCoord₂_shintaniOne {p : ℕ} (hp : 0 < p) :
    shintaniCoord₂ (shintaniOne hd1 hdsf hθd hFgen ι hp) = 0 :=
  (shintaniCoords_unique _ (q₁ := 1) (q₂ := 0) (by rw [coe_shintaniOne]; simp)).2.symm
@[simp] theorem shintaniCoord₁_shintaniInvP {p : ℕ} (hp : 0 < p) :
    shintaniCoord₁ (shintaniInvP hd1 hdsf hθd hFgen ι hp) = (p : ℚ)⁻¹ :=
  (shintaniCoords_unique _ (q₁ := (p : ℚ)⁻¹) (q₂ := 0) (by
    rw [coe_shintaniInvP]; simp [eq_ratCast])).1.symm
@[simp] theorem shintaniCoord₂_shintaniInvP {p : ℕ} (hp : 0 < p) :
    shintaniCoord₂ (shintaniInvP hd1 hdsf hθd hFgen ι hp) = 0 :=
  (shintaniCoords_unique _ (q₁ := (p : ℚ)⁻¹) (q₂ := 0) (by
    rw [coe_shintaniInvP]; simp [eq_ratCast])).2.symm
end MemSpecial
/-! ### 2. Explicit coordinate construction `shin_set_construction` and cardinality -/
section ShinSetConstruction

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
include hd1 hdsf hθd hFgen

private lemma spanSingleton_inv_mem_iff_basisThetaF {p : ℕ} (hp : 0 < p) (r : F) :
    r ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹) ↔
      ∃ A' B' : ℤ, (p : F) * r = (A' : F) + (B' : F) * (thetaF hd1 hdsf hθd : F) := by
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  constructor
  · intro hr; obtain ⟨z, hz⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hr
    have hsum := congrArg (algebraMap (𝓞 F) F) ((basisThetaF hd1 hdsf hθd hFgen).sum_repr z)
    rw [Fin.sum_univ_two, basisThetaF_zero, basisThetaF_one, zsmul_eq_mul, zsmul_eq_mul,
      mul_one, map_add, map_mul] at hsum
    have hzx : (p : F) * r = (z : F) := by
      rw [← hz, Algebra.smul_def, RingOfIntegers.coe_eq_algebraMap]; field_simp
    refine ⟨(basisThetaF hd1 hdsf hθd hFgen).repr z 0,
      (basisThetaF hd1 hdsf hθd hFgen).repr z 1, ?_⟩
    rw [hzx, RingOfIntegers.coe_eq_algebraMap, ← hsum]; simp
  · rintro ⟨A', B', hAB⟩
    refine mem_invP_of_mul_mem_range hp ⟨(A' : 𝓞 F) + (B' : 𝓞 F) * thetaF hd1 hdsf hθd, ?_⟩
    rw [← RingOfIntegers.coe_eq_algebraMap]; push_cast; exact hAB.symm

variable (ι : F →+* ℝ)
include ι

private lemma invP_thetaF_rat_coords {p : ℕ} (hp : 0 < p) {r : F}
    (hr_frac : r ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹)) {q₁ q₂ : ℚ}
    (hr_eq : r = algebraMap ℚ F q₁ +
      algebraMap ℚ F q₂ * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) :
    ∃ A' B' : ℤ, (p : ℚ) * (q₁ + (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * q₂) = (A' : ℚ) ∧
      (p : ℚ) * (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * q₂ = (B' : ℚ) := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have hε : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (s : F) + (t : F) * (thetaF hd1 hdsf hθd : F) := by
    simpa [s, t] using congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
  obtain ⟨A', B', hAB'⟩ :=
    (spanSingleton_inv_mem_iff_basisThetaF hd1 hdsf hθd hFgen hp r).mp hr_frac
  have hpr_eq : (p : F) * r = algebraMap ℚ F ((p : ℚ) * (q₁ + (s : ℚ) * q₂)) +
      algebraMap ℚ F ((p : ℚ) * (t : ℚ) * q₂) * (thetaF hd1 hdsf hθd : F) := by
    rw [hr_eq, hε]
    simp only [eq_ratCast, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_intCast]; ring
  exact ⟨A', B', eq_of_thetaF_rat_coords_eq hd1 hdsf hθd hFgen ι (hpr_eq.symm.trans (by
    rw [eq_ratCast, eq_ratCast, Rat.cast_intCast, Rat.cast_intCast]; exact hAB'))⟩

/-- **Lemma `shin_set_construction`**: `r ∈ R_{F,p}` iff `r = (A / (tp)) + (B / (tp)) * ε_F`
with `A ∈ (0, tp] ∩ ℤ`, `B ∈ [0, tp) ∩ ℤ`, and `t ∣ A + s * B`. -/
theorem mem_shintaniSet_iff_natCoords (hι : 0 < ι (θd : F)) {p : ℕ} (hp : 0 < p) (r : F) :
    r ∈ shintaniSet F hd1 hdsf hθd hFgen ι p ↔
      ∃ A B : ℤ, A ∈ Set.Ioc 0 (fundPosUnitCoordT hd1 hdsf hθd hFgen ι * p) ∧
        B ∈ Set.Ico 0 (fundPosUnitCoordT hd1 hdsf hθd hFgen ι * p) ∧
        fundPosUnitCoordT hd1 hdsf hθd hFgen ι ∣ A + fundPosUnitCoordS hd1 hdsf hθd hFgen ι * B ∧
        r = algebraMap ℚ F ((A : ℚ) / (fundPosUnitCoordT hd1 hdsf hθd hFgen ι * p)) +
          algebraMap ℚ F ((B : ℚ) / (fundPosUnitCoordT hd1 hdsf hθd hFgen ι * p)) *
            ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have ht_pos : 0 < t := fundPosUnit_im_pos hd1 hdsf hθd hFgen ι hι
  have htp_q : (0 : ℚ) < (t : ℚ) * (p : ℚ) := by
    exact_mod_cast mul_pos ht_pos (Int.natCast_pos.mpr hp)
  have hε : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (s : F) + (t : F) * (thetaF hd1 hdsf hθd : F) := by
    simpa [s, t] using congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
  constructor
  · intro hr
    obtain ⟨hr_frac, r₁, r₂, hr₁, hr₂, hr_eq⟩ :=
      (mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p r).mp hr
    obtain ⟨A', B', h1, h2⟩ := invP_thetaF_rat_coords hd1 hdsf hθd hFgen ι hp hr_frac hr_eq
    let B : ℤ := B'; let A : ℤ := t * A' - s * B'
    have hB_eq : r₂ = (B : ℚ) / ((t : ℚ) * (p : ℚ)) := (eq_div_iff htp_q.ne').mpr (by linarith [h2])
    have hA_eq : r₁ = (A : ℚ) / ((t : ℚ) * (p : ℚ)) := by
      rw [show (A : ℚ) = (t : ℚ) * (A' : ℚ) - (s : ℚ) * (B' : ℚ) by dsimp [A]; push_cast; ring,
        eq_div_iff htp_q.ne']; linear_combination (t : ℚ) * h1 - (s : ℚ) * h2
    have hA1 : 0 < A := by
      have hq := (lt_div_iff₀ htp_q).mp (hA_eq ▸ hr₁.1); rw [zero_mul] at hq; exact_mod_cast hq
    have hB1 : 0 ≤ B := by
      have hq := (le_div_iff₀ htp_q).mp (hB_eq ▸ hr₂.1); rw [zero_mul] at hq; exact_mod_cast hq
    have hA2 : A ≤ t * p := by
      exact_mod_cast (by
        simpa [Int.cast_mul, Int.cast_natCast] using (div_le_one htp_q).mp (hA_eq ▸ hr₁.2) :
          (A : ℚ) ≤ (t * p : ℤ))
    have hB2 : B < t * p := by
      exact_mod_cast (by
        simpa [Int.cast_mul, Int.cast_natCast] using (div_lt_one htp_q).mp (hB_eq ▸ hr₂.2) :
          (B : ℚ) < (t * p : ℤ))
    refine ⟨A, B, Set.mem_Ioc.mpr ⟨hA1, hA2⟩, Set.mem_Ico.mpr ⟨hB1, hB2⟩,
      ⟨A', by dsimp [A, B]; ring⟩, by rw [hr_eq, hA_eq, hB_eq]⟩
  · rintro ⟨A, B, hA, hB, ⟨A', hA'⟩, rfl⟩
    refine ⟨(spanSingleton_inv_mem_iff_basisThetaF hd1 hdsf hθd hFgen hp _).mpr ⟨A', B, ?_⟩, _, _,
      ⟨div_pos (by exact_mod_cast hA.1) htp_q, (div_le_one htp_q).mpr (by exact_mod_cast hA.2)⟩,
      ⟨div_nonneg (by exact_mod_cast hB.1) htp_q.le,
        (div_lt_one htp_q).mpr (by exact_mod_cast hB.2)⟩, rfl⟩
    have htF : (t : F) ≠ 0 := Int.cast_ne_zero.mpr ht_pos.ne'
    have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hA'_F : (A : F) + (s : F) * (B : F) = (t : F) * (A' : F) := by exact_mod_cast hA'
    rw [hε]; simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast]
    change (p : F) * ((A : F) / ((t : F) * (p : F)) +
      (B : F) / ((t : F) * (p : F)) * ((s : F) + (t : F) * (thetaF hd1 hdsf hθd : F))) = _
    field_simp; linear_combination hA'_F

private lemma shintaniSet_absCoords {p : ℕ} (hp : 0 < p)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    let m : ℕ := (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs
    ∃ A₀ B₀ : ℤ, A₀ ∈ Set.Ioc 0 ((m : ℤ) * p) ∧ B₀ ∈ Set.Ico 0 ((m : ℤ) * p) ∧
      (m : ℤ) ∣ A₀ + fundPosUnitCoordS hd1 hdsf hθd hFgen ι * B₀ ∧
      shintaniCoord₁ r = (A₀ : ℚ) / ((m : ℚ) * (p : ℚ)) ∧
      shintaniCoord₂ r = (B₀ : ℚ) / ((m : ℚ) * (p : ℚ)) := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  let m : ℕ := t.natAbs; have ht_ne : t ≠ 0 := fundPosUnitCoordT_ne_zero hd1 hdsf hθd hFgen ι
  have hmp_q : (0 : ℚ) < (m : ℚ) * (p : ℚ) := by
    have : 0 < m := Int.natAbs_pos.mpr ht_ne; positivity
  have hm_eq : (m : ℤ) = t.sign * t := (Int.sign_mul_self t).symm
  have hm_q : (m : ℚ) = (t.sign : ℚ) * (t : ℚ) := by exact_mod_cast hm_eq
  obtain ⟨A', B', h1, h2⟩ := invP_thetaF_rat_coords hd1 hdsf hθd hFgen ι hp
    ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).1 (coe_eq_coords r)
  let A₀ : ℤ := t.sign * (t * A' - s * B'); let B₀ : ℤ := t.sign * B'
  have hq1 : (m : ℚ) * (p : ℚ) * shintaniCoord₁ r = (A₀ : ℚ) := by
    rw [hm_q]; dsimp [A₀]; push_cast
    linear_combination (t.sign : ℚ) * ((t : ℚ) * h1 - (s : ℚ) * h2)
  have hq2 : (m : ℚ) * (p : ℚ) * shintaniCoord₂ r = (B₀ : ℚ) := by
    rw [hm_q]; dsimp [B₀]; push_cast; linear_combination (t.sign : ℚ) * h2
  refine ⟨A₀, B₀, ⟨by exact_mod_cast (hq1 ▸ mul_pos hmp_q (shintaniCoord₁_pos r)),
      by exact_mod_cast (by rw [← hq1]; simpa [Int.cast_mul, Int.cast_natCast] using
        mul_le_of_le_one_right hmp_q.le (shintaniCoord₁_le_one r) :
          (A₀ : ℚ) ≤ ((m : ℤ) * p : ℤ))⟩,
    ⟨by exact_mod_cast (hq2 ▸ mul_nonneg hmp_q.le (shintaniCoord₂_nonneg r)),
      by exact_mod_cast (by rw [← hq2]; simpa [Int.cast_mul, Int.cast_natCast] using
        mul_lt_of_lt_one_right hmp_q (shintaniCoord₂_lt_one r) :
          (B₀ : ℚ) < ((m : ℤ) * p : ℤ))⟩,
    ⟨A', by dsimp [A₀, B₀]; rw [hm_eq]; ring⟩,
    (eq_div_iff hmp_q.ne').mpr (by linarith [hq1]), (eq_div_iff hmp_q.ne').mpr (by linarith [hq2])⟩

/-- Explicit bijection between `shintaniSet` and `Fin p × Fin (t.natAbs * p)` for `0 < p`. -/
noncomputable def shintaniSetEquivCoords {p : ℕ} (hp : 0 < p) :
    shintaniSet F hd1 hdsf hθd hFgen ι p ≃
      Fin p × Fin ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs * p) := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  let m : ℕ := t.natAbs; have ht_ne : t ≠ 0 := fundPosUnitCoordT_ne_zero hd1 hdsf hθd hFgen ι
  have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr (Int.natAbs_pos.mpr ht_ne)
  have hmp_q : (0 : ℚ) < (m : ℚ) * (p : ℚ) := by positivity
  have hm_eq : (m : ℤ) = t.sign * t := (Int.sign_mul_self t).symm
  have htsgn : t.sign * t.sign = 1 := int_sign_sq ht_ne
  have hε : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (s : F) + (t : F) * (thetaF hd1 hdsf hθd : F) := by
    simpa [s, t] using congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
  let fwd (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : Fin p × Fin (m * p) :=
    let A₀ := ⌈(m : ℚ) * (p : ℚ) * shintaniCoord₁ r⌉
    let B₀ := ⌊(m : ℚ) * (p : ℚ) * shintaniCoord₂ r⌋
    have hA₀_pos : 0 < A₀ := Int.ceil_pos.mpr (mul_pos hmp_q (shintaniCoord₁_pos r))
    have hA₀_le : A₀ ≤ (m : ℤ) * p := Int.ceil_le.mpr
      (by simpa [Int.cast_mul, Int.cast_natCast] using
        mul_le_of_le_one_right hmp_q.le (shintaniCoord₁_le_one r))
    have hB₀_lt : B₀ < (m : ℤ) * p := Int.floor_lt.mpr
      (by simpa [Int.cast_mul, Int.cast_natCast] using
        mul_lt_of_lt_one_right hmp_q (shintaniCoord₂_lt_one r))
    (⟨((A₀ - 1) / (m : ℤ)).natAbs, by
        have h1 : 0 ≤ (A₀ - 1) / (m : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have h2 : (A₀ - 1) / (m : ℤ) < p := Int.ediv_lt_of_lt_mul hmZ (by nlinarith)
        omega⟩,
      ⟨B₀.natAbs, by
        have h1 : 0 ≤ B₀ := Int.floor_nonneg.mpr (mul_nonneg hmp_q.le (shintaniCoord₂_nonneg r))
        omega⟩)
  let bwd (q : Fin p × Fin (m * p)) : shintaniSet F hd1 hdsf hθd hFgen ι p :=
    let B₀ : ℤ := (q.2 : ℤ); let r₀ : ℤ := (m : ℤ) - (s * B₀) % (m : ℤ)
    let A₀ : ℤ := (m : ℤ) * (q.1 : ℤ) + r₀
    have h1 : 1 ≤ r₀ := by have := Int.emod_lt_of_pos (s * B₀) hmZ; omega
    have h2 : r₀ ≤ m := by have := Int.emod_nonneg (s * B₀) hmZ.ne'; omega
    have hpos : 0 < A₀ := by have : (0 : ℤ) ≤ q.1 := Int.natCast_nonneg _; nlinarith
    have hle : A₀ ≤ (m : ℤ) * p := by
      have hq1 : (q.1 : ℤ) + 1 ≤ p := by exact_mod_cast q.1.isLt
      dsimp [A₀]; nlinarith
    have hdvd : (m : ℤ) ∣ A₀ + s * B₀ := ⟨(q.1 : ℤ) + 1 + (s * B₀) / (m : ℤ), by
      have := Int.emod_add_mul_ediv (s * B₀) (m : ℤ); dsimp [A₀, r₀]; linarith⟩
    let x := algebraMap ℚ F ((A₀ : ℚ) / ((m : ℚ) * p)) +
      algebraMap ℚ F ((B₀ : ℚ) / ((m : ℚ) * p)) * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
    have hx_frac : x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹) := by
      refine (spanSingleton_inv_mem_iff_basisThetaF hd1 hdsf hθd hFgen hp x).mpr
        ⟨(A₀ + s * B₀) / (m : ℤ), t.sign * B₀, ?_⟩
      have hmF : (m : F) ≠ 0 := by exact_mod_cast hmZ.ne'
      have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hA'F : (m : F) * (((A₀ + s * B₀) / (m : ℤ) : ℤ) : F) =
          (A₀ : F) + (s : F) * (B₀ : F) := by exact_mod_cast Int.mul_ediv_cancel' hdvd
      have hm_F : (m : F) * (t.sign : F) = (t : F) := by
        exact_mod_cast (by rw [hm_eq]; linear_combination t * htsgn : (m : ℤ) * t.sign = t)
      dsimp [x]; rw [hε]
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast]
      calc (p : F) * ((A₀ : F) / ((m : F) * p) + (B₀ : F) / ((m : F) * p) *
            ((s : F) + (t : F) * (thetaF hd1 hdsf hθd : F)))
          = ((A₀ : F) + s * B₀ + B₀ * t * (thetaF hd1 hdsf hθd : F)) / m := by field_simp; ring
        _ = (m * (((A₀ + s * B₀) / (m : ℤ) : ℤ) : F) + B₀ * (m * t.sign) *
              (thetaF hd1 hdsf hθd : F)) / m := by rw [← hA'F, hm_F]
        _ = (((A₀ + s * B₀) / (m : ℤ) : ℤ) : F) +
              ((t.sign * B₀ : ℤ) : F) * (thetaF hd1 hdsf hθd : F) := by push_cast; field_simp
    ⟨x, hx_frac, _, _,
      ⟨div_pos (by exact_mod_cast hpos) hmp_q, (div_le_one hmp_q).mpr (by exact_mod_cast hle)⟩,
      ⟨div_nonneg (Int.cast_nonneg (Int.natCast_nonneg _)) hmp_q.le,
        (div_lt_one hmp_q).mpr (by exact_mod_cast q.2.isLt)⟩, rfl⟩
  refine ⟨fwd, bwd, fun r ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨A₀, B₀, hA₀, hB₀, hdvd, hq1, hq2⟩ := shintaniSet_absCoords hd1 hdsf hθd hFgen ι hp r
    have hA₀_eq : ⌈(m : ℚ) * (p : ℚ) * shintaniCoord₁ r⌉ = A₀ := by
      rw [hq1, mul_div_cancel₀ _ hmp_q.ne', Int.ceil_intCast]
    have hB₀_eq : ⌊(m : ℚ) * (p : ℚ) * shintaniCoord₂ r⌋ = B₀ := by
      rw [hq2, mul_div_cancel₀ _ hmp_q.ne', Int.floor_intCast]
    have hA₀_rec : (m : ℤ) * (((A₀ - 1) / (m : ℤ)).natAbs : ℕ) + ((m : ℤ) - (s * B₀) % (m : ℤ)) =
        A₀ := by
      have hdiv_nn : 0 ≤ (A₀ - 1) / (m : ℤ) := Int.ediv_nonneg (by linarith [hA₀.1]) hmZ.le
      rw [mod_sub_emod_eq hmZ hdvd, Int.natAbs_of_nonneg hdiv_nn]
      linarith [Int.emod_add_mul_ediv (A₀ - 1) (m : ℤ)]
    have hf1 : ((fwd r).1 : ℤ) = ((A₀ - 1) / (m : ℤ)).natAbs := by
      change (((⌈(m : ℚ) * (p : ℚ) * shintaniCoord₁ r⌉ - 1) / (m : ℤ)).natAbs : ℤ) = _
      rw [hA₀_eq]
    have hf2 : ((fwd r).2 : ℤ) = B₀.natAbs := by
      change (⌊(m : ℚ) * (p : ℚ) * shintaniCoord₂ r⌋.natAbs : ℤ) = _; rw [hB₀_eq]
    have hcoords := shintaniCoords_unique (bwd (fwd r)) (q₁ := ((m : ℤ) * ((fwd r).1 : ℤ) +
      ((m : ℤ) - (s * ((fwd r).2 : ℤ)) % (m : ℤ)) : ℤ) / ((m : ℚ) * p))
      (q₂ := (((fwd r).2 : ℤ) : ℚ) / ((m : ℚ) * p)) rfl
    exact ext_of_coords_eq
      (by rw [← hcoords.1, hf1, hf2, Int.natAbs_of_nonneg hB₀.1, hA₀_rec, hq1])
      (by rw [← hcoords.2, hf2, Int.natAbs_of_nonneg hB₀.1, hq2])
  · let B₀ : ℤ := (q.2 : ℤ); let r₀ : ℤ := (m : ℤ) - (s * B₀) % (m : ℤ)
    let A₀ : ℤ := (m : ℤ) * (q.1 : ℤ) + r₀
    have hcoords := shintaniCoords_unique (bwd q) (q₁ := (A₀ : ℚ) / ((m : ℚ) * p))
      (q₂ := (B₀ : ℚ) / ((m : ℚ) * p)) rfl
    have hdiv_eq : (A₀ - 1) / (m : ℤ) = (q.1 : ℤ) := by
      have h1 : 1 ≤ r₀ := by have := Int.emod_lt_of_pos (s * B₀) hmZ; omega
      have h2 : r₀ ≤ m := by have := Int.emod_nonneg (s * B₀) hmZ.ne'; omega
      rw [show A₀ - 1 = (r₀ - 1) + (m : ℤ) * (q.1 : ℤ) by dsimp [A₀]; ring,
        Int.add_mul_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    ext
    · dsimp [fwd]; rw [← hcoords.1, mul_div_cancel₀ _ hmp_q.ne', Int.ceil_intCast, hdiv_eq]
      exact Int.natAbs_natCast (q.1 : ℕ)
    · dsimp [fwd]; rw [← hcoords.2, mul_div_cancel₀ _ hmp_q.ne', Int.floor_intCast]
      exact Int.natAbs_natCast (q.2 : ℕ)

/-- `shintaniSet ... 0` is empty. -/
theorem isEmpty_shintaniSet_zero : IsEmpty (shintaniSet F hd1 hdsf hθd hFgen ι 0) := ⟨fun r ↦ by
  have h0 : (r : F) = 0 := by
    obtain ⟨z, hz⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp
      ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι 0 (r : F)).mp r.2).1
    rw [← hz, Nat.cast_zero, inv_zero, smul_zero]
  linarith [(shintaniCoords_unique r (by rw [h0]; simp : (r : F) = algebraMap ℚ F 0 +
    algebraMap ℚ F 0 * _)).1, shintaniCoord₁_pos r]⟩

/-- Finiteness of `shintaniSet` for every `p : ℕ`. -/
noncomputable instance instFintypeShintaniSet (p : ℕ) :
    Fintype (shintaniSet F hd1 hdsf hθd hFgen ι p) :=
  if hp : p = 0 then @Fintype.ofIsEmpty _ (hp ▸ isEmpty_shintaniSet_zero hd1 hdsf hθd hFgen ι)
  else Fintype.ofEquiv _ (shintaniSetEquivCoords hd1 hdsf hθd hFgen ι
    (Nat.pos_of_ne_zero hp)).symm

/-- Exact cardinality `|R_{F,p}| = |t| * p^2`. -/
theorem card_shintaniSet (p : ℕ) :
    Fintype.card (shintaniSet F hd1 hdsf hθd hFgen ι p) =
      (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs * p ^ 2 := by
  by_cases hp : p = 0
  · subst hp; rw [@Fintype.card_eq_zero _ _ (isEmpty_shintaniSet_zero hd1 hdsf hθd hFgen ι)]; simp
  · rw [Fintype.card_congr (shintaniSetEquivCoords hd1 hdsf hθd hFgen ι
        (Nat.pos_of_ne_zero hp)), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring

end ShinSetConstruction

/-! ### 3. `ℤ[ε_F]`-module structure and projection `shintaniProj` -/

section ModuleStructureAndProj

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)
include hd1 hdsf hθd hFgen ι

/-- Every element of `ℤ[ε_F] ⊂ F` lies in the image of `𝓞 F → F`. -/
theorem mem_range_ringOfIntegers_of_mem_adjoin {x : F}
    (hx : x ∈ Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) :
    x ∈ Set.range (algebraMap (𝓞 F) F) := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact ⟨fundPosUnit hd1 hdsf hθd hFgen ι, rfl⟩
  | algebraMap r => exact ⟨(r : 𝓞 F), by simp⟩
  | add _ _ _ _ hu hv => obtain ⟨u', rfl⟩ := hu; obtain ⟨v', rfl⟩ := hv; exact ⟨u' + v', map_add ..⟩
  | mul _ _ _ _ hu hv => obtain ⟨u', rfl⟩ := hu; obtain ⟨v', rfl⟩ := hv; exact ⟨u' * v', map_mul ..⟩

private lemma isIntegral_of_mem_adjoin {x : F}
    (hx : x ∈ Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) :
    IsIntegral ℤ x := by
  obtain ⟨z, hz⟩ := mem_range_ringOfIntegers_of_mem_adjoin hd1 hdsf hθd hFgen ι hx
  rw [← hz, ← RingOfIntegers.coe_eq_algebraMap]; exact z.isIntegral_coe

/-- Canonical ring homomorphism `ℤ[ε_F] →+* 𝓞 F`. -/
noncomputable def adjoinToRingOfIntegers :
    Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} →+* 𝓞 F where
  toFun x := ⟨x.1, isIntegral_of_mem_adjoin hd1 hdsf hθd hFgen ι x.2⟩
  map_one' := RingOfIntegers.coe_injective rfl
  map_mul' _ _ := RingOfIntegers.coe_injective rfl
  map_zero' := RingOfIntegers.coe_injective rfl
  map_add' _ _ := RingOfIntegers.coe_injective rfl
@[simp] theorem coe_adjoinToRingOfIntegers
    (x : Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) :
    ((adjoinToRingOfIntegers hd1 hdsf hθd hFgen ι x : 𝓞 F) : F) = (x : F) := (rfl)
/-- `𝓞 F` as an algebra over `ℤ[ε_F]`. -/
noncomputable instance instAlgebraAdjoinRingOfIntegers :
    Algebra (Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) (𝓞 F) :=
  RingHom.toAlgebra (adjoinToRingOfIntegers hd1 hdsf hθd hFgen ι)
@[simp] theorem algebraMap_adjoin_ringOfIntegers_coe
    (x : Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) :
    ((algebraMap (Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)})
      (𝓞 F) x : 𝓞 F) : F) = (x : F) := (rfl)
/-- Scalar tower `ℤ[ε_F] → 𝓞 F → F`. -/
instance instIsScalarTowerAdjoinRingOfIntegers :
    IsScalarTower (Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) (𝓞 F) F where
  smul_assoc c y x := by
    change ((algebraMap _ (𝓞 F) c * y : 𝓞 F) : F) * x = (c : F) * ((y : F) * x)
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul, ← RingOfIntegers.coe_eq_algebraMap,
      ← RingOfIntegers.coe_eq_algebraMap,
      algebraMap_adjoin_ringOfIntegers_coe hd1 hdsf hθd hFgen ι c, mul_assoc]
/-- Scalar tower `ℤ → ℤ[ε_F] → 𝓞 F`. -/
instance instIsScalarTowerIntAdjoinRingOfIntegers :
    IsScalarTower ℤ (Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) (𝓞 F) where
  smul_assoc n c y := by
    apply RingOfIntegers.coe_injective
    have hc := algebraMap_adjoin_ringOfIntegers_coe hd1 hdsf hθd hFgen ι c
    have hnc : ((algebraMap (Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)})
        (𝓞 F) (algebraMap ℤ _ n) : 𝓞 F) : F) = (n : F) := by
      rw [algebraMap_adjoin_ringOfIntegers_coe]; simp
    simp only [Algebra.smul_def, map_mul, ← RingOfIntegers.coe_eq_algebraMap]
    rw [hc, hnc]; simp [mul_assoc]
/-- The fractional ideal `(1/p) 𝒪_F` viewed as a `ℤ[ε_F]`-submodule of `F`. -/
noncomputable def invPSubmodule (p : ℕ) :
    Submodule (Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) F :=
  (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹) : Submodule (𝓞 F) F).restrictScalars _
/-- Definitional unfolding of `invPSubmodule`. -/
theorem invPSubmodule_def (p : ℕ) : invPSubmodule hd1 hdsf hθd hFgen ι p =
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹) : Submodule (𝓞 F) F).restrictScalars _ :=
  (rfl)
theorem mem_invPSubmodule_iff (p : ℕ) (x : F) :
    x ∈ invPSubmodule hd1 hdsf hθd hFgen ι p ↔
      x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹) := Iff.rfl
/-- `ℤ[ε_F]` viewed as a `ℤ[ε_F]`-submodule of `(1/p) 𝒪_F`. -/
noncomputable def adjoinSubmodule (p : ℕ) [NeZero p] :
    Submodule (Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)})
      (invPSubmodule hd1 hdsf hθd hFgen ι p) :=
  Submodule.span _ {⟨1, (mem_invPSubmodule_iff hd1 hdsf hθd hFgen ι p 1).mpr
    ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p 1).mp
      (one_mem_shintaniSet hd1 hdsf hθd hFgen ι (NeZero.pos p))).1⟩}
/-- Definitional unfolding of `adjoinSubmodule`. -/
theorem adjoinSubmodule_def (p : ℕ) [NeZero p] :
    adjoinSubmodule hd1 hdsf hθd hFgen ι p = Submodule.span _
      {⟨1, (mem_invPSubmodule_iff hd1 hdsf hθd hFgen ι p 1).mpr
        ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p 1).mp
          (one_mem_shintaniSet hd1 hdsf hθd hFgen ι (NeZero.pos p))).1⟩} := (rfl)
@[simp] theorem mem_adjoinSubmodule_iff (p : ℕ) [NeZero p]
    (x : invPSubmodule hd1 hdsf hθd hFgen ι p) :
    x ∈ adjoinSubmodule hd1 hdsf hθd hFgen ι p ↔
      (x : F) ∈ Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} := by
  rw [adjoinSubmodule_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ by
      have hcF := congrArg Subtype.val hc; change (c : F) * 1 = (x : F) at hcF
      rw [mul_one] at hcF; exact hcF ▸ c.2,
    fun hx ↦ ⟨⟨(x : F), hx⟩, Subtype.ext (mul_one (x : F))⟩⟩
/-- Elements of `ℤ[ε_F]` are precisely `u + v * ε_F` with `u, v : ℤ`. -/
theorem mem_adjoin_fundPosUnit_iff (x : F) :
    x ∈ Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} ↔
      ∃ u v : ℤ, x = (u : F) + (v : F) * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by
  let ε : 𝓞 F := (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F); let T : ℤ := Algebra.trace ℤ (𝓞 F) ε
  have hsq : (ε : F) ^ 2 = (T : F) * (ε : F) - 1 := ι.injective (by
    have htr : (T : ℝ) = ι (ε : F) + conjRealEmb hd1 hdsf hθd hFgen ι (ε : F) := by
      have hr : (T : ℝ) = ((Algebra.trace ℚ F (ε : F) : ℚ) : ℝ) := by
        exact_mod_cast (Algebra.coe_trace_int (K := F) ε : (T : ℚ) = Algebra.trace ℚ F (ε : F))
      rw [hr, trace_eq_add_conjRealEmb hd1 hdsf hθd hFgen ι]
    have hne : ι (ε : F) ≠ 0 :=
      (zero_lt_one.trans (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)).ne'
    have hr : (ι (ε : F)) ^ 2 = (T : ℝ) * ι (ε : F) - 1 := by
      rw [htr, conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι]; field_simp; ring
    simpa [map_pow, map_sub, map_mul, map_intCast, map_one] using hr)
  constructor
  · intro hx; induction hx using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact ⟨0, 1, by simp⟩
    | algebraMap r => exact ⟨r, 0, by simp⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨u₁, v₁, rfl⟩ := hu; obtain ⟨u₂, v₂, rfl⟩ := hv
      exact ⟨u₁ + u₂, v₁ + v₂, by push_cast; ring⟩
    | mul _ _ _ _ hu hv =>
      obtain ⟨u₁, v₁, rfl⟩ := hu; obtain ⟨u₂, v₂, rfl⟩ := hv
      refine ⟨u₁ * u₂ - v₁ * v₂, u₁ * v₂ + v₁ * u₂ + T * v₁ * v₂, ?_⟩
      push_cast; linear_combination (v₁ : F) * (v₂ : F) * hsq
  · rintro ⟨u, v, rfl⟩
    exact add_mem (algebraMap_mem _ u)
      (mul_mem (algebraMap_mem _ v) (Algebra.subset_adjoin (Set.mem_singleton _)))

private lemma invP_exists_rat_coords {p : ℕ} (hp : 0 < p) {x : F}
    (hx : x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹)) :
    ∃ q₁ q₂ : ℚ, x = algebraMap ℚ F q₁ +
      algebraMap ℚ F q₂ * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have hε : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (s : F) + (t : F) * (thetaF hd1 hdsf hθd : F) := by
    simpa [s, t] using congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
  obtain ⟨A', B', hAB'⟩ := (spanSingleton_inv_mem_iff_basisThetaF hd1 hdsf hθd hFgen hp x).mp hx
  refine ⟨(t * A' - s * B' : ℤ) / ((t : ℚ) * p), (B' : ℚ) / ((t : ℚ) * p), ?_⟩
  have htF : (t : F) ≠ 0 := Int.cast_ne_zero.mpr (fundPosUnitCoordT_ne_zero hd1 hdsf hθd hFgen ι)
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [hε]; simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast]
  field_simp; push_cast; linear_combination (t : F) * hAB'

private lemma eq_of_sub_mem_adjoin_shintani {p : ℕ} {r r' : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hsub : (r : F) - (r' : F) ∈
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) : r = r' := by
  obtain ⟨u, v, huv⟩ := (mem_adjoin_fundPosUnit_iff hd1 hdsf hθd hFgen ι _).mp hsub
  have heq : algebraMap ℚ F (shintaniCoord₁ r - shintaniCoord₁ r') +
      algebraMap ℚ F (shintaniCoord₂ r - shintaniCoord₂ r') *
        ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      algebraMap ℚ F (u : ℚ) + algebraMap ℚ F (v : ℚ) *
        ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by
    have h1 := coe_eq_coords r; have h2 := coe_eq_coords r'
    simp only [map_sub, eq_ratCast, Rat.cast_intCast] at h1 h2 ⊢; linear_combination -h1 + h2 + huv
  obtain ⟨h1, h2⟩ := eq_of_rat_coords_eq hd1 hdsf hθd hFgen ι heq
  have hu : u = 0 := by
    have hlt1 : shintaniCoord₁ r - shintaniCoord₁ r' < 1 := by
      linarith [shintaniCoord₁_le_one r, shintaniCoord₁_pos r']
    have hgt1 : -1 < shintaniCoord₁ r - shintaniCoord₁ r' := by
      linarith [shintaniCoord₁_pos r, shintaniCoord₁_le_one r']
    rw [h1] at hlt1 hgt1
    have a1 : (-1 : ℤ) < u := by exact_mod_cast hgt1
    have a2 : u < 1 := by exact_mod_cast hlt1
    omega
  have hv : v = 0 := by
    have hlt1 : shintaniCoord₂ r - shintaniCoord₂ r' < 1 := by
      linarith [shintaniCoord₂_lt_one r, shintaniCoord₂_nonneg r']
    have hgt1 : -1 < shintaniCoord₂ r - shintaniCoord₂ r' := by
      linarith [shintaniCoord₂_nonneg r, shintaniCoord₂_lt_one r']
    rw [h2] at hlt1 hgt1
    have a1 : (-1 : ℤ) < v := by exact_mod_cast hgt1
    have a2 : v < 1 := by exact_mod_cast hlt1
    omega
  exact ext_of_coords_eq (sub_eq_zero.mp (by rw [h1, hu]; simp))
    (sub_eq_zero.mp (by rw [h2, hv]; simp))

private noncomputable def reduceToShintani (p : ℕ) [NeZero p]
    (x : invPSubmodule hd1 hdsf hθd hFgen ι p) : shintaniSet F hd1 hdsf hθd hFgen ι p :=
  let hq := invP_exists_rat_coords hd1 hdsf hθd hFgen ι (NeZero.pos p)
    ((mem_invPSubmodule_iff hd1 hdsf hθd hFgen ι p (x : F)).mp x.2)
  let q₁ := Classical.choose hq; let q₂ := Classical.choose (Classical.choose_spec hq)
  let k₁ : ℤ := ⌈q₁⌉ - 1; let k₂ : ℤ := ⌊q₂⌋
  have hk₁ : (k₁ : ℚ) < q₁ ∧ q₁ - (k₁ : ℚ) ≤ 1 := by
    have := Int.ceil_lt_add_one q₁; have := Int.le_ceil q₁
    dsimp [k₁]; push_cast; exact ⟨by linarith, by linarith⟩
  let z : F := (k₁ : F) + (k₂ : F) * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  have hz_invP : z ∈ invPSubmodule hd1 hdsf hθd hFgen ι p := by
    obtain ⟨w, hw⟩ := mem_range_ringOfIntegers_of_mem_adjoin hd1 hdsf hθd hFgen ι
      ((mem_adjoin_fundPosUnit_iff hd1 hdsf hθd hFgen ι z).mpr ⟨k₁, k₂, rfl⟩)
    exact mem_invP_of_mul_mem_range (NeZero.pos p) ⟨(p : 𝓞 F) * w, by rw [map_mul, map_natCast, hw]⟩
  ⟨(x : F) - z, (invPSubmodule hd1 hdsf hθd hFgen ι p).sub_mem x.2 hz_invP,
    q₁ - k₁, q₂ - k₂, ⟨sub_pos.mpr hk₁.1, hk₁.2⟩,
    ⟨sub_nonneg.mpr (Int.floor_le q₂), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q₂)⟩, by
      rw [Classical.choose_spec (Classical.choose_spec hq)]
      simp only [z, map_sub, eq_ratCast, Rat.cast_intCast]; ring⟩

private lemma sub_reduceToShintani_mem_adjoin (p : ℕ) [NeZero p]
    (x : invPSubmodule hd1 hdsf hθd hFgen ι p) :
    (x : F) - (reduceToShintani hd1 hdsf hθd hFgen ι p x : F) ∈
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} := by
  dsimp [reduceToShintani]; rw [sub_sub_cancel]
  exact (mem_adjoin_fundPosUnit_iff hd1 hdsf hθd hFgen ι _).mpr ⟨_, _, rfl⟩

/-- Underlying equivalence between `shintaniSet` and `(1/p) 𝒪_F ⧸ ℤ[ε_F]`. -/
noncomputable def shintaniSetEquivQuotientEquiv (p : ℕ) [NeZero p] :
    shintaniSet F hd1 hdsf hθd hFgen ι p ≃
      ((invPSubmodule hd1 hdsf hθd hFgen ι p) ⧸ (adjoinSubmodule hd1 hdsf hθd hFgen ι p)) where
  toFun r := Submodule.Quotient.mk ⟨(r : F), (mem_invPSubmodule_iff hd1 hdsf hθd hFgen ι p _).mpr
    ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).1⟩
  invFun q := Quotient.liftOn' q (reduceToShintani hd1 hdsf hθd hFgen ι p) fun x y hxy ↦ by
    have hsub := (mem_adjoinSubmodule_iff hd1 hdsf hθd hFgen ι p (x - y)).mp
      ((Submodule.quotientRel_def _).mp hxy)
    apply eq_of_sub_mem_adjoin_shintani
    rw [show (reduceToShintani hd1 hdsf hθd hFgen ι p x : F) -
        (reduceToShintani hd1 hdsf hθd hFgen ι p y : F) =
        ((x : F) - (y : F)) - ((x : F) - (reduceToShintani hd1 hdsf hθd hFgen ι p x : F)) +
          ((y : F) - (reduceToShintani hd1 hdsf hθd hFgen ι p y : F)) by ring]
    exact add_mem (sub_mem hsub (sub_reduceToShintani_mem_adjoin hd1 hdsf hθd hFgen ι p x))
      (sub_reduceToShintani_mem_adjoin hd1 hdsf hθd hFgen ι p y)
  left_inv r := by
    change reduceToShintani hd1 hdsf hθd hFgen ι p ⟨(r : F), _⟩ = r
    apply eq_of_sub_mem_adjoin_shintani
    simpa using neg_mem (sub_reduceToShintani_mem_adjoin hd1 hdsf hθd hFgen ι p
      ⟨(r : F), (mem_invPSubmodule_iff hd1 hdsf hθd hFgen ι p _).mpr
        ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).1⟩)
  right_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk ⟨(reduceToShintani hd1 hdsf hθd hFgen ι p x : F), _⟩ =
        Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq, mem_adjoinSubmodule_iff]
      change (reduceToShintani hd1 hdsf hθd hFgen ι p x : F) - (x : F) ∈ _
      simpa using neg_mem (sub_reduceToShintani_mem_adjoin hd1 hdsf hθd hFgen ι p x)

/-- The `AddCommGroup` structure `r ⊕ r'` on `shintaniSet` transferred from
`(1/p) 𝒪_F ⧸ ℤ[ε_F]`. -/
noncomputable instance instAddCommGroupShintaniSet (p : ℕ) [NeZero p] :
    AddCommGroup (shintaniSet F hd1 hdsf hθd hFgen ι p) :=
  (shintaniSetEquivQuotientEquiv hd1 hdsf hθd hFgen ι p).addCommGroup
/-- The `ℤ[ε_F]`-module structure on `shintaniSet` transferred from `(1/p) 𝒪_F ⧸ ℤ[ε_F]`. -/
noncomputable instance instModuleShintaniSet (p : ℕ) [NeZero p] :
    Module (Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)})
      (shintaniSet F hd1 hdsf hθd hFgen ι p) :=
  let eAdd : shintaniSet F hd1 hdsf hθd hFgen ι p ≃+
      ((invPSubmodule hd1 hdsf hθd hFgen ι p) ⧸ (adjoinSubmodule hd1 hdsf hθd hFgen ι p)) :=
    { toEquiv := shintaniSetEquivQuotientEquiv hd1 hdsf hθd hFgen ι p
      map_add' := fun _ _ ↦
        (shintaniSetEquivQuotientEquiv hd1 hdsf hθd hFgen ι p).apply_symm_apply _ }
  eAdd.module _
/-- **Proposition `pi_prop` (part 1)**: `ℤ[ε_F]`-linear equivalence between `shintaniSet` and
`(1/p) 𝒪_F ⧸ ℤ[ε_F]`. -/
noncomputable def shintaniSetEquivQuotient (p : ℕ) [NeZero p] :
    shintaniSet F hd1 hdsf hθd hFgen ι p ≃ₗ[Algebra.adjoin ℤ
        {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}]
      ((invPSubmodule hd1 hdsf hθd hFgen ι p) ⧸ (adjoinSubmodule hd1 hdsf hθd hFgen ι p)) where
  toEquiv := shintaniSetEquivQuotientEquiv hd1 hdsf hθd hFgen ι p
  map_add' _ _ := (shintaniSetEquivQuotientEquiv hd1 hdsf hθd hFgen ι p).apply_symm_apply _
  map_smul' _ _ := (shintaniSetEquivQuotientEquiv hd1 hdsf hθd hFgen ι p).apply_symm_apply _
@[simp] theorem shintaniSetEquivQuotient_apply (p : ℕ) [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniSetEquivQuotient hd1 hdsf hθd hFgen ι p r =
      Submodule.Quotient.mk ⟨(r : F), (mem_invPSubmodule_iff hd1 hdsf hθd hFgen ι p (r : F)).mpr
        ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).1⟩ := (rfl)
@[simp] theorem coe_zero_shintaniSet (p : ℕ) [NeZero p] :
    ((0 : shintaniSet F hd1 hdsf hθd hFgen ι p) : F) = 1 := by
  let e := shintaniSetEquivQuotient hd1 hdsf hθd hFgen ι p
  have he : e (0 : shintaniSet F hd1 hdsf hθd hFgen ι p) =
      e (shintaniOne hd1 hdsf hθd hFgen ι (NeZero.pos p)) := by
    rw [map_zero, shintaniSetEquivQuotient_apply]; symm
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((mem_adjoinSubmodule_iff hd1 hdsf hθd hFgen ι p _).mpr (one_mem _))
  exact congrArg Subtype.val (e.injective he)
@[simp] theorem shintaniOne_eq_zero (p : ℕ) [NeZero p] :
    shintaniOne hd1 hdsf hθd hFgen ι (NeZero.pos p) = 0 :=
  Subtype.ext (coe_zero_shintaniSet hd1 hdsf hθd hFgen ι p).symm
/-- An element `r : shintaniSet` equals `0` iff `(r : F) = 1`. -/
theorem eq_zero_iff_coe_eq_one {p : ℕ} [NeZero p] (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    r = 0 ↔ (r : F) = 1 :=
  ⟨fun h ↦ h ▸ coe_zero_shintaniSet hd1 hdsf hθd hFgen ι p,
   fun h ↦ Subtype.ext (h.trans (coe_zero_shintaniSet hd1 hdsf hθd hFgen ι p).symm)⟩
/-- An element `r : shintaniSet` with `(r : F) ∈ ℤ[ε_F]` must satisfy `(r : F) = 1` (so `r = 0`). -/
theorem eq_zero_of_coe_mem_adjoin {p : ℕ} [NeZero p] (r : shintaniSet F hd1 hdsf hθd hFgen ι p)
    (hr : (r : F) ∈ Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}) :
    r = 0 := by
  apply eq_of_sub_mem_adjoin_shintani; rw [coe_zero_shintaniSet]; exact sub_mem hr (one_mem _)
/-- `((c • r : shintaniSet ...) : F) - (c : F) * (r : F) ∈ ℤ[ε_F]`. -/
theorem smul_sub_mul_mem_adjoin (p : ℕ) [NeZero p]
    (c : Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)})
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    ((c • r : shintaniSet F hd1 hdsf hθd hFgen ι p) : F) - (c : F) * (r : F) ∈
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} := by
  have he : shintaniSetEquivQuotient hd1 hdsf hθd hFgen ι p (c • r) =
      c • shintaniSetEquivQuotient hd1 hdsf hθd hFgen ι p r := map_smul _ _ _
  rwa [shintaniSetEquivQuotient_apply, shintaniSetEquivQuotient_apply,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_adjoinSubmodule_iff] at he

private noncomputable def invPToRingOfIntegers (p : ℕ) [NeZero p] :
    invPSubmodule hd1 hdsf hθd hFgen ι p →ₗ[Algebra.adjoin ℤ
      {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}] 𝓞 F where
  toFun x := invPMulP p x.1 ((mem_invPSubmodule_iff hd1 hdsf hθd hFgen ι p x.1).mp x.2)
  map_add' x y := RingOfIntegers.coe_injective (by
    have h1 := coe_invPMulP (NeZero.pos p) x.2
    have h2 := coe_invPMulP (NeZero.pos p) y.2
    have h12 := coe_invPMulP (NeZero.pos p) (x + y).2
    simp only [RingOfIntegers.coe_eq_algebraMap] at h1 h2 h12
    rw [map_add, h12, h1, h2]; change (p : F) * ((x : F) + (y : F)) = _; ring)
  map_smul' c x := RingOfIntegers.coe_injective (by
    have h1 := coe_invPMulP (NeZero.pos p) x.2
    have hc1 := coe_invPMulP (NeZero.pos p) (c • x).2
    have hc := algebraMap_adjoin_ringOfIntegers_coe hd1 hdsf hθd hFgen ι c
    simp only [RingOfIntegers.coe_eq_algebraMap] at h1 hc1 hc
    rw [RingHom.id_apply, Algebra.smul_def, map_mul, hc1, hc, h1]
    change (p : F) * ((c : F) * (x : F)) = _; ring)

private lemma coe_invPToRingOfIntegers (p : ℕ) [NeZero p]
    (x : invPSubmodule hd1 hdsf hθd hFgen ι p) :
    ((invPToRingOfIntegers hd1 hdsf hθd hFgen ι p x : 𝓞 F) : F) = (p : F) * (x : F) :=
  coe_invPMulP (NeZero.pos p) ((mem_invPSubmodule_iff hd1 hdsf hθd hFgen ι p x.1).mp x.2)

private noncomputable def quotToQuotSpanP (p : ℕ) [NeZero p] :
    ((invPSubmodule hd1 hdsf hθd hFgen ι p) ⧸ (adjoinSubmodule hd1 hdsf hθd hFgen ι p)) →ₗ[
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}]
      (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) :=
  let Rε := Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}
  let f : invPSubmodule hd1 hdsf hθd hFgen ι p →ₗ[Rε] (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) :=
    (Ideal.Quotient.mkₐ Rε (Ideal.span {(p : 𝓞 F)})).toLinearMap.comp
      (invPToRingOfIntegers hd1 hdsf hθd hFgen ι p)
  Submodule.liftQ (adjoinSubmodule hd1 hdsf hθd hFgen ι p) f fun x hx ↦ by
    rw [mem_adjoinSubmodule_iff] at hx; rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)})
      (invPToRingOfIntegers hd1 hdsf hθd hFgen ι p x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨algebraMap Rε (𝓞 F) ⟨(x : F), hx⟩, RingOfIntegers.coe_injective ?_⟩
    have hc : (algebraMap (𝓞 F) F) (algebraMap Rε (𝓞 F) ⟨(x : F), hx⟩) = (x : F) :=
      algebraMap_adjoin_ringOfIntegers_coe hd1 hdsf hθd hFgen ι ⟨(x : F), hx⟩
    have hinv : (algebraMap (𝓞 F) F) (invPToRingOfIntegers hd1 hdsf hθd hFgen ι p x) =
        (p : F) * (x : F) := coe_invPToRingOfIntegers hd1 hdsf hθd hFgen ι p x
    rw [map_mul, map_natCast, hinv, hc]

/-- **Proposition `pi_prop` (part 2)**: surjective `ℤ[ε_F]`-linear projection
`shintaniProj : R_{F,p} →ₗ[ℤ[ε_F]] 𝓞 F ⧸ p 𝓞 F` given by `r ↦ p * r mod p 𝒪_F`. -/
noncomputable def shintaniProj (p : ℕ) [NeZero p] :
    shintaniSet F hd1 hdsf hθd hFgen ι p →ₗ[Algebra.adjoin ℤ
        {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}]
      (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) :=
  (quotToQuotSpanP hd1 hdsf hθd hFgen ι p).comp
    (shintaniSetEquivQuotient hd1 hdsf hθd hFgen ι p).toLinearMap

/-- Evaluation of `shintaniProj` on `r : shintaniSet` with `(z : F) = (p : F) * (r : F)`. -/
theorem shintaniProj_apply {p : ℕ} [NeZero p] (r : shintaniSet F hd1 hdsf hθd hFgen ι p)
    {z : 𝓞 F} (hz : (z : F) = (p : F) * (r : F)) :
    shintaniProj hd1 hdsf hθd hFgen ι p r = Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) z := by
  let x : invPSubmodule hd1 hdsf hθd hFgen ι p := ⟨(r : F),
    (mem_invPSubmodule_iff hd1 hdsf hθd hFgen ι p (r : F)).mpr
      ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).1⟩
  have hz' : (algebraMap (𝓞 F) F) (invPToRingOfIntegers hd1 hdsf hθd hFgen ι p x) =
      (algebraMap (𝓞 F) F) z := by
    rw [← RingOfIntegers.coe_eq_algebraMap, coe_invPToRingOfIntegers,
      ← RingOfIntegers.coe_eq_algebraMap, hz]
  rw [shintaniProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    shintaniSetEquivQuotient_apply, quotToQuotSpanP, Submodule.liftQ_apply, LinearMap.comp_apply]
  exact congrArg (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}))
    (FaithfulSMul.algebraMap_injective (𝓞 F) F hz')

/-- `shintaniProj` is surjective. -/
theorem surjective_shintaniProj (p : ℕ) [NeZero p] :
    Function.Surjective (shintaniProj hd1 hdsf hθd hFgen ι p) := by
  intro q; obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  let x : invPSubmodule hd1 hdsf hθd hFgen ι p := ⟨(z : F) * (p : F)⁻¹,
    (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mpr
      ⟨z, by rw [Algebra.smul_def, RingOfIntegers.coe_eq_algebraMap]⟩⟩
  let r := (shintaniSetEquivQuotient hd1 hdsf hθd hFgen ι p).symm (Submodule.Quotient.mk x)
  have hsub : (r : F) - (x : F) ∈
      Algebra.adjoin ℤ {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)} := by
    have heq := (shintaniSetEquivQuotient hd1 hdsf hθd hFgen ι p).apply_symm_apply
      (Submodule.Quotient.mk x)
    rwa [shintaniSetEquivQuotient_apply, Submodule.Quotient.eq, mem_adjoinSubmodule_iff] at heq
  obtain ⟨w, hw⟩ := mem_range_ringOfIntegers_of_mem_adjoin hd1 hdsf hθd hFgen ι hsub
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpr : ((z + (p : 𝓞 F) * w : 𝓞 F) : F) = (p : F) * (r : F) := by
    have hr_eq : (r : F) = (z : F) * (p : F)⁻¹ + (w : F) := by
      rw [← RingOfIntegers.coe_eq_algebraMap] at hw
      change (w : F) = (r : F) - (z : F) * (p : F)⁻¹ at hw; linear_combination -hw
    rw [hr_eq]; push_cast; field_simp
  exact ⟨r, by rw [shintaniProj_apply hd1 hdsf hθd hFgen ι r hpr, map_add, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
    zero_mul, add_zero]⟩

/-- Quotient `ℤ[ε_F]`-linear equivalence
`shintaniSet ⧸ LinearMap.ker shintaniProj ≃ₗ[ℤ[ε_F]] 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}`. -/
noncomputable def shintaniProjQuotKerLinearEquiv (p : ℕ) [NeZero p] :
    (shintaniSet F hd1 hdsf hθd hFgen ι p ⧸
        LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) ≃ₗ[Algebra.adjoin ℤ
          {((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)}]
      (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) :=
  (shintaniProj hd1 hdsf hθd hFgen ι p).quotKerEquivOfSurjective
    (surjective_shintaniProj hd1 hdsf hθd hFgen ι p)

/-- Quotient additive group equivalence
`shintaniSet ⧸ LinearMap.ker shintaniProj ≃+ 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}`. -/
noncomputable def shintaniProjQuotKerAddEquiv (p : ℕ) [NeZero p] :
    (shintaniSet F hd1 hdsf hθd hFgen ι p ⧸
        LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) ≃+
      (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) :=
  (shintaniProjQuotKerLinearEquiv hd1 hdsf hθd hFgen ι p).toAddEquiv

/-- **Lemma `kernel_of_phi_lemma`**: `r ∈ ker(shintaniProj) ↔ (r : F) ∈ 𝒪_F`. -/
theorem mem_ker_shintaniProj_iff {p : ℕ} [NeZero p] (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) ↔
      (r : F) ∈ Set.range (algebraMap (𝓞 F) F) := by
  let x : invPSubmodule hd1 hdsf hθd hFgen ι p := ⟨(r : F),
    (mem_invPSubmodule_iff hd1 hdsf hθd hFgen ι p (r : F)).mpr
      ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).1⟩
  let z := invPToRingOfIntegers hd1 hdsf hθd hFgen ι p x
  have hz : (z : F) = (p : F) * (r : F) := coe_invPToRingOfIntegers hd1 hdsf hθd hFgen ι p x
  rw [LinearMap.mem_ker, shintaniProj_apply hd1 hdsf hθd hFgen ι r hz,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, (mul_left_cancel₀ hpF (by
      have hwF := congrArg (algebraMap (𝓞 F) F) hw
      rw [map_mul, ← RingOfIntegers.coe_eq_algebraMap, hz] at hwF
      simpa using hwF)).symm⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, RingOfIntegers.coe_injective
      (by rw [map_mul, map_natCast, hw, ← RingOfIntegers.coe_eq_algebraMap, hz])⟩⟩

end ModuleStructureAndProj

section QuotientField

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
include hd1 hdsf hθd hFgen

/-- `𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}` is a field when `p` is prime, `7 ≤ p`, and `(d/p) = -1`. -/
@[instance_reducible] noncomputable def fieldQuotientSpanP {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hpinert : legendreSym p d = -1) : Field (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) :=
  let _ := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  Ideal.Quotient.field (Ideal.span {(p : 𝓞 F)})
/-- The cardinality of `𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}` equals `p ^ 2`. -/
theorem card_quotient_span_p (p : ℕ) : Nat.card (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) = p ^ 2 := by
  rw [← Ideal.absNorm_eq_natCard, absNorm_span_p hd1 hdsf hθd hFgen p]
/-- Finiteness of `𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}` for `NeZero p`. -/
theorem finite_quotient_span_p (p : ℕ) [NeZero p] : Finite (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := by
  have hpos : 0 < Nat.card (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := by
    rw [card_quotient_span_p hd1 hdsf hθd hFgen p]; exact pow_pos (NeZero.pos p) 2
  exact Nat.finite_of_card_ne_zero hpos.ne'
end QuotientField
/-! ### 4. Explicit description of `ker(shintaniProj)` (`explicit_kernel`) -/
section ExplicitKernel

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)
include hd1 hdsf hθd hFgen ι

private lemma kappaElem_int_eq (hι : 0 < ι (θd : F))
    (i : Fin (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs) :
    ((((1 + ⌊(fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (i : ℚ) /
        (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ)⌋ : ℤ) : 𝓞 F) +
      ((i : ℤ) : 𝓞 F) * thetaF hd1 hdsf hθd : 𝓞 F) : F) =
      algebraMap ℚ F (1 - Int.fract ((fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (i : ℚ) /
        (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ))) +
      algebraMap ℚ F ((i : ℚ) / (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ)) *
        ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have ht_pos : 0 < t := fundPosUnit_im_pos hd1 hdsf hθd hFgen ι hι
  have hε : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (s : F) + (t : F) * (thetaF hd1 hdsf hθd : F) := by
    simpa [s, t] using congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
  have hflF : ((1 + ⌊(s : ℚ) * (i : ℚ) / (t : ℚ)⌋ : ℤ) : F) =
      algebraMap ℚ F (1 - Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ))) +
        algebraMap ℚ F ((i : ℚ) / (t : ℚ)) * (s : F) := by
    have hff := Int.fract_add_floor ((s : ℚ) * (i : ℚ) / (t : ℚ))
    have hfl : (1 + (⌊(s : ℚ) * (i : ℚ) / (t : ℚ)⌋ : ℚ)) =
        (1 - Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ))) + ((i : ℚ) / (t : ℚ)) * (s : ℚ) := by
      rw [show (i : ℚ) / (t : ℚ) * (s : ℚ) = (s : ℚ) * (i : ℚ) / (t : ℚ) by ring]; linarith
    simpa [eq_ratCast] using congrArg (algebraMap ℚ F) hfl
  have h1F : (algebraMap (𝓞 F) F) (((1 + ⌊(s : ℚ) * (i : ℚ) / (t : ℚ)⌋ : ℤ) : 𝓞 F)) =
      ((1 + ⌊(s : ℚ) * (i : ℚ) / (t : ℚ)⌋ : ℤ) : F) := by
    rw [← eq_intCast (algebraMap ℤ (𝓞 F)), ← IsScalarTower.algebraMap_apply ℤ (𝓞 F) F, eq_intCast]
  have h2F : (algebraMap (𝓞 F) F) ((i : ℤ) : 𝓞 F) = (i : F) := by
    rw [← eq_intCast (algebraMap ℤ (𝓞 F)), ← IsScalarTower.algebraMap_apply ℤ (𝓞 F) F, eq_intCast,
      Int.cast_natCast]
  have htF : (t : F) ≠ 0 := Int.cast_ne_zero.mpr ht_pos.ne'
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, h1F, h2F,
    ← RingOfIntegers.coe_eq_algebraMap, hε, hflF]
  dsimp only [s, t] at *; simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast]
  field_simp; ring
/-- The `i`-th explicit kernel element
`κ_i = 1 - Int.fract (s * i / t) + (i / t) * ε_F` in `R_{F,p}`. -/
noncomputable def kappaElem (hι : 0 < ι (θd : F)) {p : ℕ} (hp : 0 < p)
    (i : Fin (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs) :
    shintaniSet F hd1 hdsf hθd hFgen ι p :=
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have ht_pos : 0 < t := fundPosUnit_im_pos hd1 hdsf hθd hFgen ι hι
  have ht_nat : (t.natAbs : ℚ) = (t : ℚ) := congrArg Int.cast (Int.natAbs_of_nonneg ht_pos.le)
  let q₁ : ℚ := 1 - Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ)); let q₂ : ℚ := (i : ℚ) / (t : ℚ)
  let zO : 𝓞 F := ((1 + ⌊(s : ℚ) * (i : ℚ) / (t : ℚ)⌋ : ℤ) : 𝓞 F) +
      ((i : ℤ) : 𝓞 F) * thetaF hd1 hdsf hθd
  ⟨_, mem_invP_of_mul_mem_range hp ⟨(p : 𝓞 F) * zO, by
      rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast]
      rw [← RingOfIntegers.coe_eq_algebraMap]
      exact congrArg (fun x ↦ (p : F) * x) (kappaElem_int_eq hd1 hdsf hθd hFgen ι hι i)⟩,
    q₁, q₂, ⟨sub_pos.mpr (Int.fract_lt_one _), sub_le_self _ (Int.fract_nonneg _)⟩,
    ⟨div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast ht_pos.le),
      (div_lt_one (by exact_mod_cast ht_pos)).mpr (by rw [← ht_nat]; exact_mod_cast i.isLt)⟩,
    rfl⟩
/-- Definitional unfolding of `kappaElem` in `F`. -/
theorem kappaElem_def (hι : 0 < ι (θd : F)) {p : ℕ} (hp : 0 < p)
    (i : Fin (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs) :
    (kappaElem hd1 hdsf hθd hFgen ι hι hp i : F) =
      algebraMap ℚ F (1 - Int.fract ((fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (i : ℚ) /
        (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ))) +
      algebraMap ℚ F ((i : ℚ) / (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ)) *
        ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := (rfl)
@[simp] theorem shintaniCoord₁_kappaElem (hι : 0 < ι (θd : F)) {p : ℕ} (hp : 0 < p)
    (i : Fin (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs) :
    shintaniCoord₁ (kappaElem hd1 hdsf hθd hFgen ι hι hp i) =
      1 - Int.fract ((fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (i : ℚ) /
        (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ)) :=
  (shintaniCoords_unique _ (kappaElem_def hd1 hdsf hθd hFgen ι hι hp i)).1.symm
@[simp] theorem shintaniCoord₂_kappaElem (hι : 0 < ι (θd : F)) {p : ℕ} (hp : 0 < p)
    (i : Fin (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs) :
    shintaniCoord₂ (kappaElem hd1 hdsf hθd hFgen ι hι hp i) =
      (i : ℚ) / (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) :=
  (shintaniCoords_unique _ (kappaElem_def hd1 hdsf hθd hFgen ι hι hp i)).2.symm
/-- `kappaElem 0` equals `0` (`= 1 : F`) in `shintaniSet`. -/
@[simp] theorem kappaElem_zero (hι : 0 < ι (θd : F)) (p : ℕ) [NeZero p] :
    kappaElem hd1 hdsf hθd hFgen ι hι (NeZero.pos p)
        ⟨0, Int.natAbs_pos.mpr (fundPosUnitCoordT_ne_zero hd1 hdsf hθd hFgen ι)⟩ = 0 := by
  rw [eq_zero_iff_coe_eq_one, kappaElem_def]; simp
/-- Every `kappaElem i` lies in `LinearMap.ker shintaniProj`. -/
theorem kappaElem_mem_ker (hι : 0 < ι (θd : F)) (p : ℕ) [NeZero p]
    (i : Fin (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs) :
    kappaElem hd1 hdsf hθd hFgen ι hι (NeZero.pos p) i ∈
      LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) := by
  rw [mem_ker_shintaniProj_iff, kappaElem_def, ← kappaElem_int_eq hd1 hdsf hθd hFgen ι hι i]
  exact ⟨((1 + ⌊(fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (i : ℚ) /
      (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ)⌋ : ℤ) : 𝓞 F) +
    ((i : ℤ) : 𝓞 F) * thetaF hd1 hdsf hθd, (RingOfIntegers.coe_eq_algebraMap _).symm⟩
/-- **Lemma `explicit_kernel` (bijection)**: `Fin t.natAbs ≃ LinearMap.ker shintaniProj`. -/
noncomputable def kerShintaniProjEquivFin (hι : 0 < ι (θd : F)) (p : ℕ) [NeZero p] :
    Fin (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs ≃
      LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have ht_pos : 0 < t := fundPosUnit_im_pos hd1 hdsf hθd hFgen ι hι
  have hε : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (s : F) + (t : F) * (thetaF hd1 hdsf hθd : F) := by
    simpa [s, t] using congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
  have h_ex : ∀ r : LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p),
      ∃ i : Fin t.natAbs, kappaElem hd1 hdsf hθd hFgen ι hι (NeZero.pos p) i = r.1 := by
    intro r; obtain ⟨w, hw⟩ := (mem_ker_shintaniProj_iff hd1 hdsf hθd hFgen ι r.1).mp r.2
    have hsum := (basisThetaF hd1 hdsf hθd hFgen).sum_repr w
    rw [Fin.sum_univ_two, basisThetaF_zero, basisThetaF_one, zsmul_eq_mul, zsmul_eq_mul,
      mul_one] at hsum
    let a : ℤ := (basisThetaF hd1 hdsf hθd hFgen).repr w 0
    let b : ℤ := (basisThetaF hd1 hdsf hθd hFgen).repr w 1
    have hr_theta : (r.1 : F) = algebraMap ℚ F (a : ℚ) +
        algebraMap ℚ F (b : ℚ) * (thetaF hd1 hdsf hθd : F) := by
      rw [← hw, ← RingOfIntegers.coe_eq_algebraMap, ← hsum]; simp [a, b]
    have hr_coords : (r.1 : F) =
        algebraMap ℚ F (shintaniCoord₁ r.1 + (s : ℚ) * shintaniCoord₂ r.1) +
          algebraMap ℚ F ((t : ℚ) * shintaniCoord₂ r.1) * (thetaF hd1 hdsf hθd : F) := by
      have hc' : (r.1 : F) = algebraMap ℚ F (shintaniCoord₁ r.1) +
          algebraMap ℚ F (shintaniCoord₂ r.1) * ((s : F) + (t : F) * (thetaF hd1 hdsf hθd : F)) :=
        (coe_eq_coords r.1).trans (congrArg (fun x ↦ algebraMap ℚ F (shintaniCoord₁ r.1) +
          algebraMap ℚ F (shintaniCoord₂ r.1) * x) hε)
      rw [hc']; simp only [eq_ratCast, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]; ring
    obtain ⟨h1, h2⟩ := eq_of_thetaF_rat_coords_eq hd1 hdsf hθd hFgen ι
      (hr_coords.symm.trans hr_theta)
    have hb_nn_q : (0 : ℚ) ≤ (b : ℚ) := by
      rw [← h2]; exact mul_nonneg (by exact_mod_cast ht_pos.le) (shintaniCoord₂_nonneg r.1)
    have hb_lt_q : (b : ℚ) < (t : ℚ) := by
      rw [← h2]; exact mul_lt_of_lt_one_right (by exact_mod_cast ht_pos) (shintaniCoord₂_lt_one r.1)
    have hb_nn : 0 ≤ b := by exact_mod_cast hb_nn_q
    have hb_lt : b < t := by exact_mod_cast hb_lt_q
    let i : Fin t.natAbs := ⟨b.natAbs, by omega⟩
    have hi_eq : (i : ℤ) = b := Int.natAbs_of_nonneg hb_nn
    have hq2 : shintaniCoord₂ r.1 = (i : ℚ) / (t : ℚ) := by
      rw [eq_div_iff (Int.cast_ne_zero.mpr ht_pos.ne'), mul_comm, h2, ← hi_eq]; simp
    have hq1 : shintaniCoord₁ r.1 = 1 - Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ)) := by
      have hsub : (s : ℚ) * (i : ℚ) / (t : ℚ) - (1 - shintaniCoord₁ r.1) = ((a - 1 : ℤ) : ℚ) := by
        have htq : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht_pos.ne'
        have hiq : (i : ℚ) = (b : ℚ) := by exact_mod_cast hi_eq
        rw [hiq]; field_simp; push_cast; linear_combination (t : ℚ) * h1 - (s : ℚ) * h2
      have hmem : 1 - shintaniCoord₁ r.1 ∈ Set.Ico 0 1 :=
        ⟨sub_nonneg.mpr (shintaniCoord₁_le_one r.1), sub_lt_self _ (shintaniCoord₁_pos r.1)⟩
      linarith [Int.fract_eq_iff.mpr ⟨hmem.1, hmem.2, ⟨a - 1, by simpa using hsub⟩⟩]
    exact ⟨i, ext_of_coords_eq (by rw [shintaniCoord₁_kappaElem, hq1])
      (by rw [shintaniCoord₂_kappaElem, hq2])⟩
  exact
    { toFun := fun i ↦ ⟨kappaElem hd1 hdsf hθd hFgen ι hι (NeZero.pos p) i,
        kappaElem_mem_ker hd1 hdsf hθd hFgen ι hι p i⟩
      invFun := fun r ↦ Classical.choose (h_ex r)
      left_inv := fun i ↦ by
        have hspec := Classical.choose_spec (h_ex ⟨kappaElem hd1 hdsf hθd hFgen ι hι
          (NeZero.pos p) i, kappaElem_mem_ker hd1 hdsf hθd hFgen ι hι p i⟩)
        have hcoord := congrArg shintaniCoord₂ hspec
        rw [shintaniCoord₂_kappaElem, shintaniCoord₂_kappaElem] at hcoord
        exact Fin.ext (Nat.cast_injective (R := ℚ)
          ((div_left_inj₀ (Int.cast_ne_zero.mpr ht_pos.ne')).mp hcoord))
      right_inv := fun r ↦ Subtype.ext (Classical.choose_spec (h_ex r)) }
/-- **Lemma `explicit_kernel`**: `Nat.card (LinearMap.ker shintaniProj) = |t|`. -/
theorem card_ker_shintaniProj (hι : 0 < ι (θd : F)) (p : ℕ) [NeZero p] :
    Nat.card (LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) =
      (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs := by
  rw [Nat.card_congr (kerShintaniProjEquivFin hd1 hdsf hθd hFgen ι hι p).symm,
    Nat.card_eq_fintype_card, Fintype.card_fin]
/-- `Fintype.card` version of `card_ker_shintaniProj`. -/
theorem fintypeCard_ker_shintaniProj (hι : 0 < ι (θd : F)) (p : ℕ) [NeZero p] :
    @Fintype.card (LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) (Fintype.ofFinite _) =
      (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs := by
  let _ := Fintype.ofFinite (LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p))
  rw [← Nat.card_eq_fintype_card, card_ker_shintaniProj hd1 hdsf hθd hFgen ι hι p]
/-- Number of non-kernel elements: `|R_{F,p} \ ker(π)| = |t| * p^2 - |t|`. -/
theorem card_compl_ker_shintaniProj (hι : 0 < ι (θd : F)) (p : ℕ) [NeZero p] :
    @Fintype.card {r : shintaniSet F hd1 hdsf hθd hFgen ι p //
        r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)} (Fintype.ofFinite _) =
      (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs * p ^ 2 -
        (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs := by
  classical
  have hsum := Fintype.card_subtype_compl
    (fun r : shintaniSet F hd1 hdsf hθd hFgen ι p ↦
      r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p))
  have hker : Fintype.card {r : shintaniSet F hd1 hdsf hθd hFgen ι p //
      r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)} =
      (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs := by
    rw [← Nat.card_eq_fintype_card]; exact card_ker_shintaniProj hd1 hdsf hθd hFgen ι hι p
  rw [hker, card_shintaniSet hd1 hdsf hθd hFgen ι p] at hsum
  rw [Fintype.card_eq_nat_card, Nat.card_eq_fintype_card]; omega
end ExplicitKernel
end Papers.arxiv_2309_04066
