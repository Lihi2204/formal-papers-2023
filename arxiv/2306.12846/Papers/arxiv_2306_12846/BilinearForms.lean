module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12846.FiniteRReps
public import PaperLib.RepresentationTheory.Invariant.Form.Sesquilinear
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import PaperLib.Combinatorics.SimpleGraph.IntegralHomology
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Invariant Bilinear and Sesquilinear Forms on Generalized Geometric Representations

Formalization of Subsection 4.3 of Hongsheng Hu, *"Reflection Representations of Coxeter Groups
and Homology of Coxeter Graphs"* (`arXiv:2306.12846`), assuming finite Coxeter matrix entries
`M r t ≠ 0`:

* **Theorem 4.14(1)** (`exists_nonzero_isInvariantForm_ggrRep_iff`): when `c.assocGraph` is
  connected, `ggrRep cs c` admits a nonzero `W`-invariant bilinear form iff
  `c.assocChar u ∈ {1, -1}` for all `u`.
* **Theorem 4.14(2)** (`exists_nonzero_isInvariantSesqForm_ggrRep_iff`,
  `exists_nonzero_hermitian_isInvariantSesqForm_ggrRep_iff`): when `c.assocGraph` is connected,
  `ggrRep cs c` admits a nonzero `W`-invariant sesquilinear (equivalently Hermitian) form iff
  `‖(c.assocChar u : ℂ)‖ = 1` for all `u`.
* **Corollary 4.15** (`isSymm_of_isInvariantForm_ggrRep`,
  `exists_units_smul_of_isInvariantForm_ggrRep`, `ggrRep_simple_orthogonal_reflection`,
  `exists_units_smul_of_isInvariantSesqForm_ggrRep`,
  `exists_real_units_smul_of_hermitian_isInvariantSesqForm_ggrRep`): symmetry, uniqueness up to a
  unit scalar, and the orthogonal-reflection formula for invariant forms when `c.assocGraph` is
  connected.
* **Remark 4.16(1)** (`compSubrep_isInvariantForm_parabolic`,
  `compSubrep_isInvariantSesqForm_parabolic`): componentwise invariant bilinear and sesquilinear
  forms on `compSubrepresentation cs c i`.
* **Remark 4.16(2) (Erratum)** (`remark415CounterexampleCoxeterMatrix`,
  `remark415CounterexampleCoeff`, `infinite_ggrIsoClass_admitting_nonzero_isInvariantForm`,
  `finite_ggrIsoClass_connected_admitting_nonzero_isInvariantForm`,
  `finite_ggrIsoClass_all_components_nonzero_isInvariantForm`): counterexample in type `Ã₂ ⊔ A₁`
  producing infinitely many non-isomorphic GGRs admitting a nonzero `W`-invariant symmetric bilinear
  form, together with the repaired finiteness theorems under connectedness or componentwise
  nonvanishing.
* **Equation `(4.7)` & Proposition 4.17**: descent of invariant forms across R-representation
  quotients of `ggrRep cs c` lives in `BilinearFormsDescent.lean`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

/-! ### Private Trigonometry, Pair Pullbacks, and Diagonal Form Constructions -/

section Helpers

private lemma cos_k_pi_div_m_ne_zero' {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m) :
    (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) ≠ 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 < (k : ℝ) * Real.pi / m := by positivity
  have hθpi2 : (k : ℝ) * Real.pi / m < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hm0 zero_lt_two]
    have : (2 * k : ℝ) < m := by exact_mod_cast hkm
    nlinarith [Real.pi_pos]
  exact Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)).trans hθ0, hθpi2⟩).ne'

private lemma cos_k_pi_div_m_eq_zero_of_two_mul_eq {m k : ℕ} (hm : m ≠ 0) (h2k : 2 * k = m) :
    (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h2r : 2 * (k : ℝ) = m := by exact_mod_cast h2k
  have hang : (k : ℝ) * Real.pi / m = Real.pi / 2 := by field_simp; linarith
  rw [hang, Real.cos_pi_div_two, Complex.ofReal_zero]

private lemma finiteGGRAngle_cos_eq_zero_of_not_adj {B : Type*} {M : CoxeterMatrix B}
    (ang : FiniteGGRAngle M) {r t : B} (hrt : r ≠ t) (hnadj : ¬ ang.assocGraph.Adj r t) :
    (Real.cos ((ang.k r t : ℝ) * Real.pi / M r t) : ℂ) = 0 := by
  have h2le := ang.two_mul_le hrt
  have hnotlt : ¬ 2 * ang.k r t < M r t := fun hlt ↦
    hnadj (ang.assocGraph_adj_iff.mpr ⟨hrt, hlt⟩)
  exact cos_k_pi_div_m_eq_zero_of_two_mul_eq (ang.matrix_ne_zero r t) (by omega)

private lemma units_sq_eq_one_iff (z : ℂˣ) : (z = 1 ∨ z = -1) ↔ z ^ 2 = 1 := by
  refine ⟨by rintro (rfl | rfl) <;> ext <;> norm_num, fun hsq ↦ ?_⟩
  have hval : (z : ℂ) ^ 2 - 1 = 0 := by
    have := congrArg Units.val hsq
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at this; linear_combination this
  rcases mul_eq_zero.mp (show ((z : ℂ) - 1) * ((z : ℂ) + 1) = 0 by linear_combination hval)
    with h1 | h2
  · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
  · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2))

private lemma units_norm_eq_one_iff (z : ℂˣ) : ‖(z : ℂ)‖ = 1 ↔ Complex.normSq (z : ℂ) = 1 := by
  rw [Complex.normSq_eq_norm_sq, sq_eq_one_iff]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | h)
    · exact h
    · exfalso; linarith [norm_nonneg (z : ℂ)]

private noncomputable def normSqUnitsHom : ℂˣ →* ℝˣ where
  toFun z := Units.mk0 (Complex.normSq (z : ℂ)) (Complex.normSq_pos.mpr (Units.ne_zero z)).ne'
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Complex.normSq_mul]

@[simp]
private lemma coe_normSqUnitsHom (z : ℂˣ) :
    (normSqUnitsHom z : ℝ) = Complex.normSq (z : ℂ) := rfl

private lemma cocycle_normSq_map {V : Type*} {G : SimpleGraph V} (w : G.OneCocycle ℂˣ) :
    let w' : G.OneCocycle ℝˣ :=
      ⟨fun d ↦ normSqUnitsHom (w d), fun d ↦ by rw [w.map_symm, map_inv]⟩
    ∀ z : Multiplicative G.FirstHomology,
      w'.toHomologyChar z = normSqUnitsHom (w.toHomologyChar z) := by
  intro w' z
  change w'.toHomologyChar z = (normSqUnitsHom.comp w.toHomologyChar) z
  congr 1
  refine SimpleGraph.homologyChar_eq_iff_forall_isCycle.mpr fun u p _ ↦ ?_
  rw [SimpleGraph.OneCocycle.toHomologyChar_ofAdd_toFirstHomology, MonoidHom.comp_apply,
    SimpleGraph.OneCocycle.toHomologyChar_ofAdd_toFirstHomology]
  have hwalk : ∀ {a b : V} (q : G.Walk a b),
      w'.walkProd q = normSqUnitsHom (w.walkProd q) := fun q ↦ by
    induction q with
    | nil => simp
    | cons h r ih => simp [SimpleGraph.OneCocycle.walkProd_cons, w', ih]
  exact hwalk p

private lemma ggrBilinPairPullback_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ)
    {r t : B} (hadj : c.assocGraph.Adj r t) :
    Φ (Finsupp.single t 1) (Finsupp.single t 1) =
        ((c.a r t : ℂ) / (c.a t r : ℂ)) ^ 2 * Φ (Finsupp.single r 1) (Finsupp.single r 1) ∧
      Φ (Finsupp.single r 1) (Finsupp.single t 1) =
        -(((c.a r t : ℂ) / (c.a t r : ℂ)) *
          (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) *
          Φ (Finsupp.single r 1) (Finsupp.single r 1) ∧
      Φ (Finsupp.single t 1) (Finsupp.single r 1) =
        Φ (Finsupp.single r 1) (Finsupp.single t 1) := by
  have hrt : r ≠ t := (c.assocGraph_adj_iff.mp hadj).1
  have h2k : 2 * c.k r t < M r t := (c.assocGraph_adj_iff.mp hadj).2
  let P := pairSubrepresentation cs (ggrRep cs c)
    (isReflectionAt_ggrRep_simple cs c r) (isReflectionAt_ggrRep_simple cs c t)
  let ψ := rhoKEquivGgrPair cs c hrt
  let f : (Fin 2 → ℂ) →ₗ[ℂ] (B →₀ ℂ) := P.toSubmodule.subtype.comp ψ.toLinearMap
  let B₀ : LinearMap.BilinForm ℂ (Fin 2 → ℂ) := Φ.compl₁₂ f f
  have hB₀ : TauCeti.Representation.IsInvariantForm (rhoK (M r t) (c.k r t) (c.one_le hrt)
      (c.two_mul_le hrt)) B₀ := by
    rw [TauCeti.Representation.isInvariantForm_iff]; intro g x y
    have hx : (ψ (rhoK _ _ _ _ g x) : B →₀ ℂ) = ggrRep cs c (dihedralPairHom cs r t g) (ψ x) :=
      congrArg Subtype.val (LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) x)
    have hy : (ψ (rhoK _ _ _ _ g y) : B →₀ ℂ) = ggrRep cs c (dihedralPairHom cs r t g) (ψ y) :=
      congrArg Subtype.val (LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) y)
    change Φ (ψ (rhoK _ _ _ _ g x) : B →₀ ℂ) (ψ (rhoK _ _ _ _ g y) : B →₀ ℂ) =
      Φ (ψ x : B →₀ ℂ) (ψ y : B →₀ ℂ)
    rw [hx, hy, hΦ.apply]
  obtain ⟨μ, hμ⟩ := (isInvariantForm_rhoK_iff (c.one_le hrt) h2k B₀).mp hB₀
  have har : (c.a r t : ℂ) ≠ 0 := Units.ne_zero _
  have hat : (c.a t r : ℂ) ≠ 0 := Units.ne_zero _
  have eval_ij : ∀ i j : Fin 2,
      B₀ (Pi.single i 1) (Pi.single j 1) = μ * rhoKBilinForm (M r t) (c.k r t)
        (Pi.single i 1) (Pi.single j 1) := fun i j ↦ by rw [hμ]; rfl
  have e00 := eval_ij 0 0
  have e11 := eval_ij 1 1
  have e01 := eval_ij 0 1
  have e10 := eval_ij 1 0
  have hf0 : f (Pi.single 0 1) = (c.a r t : ℂ) • Finsupp.single r 1 :=
    coe_rhoKEquivGgrPair_single_zero cs c hrt
  have hf1 : f (Pi.single 1 1) = (c.a t r : ℂ) • Finsupp.single t 1 :=
    coe_rhoKEquivGgrPair_single_one cs c hrt
  simp only [B₀, LinearMap.compl₁₂_apply, hf0, hf1, LinearMap.map_smul, smul_eq_mul,
    rhoKBilinForm_single_zero_zero, rhoKBilinForm_single_one_one,
    rhoKBilinForm_single_zero_one, rhoKBilinForm_single_one_zero, mul_one] at e00 e11 e01 e10
  simp only [LinearMap.smul_apply, smul_eq_mul] at e00 e11 e01 e10
  have hμeq : μ = (c.a r t : ℂ) * (c.a r t : ℂ) * Φ (Finsupp.single r 1) (Finsupp.single r 1) := by
    linear_combination -e00
  rw [hμeq] at e11 e01 e10
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hat]; linear_combination e11
  · field_simp [har, hat] at e01 ⊢; linear_combination e01
  · have hsym : (c.a r t : ℂ) * (c.a t r : ℂ) *
        (Φ (Finsupp.single t 1) (Finsupp.single r 1) -
          Φ (Finsupp.single r 1) (Finsupp.single t 1)) = 0 := by linear_combination e10 - e01
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsym).resolve_left (mul_ne_zero har hat))

private lemma ggrBilinNotAdj_zero {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ)
    {r t : B} (hrt : r ≠ t) (hnadj : ¬ c.assocGraph.Adj r t) :
    Φ (Finsupp.single r 1) (Finsupp.single t 1) = 0 ∧
      Φ (Finsupp.single t 1) (Finsupp.single r 1) = 0 := by
  have hcos := finiteGGRAngle_cos_eq_zero_of_not_adj c.toFiniteGGRAngle hrt hnadj
  have hact_t : ggrRep cs c (cs.simple r) (Finsupp.single t 1) = Finsupp.single t 1 := by
    rw [ggrRep_simple_single_of_ne cs c hrt, hcos, mul_zero, zero_smul, add_zero]
  have hact_r : ggrRep cs c (cs.simple r) (Finsupp.single r 1) = -Finsupp.single r 1 :=
    ggrRep_simple_single_self cs c r
  have h1 := hΦ.apply (cs.simple r) (Finsupp.single r 1) (Finsupp.single t 1)
  have h2 := hΦ.apply (cs.simple r) (Finsupp.single t 1) (Finsupp.single r 1)
  rw [hact_r, hact_t, map_neg, LinearMap.neg_apply] at h1
  rw [hact_t, hact_r, map_neg] at h2
  exact ⟨by linear_combination -h1 / 2, by linear_combination -h2 / 2⟩

private lemma ggrBilinOffDiag_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ)
    {r t : B} (hrt : r ≠ t) :
    Φ (Finsupp.single r 1) (Finsupp.single t 1) =
        -(((c.a r t : ℂ) / (c.a t r : ℂ)) *
          (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) *
          Φ (Finsupp.single r 1) (Finsupp.single r 1) ∧
      Φ (Finsupp.single t 1) (Finsupp.single r 1) =
        Φ (Finsupp.single r 1) (Finsupp.single t 1) := by
  by_cases hadj : c.assocGraph.Adj r t
  · exact (ggrBilinPairPullback_eq cs c hΦ hadj).2
  · obtain ⟨h1, h2⟩ := ggrBilinNotAdj_zero cs c hΦ hrt hadj
    have hcos := finiteGGRAngle_cos_eq_zero_of_not_adj c.toFiniteGGRAngle hrt hadj
    rw [hcos, h1, h2]; simp

private lemma ggrSesqPairPullback_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {H : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ}
    (hH : Representation.IsInvariantSesqForm (ggrRep cs c) H)
    {r t : B} (hadj : c.assocGraph.Adj r t) :
    H (Finsupp.single t 1) (Finsupp.single t 1) =
        Complex.normSq ((c.a r t : ℂ) / (c.a t r : ℂ)) *
          H (Finsupp.single r 1) (Finsupp.single r 1) ∧
      H (Finsupp.single r 1) (Finsupp.single t 1) =
        -((c.a r t : ℂ) / (c.a t r : ℂ) *
          (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) *
          H (Finsupp.single r 1) (Finsupp.single r 1) ∧
      H (Finsupp.single t 1) (Finsupp.single r 1) =
        -(starRingEnd ℂ ((c.a r t : ℂ) / (c.a t r : ℂ)) *
          (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) *
          H (Finsupp.single r 1) (Finsupp.single r 1) := by
  have hrt : r ≠ t := (c.assocGraph_adj_iff.mp hadj).1
  have h2k : 2 * c.k r t < M r t := (c.assocGraph_adj_iff.mp hadj).2
  let P := pairSubrepresentation cs (ggrRep cs c)
    (isReflectionAt_ggrRep_simple cs c r) (isReflectionAt_ggrRep_simple cs c t)
  let ψ := rhoKEquivGgrPair cs c hrt
  let f : (Fin 2 → ℂ) →ₗ[ℂ] (B →₀ ℂ) := P.toSubmodule.subtype.comp ψ.toLinearMap
  let H₀ : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ := (H.comp f).compl₂ f
  have hH₀ : Representation.IsInvariantSesqForm (rhoK (M r t) (c.k r t) (c.one_le hrt)
      (c.two_mul_le hrt)) H₀ := by
    rw [Representation.isInvariantSesqForm_iff]; intro g x y
    have hx : (ψ (rhoK _ _ _ _ g x) : B →₀ ℂ) = ggrRep cs c (dihedralPairHom cs r t g) (ψ x) :=
      congrArg Subtype.val (LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) x)
    have hy : (ψ (rhoK _ _ _ _ g y) : B →₀ ℂ) = ggrRep cs c (dihedralPairHom cs r t g) (ψ y) :=
      congrArg Subtype.val (LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) y)
    change H (ψ (rhoK _ _ _ _ g x) : B →₀ ℂ) (ψ (rhoK _ _ _ _ g y) : B →₀ ℂ) =
      H (ψ x : B →₀ ℂ) (ψ y : B →₀ ℂ)
    rw [hx, hy, hH.apply]
  obtain ⟨μ, hμ⟩ := (isInvariantSesqForm_rhoK_iff (c.one_le hrt) h2k H₀).mp hH₀
  have har : (c.a r t : ℂ) ≠ 0 := Units.ne_zero _
  have hat : (c.a t r : ℂ) ≠ 0 := Units.ne_zero _
  have hsar : starRingEnd ℂ (c.a r t : ℂ) ≠ 0 := (map_ne_zero _).mpr har
  have hsat : starRingEnd ℂ (c.a t r : ℂ) ≠ 0 := (map_ne_zero _).mpr hat
  have eval_ij : ∀ i j : Fin 2,
      H₀ (Pi.single i 1) (Pi.single j 1) = μ * rhoKSesqForm (M r t) (c.k r t)
        (Pi.single i 1) (Pi.single j 1) := fun i j ↦ by rw [hμ]; rfl
  have e00 := eval_ij 0 0
  have e11 := eval_ij 1 1
  have e01 := eval_ij 0 1
  have e10 := eval_ij 1 0
  have hf0 : f (Pi.single 0 1) = (c.a r t : ℂ) • Finsupp.single r 1 :=
    coe_rhoKEquivGgrPair_single_zero cs c hrt
  have hf1 : f (Pi.single 1 1) = (c.a t r : ℂ) • Finsupp.single t 1 :=
    coe_rhoKEquivGgrPair_single_one cs c hrt
  simp only [H₀, LinearMap.compl₂_apply, LinearMap.comp_apply, RingHom.id_apply,
    hf0, hf1, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    rhoKSesqForm_single_zero_zero, rhoKSesqForm_single_one_one,
    rhoKSesqForm_single_zero_one, rhoKSesqForm_single_one_zero, mul_one] at e00 e11 e01 e10
  have hμeq : μ = starRingEnd ℂ (c.a r t : ℂ) * (c.a r t : ℂ) *
      H (Finsupp.single r 1) (Finsupp.single r 1) := by linear_combination -e00
  rw [hμeq] at e11 e01 e10
  have hnorm_div : (Complex.normSq ((c.a r t : ℂ) / (c.a t r : ℂ)) : ℂ) =
      (starRingEnd ℂ (c.a r t : ℂ) * (c.a r t : ℂ)) /
        (starRingEnd ℂ (c.a t r : ℂ) * (c.a t r : ℂ)) := by
    rw [Complex.normSq_div, Complex.ofReal_div]
    have hr' : (Complex.normSq (c.a r t : ℂ) : ℂ) =
        starRingEnd ℂ (c.a r t : ℂ) * (c.a r t : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have ht' : (Complex.normSq (c.a t r : ℂ) : ℂ) =
        starRingEnd ℂ (c.a t r : ℂ) * (c.a t r : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hr', ht']
  have h01 : H (Finsupp.single r 1) (Finsupp.single t 1) =
      -((c.a r t : ℂ) / (c.a t r : ℂ) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) *
        H (Finsupp.single r 1) (Finsupp.single r 1) := by
    field_simp [har, hat, hsar] at e01 ⊢
    linear_combination e01
  have h10 : H (Finsupp.single t 1) (Finsupp.single r 1) =
      -(starRingEnd ℂ ((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) *
        H (Finsupp.single r 1) (Finsupp.single r 1) := by
    rw [map_div₀]
    field_simp [har, hat, hsar, hsat] at e10 ⊢
    linear_combination e10
  refine ⟨?_, h01, h10⟩
  rw [hnorm_div]; field_simp [hat, hsat] at e11 ⊢; linear_combination e11

private lemma ggrSesqNotAdj_zero {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {H : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ}
    (hH : Representation.IsInvariantSesqForm (ggrRep cs c) H)
    {r t : B} (hrt : r ≠ t) (hnadj : ¬ c.assocGraph.Adj r t) :
    H (Finsupp.single r 1) (Finsupp.single t 1) = 0 ∧
      H (Finsupp.single t 1) (Finsupp.single r 1) = 0 := by
  have hcos := finiteGGRAngle_cos_eq_zero_of_not_adj c.toFiniteGGRAngle hrt hnadj
  have hact_t : ggrRep cs c (cs.simple r) (Finsupp.single t 1) = Finsupp.single t 1 := by
    rw [ggrRep_simple_single_of_ne cs c hrt, hcos, mul_zero, zero_smul, add_zero]
  have hact_r : ggrRep cs c (cs.simple r) (Finsupp.single r 1) = -Finsupp.single r 1 :=
    ggrRep_simple_single_self cs c r
  have h1 := hH.apply (cs.simple r) (Finsupp.single r 1) (Finsupp.single t 1)
  have h2 := hH.apply (cs.simple r) (Finsupp.single t 1) (Finsupp.single r 1)
  rw [hact_r, hact_t, map_neg, LinearMap.neg_apply] at h1
  rw [hact_t, hact_r, map_neg] at h2
  exact ⟨by linear_combination -h1 / 2, by linear_combination -h2 / 2⟩

private lemma ggrSesqOffDiag_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {H : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ}
    (hH : Representation.IsInvariantSesqForm (ggrRep cs c) H)
    {r t : B} (hrt : r ≠ t) :
    H (Finsupp.single r 1) (Finsupp.single t 1) =
        -((c.a r t : ℂ) / (c.a t r : ℂ) *
          (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) *
          H (Finsupp.single r 1) (Finsupp.single r 1) ∧
      H (Finsupp.single t 1) (Finsupp.single r 1) =
        -(starRingEnd ℂ ((c.a r t : ℂ) / (c.a t r : ℂ)) *
          (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) *
          H (Finsupp.single r 1) (Finsupp.single r 1) := by
  by_cases hadj : c.assocGraph.Adj r t
  · exact (ggrSesqPairPullback_eq cs c hH hadj).2
  · obtain ⟨h1, h2⟩ := ggrSesqNotAdj_zero cs c hH hrt hadj
    have hcos := finiteGGRAngle_cos_eq_zero_of_not_adj c.toFiniteGGRAngle hrt hadj
    rw [hcos, h1, h2]; simp

private noncomputable def mkFiniteBilinForm {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (g : B → ℂˣ) : LinearMap.BilinForm ℂ (B →₀ ℂ) := by
  classical
  exact Finsupp.linearCombination ℂ fun r : B ↦
    Finsupp.linearCombination ℂ fun t : B ↦
      if r = t then (g r : ℂ)
      else -(((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) * (g r : ℂ)

private lemma mkFiniteBilinForm_single_self {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (g : B → ℂˣ) (r : B) :
    mkFiniteBilinForm c g (Finsupp.single r 1) (Finsupp.single r 1) = (g r : ℂ) := by
  classical simp [mkFiniteBilinForm]

private lemma mkFiniteBilinForm_single_of_ne {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (g : B → ℂˣ) {r t : B} (hrt : r ≠ t) :
    mkFiniteBilinForm c g (Finsupp.single r 1) (Finsupp.single t 1) =
      -(((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) * (g r : ℂ) := by
  classical simp [mkFiniteBilinForm, hrt]

private noncomputable def mkFiniteSesqForm {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (g : B → ℂ) : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ := by
  classical
  let row : B → (B →₀ ℂ) →ₗ[ℂ] ℂ := fun r ↦
    Finsupp.linearCombination ℂ fun t : B ↦
      if r = t then g r
      else -(((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) * g r
  exact LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v ↦ u.sum fun r a ↦ starRingEnd ℂ a * row r v)
    (fun u₁ u₂ v ↦ by
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_mul])])
    (fun a u v ↦ by
      rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
      change (u.sum fun r x ↦ starRingEnd ℂ (a * x) * row r v) =
        starRingEnd ℂ a * u.sum fun r x ↦ starRingEnd ℂ x * row r v
      rw [Finsupp.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only
      rw [map_mul, mul_assoc])
    (fun u v₁ v₂ ↦ by
      simp only [map_add, mul_add, Finsupp.sum]
      exact Finset.sum_add_distrib)
    (fun a u v ↦ by
      simp only [RingHom.id_apply, map_smul, smul_eq_mul, Finsupp.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring)

private lemma mkFiniteSesqForm_single_self {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (g : B → ℂ) (r : B) :
    mkFiniteSesqForm c g (Finsupp.single r 1) (Finsupp.single r 1) = g r := by
  classical simp [mkFiniteSesqForm]

private lemma mkFiniteSesqForm_single_of_ne {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (g : B → ℂ) {r t : B} (hrt : r ≠ t) :
    mkFiniteSesqForm c g (Finsupp.single r 1) (Finsupp.single t 1) =
      -(((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) * g r := by
  classical simp [mkFiniteSesqForm, hrt]

private lemma sesqForm_ext_single {B : Type*} {H₁ H₂ : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ}
    (h : ∀ r t : B, H₁ (Finsupp.single r 1) (Finsupp.single t 1) =
      H₂ (Finsupp.single r 1) (Finsupp.single t 1)) :
    H₁ = H₂ := by
  refine LinearMap.ext₂ fun u v ↦ ?_
  have hu : u ∈ (⊤ : Submodule ℂ (B →₀ ℂ)) := trivial
  have hv : v ∈ (⊤ : Submodule ℂ (B →₀ ℂ)) := trivial
  rw [← Finsupp.supported_univ, Finsupp.supported_eq_span_single] at hu hv
  simp only [Set.image_univ] at hu hv
  refine Submodule.span_induction
    (p := fun x _ ↦ H₁ x v = H₂ x v) (by
      rintro _ ⟨r, rfl⟩
      exact Submodule.span_induction (p := fun y _ ↦ H₁ (Finsupp.single r 1) y =
        H₂ (Finsupp.single r 1) y) (by rintro _ ⟨t, rfl⟩; exact h r t)
        (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
        (fun _ _ _ ha ↦ by simp [ha]) hv)
    (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
    (fun a _ _ ha ↦ by simp only [map_smulₛₗ, LinearMap.smul_apply, ha]) hu

private lemma walk_diag_bilin_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ)
    {u v : B} (p : c.assocGraph.Walk u v) :
    Φ (Finsupp.single v 1) (Finsupp.single v 1) =
      (((c.assocOneCocycle.walkProd p)⁻¹ : ℂˣ) : ℂ) ^ 2 *
        Φ (Finsupp.single u 1) (Finsupp.single u 1) := by
  induction p with
  | nil => simp
  | cons hxy _ ih =>
    rw [ih, (ggrBilinPairPullback_eq cs c hΦ hxy).1,
      SimpleGraph.OneCocycle.walkProd_cons, mul_inv]
    simp only [FiniteGGRCoeff.assocOneCocycle_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]

private lemma walk_diag_sesq_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {H : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ}
    (hH : Representation.IsInvariantSesqForm (ggrRep cs c) H)
    {u v : B} (p : c.assocGraph.Walk u v) :
    H (Finsupp.single v 1) (Finsupp.single v 1) =
      (Complex.normSq ((c.assocOneCocycle.walkProd p : ℂˣ) : ℂ)⁻¹ : ℂ) *
        H (Finsupp.single u 1) (Finsupp.single u 1) := by
  induction p with
  | nil => simp
  | @cons u' v' _ hxy _ ih =>
    rw [ih, (ggrSesqPairPullback_eq cs c hH hxy).1, SimpleGraph.OneCocycle.walkProd_cons]
    simp only [FiniteGGRCoeff.assocOneCocycle_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      mul_inv, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_div,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div]
    have hx : Complex.normSq (c.a u' v' : ℂ) ≠ 0 :=
      (Complex.normSq_pos.mpr (Units.ne_zero (c.a u' v'))).ne'
    have hy : Complex.normSq (c.a v' u' : ℂ) ≠ 0 :=
      (Complex.normSq_pos.mpr (Units.ne_zero (c.a v' u'))).ne'
    field_simp

theorem diag_ne_zero_of_nonzero_bilin {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ) (hΦ0 : Φ ≠ 0) (s : B) :
    Φ (Finsupp.single s 1) (Finsupp.single s 1) ≠ 0 := by
  intro hs0
  have hall : ∀ r : B, Φ (Finsupp.single r 1) (Finsupp.single r 1) = 0 := fun r ↦ by
    obtain ⟨p⟩ := hconn s r; rw [walk_diag_bilin_eq cs c hΦ p, hs0, mul_zero]
  refine hΦ0 (LinearMap.BilinForm.ext_basis Finsupp.basisSingleOne fun r t ↦ ?_)
  simp only [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
  by_cases hrt : r = t
  · subst hrt; exact hall r
  · rw [(ggrBilinOffDiag_eq cs c hΦ hrt).1, hall r, mul_zero]

theorem diag_ne_zero_of_nonzero_sesq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    {H : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ}
    (hH : Representation.IsInvariantSesqForm (ggrRep cs c) H) (hH0 : H ≠ 0) (s : B) :
    H (Finsupp.single s 1) (Finsupp.single s 1) ≠ 0 := by
  intro hs0
  have hall : ∀ r : B, H (Finsupp.single r 1) (Finsupp.single r 1) = 0 := fun r ↦ by
    obtain ⟨p⟩ := hconn s r; rw [walk_diag_sesq_eq cs c hH p, hs0, mul_zero]
  refine hH0 (sesqForm_ext_single fun r t ↦ ?_)
  simp only [LinearMap.zero_apply]
  by_cases hrt : r = t
  · subst hrt; exact hall r
  · rw [(ggrSesqOffDiag_eq cs c hH hrt).1, hall r, mul_zero]

end Helpers

/-! ### Theorem 4.14 and Corollary 4.15 -/

section Theorem413AndCorollary414

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- **Corollary 4.15(1) (symmetry)**: Every `W`-invariant bilinear form on `ggrRep cs c` is
symmetric (without requiring connectedness). -/
theorem isSymm_of_isInvariantForm_ggrRep (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ) :
    Φ.IsSymm := by
  have hflip : Φ.flip = Φ :=
    LinearMap.BilinForm.ext_basis Finsupp.basisSingleOne fun r t ↦ by
      simp only [Finsupp.coe_basisSingleOne]
      by_cases hrt : r = t
      · subst hrt; rfl
      · exact (ggrBilinOffDiag_eq cs c hΦ hrt).2
  exact ⟨fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hflip y) x⟩

/-- **Corollary 4.15(1) (uniqueness)**: When `c.assocGraph` is connected, any two nonzero
`W`-invariant bilinear forms on `ggrRep cs c` agree up to a `ℂˣ` scalar. -/
theorem exists_units_smul_of_isInvariantForm_ggrRep (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (hconn : c.assocGraph.Connected) {Φ₁ Φ₂ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ₁ : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ₁) (hΦ₁0 : Φ₁ ≠ 0)
    (hΦ₂ : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ₂) (hΦ₂0 : Φ₂ ≠ 0) :
    ∃ μ : ℂˣ, Φ₂ = (μ : ℂ) • Φ₁ := by
  obtain ⟨s₀⟩ := hconn.nonempty
  have h1 := diag_ne_zero_of_nonzero_bilin cs c hconn hΦ₁ hΦ₁0 s₀
  have h2 := diag_ne_zero_of_nonzero_bilin cs c hconn hΦ₂ hΦ₂0 s₀
  let μ : ℂˣ := Units.mk0 _ h2 * (Units.mk0 _ h1)⁻¹
  refine ⟨μ, LinearMap.BilinForm.ext_basis Finsupp.basisSingleOne fun r t ↦ ?_⟩
  simp only [Finsupp.coe_basisSingleOne, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨p⟩ := hconn s₀ r
  have hdiag : Φ₂ (Finsupp.single r 1) (Finsupp.single r 1) =
      (μ : ℂ) * Φ₁ (Finsupp.single r 1) (Finsupp.single r 1) := by
    rw [walk_diag_bilin_eq cs c hΦ₂ p, walk_diag_bilin_eq cs c hΦ₁ p]
    simp only [μ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [h1]
  by_cases hrt : r = t
  · subst hrt; exact hdiag
  · rw [(ggrBilinOffDiag_eq cs c hΦ₂ hrt).1, (ggrBilinOffDiag_eq cs c hΦ₁ hrt).1, hdiag]; ring

/-- **Corollary 4.15(1) (reflection formula)**: Under a nonzero `W`-invariant bilinear form `Φ` on
`ggrRep cs c` (`c.assocGraph` connected), every simple reflection `cs.simple s` acts as the
`Φ`-orthogonal reflection across `α_s`. -/
theorem ggrRep_simple_orthogonal_reflection (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (hconn : c.assocGraph.Connected) {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ) (hΦ0 : Φ ≠ 0) (s t : B) :
    ggrRep cs c (cs.simple s) (Finsupp.single t 1) =
      Finsupp.single t 1 -
        (2 * Φ (Finsupp.single t 1) (Finsupp.single s 1) /
          Φ (Finsupp.single s 1) (Finsupp.single s 1)) • Finsupp.single s 1 := by
  have hss := diag_ne_zero_of_nonzero_bilin cs c hconn hΦ hΦ0 s
  by_cases hst : s = t
  · subst hst; rw [ggrRep_simple_single_self, mul_div_cancel_right₀ 2 hss, two_smul]; abel
  · obtain ⟨hoff, hsym⟩ := ggrBilinOffDiag_eq cs c hΦ hst
    rw [ggrRep_simple_single_of_ne cs c hst, hsym, hoff]
    have hsc : -((2 * (-(((c.a s t : ℂ) / (c.a t s : ℂ)) *
        (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ)) *
        Φ (Finsupp.single s 1) (Finsupp.single s 1))) /
        Φ (Finsupp.single s 1) (Finsupp.single s 1)) =
        2 * ((c.a s t : ℂ) / (c.a t s : ℂ)) *
          (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ) := by
      field_simp [hss]
    rw [sub_eq_add_neg, ← neg_smul, hsc]

/-- **Corollary 4.15(2) (uniqueness of sesquilinear forms)**: When `c.assocGraph` is connected,
any two nonzero `W`-invariant sesquilinear forms on `ggrRep cs c` agree up to a `ℂˣ` scalar. -/
theorem exists_units_smul_of_isInvariantSesqForm_ggrRep (cs : CoxeterSystem M W)
    (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    {H₁ H₂ : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ}
    (hH₁ : Representation.IsInvariantSesqForm (ggrRep cs c) H₁) (hH₁0 : H₁ ≠ 0)
    (hH₂ : Representation.IsInvariantSesqForm (ggrRep cs c) H₂) (hH₂0 : H₂ ≠ 0) :
    ∃ μ : ℂˣ, H₂ = (μ : ℂ) • H₁ := by
  obtain ⟨s₀⟩ := hconn.nonempty
  have h1 := diag_ne_zero_of_nonzero_sesq cs c hconn hH₁ hH₁0 s₀
  have h2 := diag_ne_zero_of_nonzero_sesq cs c hconn hH₂ hH₂0 s₀
  let μ : ℂˣ := Units.mk0 _ h2 * (Units.mk0 _ h1)⁻¹
  refine ⟨μ, sesqForm_ext_single fun r t ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨p⟩ := hconn s₀ r
  have hdiag : H₂ (Finsupp.single r 1) (Finsupp.single r 1) =
      (μ : ℂ) * H₁ (Finsupp.single r 1) (Finsupp.single r 1) := by
    rw [walk_diag_sesq_eq cs c hH₂ p, walk_diag_sesq_eq cs c hH₁ p]
    simp only [μ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [h1]
  by_cases hrt : r = t
  · subst hrt; exact hdiag
  · rw [(ggrSesqOffDiag_eq cs c hH₂ hrt).1, (ggrSesqOffDiag_eq cs c hH₁ hrt).1, hdiag]; ring

/-- **Corollary 4.15(2) (uniqueness of Hermitian forms)**: Any two nonzero `W`-invariant Hermitian
forms on `ggrRep cs c` (`c.assocGraph` connected) differ by a nonzero real scalar. -/
theorem exists_real_units_smul_of_hermitian_isInvariantSesqForm_ggrRep (cs : CoxeterSystem M W)
    (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    {H₁ H₂ : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ}
    (hH₁ : Representation.IsInvariantSesqForm (ggrRep cs c) H₁) (hS₁ : H₁.IsSymm) (hH₁0 : H₁ ≠ 0)
    (hH₂ : Representation.IsInvariantSesqForm (ggrRep cs c) H₂) (hS₂ : H₂.IsSymm) (hH₂0 : H₂ ≠ 0) :
    ∃ μ : ℝˣ, H₂ = ((μ : ℝ) : ℂ) • H₁ := by
  obtain ⟨μ, hμ⟩ := exists_units_smul_of_isInvariantSesqForm_ggrRep cs c hconn hH₁ hH₁0 hH₂ hH₂0
  obtain ⟨s₀⟩ := hconn.nonempty
  have h1_ne := diag_ne_zero_of_nonzero_sesq cs c hconn hH₁ hH₁0 s₀
  have h1_im : (H₁ (Finsupp.single s₀ 1) (Finsupp.single s₀ 1)).im = 0 :=
    Complex.conj_eq_iff_im.mp (hS₁.eq _ _)
  have h2_im : (H₂ (Finsupp.single s₀ 1) (Finsupp.single s₀ 1)).im = 0 :=
    Complex.conj_eq_iff_im.mp (hS₂.eq _ _)
  have hμ_eq := congrArg (fun H : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ ↦
    H (Finsupp.single s₀ 1) (Finsupp.single s₀ 1)) hμ
  simp only [LinearMap.smul_apply, smul_eq_mul] at hμ_eq
  have hconj : starRingEnd ℂ (μ : ℂ) = (μ : ℂ) := by
    have hconj' := congrArg (starRingEnd ℂ) hμ_eq
    rw [map_mul, Complex.conj_eq_iff_im.mpr h1_im, Complex.conj_eq_iff_im.mpr h2_im] at hconj'
    exact mul_right_cancel₀ h1_ne (hconj'.symm.trans hμ_eq)
  have him : (μ : ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
  have hre_ne : (μ : ℂ).re ≠ 0 := fun hr ↦ Units.ne_zero μ (Complex.ext hr him)
  refine ⟨Units.mk0 (μ : ℂ).re hre_ne, ?_⟩
  rw [hμ]; congr 1; exact Complex.ext rfl him

/-- **Theorem 4.14(1)**: When `c.assocGraph` is connected, `ggrRep cs c` admits a nonzero
`W`-invariant bilinear form if and only if `c.assocChar u ∈ {1, -1}` for all `u`. -/
theorem exists_nonzero_isInvariantForm_ggrRep_iff (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (hconn : c.assocGraph.Connected) :
    (∃ Φ : LinearMap.BilinForm ℂ (B →₀ ℂ),
      TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ ∧ Φ ≠ 0) ↔
      ∀ u : Multiplicative c.assocGraph.FirstHomology,
        c.assocChar u = 1 ∨ c.assocChar u = -1 := by
  simp_rw [units_sq_eq_one_iff, FiniteGGRCoeff.assocChar_def,
    SimpleGraph.OneCocycle.forall_toHomologyChar_sq_eq_one_iff]
  constructor
  · rintro ⟨Φ, hΦ, hΦ0⟩
    have hdiag := diag_ne_zero_of_nonzero_bilin cs c hconn hΦ hΦ0
    refine ⟨fun s ↦ (Units.mk0 (Φ (Finsupp.single s 1) (Finsupp.single s 1)) (hdiag s))⁻¹,
      fun ⟨⟨r, t⟩, hadj⟩ ↦ ?_⟩
    have heq := (ggrBilinPairPullback_eq cs c hΦ hadj).1
    apply Units.val_inj.mp
    simp only [FiniteGGRCoeff.assocOneCocycle_apply, Units.val_pow_eq_pow_val, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
    have hr := hdiag r; have ht := hdiag t
    field_simp [Units.ne_zero, hr, ht] at heq ⊢
    exact heq
  · rintro ⟨q, hq⟩
    let g : B → ℂˣ := fun s ↦ (q s)⁻¹
    let Φ := mkFiniteBilinForm c g
    have hg_adj : ∀ {r t : B} (hadj : c.assocGraph.Adj r t),
        (g t : ℂ) = ((c.a r t : ℂ) / (c.a t r : ℂ)) ^ 2 * (g r : ℂ) := fun {r t} hadj ↦ by
      have hd := congrArg Units.val (hq ⟨(r, t), hadj⟩)
      simp only [FiniteGGRCoeff.assocOneCocycle_apply, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_inv_eq_inv_val, g] at hd ⊢
      field_simp [Units.ne_zero] at hd ⊢; linear_combination hd
    have hsym_single : ∀ r t : B,
        Φ (Finsupp.single r 1) (Finsupp.single t 1) =
          Φ (Finsupp.single t 1) (Finsupp.single r 1) := by
      intro r t; by_cases hrt : r = t
      · subst hrt; rfl
      · rw [mkFiniteBilinForm_single_of_ne c g hrt,
          mkFiniteBilinForm_single_of_ne c g (Ne.symm hrt), c.k_symm t r, M.symmetric t r]
        by_cases hadj : c.assocGraph.Adj r t
        · rw [hg_adj hadj]; field_simp [Units.ne_zero]
        · rw [finiteGGRAngle_cos_eq_zero_of_not_adj c.toFiniteGGRAngle hrt hadj]; ring
    have hsym : Φ.IsSymm := by
      have hflip : Φ.flip = Φ :=
        LinearMap.BilinForm.ext_basis Finsupp.basisSingleOne fun r t ↦ by
          simpa using (hsym_single r t).symm
      exact ⟨fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hflip y) x⟩
    have horth : ∀ s : B, ∀ v : B →₀ ℂ,
        ggrRep cs c (cs.simple s) v =
          v - (2 * Φ (Finsupp.single s 1) v / (g s : ℂ)) • Finsupp.single s 1 := by
      intro s
      have hlin : ggrRep cs c (cs.simple s) =
          LinearMap.id - ((2 / (g s : ℂ)) • Φ (Finsupp.single s 1)).smulRight
            (Finsupp.single s 1) := by
        refine Finsupp.basisSingleOne.ext fun t ↦ ?_
        simp only [Finsupp.coe_basisSingleOne, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
        have hgs : (g s : ℂ) ≠ 0 := Units.ne_zero _
        by_cases hst : s = t
        · subst hst
          rw [ggrRep_simple_single_self,
            show Φ (Finsupp.single s 1) (Finsupp.single s 1) = (g s : ℂ) from
              mkFiniteBilinForm_single_self c g s,
            div_mul_cancel₀ 2 hgs, two_smul]; abel
        · rw [ggrRep_simple_single_of_ne cs c hst,
            show Φ (Finsupp.single s 1) (Finsupp.single t 1) = _ from
              mkFiniteBilinForm_single_of_ne c g hst]
          have hsc : -(2 / (g s : ℂ) *
              (-(((c.a s t : ℂ) / (c.a t s : ℂ)) *
                (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ)) * (g s : ℂ))) =
              2 * ((c.a s t : ℂ) / (c.a t s : ℂ)) *
                (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ) := by
            field_simp [hgs]
          rw [sub_eq_add_neg, ← neg_smul, hsc]
      intro v; simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        LinearMap.congr_fun hlin v
    have hinv : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ := by
      rw [TauCeti.Representation.isInvariantForm_iff]; intro w
      refine cs.simple_induction
        (p := fun y ↦ ∀ u v : B →₀ ℂ, Φ (ggrRep cs c y u) (ggrRep cs c y v) = Φ u v) w
        (fun s u v ↦ ?_) (by simp)
        (fun w₁ w₂ h₁ h₂ u v ↦ by
          rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
            h₁ _ _, h₂ u v])
      have hgs : (g s : ℂ) ≠ 0 := Units.ne_zero _
      have hss : Φ (Finsupp.single s 1) (Finsupp.single s 1) = (g s : ℂ) :=
        mkFiniteBilinForm_single_self c g s
      have hus : Φ u (Finsupp.single s 1) = Φ (Finsupp.single s 1) u := hsym.eq _ _
      rw [horth s u, horth s v]
      simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smul, LinearMap.smul_apply,
        smul_eq_mul, hss, hus]
      field_simp [hgs]; ring
    obtain ⟨s₀⟩ := hconn.nonempty
    refine ⟨Φ, hinv, fun h0 ↦ ?_⟩
    have h1 : Φ (Finsupp.single s₀ 1) (Finsupp.single s₀ 1) = (g s₀ : ℂ) :=
      mkFiniteBilinForm_single_self c g s₀
    rw [h0] at h1; exact Units.ne_zero (g s₀) h1.symm

private lemma forall_norm_eq_one_of_nonzero_isInvariantSesqForm (cs : CoxeterSystem M W)
    (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    {H : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ}
    (hH : Representation.IsInvariantSesqForm (ggrRep cs c) H) (hH0 : H ≠ 0) :
    ∀ u : Multiplicative c.assocGraph.FirstHomology, ‖(c.assocChar u : ℂ)‖ = 1 := by
  let wAbs : c.assocGraph.OneCocycle ℝˣ :=
    ⟨fun d ↦ normSqUnitsHom (c.assocOneCocycle d),
      fun d ↦ by rw [c.assocOneCocycle.map_symm, map_inv]⟩
  have hwAbs_iff : (∀ u : Multiplicative c.assocGraph.FirstHomology, ‖(c.assocChar u : ℂ)‖ = 1) ↔
      wAbs.toHomologyChar = 1 := by
    have hchar : ∀ u, wAbs.toHomologyChar u = normSqUnitsHom (c.assocChar u) :=
      cocycle_normSq_map c.assocOneCocycle
    rw [MonoidHom.ext_iff]
    refine forall_congr' fun u ↦ ?_
    rw [hchar u, MonoidHom.one_apply, units_norm_eq_one_iff, ← Units.val_inj, coe_normSqUnitsHom,
      Units.val_one]
  rw [hwAbs_iff, SimpleGraph.OneCocycle.toHomologyChar_eq_one_iff]
  have hdiag := diag_ne_zero_of_nonzero_sesq cs c hconn hH hH0
  obtain ⟨s₀⟩ := hconn.nonempty
  have hs₀_ne := hdiag s₀
  let c₀ : ℂˣ := Units.mk0 (H (Finsupp.single s₀ 1) (Finsupp.single s₀ 1)) hs₀_ne
  have hall_nz : ∀ s : B, ∃ rpos : ℝ, rpos > 0 ∧
      (H (Finsupp.single s 1) (Finsupp.single s 1)) / (c₀ : ℂ) = (rpos : ℂ) := by
    intro s; obtain ⟨p⟩ := hconn s₀ s
    have hwalk := walk_diag_sesq_eq cs c hH p
    have hc0 : (H (Finsupp.single s₀ 1) (Finsupp.single s₀ 1)) = (c₀ : ℂ) := rfl
    rw [hc0] at hwalk
    have hpos : 0 < Complex.normSq ((c.assocOneCocycle.walkProd p : ℂˣ) : ℂ)⁻¹ :=
      Complex.normSq_pos.mpr (inv_ne_zero (Units.ne_zero _))
    refine ⟨_, hpos, ?_⟩
    rw [hwalk, mul_div_cancel_right₀ _ (Units.ne_zero c₀)]
  let q : B → ℝˣ := fun s ↦
    (Units.mk0 (hall_nz s).choose (hall_nz s).choose_spec.1.ne')⁻¹
  refine ⟨q, ?_⟩
  ext ⟨⟨r, t⟩, hadj⟩
  have heq := (ggrSesqPairPullback_eq cs c hH hadj).1
  have hcoe_wAbs : (wAbs ⟨(r, t), hadj⟩ : ℝ) = Complex.normSq ((c.a t r : ℂ) * (c.a r t : ℂ)⁻¹) :=
    by simp [wAbs]
  have hnorm_ab : (wAbs ⟨(r, t), hadj⟩ : ℝ) =
      ((SimpleGraph.OneCocycle.coboundary c.assocGraph q ⟨(r, t), hadj⟩ : ℝˣ) : ℝ) := by
    rw [hcoe_wAbs]
    simp only [SimpleGraph.OneCocycle.coboundary_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      q, inv_inv, Units.val_mk0]
    have hr_val := (hall_nz r).choose_spec.2
    have ht_val := (hall_nz t).choose_spec.2
    have hdiv : ((hall_nz t).choose : ℂ) =
        (Complex.normSq ((c.a r t : ℂ) / (c.a t r : ℂ)) : ℂ) * ((hall_nz r).choose : ℂ) := by
      rw [← ht_val, ← hr_val, heq]; ring
    have hdiv_r := congrArg Complex.re hdiv
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
      at hdiv_r
    have har_nsq : Complex.normSq (c.a r t : ℂ) ≠ 0 :=
      (Complex.normSq_pos.mpr (Units.ne_zero _)).ne'
    have hat_nsq : Complex.normSq (c.a t r : ℂ) ≠ 0 :=
      (Complex.normSq_pos.mpr (Units.ne_zero _)).ne'
    have hnsq_div : Complex.normSq ((c.a r t : ℂ) / (c.a t r : ℂ)) =
        Complex.normSq (c.a r t : ℂ) / Complex.normSq (c.a t r : ℂ) := Complex.normSq_div _ _
    rw [Complex.normSq_mul, Complex.normSq_inv]
    rw [hnsq_div] at hdiv_r
    have hct := (hall_nz t).choose_spec.1.ne'
    rw [← div_eq_mul_inv, inv_mul_eq_div, div_eq_div_iff har_nsq hct]
    rw [div_mul_eq_mul_div, eq_div_iff hat_nsq] at hdiv_r
    linear_combination hdiv_r
  exact hnorm_ab

/-- **Theorem 4.14(2) (Hermitian existence)**: When `c.assocGraph` is connected, `ggrRep cs c`
admits a nonzero `W`-invariant Hermitian sesquilinear form if and only if
`‖(c.assocChar u : ℂ)‖ = 1` for all `u`. -/
theorem exists_nonzero_hermitian_isInvariantSesqForm_ggrRep_iff (cs : CoxeterSystem M W)
    (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected) :
    (∃ H : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ,
      Representation.IsInvariantSesqForm (ggrRep cs c) H ∧ H.IsSymm ∧ H ≠ 0) ↔
      ∀ u : Multiplicative c.assocGraph.FirstHomology, ‖(c.assocChar u : ℂ)‖ = 1 := by
  let wAbs : c.assocGraph.OneCocycle ℝˣ :=
    ⟨fun d ↦ normSqUnitsHom (c.assocOneCocycle d),
      fun d ↦ by rw [c.assocOneCocycle.map_symm, map_inv]⟩
  have hwAbs_iff : (∀ u : Multiplicative c.assocGraph.FirstHomology, ‖(c.assocChar u : ℂ)‖ = 1) ↔
      wAbs.toHomologyChar = 1 := by
    have hchar : ∀ u, wAbs.toHomologyChar u = normSqUnitsHom (c.assocChar u) :=
      cocycle_normSq_map c.assocOneCocycle
    rw [MonoidHom.ext_iff]
    refine forall_congr' fun u ↦ ?_
    rw [hchar u, MonoidHom.one_apply, units_norm_eq_one_iff, ← Units.val_inj, coe_normSqUnitsHom,
      Units.val_one]
  rw [hwAbs_iff, SimpleGraph.OneCocycle.toHomologyChar_eq_one_iff]
  constructor
  · rintro ⟨_, hH, _, hH0⟩
    rw [← SimpleGraph.OneCocycle.toHomologyChar_eq_one_iff, ← hwAbs_iff]
    exact forall_norm_eq_one_of_nonzero_isInvariantSesqForm cs c hconn hH hH0
  · rintro ⟨q, hq⟩
    let gℝ : B → ℝ := fun s ↦ |((q s : ℝ)⁻¹)|
    have hgℝ_pos : ∀ s : B, 0 < gℝ s := fun s ↦ abs_pos.mpr (inv_ne_zero (Units.ne_zero (q s)))
    have hgℝ_adj : ∀ {r t : B} (hadj : c.assocGraph.Adj r t),
        gℝ t = Complex.normSq ((c.a r t : ℂ) / (c.a t r : ℂ)) * gℝ r := fun {r t} hadj ↦ by
      have hd := congrArg Units.val (congrFun (congrArg SimpleGraph.OneCocycle.toFun hq)
        ⟨(r, t), hadj⟩)
      simp only [wAbs, FiniteGGRCoeff.assocOneCocycle_apply,
        Units.val_mul, Units.val_inv_eq_inv_val, SimpleGraph.OneCocycle.coboundary_apply] at hd
      rw [coe_normSqUnitsHom] at hd; push_cast at hd
      have hpos : 0 < Complex.normSq ((c.a t r : ℂ) * ((c.a r t : ℂ))⁻¹) :=
        Complex.normSq_pos.mpr (mul_ne_zero (Units.ne_zero _) (inv_ne_zero (Units.ne_zero _)))
      have hnorm_eq : Complex.normSq ((c.a r t : ℂ) / (c.a t r : ℂ)) =
          (Complex.normSq ((c.a t r : ℂ) * (c.a r t : ℂ)⁻¹))⁻¹ := by
        rw [div_eq_mul_inv, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_mul,
          Complex.normSq_inv, mul_inv, inv_inv, mul_comm]
      have hqt : (q t : ℝ)⁻¹ =
          (Complex.normSq ((c.a t r : ℂ) * (c.a r t : ℂ)⁻¹))⁻¹ * (q r : ℝ)⁻¹ := by
        have hqr0 : (q r : ℝ) ≠ 0 := Units.ne_zero _
        have hqt0 : (q t : ℝ) ≠ 0 := Units.ne_zero _
        have hne := hpos.ne'
        field_simp at hd ⊢; linarith
      dsimp only [gℝ]
      rw [hqt, abs_mul, abs_of_pos (inv_pos.mpr hpos), hnorm_eq]
    let g : B → ℂ := fun s ↦ (gℝ s : ℂ)
    let H := mkFiniteSesqForm c g
    have hsym : H.IsSymm := by
      refine ⟨fun x y ↦ ?_⟩
      change starRingEnd ℂ (H x y) = H y x
      suffices hbase : ∀ r t : B,
          starRingEnd ℂ (H (Finsupp.single r 1) (Finsupp.single t 1)) =
            H (Finsupp.single t 1) (Finsupp.single r 1) by
        have hx : x ∈ (⊤ : Submodule ℂ (B →₀ ℂ)) := trivial
        have hy : y ∈ (⊤ : Submodule ℂ (B →₀ ℂ)) := trivial
        rw [← Finsupp.supported_univ, Finsupp.supported_eq_span_single] at hx hy
        simp only [Set.image_univ] at hx hy
        refine Submodule.span_induction (p := fun u _ ↦ starRingEnd ℂ (H u y) = H y u) (by
            rintro _ ⟨r, rfl⟩
            exact Submodule.span_induction
              (p := fun v _ ↦ starRingEnd ℂ (H (Finsupp.single r 1) v) =
                H v (Finsupp.single r 1))
              (by rintro _ ⟨t, rfl⟩; exact hbase r t) (by simp)
              (fun _ _ _ _ ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
              (fun a _ _ ha ↦ by
                simp only [smul_eq_mul, map_mul, map_smulₛₗ, RingHom.id_apply, ha]
                rfl) hy)
          (by simp) (fun _ _ _ _ ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
          (fun a _ _ ha ↦ by
            simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul,
              Complex.conj_conj, RingHom.id_apply, ha]) hx
      intro r t; by_cases hrt : r = t
      · subst hrt; simp [H, mkFiniteSesqForm_single_self, g]
      · rw [mkFiniteSesqForm_single_of_ne c g hrt, mkFiniteSesqForm_single_of_ne c g (Ne.symm hrt)]
        simp only [map_mul, map_neg, map_div₀, Complex.conj_ofReal, g]
        rw [c.k_symm t r, M.symmetric t r]
        by_cases hadj : c.assocGraph.Adj r t
        · have hgt : (gℝ t : ℂ) =
              (Complex.normSq ((c.a r t : ℂ) / (c.a t r : ℂ)) : ℂ) * (gℝ r : ℂ) := by
            exact_mod_cast hgℝ_adj hadj
          rw [hgt, Complex.normSq_div, Complex.ofReal_div]
          have hnorm_r : (Complex.normSq (c.a r t : ℂ) : ℂ) =
              (c.a r t : ℂ) * starRingEnd ℂ (c.a r t : ℂ) := by rw [Complex.mul_conj]
          have hnorm_t : (Complex.normSq (c.a t r : ℂ) : ℂ) =
              (c.a t r : ℂ) * starRingEnd ℂ (c.a t r : ℂ) := by rw [Complex.mul_conj]
          rw [hnorm_r, hnorm_t]
          have h1 : (c.a r t : ℂ) ≠ 0 := Units.ne_zero _
          have h2 : (c.a t r : ℂ) ≠ 0 := Units.ne_zero _
          have h3 : starRingEnd ℂ (c.a r t : ℂ) ≠ 0 := (map_ne_zero _).mpr h1
          have h4 : starRingEnd ℂ (c.a t r : ℂ) ≠ 0 := (map_ne_zero _).mpr h2
          field_simp
        · rw [finiteGGRAngle_cos_eq_zero_of_not_adj c.toFiniteGGRAngle hrt hadj]; ring
    have horth : ∀ s : B, ∀ v : B →₀ ℂ,
        ggrRep cs c (cs.simple s) v =
          v - (2 * H (Finsupp.single s 1) v / g s) • Finsupp.single s 1 := by
      intro s
      have hlin : ggrRep cs c (cs.simple s) =
          LinearMap.id - ((2 / g s) • H (Finsupp.single s 1)).smulRight
            (Finsupp.single s 1) := by
        refine Finsupp.basisSingleOne.ext fun t ↦ ?_
        simp only [Finsupp.coe_basisSingleOne, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
        have hgs : g s ≠ 0 := Complex.ofReal_ne_zero.mpr (hgℝ_pos s).ne'
        by_cases hst : s = t
        · subst hst
          rw [ggrRep_simple_single_self,
            show H (Finsupp.single s 1) (Finsupp.single s 1) = g s from
              mkFiniteSesqForm_single_self c g s, div_mul_cancel₀ 2 hgs, two_smul]; abel
        · rw [ggrRep_simple_single_of_ne cs c hst,
            show H (Finsupp.single s 1) (Finsupp.single t 1) = _ from
              mkFiniteSesqForm_single_of_ne c g hst]
          have hsc : -(2 / g s *
              (-(((c.a s t : ℂ) / (c.a t s : ℂ)) *
                (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ)) * g s)) =
              2 * ((c.a s t : ℂ) / (c.a t s : ℂ)) *
                (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ) := by
            field_simp [hgs]
          rw [sub_eq_add_neg, ← neg_smul, hsc]
      intro v; simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        LinearMap.congr_fun hlin v
    have hinv : Representation.IsInvariantSesqForm (ggrRep cs c) H := by
      rw [Representation.isInvariantSesqForm_iff]; intro w
      refine cs.simple_induction
        (p := fun y ↦ ∀ u v : B →₀ ℂ, H (ggrRep cs c y u) (ggrRep cs c y v) = H u v) w
        (fun s u v ↦ ?_) (by simp)
        (fun w₁ w₂ h₁ h₂ u v ↦ by
          rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
            h₁ _ _, h₂ u v])
      have hgs : g s ≠ 0 := Complex.ofReal_ne_zero.mpr (hgℝ_pos s).ne'
      have hss : H (Finsupp.single s 1) (Finsupp.single s 1) = g s :=
        mkFiniteSesqForm_single_self c g s
      have hus : H u (Finsupp.single s 1) = starRingEnd ℂ (H (Finsupp.single s 1) u) :=
        (hsym.eq _ _).symm
      have hconj_gs : starRingEnd ℂ (g s) = g s := Complex.conj_ofReal _
      rw [horth s u, horth s v]
      simp only [map_sub, map_smulₛₗ, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hss, hus, map_div₀, map_mul, map_ofNat, hconj_gs,
        RingHom.id_apply]
      field_simp [hgs]; ring
    obtain ⟨s₀⟩ := hconn.nonempty
    refine ⟨H, hinv, hsym, fun h0 ↦ ?_⟩
    have h1 : H (Finsupp.single s₀ 1) (Finsupp.single s₀ 1) = g s₀ :=
      mkFiniteSesqForm_single_self c g s₀
    rw [h0] at h1
    exact Complex.ofReal_ne_zero.mpr (hgℝ_pos s₀).ne' h1.symm

/-- **Theorem 4.14(2)**: When `c.assocGraph` is connected, `ggrRep cs c` admits a nonzero
`W`-invariant sesquilinear form if and only if `‖(c.assocChar u : ℂ)‖ = 1` for all `u`. -/
theorem exists_nonzero_isInvariantSesqForm_ggrRep_iff (cs : CoxeterSystem M W)
    (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected) :
    (∃ H : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ,
      Representation.IsInvariantSesqForm (ggrRep cs c) H ∧ H ≠ 0) ↔
      ∀ u : Multiplicative c.assocGraph.FirstHomology, ‖(c.assocChar u : ℂ)‖ = 1 := by
  refine ⟨fun ⟨_, hH, hH0⟩ ↦
      forall_norm_eq_one_of_nonzero_isInvariantSesqForm cs c hconn hH hH0, fun h ↦ ?_⟩
  obtain ⟨H, hH, _, hH0⟩ :=
    (exists_nonzero_hermitian_isInvariantSesqForm_ggrRep_iff cs c hconn).mpr h
  exact ⟨H, hH, hH0⟩

end Theorem413AndCorollary414

/-! ### Remark 4.16: Componentwise Invariant Forms and Disconnected Finiteness Counterexample -/

section Remark415

variable {B W : Type*} {M : CoxeterMatrix B}

/-- **Remark 4.16(1) (bilinear)**: Componentwise existence of a nonzero invariant bilinear form on
`compSubrepresentation cs c i` for the parabolic subgroup generated by `i.supp` (`W_i`). -/
theorem compSubrep_isInvariantForm_parabolic [Group W] (cs : CoxeterSystem M W)
    (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    (∃ Φ : LinearMap.BilinForm ℂ (compSubrepresentation cs c i).toSubmodule,
      TauCeti.Representation.IsInvariantForm
        ((compSubrepresentation cs c i).toRepresentation.comp (parabolicInclusionHom cs i.supp))
        Φ ∧ Φ ≠ 0) ↔
      ∀ u : Multiplicative (c.restrict i.supp).assocGraph.FirstHomology,
        (c.restrict i.supp).assocChar u = 1 ∨ (c.restrict i.supp).assocChar u = -1 := by
  let csi := (M.restrict i.supp).toCoxeterSystem
  have hconn : (c.restrict i.supp).assocGraph.Connected := c.connected_restrict_assocGraph i
  let e := compSubrepParabolicHomEquiv cs c i
  rw [← exists_nonzero_isInvariantForm_ggrRep_iff csi (c.restrict i.supp) hconn]
  constructor
  · rintro ⟨Φ, hΦ, hΦ0⟩
    refine ⟨Φ.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap, ?_, fun h0 ↦ hΦ0 ?_⟩
    · rw [TauCeti.Representation.isInvariantForm_iff]; intro g x y
      have hgx : e.symm (ggrRep csi (c.restrict i.supp) g x) =
          ((compSubrepresentation cs c i).toRepresentation.comp (parabolicInclusionHom cs i.supp))
            g (e.symm x) := by
        simpa using LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) x
      have hgy : e.symm (ggrRep csi (c.restrict i.supp) g y) =
          ((compSubrepresentation cs c i).toRepresentation.comp (parabolicInclusionHom cs i.supp))
            g (e.symm y) := by
        simpa using LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) y
      change Φ (e.symm (ggrRep csi (c.restrict i.supp) g x))
          (e.symm (ggrRep csi (c.restrict i.supp) g y)) = Φ (e.symm x) (e.symm y)
      rw [hgx, hgy, hΦ.apply]
    · refine LinearMap.ext₂ fun x y ↦ ?_
      simpa using DFunLike.congr_fun (DFunLike.congr_fun h0 (e x)) (e y)
  · rintro ⟨Ψ, hΨ, hΨ0⟩
    refine ⟨Ψ.compl₁₂ e.toLinearMap e.toLinearMap, ?_, fun h0 ↦ hΨ0 ?_⟩
    · rw [TauCeti.Representation.isInvariantForm_iff]; intro g x y
      have hgx : e (((compSubrepresentation cs c i).toRepresentation.comp
          (parabolicInclusionHom cs i.supp)) g x) = ggrRep csi (c.restrict i.supp) g (e x) := by
        simpa using LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
      have hgy : e (((compSubrepresentation cs c i).toRepresentation.comp
          (parabolicInclusionHom cs i.supp)) g y) = ggrRep csi (c.restrict i.supp) g (e y) := by
        simpa using LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) y
      change Ψ (e (((compSubrepresentation cs c i).toRepresentation.comp
          (parabolicInclusionHom cs i.supp)) g x))
        (e (((compSubrepresentation cs c i).toRepresentation.comp
          (parabolicInclusionHom cs i.supp)) g y)) = Ψ (e x) (e y)
      rw [hgx, hgy, hΨ.apply]
    · refine LinearMap.ext₂ fun x y ↦ ?_
      simpa using DFunLike.congr_fun (DFunLike.congr_fun h0 (e.symm x)) (e.symm y)

/-- **Remark 4.16(1) (sesquilinear)**: Componentwise existence of a nonzero invariant sesquilinear
form on `compSubrepresentation cs c i` for `W_i`. -/
theorem compSubrep_isInvariantSesqForm_parabolic [Group W] (cs : CoxeterSystem M W)
    (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    (∃ H : (compSubrepresentation cs c i).toSubmodule →ₗ⋆[ℂ]
        (compSubrepresentation cs c i).toSubmodule →ₗ[ℂ] ℂ,
      Representation.IsInvariantSesqForm
        ((compSubrepresentation cs c i).toRepresentation.comp (parabolicInclusionHom cs i.supp))
        H ∧ H ≠ 0) ↔
      ∀ u : Multiplicative (c.restrict i.supp).assocGraph.FirstHomology,
        ‖((c.restrict i.supp).assocChar u : ℂ)‖ = 1 := by
  let csi := (M.restrict i.supp).toCoxeterSystem
  have hconn : (c.restrict i.supp).assocGraph.Connected := c.connected_restrict_assocGraph i
  let e := compSubrepParabolicHomEquiv cs c i
  rw [← exists_nonzero_isInvariantSesqForm_ggrRep_iff csi (c.restrict i.supp) hconn]
  constructor
  · rintro ⟨H, hH, hH0⟩
    refine ⟨(H.comp e.symm.toLinearMap).compl₂ e.symm.toLinearMap, ?_, fun h0 ↦ hH0 ?_⟩
    · rw [Representation.isInvariantSesqForm_iff]; intro g x y
      have hgx : e.symm (ggrRep csi (c.restrict i.supp) g x) =
          ((compSubrepresentation cs c i).toRepresentation.comp (parabolicInclusionHom cs i.supp))
            g (e.symm x) := by
        simpa using LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) x
      have hgy : e.symm (ggrRep csi (c.restrict i.supp) g y) =
          ((compSubrepresentation cs c i).toRepresentation.comp (parabolicInclusionHom cs i.supp))
            g (e.symm y) := by
        simpa using LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) y
      change H (e.symm (ggrRep csi (c.restrict i.supp) g x))
          (e.symm (ggrRep csi (c.restrict i.supp) g y)) = H (e.symm x) (e.symm y)
      rw [hgx, hgy, hH.apply]
    · refine LinearMap.ext₂ fun x y ↦ ?_
      simpa using DFunLike.congr_fun (DFunLike.congr_fun h0 (e x)) (e y)
  · rintro ⟨K, hK, hK0⟩
    refine ⟨(K.comp e.toLinearMap).compl₂ e.toLinearMap, ?_, fun h0 ↦ hK0 ?_⟩
    · rw [Representation.isInvariantSesqForm_iff]; intro g x y
      have hgx : e (((compSubrepresentation cs c i).toRepresentation.comp
          (parabolicInclusionHom cs i.supp)) g x) = ggrRep csi (c.restrict i.supp) g (e x) := by
        simpa using LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
      have hgy : e (((compSubrepresentation cs c i).toRepresentation.comp
          (parabolicInclusionHom cs i.supp)) g y) = ggrRep csi (c.restrict i.supp) g (e y) := by
        simpa using LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) y
      change K (e (((compSubrepresentation cs c i).toRepresentation.comp
          (parabolicInclusionHom cs i.supp)) g x))
        (e (((compSubrepresentation cs c i).toRepresentation.comp
          (parabolicInclusionHom cs i.supp)) g y)) = K (e x) (e y)
      rw [hgx, hgy, hK.apply]
    · refine LinearMap.ext₂ fun x y ↦ ?_
      simpa using DFunLike.congr_fun (DFunLike.congr_fun h0 (e.symm x)) (e.symm y)

/-! #### Remark 4.16(2) Counterexample (`Ã₂ ⊔ A₁`) and Repaired Finiteness -/

/-- Four-vertex Coxeter matrix of type `Ã₂ ⊔ A₁` on `Fin 4`: `{0, 1, 2}` carries `Ã₂`
(entries `3`), vertex `3` is isolated from `{0, 1, 2}` (entries `2`). -/
@[expose]
def remark415CounterexampleCoxeterMatrix : CoxeterMatrix (Fin 4) where
  M := !![1, 3, 3, 2; 3, 1, 3, 2; 3, 3, 1, 2; 2, 2, 2, 1]
  isSymm := by decide
  diagonal i := by fin_cases i <;> decide
  off_diagonal i j hij := by fin_cases i <;> fin_cases j <;> simp_all

theorem remark415CounterexampleCoxeterMatrix_ne_zero (i j : Fin 4) :
    remark415CounterexampleCoxeterMatrix i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- One-parameter family `x : ℂˣ` of generalized geometric representations of `Ã₂ ⊔ A₁`, with
`a 0 2 = x` and all other off-diagonal parameters equal to `1`. -/
noncomputable def remark415CounterexampleCoeff (x : ℂˣ) :
    FiniteGGRCoeff remark415CounterexampleCoxeterMatrix where
  toFiniteGGRAngle := oneAngle remark415CounterexampleCoxeterMatrix
    remark415CounterexampleCoxeterMatrix_ne_zero
  a r t := if r = 0 ∧ t = 2 then x else 1
  a_diag r := by fin_cases r <;> simp

@[simp]
private lemma remark415CounterexampleCoeff_a (x : ℂˣ) (r t : Fin 4) :
    (remark415CounterexampleCoeff x).a r t = if r = 0 ∧ t = 2 then x else 1 := rfl

private lemma remark415CounterexampleCoeff_k (x : ℂˣ) (r t : Fin 4) :
    (remark415CounterexampleCoeff x).k r t = if r = t then 0 else 1 := by
  by_cases hrt : r = t
  · subst hrt; simp
  · rw [show (remark415CounterexampleCoeff x).k r t = (oneAngle
      remark415CounterexampleCoxeterMatrix remark415CounterexampleCoxeterMatrix_ne_zero).k r t
      from rfl, oneAngle_k_of_ne _ hrt, ite_eq_right_iff.mpr fun h ↦ absurd h hrt]

private def remark415TriangleWalk :
    (oneAngle remark415CounterexampleCoxeterMatrix
      remark415CounterexampleCoxeterMatrix_ne_zero).assocGraph.Walk 0 0 :=
  have hadj02 :
      (oneAngle remark415CounterexampleCoxeterMatrix
        remark415CounterexampleCoxeterMatrix_ne_zero).assocGraph.Adj 0 2 := by
    rw [oneAngle_assocGraph, CoxeterMatrix.graph_adj]; decide
  have hadj21 :
      (oneAngle remark415CounterexampleCoxeterMatrix
        remark415CounterexampleCoxeterMatrix_ne_zero).assocGraph.Adj 2 1 := by
    rw [oneAngle_assocGraph, CoxeterMatrix.graph_adj]; decide
  have hadj10 :
      (oneAngle remark415CounterexampleCoxeterMatrix
        remark415CounterexampleCoxeterMatrix_ne_zero).assocGraph.Adj 1 0 := by
    rw [oneAngle_assocGraph, CoxeterMatrix.graph_adj]; decide
  SimpleGraph.Walk.cons hadj02 (SimpleGraph.Walk.cons hadj21
    (SimpleGraph.Walk.cons hadj10 SimpleGraph.Walk.nil))

/-- Every representation in the family `remark415CounterexampleCoeff x` admits a nonzero symmetric
`W`-invariant bilinear form `Φ(u, v) = u 3 * v 3`, and distinct `x : ℂˣ` give non-isomorphic
representations. -/
theorem infinite_ggrIsoClass_admitting_nonzero_isInvariantForm
    {W : Type*} [Group W] (cs : CoxeterSystem remark415CounterexampleCoxeterMatrix W) :
    {q : GGRIsoClass cs | ∃ (c : FiniteGGRCoeff remark415CounterexampleCoxeterMatrix),
      q = ggrRepIsoClass cs c ∧
        ∃ Φ : LinearMap.BilinForm ℂ (Fin 4 →₀ ℂ),
          TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ ∧ Φ.IsSymm ∧ Φ ≠ 0}.Infinite := by
  let Φ₀ : LinearMap.BilinForm ℂ (Fin 4 →₀ ℂ) :=
    LinearMap.mk₂ ℂ (fun u v ↦ u 3 * v 3)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
  have hΦ₀_sym : Φ₀.IsSymm := ⟨fun u v ↦ mul_comm (u 3) (v 3)⟩
  have hΦ₀_ne : Φ₀ ≠ 0 := fun h0 ↦ by
    have h1 : Φ₀ (Finsupp.single 3 1) (Finsupp.single 3 1) = 1 := by simp [Φ₀]
    rw [h0] at h1; norm_num at h1
  have hΦ₀_inv : ∀ x : ℂˣ,
      TauCeti.Representation.IsInvariantForm (ggrRep cs (remark415CounterexampleCoeff x)) Φ₀ :=
    fun x ↦ by
      rw [TauCeti.Representation.isInvariantForm_iff]; intro w
      refine cs.simple_induction
        (p := fun y ↦ ∀ u v, Φ₀ (ggrRep cs (remark415CounterexampleCoeff x) y u)
          (ggrRep cs (remark415CounterexampleCoeff x) y v) = Φ₀ u v) w
        (fun s u v ↦ ?_) (by simp)
        (fun w₁ w₂ h₁ h₂ u v ↦ by
          rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
            h₁ _ _, h₂ u v])
      have hcoord3 : ∀ z : Fin 4 →₀ ℂ,
          ggrRep cs (remark415CounterexampleCoeff x) (cs.simple s) z 3 =
            if s = 3 then -z 3 else z 3 := by
        intro z
        have hz : z = ∑ i : Fin 4, z i • Finsupp.single i (1 : ℂ) := by ext j; simp
        rw [hz, map_sum]
        have hsum_apply : ∀ (t : Finset (Fin 4)) (f : Fin 4 → (Fin 4 →₀ ℂ)),
            (∑ i ∈ t, f i) 3 = ∑ i ∈ t, (f i) 3 := fun t f ↦ by
          induction t using Finset.induction_on with
          | empty => simp
          | insert a s ha _ => simp [Finset.sum_insert ha]
        rw [hsum_apply]
        simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        have hm30 : remark415CounterexampleCoxeterMatrix 3 0 = 2 := by decide
        have hm31 : remark415CounterexampleCoxeterMatrix 3 1 = 2 := by decide
        have hm32 : remark415CounterexampleCoxeterMatrix 3 2 = 2 := by decide
        fin_cases s <;> simp [Fin.sum_univ_four, remark415CounterexampleCoeff_k, hm30, hm31, hm32,
          Real.cos_pi_div_two]
      change _ * _ = u 3 * v 3
      rw [hcoord3 u, hcoord3 v]; split_ifs <;> ring
  have hinj :
      Function.Injective fun n : ℕ ↦
        ggrRepIsoClass cs (remark415CounterexampleCoeff (Units.mk0 ((n : ℂ) + 1)
          (by exact_mod_cast Nat.succ_ne_zero n))) := by
    intro n₁ n₂ h
    have hcl := congrArg (ggrClassificationEquiv cs remark415CounterexampleCoxeterMatrix_ne_zero) h
    rw [ggrClassificationEquiv_ggrRepIsoClass, ggrClassificationEquiv_ggrRepIsoClass] at hcl
    have hχ : (remark415CounterexampleCoeff (Units.mk0 ((n₁ : ℂ) + 1)
        (by exact_mod_cast Nat.succ_ne_zero n₁))).assocChar =
        (remark415CounterexampleCoeff (Units.mk0 ((n₂ : ℂ) + 1)
          (by exact_mod_cast Nat.succ_ne_zero n₂))).assocChar :=
      eq_of_heq (Sigma.ext_iff.mp hcl).2
    have hwalk : ∀ x : ℂˣ,
        (remark415CounterexampleCoeff x).assocChar
          (Multiplicative.ofAdd remark415TriangleWalk.toFirstHomology) = x⁻¹ := fun x ↦
      (SimpleGraph.OneCocycle.toHomologyChar_ofAdd_toFirstHomology
        (w := (remark415CounterexampleCoeff x).assocOneCocycle) remark415TriangleWalk).trans (by
        change ((remark415CounterexampleCoeff x).a 2 0 *
            ((remark415CounterexampleCoeff x).a 0 2)⁻¹) *
          (((remark415CounterexampleCoeff x).a 1 2 *
            ((remark415CounterexampleCoeff x).a 2 1)⁻¹) *
          (((remark415CounterexampleCoeff x).a 0 1 *
            ((remark415CounterexampleCoeff x).a 1 0)⁻¹) * 1)) = x⁻¹
        simp)
    have heval := congrArg
      (fun χ ↦ χ (Multiplicative.ofAdd remark415TriangleWalk.toFirstHomology)) hχ
    have hwalk1 := hwalk (Units.mk0 ((n₁ : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero n₁))
    have hwalk2 := hwalk (Units.mk0 ((n₂ : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero n₂))
    have heq : Units.mk0 ((n₁ : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero n₁) =
        Units.mk0 ((n₂ : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero n₂) :=
      inv_injective (hwalk1.symm.trans (heval.trans hwalk2))
    have hn : (n₁ : ℂ) = (n₂ : ℂ) := by
      have hval := congrArg Units.val heq
      simp only [Units.val_mk0] at hval; linear_combination hval
    exact Nat.cast_injective hn
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨remark415CounterexampleCoeff (Units.mk0 ((n : ℂ) + 1)
    (by exact_mod_cast Nat.succ_ne_zero n)), rfl, Φ₀, hΦ₀_inv _, hΦ₀_sym, hΦ₀_ne⟩

private theorem finite_ggrIsoClass_aux {B W : Type*} [Group W] [Finite B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hm : ∀ r t, M r t ≠ 0)
    (P : FiniteGGRCoeff M → Prop)
    (hP : ∀ c : FiniteGGRCoeff M, P c →
      ∀ u : Multiplicative c.assocGraph.FirstHomology, c.assocChar u = 1 ∨ c.assocChar u = -1) :
    {q : GGRIsoClass cs | ∃ c : FiniteGGRCoeff M, q = ggrRepIsoClass cs c ∧ P c}.Finite := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have hfin_ang : Finite (FiniteGGRAngle M) := by
    let f : FiniteGGRAngle M → (r : B) → (t : B) → Fin (M r t + 1) :=
      fun ang r t ↦ ⟨ang.k r t, by
        by_cases hrt : r = t
        · subst hrt; simp
        · have := ang.two_mul_le hrt; omega⟩
    have hf_inj : Function.Injective f := fun a₁ a₂ h ↦
      FiniteGGRAngle.ext_iff'.mpr fun r t ↦ congrArg Fin.val (congrFun (congrFun h r) t)
    exact Finite.of_injective f hf_inj
  have hfin_hom : ∀ ang : FiniteGGRAngle M,
      Finite {χ : Multiplicative ang.assocGraph.FirstHomology →* ℂˣ //
        ∀ u, χ u = 1 ∨ χ u = -1} := fun ang ↦ by
    obtain ⟨O, hO⟩ := ang.assocGraph.exists_isOrientation
    obtain ⟨T, hTG, hT, hreach⟩ := ang.assocGraph.exists_spanningForest_subgraph
    let b := SimpleGraph.spanningForestBasis hO hTG hT hreach
    let Chord := {d : O // ¬ T.Adj d.1.fst d.1.snd}
    have : Finite ang.assocGraph.Dart :=
      Finite.of_injective (fun d ↦ d.toProd) fun a b h ↦ by
        cases a; cases b; cases h; rfl
    have : Finite O := Subtype.finite
    have : Finite Chord := Subtype.finite
    let g : {χ : Multiplicative ang.assocGraph.FirstHomology →* ℂˣ // ∀ u, χ u = 1 ∨ χ u = -1} →
        (Chord → Bool) := fun ⟨χ, _⟩ d ↦ decide (χ (Multiplicative.ofAdd (b d)) = 1)
    have hg_inj : Function.Injective g := by
      rintro ⟨χ₁, h₁⟩ ⟨χ₂, h₂⟩ heq
      apply Subtype.ext
      apply MonoidHom.ext; intro z
      obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective z
      have hbasis : ∀ d : Chord,
          χ₁ (Multiplicative.ofAdd (b d)) = χ₂ (Multiplicative.ofAdd (b d)) := fun d ↦ by
        have hd := congrFun heq d
        dsimp only [g] at hd
        rcases h₁ (Multiplicative.ofAdd (b d)) with h1 | h1 <;>
          rcases h₂ (Multiplicative.ofAdd (b d)) with h2 | h2
        · rw [h1, h2]
        · have : (-1 : ℂˣ) = 1 := by
            have hd' : decide (χ₂ (Multiplicative.ofAdd (b d)) = 1) = true := by
              simpa [h1] using hd.symm
            rw [← h2]; exact decide_eq_true_eq.mp hd'
          exfalso; have := congrArg Units.val this; norm_num at this
        · have : (-1 : ℂˣ) = 1 := by
            have hd' : decide (χ₁ (Multiplicative.ofAdd (b d)) = 1) = true := by
              simpa [h2] using hd
            rw [← h1]; exact decide_eq_true_eq.mp hd'
          exfalso; have := congrArg Units.val this; norm_num at this
        · rw [h1, h2]
      have hz : z ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
      refine Submodule.span_induction
        (p := fun w _ ↦ χ₁ (Multiplicative.ofAdd w) = χ₂ (Multiplicative.ofAdd w))
        (by rintro _ ⟨d, rfl⟩; exact hbasis d) (by simp [ofAdd_zero])
        (fun x y _ _ hx hy ↦ by rw [ofAdd_add, map_mul, map_mul, hx, hy])
        (fun a x _ hx ↦ by
          change χ₁ (Multiplicative.ofAdd (a • x)) = χ₂ (Multiplicative.ofAdd (a • x))
          rw [ofAdd_zsmul, map_zpow, map_zpow, hx]) hz
    exact Finite.of_injective g hg_inj
  let TSet := {q : GGRIsoClass cs | ∃ c : FiniteGGRCoeff M, q = ggrRepIsoClass cs c ∧ P c}
  let ψ : TSet → (ang : FiniteGGRAngle M) ×
      {χ : Multiplicative ang.assocGraph.FirstHomology →* ℂˣ // ∀ u, χ u = 1 ∨ χ u = -1} :=
    fun q ↦
      let c := q.2.choose
      ⟨c.toFiniteGGRAngle, c.assocChar, hP c q.2.choose_spec.2⟩
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ heq
    apply Subtype.ext
    rw [q₁.2.choose_spec.1, q₂.2.choose_spec.1]
    apply (ggrClassificationEquiv cs hm).injective
    rw [ggrClassificationEquiv_ggrRepIsoClass, ggrClassificationEquiv_ggrRepIsoClass]
    have h_pair : ∀ (a₁ a₂ : FiniteGGRAngle M)
        (x₁ : Multiplicative a₁.assocGraph.FirstHomology →* ℂˣ)
        (x₂ : Multiplicative a₂.assocGraph.FirstHomology →* ℂˣ)
        (h₁ : ∀ u, x₁ u = 1 ∨ x₁ u = -1) (h₂ : ∀ u, x₂ u = 1 ∨ x₂ u = -1),
        (⟨a₁, ⟨x₁, h₁⟩⟩ : (ang : FiniteGGRAngle M) ×
          {χ : Multiplicative ang.assocGraph.FirstHomology →* ℂˣ //
            ∀ u, χ u = 1 ∨ χ u = -1}) = ⟨a₂, ⟨x₂, h₂⟩⟩ →
        (⟨a₁, x₁⟩ : (ang : FiniteGGRAngle M) ×
          (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ)) = ⟨a₂, x₂⟩ := by
      rintro a₁ a₂ x₁ x₂ h₁ h₂ hp; cases hp; rfl
    exact h_pair _ _ _ _ _ _ heq
  let : ∀ ang : FiniteGGRAngle M,
      Finite {χ : Multiplicative ang.assocGraph.FirstHomology →* ℂˣ //
        ∀ u, χ u = 1 ∨ χ u = -1} := hfin_hom
  have : Finite TSet := Finite.of_injective ψ hψ_inj
  exact Set.toFinite _

/-- **Remark 4.16(2) (repaired finiteness, connected case)**: For finite `B` with `M r t ≠ 0`,
there are only finitely many isomorphism classes of generalized geometric representations
`ggrRep cs c` with `c.assocGraph.Connected` admitting a nonzero `W`-invariant bilinear form. -/
theorem finite_ggrIsoClass_connected_admitting_nonzero_isInvariantForm
    {B W : Type*} [Group W] [Finite B] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hm : ∀ r t, M r t ≠ 0) :
    {q : GGRIsoClass cs | ∃ c : FiniteGGRCoeff M, q = ggrRepIsoClass cs c ∧
      c.assocGraph.Connected ∧
      ∃ Φ : LinearMap.BilinForm ℂ (B →₀ ℂ),
        TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ ∧ Φ ≠ 0}.Finite :=
  finite_ggrIsoClass_aux cs hm _ fun c ⟨hconn, hΦ⟩ ↦
    (exists_nonzero_isInvariantForm_ggrRep_iff cs c hconn).mp hΦ

private def liftComponentWalk {B : Type*} {M : CoxeterMatrix B} (c : FiniteGGRCoeff M)
    (i : c.assocGraph.ConnectedComponent) :
    ∀ {u v : B} (q : c.assocGraph.Walk u v) (hq : ∀ x ∈ q.support, x ∈ i.supp),
      (c.restrict i.supp).assocGraph.Walk
        ⟨u, hq u q.start_mem_support⟩ ⟨v, hq v q.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | u, _, .cons (v := v) hadj q, hq =>
    .cons
      (show (c.restrict i.supp).assocGraph.Adj
          ⟨u, hq u (SimpleGraph.Walk.start_mem_support _)⟩
          ⟨v, hq v (List.mem_cons_of_mem _ q.start_mem_support)⟩ by
        rw [FiniteGGRCoeff.restrict_assocGraph]; exact hadj)
      (liftComponentWalk c i q fun x hx ↦ hq x (List.mem_cons_of_mem _ hx))

private lemma liftComponentWalk_walkProd {B : Type*} {M : CoxeterMatrix B} (c : FiniteGGRCoeff M)
    (i : c.assocGraph.ConnectedComponent) {u v : B} (q : c.assocGraph.Walk u v)
    (hq : ∀ x ∈ q.support, x ∈ i.supp) :
    (c.restrict i.supp).assocOneCocycle.walkProd (liftComponentWalk c i q hq) =
      c.assocOneCocycle.walkProd q := by
  induction q with
  | nil => rfl
  | cons hadj r ih =>
    simp only [liftComponentWalk, SimpleGraph.OneCocycle.walkProd_cons,
      FiniteGGRCoeff.assocOneCocycle_apply, FiniteGGRCoeff.restrict_a]
    rw [ih]

/-- **Remark 4.16(2) (repaired finiteness, componentwise nonzero case)**: For finite `B` with
`M r t ≠ 0`, there are only finitely many isomorphism classes of `ggrRep cs c` admitting a
`W`-invariant bilinear form whose restriction to every component `compSubrepresentation cs c i` is
nonzero. -/
theorem finite_ggrIsoClass_all_components_nonzero_isInvariantForm
    {B W : Type*} [Group W] [Finite B] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hm : ∀ r t, M r t ≠ 0) :
    {q : GGRIsoClass cs | ∃ c : FiniteGGRCoeff M, q = ggrRepIsoClass cs c ∧
      ∃ Φ : LinearMap.BilinForm ℂ (B →₀ ℂ),
        TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ ∧
        ∀ i : c.assocGraph.ConnectedComponent,
          Φ.restrict (compSubrepresentation cs c i).toSubmodule ≠ 0}.Finite := by
  classical
  refine finite_ggrIsoClass_aux cs hm _ fun c ⟨Φ, hΦ, hall⟩ u ↦ ?_
  have hwalk : ∀ i : c.assocGraph.ConnectedComponent,
      ∀ z : Multiplicative (c.restrict i.supp).assocGraph.FirstHomology,
      (c.restrict i.supp).assocChar z = 1 ∨ (c.restrict i.supp).assocChar z = -1 := by
    intro i z
    refine (compSubrep_isInvariantForm_parabolic cs c i).mp ⟨Φ.restrict _, ?_, hall i⟩ z
    rw [TauCeti.Representation.isInvariantForm_iff]; intro g x y
    exact hΦ.apply (parabolicInclusionHom cs i.supp g) x.1 y.1
  obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective u
  have hcyc : ∀ (r₀ : B) (p : c.assocGraph.Walk r₀ r₀),
      c.assocChar (Multiplicative.ofAdd p.toFirstHomology) = 1 ∨
        c.assocChar (Multiplicative.ofAdd p.toFirstHomology) = -1 := by
    intro r₀ p
    let i := c.assocGraph.connectedComponentMk r₀
    have hp_mem : ∀ v ∈ p.support, v ∈ i.supp := fun v hv ↦ by
      rw [i.mem_supp_iff]; exact SimpleGraph.ConnectedComponent.eq.mpr
        ((SimpleGraph.Walk.reachable (p.takeUntil v hv)).symm)
    let q := liftComponentWalk c i p hp_mem
    have hprod := liftComponentWalk_walkProd c i p hp_mem
    have hch := hwalk i (Multiplicative.ofAdd q.toFirstHomology)
    have h1 : (c.restrict i.supp).assocChar (Multiplicative.ofAdd q.toFirstHomology) =
        c.assocChar (Multiplicative.ofAdd p.toFirstHomology) := by
      have hc1 : (c.restrict i.supp).assocChar =
          (c.restrict i.supp).assocOneCocycle.toHomologyChar := rfl
      have hc2 : c.assocChar = c.assocOneCocycle.toHomologyChar := rfl
      rw [hc1, hc2, SimpleGraph.OneCocycle.toHomologyChar_ofAdd_toFirstHomology,
        SimpleGraph.OneCocycle.toHomologyChar_ofAdd_toFirstHomology]
      exact hprod
    rwa [h1] at hch
  have hsq : c.assocChar (Multiplicative.ofAdd z) ^ 2 = 1 := by
    have hz : z ∈ Submodule.span ℤ
        {w : c.assocGraph.FirstHomology | ∃ (r₀ : B) (p : c.assocGraph.Walk r₀ r₀),
          p.IsCycle ∧ p.toFirstHomology = w} := by
      rw [SimpleGraph.span_isCycle_toFirstHomology]; trivial
    refine Submodule.span_induction
      (p := fun w _ ↦ c.assocChar (Multiplicative.ofAdd w) ^ 2 = 1) (by
        rintro _ ⟨r₀, p, _, rfl⟩
        rcases hcyc r₀ p with h1 | h1 <;> [rw [h1, one_pow]; rw [h1, neg_one_sq]])
      (by simp [ofAdd_zero])
      (fun x y _ _ hx hy ↦ by rw [ofAdd_add, map_mul, mul_pow, hx, hy, one_mul])
      (fun a x _ hx ↦ by
        change c.assocChar (Multiplicative.ofAdd (a • x)) ^ 2 = 1
        rw [ofAdd_zsmul, map_zpow, ← zpow_ofNat _ 2, ← zpow_mul, mul_comm a 2,
          zpow_mul, zpow_ofNat, hx, one_zpow]) hz
  exact (units_sq_eq_one_iff _).mpr hsq

end Remark415

end Papers.arxiv_2306_12846

