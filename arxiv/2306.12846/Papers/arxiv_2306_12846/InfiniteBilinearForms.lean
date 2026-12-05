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

public import Papers.arxiv_2306_12846.InfiniteReducibility
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import PaperLib.Combinatorics.SimpleGraph.IntegralHomology
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Invariant Bilinear Forms (`m_{rt} = ∞` Allowed) and General Bourbaki Criterion

Formalizes Subsection 5.4 of Hongsheng Hu, *"Reflection Representations of Coxeter Groups and
Homology of Coxeter Graphs"* (`arXiv:2306.12846`), permitting `M r t = 0` (`m_{rt} = ∞`), together
with Bourbaki's irreducibility and maximal-subrepresentation criterion for the standard geometric
representation without finiteness restrictions on Coxeter matrix entries:

* **Subsection 5.4**: the three-vertex counterexample (`counterexampleCoxeterMatrix`,
  `counterexampleGenCoeff`, `eq_zero_of_isInvariantForm_counterexampleGenCoeff`) with connected
  associated graph and trivial homology character admitting no nonzero invariant bilinear form,
  and the positive invariant-bilinear-form classification
  (`exists_nonzero_isInvariantForm_genGGRRep_iff`, `isSymm_of_isInvariantForm_genGGRRep`,
  `exists_units_smul_of_isInvariantForm_genGGRRep`, and `genGGRRep_simple_orthogonal_reflection`)
  when no pair has parameter `infRT` or `infTR`.
* **General Bourbaki Proposition**: `genOneCoeff`, `stdGeomRepEquivGenGGRRep`,
  `isIrreducible_stdGeomRep_iff_nondegenerate_of_connected`, and
  `reducible_stdGeomRep_invariants_maximal_of_connected` for arbitrary Coxeter matrices with
  connected Coxeter graph.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

/-! ### Private Trigonometric and Dihedral Form Helpers -/

private lemma cos_pos_of_two_mul_lt_gen {k m : ℕ} (hkm : 2 * k < m) :
    0 < Real.cos ((k : ℝ) * Real.pi / m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine Real.cos_pos_of_mem_Ioo
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) (by positivity), ?_⟩
  rw [div_lt_div_iff₀ hm zero_lt_two]
  have : (2 * k : ℝ) < m := by exact_mod_cast hkm
  nlinarith [Real.pi_pos]

private lemma cos_pi_div_ne_zero_of_ne_two {m : ℕ} (hm2 : m ≠ 2) (hm1 : m ≠ 1) :
    (Real.cos (Real.pi / m) : ℂ) ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hlt : 2 * 1 < m := by omega
    simpa using Complex.ofReal_ne_zero.mpr (cos_pos_of_two_mul_lt_gen hlt).ne'

private lemma canonicalSqrt_four_eq_two : canonicalSqrt (4 : ℂ) = 2 := by
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, canonicalSqrt_of_nonneg (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma isInvariantForm_repOfParam_infRT {m : ℕ} (hm : m = 0)
    {B₀ : LinearMap.BilinForm ℂ (Fin 2 → ℂ)}
    (h : TauCeti.Representation.IsInvariantForm (repOfParam (.infRT hm)) B₀) :
    ∃ μ : ℂ, B₀ = μ • varrhoRTBilinForm := by
  subst hm; exact (isInvariantForm_varrhoRT_iff B₀).mp (by simpa using h)

private lemma isInvariantForm_repOfParam_infZ {m : ℕ} (hm : m = 0) {z : ℂ} (hz : z ≠ 0)
    {B₀ : LinearMap.BilinForm ℂ (Fin 2 → ℂ)}
    (h : TauCeti.Representation.IsInvariantForm (repOfParam (.infZ hm z)) B₀) :
    ∃ μ : ℂ, B₀ = μ • varrhoZBilinForm z := by
  subst hm; exact (isInvariantForm_varrhoZ_iff hz B₀).mp (by simpa using h)

/-! ### Invariant Bilinear Forms: Counterexample and Positive Classification -/

section BilinearForms

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private noncomputable def pairPullbackForm (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)) {r t : B} (hrt : r ≠ t) :
    LinearMap.BilinForm ℂ (Fin 2 → ℂ) :=
  let P := pairSubrepresentation cs (genGGRRep cs c)
    (isReflectionAt_genGGRRep_simple cs c r) (isReflectionAt_genGGRRep_simple cs c t)
  let ψ := repOfParamEquivGenGgrPair cs c hrt
  Φ.compl₁₂ (P.toSubmodule.subtype.comp ψ.toLinearMap) (P.toSubmodule.subtype.comp ψ.toLinearMap)

private lemma pairPullbackForm_apply (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)) {r t : B} (hrt : r ≠ t) (x y : Fin 2 → ℂ) :
    pairPullbackForm cs c Φ hrt x y =
      Φ (repOfParamEquivGenGgrPair cs c hrt x : B →₀ ℂ)
        (repOfParamEquivGenGgrPair cs c hrt y : B →₀ ℂ) := rfl

private lemma isInvariantForm_pairPullbackForm (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ)
    {r t : B} (hrt : r ≠ t) :
    TauCeti.Representation.IsInvariantForm (repOfParam (c.δ hrt))
      (pairPullbackForm cs c Φ hrt) := by
  rw [TauCeti.Representation.isInvariantForm_iff]; intro g x y
  let ψ := repOfParamEquivGenGgrPair cs c hrt
  have hx : (ψ (repOfParam (c.δ hrt) g x) : B →₀ ℂ) =
      genGGRRep cs c (dihedralPairHom cs r t g) (ψ x : B →₀ ℂ) :=
    congrArg Subtype.val (LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) x)
  have hy : (ψ (repOfParam (c.δ hrt) g y) : B →₀ ℂ) =
      genGGRRep cs c (dihedralPairHom cs r t g) (ψ y : B →₀ ℂ) :=
    congrArg Subtype.val (LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) y)
  change Φ (ψ (repOfParam (c.δ hrt) g x) : B →₀ ℂ) (ψ (repOfParam (c.δ hrt) g y) : B →₀ ℂ) =
    Φ (ψ x : B →₀ ℂ) (ψ y : B →₀ ℂ)
  rw [hx, hy, hΦ.apply]

private lemma form_diag_zero_of_infRT (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ)
    {r t : B} (hrt : r ≠ t) {hm : M r t = 0} (hδ : c.δ hrt = .infRT hm) :
    Φ (Finsupp.single r 1) (Finsupp.single r 1) = 0 ∧
      (Φ (Finsupp.single t 1) (Finsupp.single t 1) = 0 →
        Φ (Finsupp.single r 1) (Finsupp.single t 1) = 0 ∧
          Φ (Finsupp.single t 1) (Finsupp.single r 1) = 0) := by
  have hinv := isInvariantForm_pairPullbackForm cs c hΦ hrt
  set B₀ := pairPullbackForm cs c Φ hrt
  rw [hδ] at hinv
  obtain ⟨μ, hμ⟩ := isInvariantForm_repOfParam_infRT hm hinv
  have eval_ij : ∀ (i j : Fin 2) (s₁ s₂ : B) (a₁ a₂ : ℂˣ),
      (repOfParamEquivGenGgrPair cs c hrt (Pi.single i 1) : B →₀ ℂ) =
        (a₁ : ℂ) • Finsupp.single s₁ 1 →
      (repOfParamEquivGenGgrPair cs c hrt (Pi.single j 1) : B →₀ ℂ) =
        (a₂ : ℂ) • Finsupp.single s₂ 1 →
      (a₁ : ℂ) * (a₂ : ℂ) * Φ (Finsupp.single s₁ 1) (Finsupp.single s₂ 1) =
        μ * varrhoRTBilinForm (Pi.single i 1) (Pi.single j 1) := by
    intro i j s₁ s₂ a₁ a₂ h1 h2
    have hb : B₀ (Pi.single i 1) (Pi.single j 1) =
        μ * varrhoRTBilinForm (Pi.single i 1) (Pi.single j 1) := by rw [hμ]; simp
    rw [pairPullbackForm_apply, h1, h2, LinearMap.map_smul₂, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul] at hb
    linear_combination hb
  have h00 := eval_ij 0 0 r r (c.a r t) (c.a r t)
    (coe_repOfParamEquivGenGgrPair_single_zero cs c hrt)
    (coe_repOfParamEquivGenGgrPair_single_zero cs c hrt)
  have h01 := eval_ij 0 1 r t (c.a r t) (c.a t r)
    (coe_repOfParamEquivGenGgrPair_single_zero cs c hrt)
    (coe_repOfParamEquivGenGgrPair_single_one cs c hrt)
  have h10 := eval_ij 1 0 t r (c.a t r) (c.a r t)
    (coe_repOfParamEquivGenGgrPair_single_one cs c hrt)
    (coe_repOfParamEquivGenGgrPair_single_zero cs c hrt)
  simp only [varrhoRTBilinForm_single_zero_zero, varrhoRTBilinForm_single_zero_one,
    varrhoRTBilinForm_single_one_zero, mul_zero] at h00 h01 h10
  have har : (c.a r t : ℂ) ≠ 0 := Units.ne_zero _
  have hat : (c.a t r : ℂ) ≠ 0 := Units.ne_zero _
  refine ⟨(mul_eq_zero.mp h00).resolve_left (mul_ne_zero har har), fun _ ↦
    ⟨(mul_eq_zero.mp h01).resolve_left (mul_ne_zero har hat),
      (mul_eq_zero.mp h10).resolve_left (mul_ne_zero hat har)⟩⟩

private lemma form_adj_eqns_of_no_asym (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ)
    {r t : B} (hadj : c.assocGraph.Adj r t)
    (hno : ∀ hm : M r t = 0, c.δ hadj.ne ≠ .infRT hm ∧ c.δ hadj.ne ≠ .infTR hm) :
    Φ (Finsupp.single t 1) (Finsupp.single t 1) =
        ((c.a r t : ℂ) / (c.a t r : ℂ)) ^ 2 * Φ (Finsupp.single r 1) (Finsupp.single r 1) ∧
      Φ (Finsupp.single r 1) (Finsupp.single t 1) =
        -((1 / 2 : ℂ) * ((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff (c.δ hadj.ne)) *
          Φ (Finsupp.single r 1) (Finsupp.single r 1) ∧
      Φ (Finsupp.single t 1) (Finsupp.single r 1) =
        Φ (Finsupp.single r 1) (Finsupp.single t 1) := by
  have hrt : r ≠ t := hadj.ne
  have hadj' := (c.assocGraph_adj_iff.mp hadj).2
  have hinv := isInvariantForm_pairPullbackForm cs c hΦ hrt
  set B₀ := pairPullbackForm cs c Φ hrt
  have har : (c.a r t : ℂ) ≠ 0 := Units.ne_zero _
  have hat : (c.a t r : ℂ) ≠ 0 := Units.ne_zero _
  have hb00 : B₀ (Pi.single 0 1) (Pi.single 0 1) =
      (c.a r t : ℂ) ^ 2 * Φ (Finsupp.single r 1) (Finsupp.single r 1) := by
    rw [pairPullbackForm_apply, coe_repOfParamEquivGenGgrPair_single_zero,
      LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hb11 : B₀ (Pi.single 1 1) (Pi.single 1 1) =
      (c.a t r : ℂ) ^ 2 * Φ (Finsupp.single t 1) (Finsupp.single t 1) := by
    rw [pairPullbackForm_apply, coe_repOfParamEquivGenGgrPair_single_one,
      LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hb01 : B₀ (Pi.single 0 1) (Pi.single 1 1) =
      (c.a r t : ℂ) * (c.a t r : ℂ) * Φ (Finsupp.single r 1) (Finsupp.single t 1) := by
    rw [pairPullbackForm_apply, coe_repOfParamEquivGenGgrPair_single_zero,
      coe_repOfParamEquivGenGgrPair_single_one,
      LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hb10 : B₀ (Pi.single 1 1) (Pi.single 0 1) =
      (c.a t r : ℂ) * (c.a r t : ℂ) * Φ (Finsupp.single t 1) (Finsupp.single r 1) := by
    rw [pairPullbackForm_apply, coe_repOfParamEquivGenGgrPair_single_one,
      coe_repOfParamEquivGenGgrPair_single_zero,
      LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring
  have deduce : ∀ (p : GenDihedralParam (M r t)) (d : ℂ), dihedralCoeff p = 2 * d →
      B₀ (Pi.single 1 1) (Pi.single 1 1) = B₀ (Pi.single 0 1) (Pi.single 0 1) →
      B₀ (Pi.single 0 1) (Pi.single 1 1) = -d * B₀ (Pi.single 0 1) (Pi.single 0 1) →
      B₀ (Pi.single 1 1) (Pi.single 0 1) = -d * B₀ (Pi.single 0 1) (Pi.single 0 1) →
      Φ (Finsupp.single t 1) (Finsupp.single t 1) =
          ((c.a r t : ℂ) / (c.a t r : ℂ)) ^ 2 * Φ (Finsupp.single r 1) (Finsupp.single r 1) ∧
        Φ (Finsupp.single r 1) (Finsupp.single t 1) =
          -((1 / 2 : ℂ) * ((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff p) *
            Φ (Finsupp.single r 1) (Finsupp.single r 1) ∧
        Φ (Finsupp.single t 1) (Finsupp.single r 1) =
          Φ (Finsupp.single r 1) (Finsupp.single t 1) := by
    intro p d hd e11 e01 e10
    rw [hb00, hb11] at e11; rw [hb00, hb01] at e01; rw [hb00, hb10] at e10
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hat]; linear_combination e11
    · rw [hd]; field_simp [har, hat] at e01 ⊢; linear_combination e01
    · have hsym : (c.a r t : ℂ) * (c.a t r : ℂ) *
          (Φ (Finsupp.single t 1) (Finsupp.single r 1) -
            Φ (Finsupp.single r 1) (Finsupp.single t 1)) = 0 := by
        linear_combination e10 - e01
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsym).resolve_left (mul_ne_zero har hat))
  cases hδ : c.δ hrt with
  | infRT hm => exact absurd hδ (hno hm).1
  | infTR hm => exact absurd hδ (hno hm).2
  | fin hm k hk hkm =>
    have hlt : 2 * k < M r t := by
      have hne : 2 * k ≠ M r t := fun heq ↦ hadj' (Or.inl ⟨hm, k, hk, hkm, hδ, heq⟩)
      omega
    rw [hδ, repOfParam_fin] at hinv
    obtain ⟨μ, hμ⟩ := (isInvariantForm_rhoK_iff hk hlt B₀).mp hinv
    have hμ0 : μ = B₀ (Pi.single 0 1) (Pi.single 0 1) := by
      simpa using (DFunLike.congr_fun (DFunLike.congr_fun hμ (Pi.single 0 1)) (Pi.single 0 1)).symm
    refine deduce _ (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ) (dihedralCoeff_fin hm k hk hkm)
        ?_ ?_ ?_ <;>
      (rw [hμ, hμ0]; simp [mul_comm, neg_mul])
  | infZ hm z =>
    have hz : z ≠ 0 := fun hz0 ↦ hadj' (Or.inr ⟨hm, hz0 ▸ hδ⟩)
    rw [hδ] at hinv
    obtain ⟨μ, hμ⟩ := isInvariantForm_repOfParam_infZ hm hz hinv
    have hμ0 : μ = B₀ (Pi.single 0 1) (Pi.single 0 1) := by
      simpa using (DFunLike.congr_fun (DFunLike.congr_fun hμ (Pi.single 0 1)) (Pi.single 0 1)).symm
    refine deduce _ (canonicalSqrt z / 2) (by rw [dihedralCoeff_infZ]; ring) ?_ ?_ ?_ <;>
      (rw [hμ, hμ0]; simp [mul_comm, neg_mul])

private lemma form_not_adj_zero (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ)
    {r t : B} (hrt : r ≠ t) (hnadj : ¬ c.assocGraph.Adj r t) :
    Φ (Finsupp.single r 1) (Finsupp.single t 1) = 0 ∧
      Φ (Finsupp.single t 1) (Finsupp.single r 1) = 0 := by
  have hd : dihedralCoeff (c.δ hrt) = 0 := c.dihedralCoeff_eq_zero_of_not_adj hrt hnadj
  have hact_t : genGGRRep cs c (cs.simple r) (Finsupp.single t 1) = Finsupp.single t 1 := by
    rw [genGGRRep_simple, genSimpleEnd_single_of_ne c hrt, hd, mul_zero, zero_smul, add_zero]
  have hact_r : genGGRRep cs c (cs.simple r) (Finsupp.single r 1) = -Finsupp.single r 1 := by
    rw [genGGRRep_simple, genSimpleEnd_single_self]
  have h1 := hΦ.apply (cs.simple r) (Finsupp.single r 1) (Finsupp.single t 1)
  have h2 := hΦ.apply (cs.simple r) (Finsupp.single t 1) (Finsupp.single r 1)
  rw [hact_r, hact_t, map_neg, LinearMap.neg_apply] at h1
  rw [hact_t, hact_r, map_neg] at h2
  exact ⟨by linear_combination -h1 / 2, by linear_combination -h2 / 2⟩

/-! #### Three-Vertex Counterexample -/

/-- Three-vertex Coxeter matrix on `Fin 3` (`0 = s, 1 = t, 2 = r`) with `M 0 1 = 0` (`∞`) and
`M 1 2 = M 0 2 = 3`. -/
@[expose]
def counterexampleCoxeterMatrix : CoxeterMatrix (Fin 3) where
  M := !![1, 0, 3; 0, 1, 3; 3, 3, 1]
  isSymm := by decide
  diagonal i := by fin_cases i <;> decide
  off_diagonal i j hij := by fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem counterexampleCoxeterMatrix_zero_one : counterexampleCoxeterMatrix 0 1 = 0 := rfl
@[simp] theorem counterexampleCoxeterMatrix_one_two : counterexampleCoxeterMatrix 1 2 = 3 := rfl
@[simp] theorem counterexampleCoxeterMatrix_zero_two : counterexampleCoxeterMatrix 0 2 = 3 := rfl

/-- Three-vertex GGR datum with `δ_{st} = .infRT rfl` (`ϱ_s^t`), `k = 1` on `{t, r}` and
`{s, r}`, and trivial cocycle `a = 1`. -/
def counterexampleGenCoeff : GenGGRCoeff counterexampleCoxeterMatrix where
  δ {i j} hij :=
    match i, j with
    | 0, 1 => .infRT rfl
    | 1, 0 => .infTR rfl
    | 0, 2 | 2, 0 | 1, 2 | 2, 1 => .fin (by decide) 1 (by decide) (by decide)
    | 0, 0 | 1, 1 | 2, 2 => False.elim (hij rfl)
  δ_symm {i j} hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    all_goals first | exact absurd rfl hij | rfl
  a _ _ := 1
  a_diag _ := rfl

@[simp]
theorem counterexampleGenCoeff_δ_zero_one :
    counterexampleGenCoeff.δ (by decide : (0 : Fin 3) ≠ 1) = .infRT rfl := by rfl

/-- The associated graph of `counterexampleGenCoeff` is connected. -/
theorem counterexampleGenCoeff_assocGraph_connected :
    counterexampleGenCoeff.assocGraph.Connected := by
  have hadj : ∀ {i j : Fin 3}, i ≠ j → counterexampleGenCoeff.assocGraph.Adj i j := by
    intro i j hij
    rw [GenGGRShape.assocGraph_def, CoxeterMatrix.graph_adj,
      GenGGRShape.assocCoxeterMatrix_apply_of_ne _ hij]
    refine ⟨hij, ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change (GenDihedralParam.infRT (rfl : (0 : ℕ) = 0)).order ≠ 2
      rw [GenDihedralParam.order_infRT]; omega
    · exact show (counterexampleGenCoeff.δ (by decide : (0 : Fin 3) ≠ 2)).order ≠ 2 by
        rw [show counterexampleGenCoeff.δ (by decide : (0 : Fin 3) ≠ 2) =
          .fin (by decide) 1 (by decide) (by decide) from rfl, GenDihedralParam.order_fin]
        decide
    · change (GenDihedralParam.infTR (rfl : (0 : ℕ) = 0)).order ≠ 2
      rw [GenDihedralParam.order_infTR]; omega
    · exact absurd rfl hij
    · exact show (counterexampleGenCoeff.δ (by decide : (1 : Fin 3) ≠ 2)).order ≠ 2 by
        rw [show counterexampleGenCoeff.δ (by decide : (1 : Fin 3) ≠ 2) =
          .fin (by decide) 1 (by decide) (by decide) from rfl, GenDihedralParam.order_fin]
        decide
    · exact show (counterexampleGenCoeff.δ (by decide : (2 : Fin 3) ≠ 0)).order ≠ 2 by
        rw [show counterexampleGenCoeff.δ (by decide : (2 : Fin 3) ≠ 0) =
          .fin (by decide) 1 (by decide) (by decide) from rfl, GenDihedralParam.order_fin]
        decide
    · exact show (counterexampleGenCoeff.δ (by decide : (2 : Fin 3) ≠ 1)).order ≠ 2 by
        rw [show counterexampleGenCoeff.δ (by decide : (2 : Fin 3) ≠ 1) =
          .fin (by decide) 1 (by decide) (by decide) from rfl, GenDihedralParam.order_fin]
        decide
    · exact absurd rfl hij
  exact ⟨fun i j ↦ if hij : i = j then hij ▸ SimpleGraph.Reachable.refl i
    else (hadj hij).reachable⟩

/-- The associated homology character of `counterexampleGenCoeff` is identically `1`. -/
@[simp]
theorem counterexampleGenCoeff_assocChar_eq_one :
    counterexampleGenCoeff.assocChar = 1 := by
  have hc : counterexampleGenCoeff.assocOneCocycle = 1 := by
    ext d : 2
    rw [GenGGRCoeff.assocOneCocycle_apply, SimpleGraph.OneCocycle.one_apply]
    simp [counterexampleGenCoeff]
  rw [GenGGRCoeff.assocChar_def, hc, SimpleGraph.OneCocycle.toHomologyChar_one]

theorem counterexampleGenCoeff_assocChar_mem_pm_one
    (u : Multiplicative counterexampleGenCoeff.assocGraph.FirstHomology) :
    counterexampleGenCoeff.assocChar u ∈ ({1, -1} : Set ℂˣ) := by simp

/-- Every `W`-invariant bilinear form on `genGGRRep cs counterexampleGenCoeff` is zero, despite
`counterexampleGenCoeff.assocGraph` being connected and `assocChar = 1`. -/
theorem eq_zero_of_isInvariantForm_counterexampleGenCoeff
    (cs : CoxeterSystem counterexampleCoxeterMatrix W)
    (Φ : LinearMap.BilinForm ℂ (Fin 3 →₀ ℂ))
    (hΦ : TauCeti.Representation.IsInvariantForm (genGGRRep cs counterexampleGenCoeff) Φ) :
    Φ = 0 := by
  obtain ⟨h00, h01_imp⟩ := form_diag_zero_of_infRT cs counterexampleGenCoeff hΦ
    (by decide : (0 : Fin 3) ≠ 1) counterexampleGenCoeff_δ_zero_one
  have hadj02 : counterexampleGenCoeff.assocGraph.Adj 0 2 := by
    rw [GenGGRShape.assocGraph_def, CoxeterMatrix.graph_adj,
      GenGGRShape.assocCoxeterMatrix_apply_of_ne _ (by decide)]
    exact ⟨by decide, by
      rw [show counterexampleGenCoeff.δ (by decide : (0 : Fin 3) ≠ 2) =
        .fin (by decide) 1 (by decide) (by decide) from rfl, GenDihedralParam.order_fin]
      decide⟩
  have hadj21 : counterexampleGenCoeff.assocGraph.Adj 2 1 := by
    rw [GenGGRShape.assocGraph_def, CoxeterMatrix.graph_adj,
      GenGGRShape.assocCoxeterMatrix_apply_of_ne _ (by decide)]
    exact ⟨by decide, by
      rw [show counterexampleGenCoeff.δ (by decide : (2 : Fin 3) ≠ 1) =
        .fin (by decide) 1 (by decide) (by decide) from rfl, GenDihedralParam.order_fin]
      decide⟩
  obtain ⟨h22, h02, h20⟩ := form_adj_eqns_of_no_asym cs counterexampleGenCoeff hΦ hadj02
    (fun hm ↦ absurd hm (by decide))
  obtain ⟨h11, h21, h12⟩ := form_adj_eqns_of_no_asym cs counterexampleGenCoeff hΦ hadj21
    (fun hm ↦ absurd hm (by decide))
  rw [h00, mul_zero] at h22 h02; rw [h02] at h20
  rw [h22, mul_zero] at h11 h21; rw [h21] at h12
  obtain ⟨h01, h10⟩ := h01_imp h11
  refine LinearMap.BilinForm.ext_basis Finsupp.basisSingleOne fun i j ↦ ?_
  simp only [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
  fin_cases i <;> fin_cases j <;> assumption

/-! #### Positive Invariant Bilinear Form Theorem (No `infRT` / `infTR` Edges) -/

private lemma offDiag_form_eq_of_no_asym (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ)
    (hno : ∀ {r t : B} (hrt : r ≠ t) (hm : M r t = 0),
      c.δ hrt ≠ .infRT hm ∧ c.δ hrt ≠ .infTR hm)
    {r t : B} (hrt : r ≠ t) :
    Φ (Finsupp.single r 1) (Finsupp.single t 1) =
        -((1 / 2 : ℂ) * ((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff (c.δ hrt)) *
          Φ (Finsupp.single r 1) (Finsupp.single r 1) ∧
      Φ (Finsupp.single t 1) (Finsupp.single r 1) =
        Φ (Finsupp.single r 1) (Finsupp.single t 1) := by
  by_cases hadj : c.assocGraph.Adj r t
  · exact (form_adj_eqns_of_no_asym cs c hΦ hadj (hno hadj.ne)).2
  · obtain ⟨h1, h2⟩ := form_not_adj_zero cs c hΦ hrt hadj
    rw [c.dihedralCoeff_eq_zero_of_not_adj hrt hadj, h1, h2]; simp

/-- When no pair `{r, t}` has parameter `infRT` or `infTR`, every `W`-invariant bilinear form on
`genGGRRep cs c` is symmetric. -/
theorem isSymm_of_isInvariantForm_genGGRRep (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (hno : ∀ {r t : B} (hrt : r ≠ t) (hm : M r t = 0),
      c.δ hrt ≠ .infRT hm ∧ c.δ hrt ≠ .infTR hm)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ) :
    Φ.IsSymm := by
  have hflip : Φ.flip = Φ :=
    LinearMap.BilinForm.ext_basis Finsupp.basisSingleOne fun r t ↦ by
      simp only [Finsupp.coe_basisSingleOne]
      by_cases hrt : r = t
      · subst hrt; rfl
      · exact (offDiag_form_eq_of_no_asym cs c hΦ hno hrt).2
  exact ⟨fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hflip y) x⟩

private lemma walk_diag_form_eq (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ)
    (hno : ∀ {r t : B} (hrt : r ≠ t) (hm : M r t = 0),
      c.δ hrt ≠ .infRT hm ∧ c.δ hrt ≠ .infTR hm)
    {u v : B} (p : c.assocGraph.Walk u v) :
    Φ (Finsupp.single v 1) (Finsupp.single v 1) =
      (((c.assocOneCocycle.walkProd p)⁻¹ : ℂˣ) : ℂ) ^ 2 *
        Φ (Finsupp.single u 1) (Finsupp.single u 1) := by
  induction p with
  | nil => simp
  | cons hxy _ ih =>
    rw [ih, (form_adj_eqns_of_no_asym cs c hΦ hxy (hno hxy.ne)).1,
      SimpleGraph.OneCocycle.walkProd_cons, mul_inv]
    simp only [GenGGRCoeff.assocOneCocycle_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]

private lemma diag_ne_zero_of_nonzero_isInvariantForm (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (hconn : c.assocGraph.Connected)
    (hno : ∀ {r t : B} (hrt : r ≠ t) (hm : M r t = 0),
      c.δ hrt ≠ .infRT hm ∧ c.δ hrt ≠ .infTR hm)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ) (hΦ0 : Φ ≠ 0) (s : B) :
    Φ (Finsupp.single s 1) (Finsupp.single s 1) ≠ 0 := by
  intro hs0
  have hall_diag : ∀ r : B, Φ (Finsupp.single r 1) (Finsupp.single r 1) = 0 := fun r ↦ by
    obtain ⟨p⟩ := hconn s r
    rw [walk_diag_form_eq cs c hΦ hno p, hs0, mul_zero]
  refine hΦ0 (LinearMap.BilinForm.ext_basis Finsupp.basisSingleOne fun r t ↦ ?_)
  simp only [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
  by_cases hrt : r = t
  · subst hrt; exact hall_diag r
  · rw [(offDiag_form_eq_of_no_asym cs c hΦ hno hrt).1, hall_diag r, mul_zero]

/-- When `c.assocGraph` is connected and no pair has parameter `infRT` or `infTR`, a nonzero
`W`-invariant bilinear form on `genGGRRep cs c` is unique up to a `ℂˣ` scalar. -/
theorem exists_units_smul_of_isInvariantForm_genGGRRep (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (hconn : c.assocGraph.Connected)
    (hno : ∀ {r t : B} (hrt : r ≠ t) (hm : M r t = 0),
      c.δ hrt ≠ .infRT hm ∧ c.δ hrt ≠ .infTR hm)
    {Φ₁ Φ₂ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ₁ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ₁) (hΦ₁0 : Φ₁ ≠ 0)
    (hΦ₂ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ₂) (hΦ₂0 : Φ₂ ≠ 0) :
    ∃ μ : ℂˣ, Φ₂ = (μ : ℂ) • Φ₁ := by
  obtain ⟨s₀⟩ := hconn.nonempty
  have h1 := diag_ne_zero_of_nonzero_isInvariantForm cs c hconn hno hΦ₁ hΦ₁0 s₀
  have h2 := diag_ne_zero_of_nonzero_isInvariantForm cs c hconn hno hΦ₂ hΦ₂0 s₀
  let μ : ℂˣ := Units.mk0 _ h2 * (Units.mk0 _ h1)⁻¹
  refine ⟨μ, LinearMap.BilinForm.ext_basis Finsupp.basisSingleOne fun r t ↦ ?_⟩
  simp only [Finsupp.coe_basisSingleOne, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨p⟩ := hconn s₀ r
  have hdiag : Φ₂ (Finsupp.single r 1) (Finsupp.single r 1) =
      (μ : ℂ) * Φ₁ (Finsupp.single r 1) (Finsupp.single r 1) := by
    rw [walk_diag_form_eq cs c hΦ₂ hno p, walk_diag_form_eq cs c hΦ₁ hno p]
    simp only [μ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [h1]
  by_cases hrt : r = t
  · subst hrt; exact hdiag
  · rw [(offDiag_form_eq_of_no_asym cs c hΦ₂ hno hrt).1,
      (offDiag_form_eq_of_no_asym cs c hΦ₁ hno hrt).1, hdiag]; ring

/-- Under a nonzero `W`-invariant bilinear form `Φ` on `genGGRRep cs c` (with `c.assocGraph`
connected and no `infRT`/`infTR` parameters), every simple generator acts as an orthogonal
reflection with respect to `Φ`. -/
theorem genGGRRep_simple_orthogonal_reflection (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (hconn : c.assocGraph.Connected)
    (hno : ∀ {r t : B} (hrt : r ≠ t) (hm : M r t = 0),
      c.δ hrt ≠ .infRT hm ∧ c.δ hrt ≠ .infTR hm)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ) (hΦ0 : Φ ≠ 0) (s t : B) :
    genGGRRep cs c (cs.simple s) (Finsupp.single t 1) =
      Finsupp.single t 1 -
        (2 * Φ (Finsupp.single t 1) (Finsupp.single s 1) /
          Φ (Finsupp.single s 1) (Finsupp.single s 1)) • Finsupp.single s 1 := by
  have hss := diag_ne_zero_of_nonzero_isInvariantForm cs c hconn hno hΦ hΦ0 s
  rw [genGGRRep_simple]
  by_cases hst : s = t
  · subst hst; rw [genSimpleEnd_single_self, mul_div_cancel_right₀ 2 hss, two_smul]; abel
  · obtain ⟨hoff, hsym⟩ := offDiag_form_eq_of_no_asym cs c hΦ hno hst
    rw [genSimpleEnd_single_of_ne c hst, hsym, hoff]
    have hsc : -((2 * (-((1 / 2 : ℂ) * ((c.a s t : ℂ) / (c.a t s : ℂ)) *
        dihedralCoeff (c.δ hst)) * Φ (Finsupp.single s 1) (Finsupp.single s 1))) /
        Φ (Finsupp.single s 1) (Finsupp.single s 1)) =
        ((c.a s t : ℂ) / (c.a t s : ℂ)) * dihedralCoeff (c.δ hst) := by field_simp [hss]
    rw [sub_eq_add_neg, ← neg_smul, hsc]

private noncomputable def mkGenBilinForm (c : GenGGRCoeff M) (g : B → ℂˣ) :
    LinearMap.BilinForm ℂ (B →₀ ℂ) := by
  classical
  exact Finsupp.linearCombination ℂ fun r : B ↦
    Finsupp.linearCombination ℂ fun t : B ↦
      if hrt : r = t then (g r : ℂ)
      else -((1 / 2 : ℂ) * ((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff (c.δ hrt)) * (g r : ℂ)

private lemma mkGenBilinForm_single_self (c : GenGGRCoeff M) (g : B → ℂˣ) (r : B) :
    mkGenBilinForm c g (Finsupp.single r 1) (Finsupp.single r 1) = (g r : ℂ) := by
  classical simp [mkGenBilinForm]

private lemma mkGenBilinForm_single_of_ne (c : GenGGRCoeff M) (g : B → ℂˣ)
    {r t : B} (hrt : r ≠ t) :
    mkGenBilinForm c g (Finsupp.single r 1) (Finsupp.single t 1) =
      -((1 / 2 : ℂ) * ((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff (c.δ hrt)) * (g r : ℂ) := by
  classical simp [mkGenBilinForm, hrt]

/-- When `c.assocGraph` is connected and no pair `{r, t}` has parameter `infRT` or `infTR`,
`genGGRRep cs c` admits a nonzero `W`-invariant bilinear form if and only if the associated
homology character `c.assocChar` takes values in `{1, -1}`. -/
theorem exists_nonzero_isInvariantForm_genGGRRep_iff (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (hconn : c.assocGraph.Connected)
    (hno : ∀ {r t : B} (hrt : r ≠ t) (hm : M r t = 0),
      c.δ hrt ≠ .infRT hm ∧ c.δ hrt ≠ .infTR hm) :
    (∃ Φ : LinearMap.BilinForm ℂ (B →₀ ℂ),
      TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ ∧ Φ ≠ 0) ↔
      ∀ u : Multiplicative c.assocGraph.FirstHomology,
        c.assocChar u = 1 ∨ c.assocChar u = -1 := by
  have hpm_iff : ∀ z : ℂˣ, (z = 1 ∨ z = -1) ↔ z ^ 2 = 1 := fun z ↦ by
    refine ⟨by rintro (rfl | rfl) <;> ext <;> norm_num, fun hsq ↦ ?_⟩
    have hval : (z : ℂ) ^ 2 - 1 = 0 := by
      have := congrArg Units.val hsq
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at this; linear_combination this
    rcases mul_eq_zero.mp (show ((z : ℂ) - 1) * ((z : ℂ) + 1) = 0 by
      linear_combination hval) with h1 | h2
    · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
    · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2))
  simp_rw [hpm_iff, GenGGRCoeff.assocChar_def,
    SimpleGraph.OneCocycle.forall_toHomologyChar_sq_eq_one_iff]
  constructor
  · rintro ⟨Φ, hΦ, hΦ0⟩
    have hdiag := diag_ne_zero_of_nonzero_isInvariantForm cs c hconn hno hΦ hΦ0
    refine ⟨fun s ↦ (Units.mk0 (Φ (Finsupp.single s 1) (Finsupp.single s 1)) (hdiag s))⁻¹,
      fun ⟨⟨r, t⟩, hadj⟩ ↦ ?_⟩
    have heq := (form_adj_eqns_of_no_asym cs c hΦ hadj (hno hadj.ne)).1
    apply Units.val_inj.mp
    simp only [GenGGRCoeff.assocOneCocycle_apply, Units.val_pow_eq_pow_val, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
    have hr := hdiag r; have ht := hdiag t
    field_simp [Units.ne_zero, hr, ht] at heq ⊢
    exact heq
  · rintro ⟨q, hq⟩
    let g : B → ℂˣ := fun s ↦ (q s)⁻¹
    let Φ := mkGenBilinForm c g
    have hg_adj : ∀ {r t : B} (hadj : c.assocGraph.Adj r t),
        (g t : ℂ) = ((c.a r t : ℂ) / (c.a t r : ℂ)) ^ 2 * (g r : ℂ) := by
      intro r t hadj
      have hd := congrArg Units.val (hq ⟨(r, t), hadj⟩)
      simp only [GenGGRCoeff.assocOneCocycle_apply, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_inv_eq_inv_val, g] at hd ⊢
      field_simp [Units.ne_zero] at hd ⊢; linear_combination hd
    have hswap_eq : ∀ {r t : B} (hrt : r ≠ t),
        dihedralCoeff (c.δ hrt.symm) = dihedralCoeff (c.δ hrt) := by
      intro r t hrt; rw [dihedralCoeff_δ_symm c.toGenGGRShape hrt]
      cases hδ : c.δ hrt with
      | fin _ _ _ _ | infZ _ _ => rfl
      | infRT hm => exact absurd hδ (hno hrt hm).1
      | infTR hm => exact absurd hδ (hno hrt hm).2
    have hsym_single : ∀ r t : B,
        Φ (Finsupp.single r 1) (Finsupp.single t 1) =
          Φ (Finsupp.single t 1) (Finsupp.single r 1) := by
      intro r t; by_cases hrt_eq : r = t
      · subst hrt_eq; rfl
      · have hrt : r ≠ t := hrt_eq
        rw [mkGenBilinForm_single_of_ne c g hrt, mkGenBilinForm_single_of_ne c g hrt.symm,
          hswap_eq hrt]
        by_cases hadj : c.assocGraph.Adj r t
        · rw [hg_adj hadj]; field_simp [Units.ne_zero]
        · rw [c.dihedralCoeff_eq_zero_of_not_adj hrt hadj]; ring
    have hsym : Φ.IsSymm := by
      have hflip : Φ.flip = Φ :=
        LinearMap.BilinForm.ext_basis Finsupp.basisSingleOne fun r t ↦ by
          simpa using (hsym_single r t).symm
      exact ⟨fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hflip y) x⟩
    have horth : ∀ s : B, ∀ v : B →₀ ℂ,
        genGGRRep cs c (cs.simple s) v =
          v - (2 * Φ (Finsupp.single s 1) v / (g s : ℂ)) • Finsupp.single s 1 := by
      intro s
      have hlin : genGGRRep cs c (cs.simple s) =
          LinearMap.id - ((2 / (g s : ℂ)) • Φ (Finsupp.single s 1)).smulRight
            (Finsupp.single s 1) := by
        refine Finsupp.basisSingleOne.ext fun t ↦ ?_
        simp only [Finsupp.coe_basisSingleOne, genGGRRep_simple, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
        have hgs : (g s : ℂ) ≠ 0 := Units.ne_zero _
        by_cases hst : s = t
        · subst hst
          rw [genSimpleEnd_single_self, show Φ (Finsupp.single s 1) (Finsupp.single s 1) = (g s : ℂ)
            from mkGenBilinForm_single_self c g s, div_mul_cancel₀ 2 hgs, two_smul]; abel
        · rw [genSimpleEnd_single_of_ne c hst, show Φ (Finsupp.single s 1) (Finsupp.single t 1) = _
            from mkGenBilinForm_single_of_ne c g hst]
          have hsc : -(2 / (g s : ℂ) *
              (-((1 / 2 : ℂ) * ((c.a s t : ℂ) / (c.a t s : ℂ)) * dihedralCoeff (c.δ hst)) *
                (g s : ℂ))) =
              ((c.a s t : ℂ) / (c.a t s : ℂ)) * dihedralCoeff (c.δ hst) := by field_simp [hgs]
          rw [sub_eq_add_neg, ← neg_smul, hsc]
      intro v; simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        LinearMap.congr_fun hlin v
    have hinv : TauCeti.Representation.IsInvariantForm (genGGRRep cs c) Φ := by
      rw [TauCeti.Representation.isInvariantForm_iff]; intro w
      refine cs.simple_induction
        (p := fun y ↦ ∀ u v : B →₀ ℂ, Φ (genGGRRep cs c y u) (genGGRRep cs c y v) = Φ u v) w
        (fun s u v ↦ ?_) (by simp)
        (fun w₁ w₂ h₁ h₂ u v ↦ by
          rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
            h₁ _ _, h₂ u v])
      have hgs : (g s : ℂ) ≠ 0 := Units.ne_zero _
      have hss : Φ (Finsupp.single s 1) (Finsupp.single s 1) = (g s : ℂ) :=
        mkGenBilinForm_single_self c g s
      have hus : Φ u (Finsupp.single s 1) = Φ (Finsupp.single s 1) u := hsym.eq _ _
      rw [horth s u, horth s v]
      simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smul, LinearMap.smul_apply,
        smul_eq_mul, hss, hus]
      field_simp [hgs]; ring
    obtain ⟨s₀⟩ := hconn.nonempty
    have hne : Φ ≠ 0 := fun h0 ↦ by
      have h1 : Φ (Finsupp.single s₀ 1) (Finsupp.single s₀ 1) = (g s₀ : ℂ) :=
        mkGenBilinForm_single_self c g s₀
      rw [h0] at h1; exact Units.ne_zero (g s₀) h1.symm
    exact ⟨Φ, hinv, hne⟩

end BilinearForms

/-! ### General Bourbaki Proposition (Allowing `M r t = 0`) -/

section GeneralBourbaki

variable {B W : Type*} [Group W]

/-- Canonical general GGR datum `genOneCoeff M` for the standard geometric representation of any
Coxeter matrix `M` (allowing `M r t = 0`): `.fin hm 1 ...` when `M r t ≠ 0`, `.infZ hm 4` when
`M r t = 0`, and `a = 1`. -/
noncomputable def genOneCoeff (M : CoxeterMatrix B) : GenGGRCoeff M where
  δ {r t} hrt :=
    if hm : M r t = 0 then .infZ hm 4
    else .fin hm 1 (le_refl 1) (by have := M.off_diagonal r t hrt; omega)
  δ_symm {r t} hrt := by
    by_cases hm : M r t = 0
    · have hmt : M t r = 0 := (M.symmetric t r).trans hm
      simp [hm, hmt]
    · have hmt : M t r ≠ 0 := fun h0 ↦ hm ((M.symmetric r t).trans h0)
      simp [hm, hmt]
  a _ _ := 1
  a_diag _ := rfl

@[simp]
theorem genOneCoeff_a (M : CoxeterMatrix B) (r t : B) : (genOneCoeff M).a r t = 1 := by rfl

theorem genOneCoeff_δ_of_eq_zero (M : CoxeterMatrix B) {r t : B} (hrt : r ≠ t) (hm : M r t = 0) :
    (genOneCoeff M).δ hrt = .infZ hm 4 := by simp [genOneCoeff, hm]

theorem genOneCoeff_δ_of_ne_zero (M : CoxeterMatrix B) {r t : B} (hrt : r ≠ t) (hm : M r t ≠ 0) :
    (genOneCoeff M).δ hrt = .fin hm 1 (le_refl 1) (by have := M.off_diagonal r t hrt; omega) := by
  simp [genOneCoeff, hm]

@[simp]
theorem dihedralCoeff_genOneCoeff_δ (M : CoxeterMatrix B) {r t : B} (hrt : r ≠ t) :
    dihedralCoeff ((genOneCoeff M).δ hrt) = 2 * (Real.cos (Real.pi / M r t) : ℂ) := by
  by_cases hm : M r t = 0
  · rw [genOneCoeff_δ_of_eq_zero M hrt hm, dihedralCoeff_infZ, canonicalSqrt_four_eq_two, hm]
    simp
  · rw [genOneCoeff_δ_of_ne_zero M hrt hm, dihedralCoeff_fin]; simp

@[simp]
theorem genOneCoeff_assocCoxeterMatrix (M : CoxeterMatrix B) :
    (genOneCoeff M).assocCoxeterMatrix = M := by
  ext r t
  by_cases hrt : r = t
  · subst hrt; rw [GenGGRShape.assocCoxeterMatrix_apply_self, M.diagonal]
  · rw [GenGGRShape.assocCoxeterMatrix_apply_of_ne _ hrt]
    by_cases hm : M r t = 0
    · rw [genOneCoeff_δ_of_eq_zero M hrt hm,
        GenDihedralParam.order_infZ_otherwise hm (by norm_num) ?_]
      · exact hm.symm
      · rintro ⟨k, n, -, hk, hkn, heq⟩
        have hpos := cos_pos_of_two_mul_lt_gen hkn
        have hlt1 : Real.cos ((k : ℝ) * Real.pi / n) < 1 := by
          rw [← Real.cos_zero]
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hθ0 : 0 < (k : ℝ) * Real.pi / n := by
            have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            positivity
          have hθpi : (k : ℝ) * Real.pi / n ≤ Real.pi := by
            rw [div_le_iff₀ hn0]
            have : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
            nlinarith [Real.pi_pos]
          exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi⟩ hθ0
        have hr : (4 : ℝ) = 4 * Real.cos ((k : ℝ) * Real.pi / n) ^ 2 :=
          Complex.ofReal_injective (by simpa using heq)
        nlinarith
    · rw [genOneCoeff_δ_of_ne_zero M hrt hm, GenDihedralParam.order_fin, Nat.gcd_one_right,
        Nat.div_one]

@[simp]
theorem genOneCoeff_assocGraph (M : CoxeterMatrix B) :
    (genOneCoeff M).assocGraph = M.graph := by
  rw [GenGGRShape.assocGraph_def, genOneCoeff_assocCoxeterMatrix]

@[simp]
theorem genOneCoeff_assocChar (M : CoxeterMatrix B) :
    (genOneCoeff M).assocChar = 1 := by
  have hc : (genOneCoeff M).assocOneCocycle = 1 := by
    ext d : 2; rw [GenGGRCoeff.assocOneCocycle_apply, SimpleGraph.OneCocycle.one_apply]; simp
  rw [GenGGRCoeff.assocChar_def, hc, SimpleGraph.OneCocycle.toHomologyChar_one]

theorem genArrow_genOneCoeff_iff (M : CoxeterMatrix B) {r t : B} :
    genArrow (genOneCoeff M).toGenGGRShape r t ↔ M.graph.Adj r t := by
  rw [genArrow_iff_dihedralCoeff_ne_zero, CoxeterMatrix.graph_adj]
  by_cases hrt_eq : r = t
  · subst hrt_eq; simp
  · have hrt : r ≠ t := hrt_eq
    refine ⟨fun ⟨htr, hd⟩ ↦ ⟨hrt, fun hm2 ↦ ?_⟩, fun ⟨_, hm2⟩ ↦ ⟨hrt.symm, ?_⟩⟩
    · rw [dihedralCoeff_genOneCoeff_δ M htr, M.symmetric t r, hm2] at hd
      simp [Real.cos_pi_div_two] at hd
    · rw [dihedralCoeff_genOneCoeff_δ M hrt.symm, M.symmetric t r]
      exact mul_ne_zero two_ne_zero
        (cos_pi_div_ne_zero_of_ne_two hm2 (M.off_diagonal r t hrt))

theorem genEquiv_genOneCoeff_of_connected {M : CoxeterMatrix B} (hconn : M.graph.Connected)
    (r t : B) : genEquiv (genOneCoeff M).toGenGGRShape r t := by
  have hreach : ∀ u v : B, M.graph.Reachable u v → genLE (genOneCoeff M).toGenGGRShape v u := by
    intro u v ⟨p⟩; induction p with
    | nil => exact genLE_refl _ _
    | cons hadj _ ih =>
      exact genLE_trans ih (genLE_of_genArrow ((genArrow_genOneCoeff_iff M).mpr hadj))
  exact (genEquiv_iff _ _ _).mpr ⟨hreach t r (hconn t r), hreach r t (hconn r t)⟩

/-- Explicit representation equivalence between `stdGeomRep cs` and
`genGGRRep cs (genOneCoeff M)` for any Coxeter matrix `M` (allowing `M r t = 0`). -/
noncomputable def stdGeomRepEquivGenGGRRep {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    (stdGeomRep cs).Equiv (genGGRRep cs (genOneCoeff M)) :=
  Representation.Equiv.mk (stdGeomBasis B).repr fun w ↦
    cs.simple_induction
      (p := fun y ↦ (stdGeomBasis B).repr.toLinearMap ∘ₗ stdGeomRep cs y =
        genGGRRep cs (genOneCoeff M) y ∘ₗ (stdGeomBasis B).repr.toLinearMap) w
      (fun r ↦ (stdGeomBasis B).ext fun t ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self]
        by_cases hrt : r = t
        · subst hrt
          rw [stdGeomRep_simple_basis_self, map_neg, Module.Basis.repr_self, genGGRRep_simple,
            genSimpleEnd_single_self]
        · rw [stdGeomRep_simple_basis, map_add, map_smul, Module.Basis.repr_self,
            Module.Basis.repr_self, genGGRRep_simple, genSimpleEnd_single_of_ne _ hrt,
            dihedralCoeff_genOneCoeff_δ M hrt]; simp)
      (by simp [Module.End.one_eq_id])
      (fun w₁ w₂ h₁ h₂ ↦ by
        rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])

/-- The Gram matrix of `stdGeomForm M` in `stdGeomBasis B` coincides with
`genGGRMatrix (genOneCoeff M)` for any finite Coxeter system (allowing `M r t = 0`). -/
theorem toMatrix_stdGeomForm_eq_genGGRMatrix_genOneCoeff [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) :
    LinearMap.BilinForm.toMatrix (stdGeomBasis B) (stdGeomForm M) =
      genGGRMatrix (genOneCoeff M) := by
  ext r t; rw [LinearMap.BilinForm.toMatrix_apply, stdGeomForm_apply_basis]
  by_cases hrt : r = t
  · subst hrt; simp
  · rw [genGGRMatrix_apply_of_ne _ hrt, dihedralCoeff_genOneCoeff_δ M hrt]; simp

/-- When `B` is finite and nonempty and all elements of `B` are `genEquiv`-equivalent,
`genGGRRep cs c` is irreducible if and only if `(genGGRMatrix c).det ≠ 0`. -/
theorem isIrreducible_genGGRRep_iff_det_genGGRMatrix_ne_zero [Fintype B] [DecidableEq B]
    [Nonempty B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (heqv : ∀ r t : B, genEquiv c.toGenGGRShape r t) :
    (genGGRRep cs c).IsIrreducible ↔ (genGGRMatrix c).det ≠ 0 := by
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  let e := Finsupp.linearEquivFunOnFinite ℂ ℂ B
  have hcoatom := isCoatom_invariants_genGGRRep_of_forall_genEquiv cs c heqv
  refine ⟨fun hirr ⟨x, hx0, hmul⟩ ↦ ?_, fun hnoZero ↦ ?_⟩
  · have hv0 : e.symm x ≠ 0 := fun h ↦ hx0 (e.symm.injective (h.trans (map_zero _).symm))
    have hvinv : e.symm x ∈ (invariantsSubrepresentation (genGGRRep cs c)).toSubmodule := by
      rw [invariantsSubrepresentation_toSubmodule]
      exact (mem_invariants_genGGRRep_iff_mulVec cs c (e.symm x)).mpr (by simpa [e] using hmul)
    rcases hirr.eq_bot_or_eq_top (invariantsSubrepresentation (genGGRRep cs c)) with hbot | htop
    · rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hvinv; exact hv0 hvinv
    · exact hcoatom.1 htop
  · refine ⟨fun U ↦ ?_⟩; by_cases hU : U = ⊤
    · exact Or.inr hU
    · refine Or.inl (eq_bot_iff.mpr fun v hv ↦ ?_)
      have hmul := (mem_invariants_genGGRRep_iff_mulVec cs c v).mp
        ((mem_invariantsSubrepresentation_iff _ _).mp
          (genSubrep_le_invariants_of_lt_top cs c heqv (lt_top_iff_ne_top.mpr hU) hv))
      exact (Submodule.mem_bot ℂ).mpr (e.injective
        ((by_contra fun hne ↦ hnoZero ⟨e v, hne, hmul⟩ : e v = 0).trans (map_zero e).symm))

/-- General Bourbaki irreducibility criterion (without `M r t ≠ 0`): for any finite-rank
irreducible Coxeter system `(W, S)` (`M.graph.Connected`), `stdGeomRep cs` is irreducible if and
only if `stdGeomForm M` is nondegenerate. -/
theorem isIrreducible_stdGeomRep_iff_nondegenerate_of_connected [Finite B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hconn : M.graph.Connected) :
    (stdGeomRep cs).IsIrreducible ↔ (stdGeomForm M).Nondegenerate := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have : Nonempty B := hconn.nonempty
  rw [isIrreducible_iff_of_equiv (stdGeomRepEquivGenGGRRep cs),
    isIrreducible_genGGRRep_iff_det_genGGRMatrix_ne_zero cs (genOneCoeff M)
      (genEquiv_genOneCoeff_of_connected hconn),
    ← toMatrix_stdGeomForm_eq_genGGRMatrix_genOneCoeff M,
    ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (stdGeomBasis B)]

/-- General Bourbaki maximal-subrepresentation theorem (without `M r t ≠ 0` or finiteness of `B`):
for any irreducible Coxeter system `(W, S)` (`M.graph.Connected`) whose standard geometric
representation is reducible, `invariantsSubrepresentation (stdGeomRep cs)` is the unique maximal
proper subrepresentation and its quotient is irreducible. -/
theorem reducible_stdGeomRep_invariants_maximal_of_connected {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hconn : M.graph.Connected)
    (hred : ¬ (stdGeomRep cs).IsIrreducible) :
    ⊥ < invariantsSubrepresentation (stdGeomRep cs) ∧
      invariantsSubrepresentation (stdGeomRep cs) < ⊤ ∧
      (∀ U : Subrepresentation (stdGeomRep cs),
        U < ⊤ → U ≤ invariantsSubrepresentation (stdGeomRep cs)) ∧
      (invariantsSubrepresentation (stdGeomRep cs)).quotient.IsIrreducible := by
  have : Nonempty B := hconn.nonempty
  let e := stdGeomRepEquivGenGGRRep cs
  let iso := subrepOrderIsoOfEquiv e
  obtain ⟨hbot, htop, hmax, hirr⟩ := invariants_genGGRRep_maximal_of_not_isIrreducible cs
    (genOneCoeff M) (genEquiv_genOneCoeff_of_connected hconn)
    (by rwa [← isIrreducible_iff_of_equiv e])
  have hinv_eq := map_invariantsSubrepresentation_of_equiv e
  refine ⟨?_, ?_, fun U hU ↦ ?_, ?_⟩
  · rw [← iso.lt_iff_lt, hinv_eq]; simpa [iso] using hbot
  · rw [← iso.lt_iff_lt, hinv_eq]; simpa [iso] using htop
  · rw [← iso.le_iff_le, hinv_eq]; exact hmax (iso U) (iso.map_top ▸ (iso.lt_iff_lt).mpr hU)
  · exact (isIrreducible_iff_of_equiv
      (hinv_eq ▸ quotientEquivOfEquiv e (invariantsSubrepresentation (stdGeomRep cs)))).mpr hirr

end GeneralBourbaki

end Papers.arxiv_2306_12846
