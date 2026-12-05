module

public import Papers.arxiv_2307_01132.Basic
public import Papers.arxiv_2307_01132.EntireExtension
public import Papers.arxiv_2307_01132.InvertibleCase
public import Papers.arxiv_2307_01132.JordanBlock
public import Papers.arxiv_2307_01132.JordanInduction
public import PaperLib.Probability.Distributions.CramerDecomposition
public import PaperLib.Analysis.Complex.ZeroFreeOrder
public import PaperLib.LinearAlgebra.Eigenspace.Fitting
public import TauCeti.LinearAlgebra.End.JordanChain.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Main Characterization Theorem in `ℝⁿ`, Corollary 2.6, and Remark 2.7

Formalization of G.M. Feldman's main characterization results in
*On a characterization theorem in the space `ℝⁿ`* (`arXiv:2307.01132`,
`main.tex`, Section 2):

* **Corollary 2.6 (`co1`, `main.tex:352-357`)**:
  `exists_invariant_complement_supported_in_ker_add_complement`.
* **Remark 2.7 (`re1`, `main.tex:366-369`)**: `singular_of_ker_lt_rootSubspace`.
* **Theorem 2.1 (`th1`, `main.tex:143-147` & `370-469`)**: `heyde_characterization_rn`.
* **Theorem 2.1 converse (`main.tex:475-490`)**: `heyde_characterization_rn_converse`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01132

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

section Helpers

private lemma injective_iff_bijective_of_fd {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] (f : E →ₗ[𝕜] E) :
    Function.Injective f ↔ Function.Bijective f :=
  ⟨fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩, fun h ↦ h.1⟩

private lemma mapsTo_sub_smul_maxGenEigenspace {E : Type*} [AddCommGroup E]
    [Module ℝ E] (f : Module.End ℝ E) (μ : ℝ) :
    Set.MapsTo (f - μ • (1 : Module.End ℝ E))
      (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) := by
  intro x hx
  rw [SetLike.mem_coe, Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hk, map_zero]

private lemma isNilpotent_restrict_sub_smul_maxGenEigenspace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (f : Module.End ℝ E) (μ : ℝ) :
    IsNilpotent ((f - μ • (1 : Module.End ℝ E)).restrict
      (mapsTo_sub_smul_maxGenEigenspace f μ)) := by
  obtain ⟨N, _, _, hmax, _⟩ := f.exists_stable_genEigenspace_genEigenrange μ
  refine ⟨N, LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
  have hxN : x ∈ f.genEigenspace μ N := by rwa [← hmax]
  rw [Module.End.mem_genEigenspace_nat] at hxN
  have hpow : ∀ m : ℕ, (((f - μ • (1 : Module.End ℝ E)).restrict
      (mapsTo_sub_smul_maxGenEigenspace f μ) ^ m) ⟨x, hx⟩ : E) =
      ((f - μ • (1 : Module.End ℝ E)) ^ m) x := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
  rw [hpow N]; exact hxN

private lemma charFun_neg_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (y : E) :
    charFun (μ.map (-id)) y = charFun μ (-y) := by
  rw [show (-id : E → E) = Neg.neg from rfl, charFun_apply,
    integral_map (by fun_prop) (by fun_prop), charFun_apply]; congr with x; simp

end Helpers

section FittingJordanReduction

private lemma jordan_block_shift_balance
    {m : ℕ} {ν₁ ν₂ ρ : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {s₁ s₂ : EuclideanSpace ℝ (Fin m)}
    (hρ₁ : ν₁ ∗ Measure.dirac s₁ = ρ)
    (hρ₂ : ν₂ ∗ Measure.dirac s₂ = ρ)
    (hρ_supp : ρ (LinearMap.ker ((LinearMap.id :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) +
        jordanNegOneOp m) : Set (EuclideanSpace ℝ (Fin m)))ᶜ = 0)
    (hν_heyde : SatisfiesHeydeEq (jordanNegOneOp m) ν₁ ν₂) :
    s₁ + jordanNegOneOp m s₂ = 0 := by
  have hρ_adj : ∀ u : EuclideanSpace ℝ (Fin m),
      charFun ρ (LinearMap.adjoint (jordanNegOneOp m) u) = charFun ρ (-u) := fun u ↦ by
    rw [charFun_apply, charFun_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hρ_supp] with x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply,
      LinearMap.id_apply, add_eq_zero_iff_eq_neg'] at hx
    rw [LinearMap.adjoint_inner_right, hx, inner_neg_left, inner_neg_right]
  let d_i : EuclideanSpace ℝ (Fin m) := s₁ + jordanNegOneOp m s₂
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    ((MeasureTheory.continuous_charFun (μ := ν₁)).continuousAt (x := 0))
    (1 / 2 : ℝ) (by norm_num)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    ((MeasureTheory.continuous_charFun (μ := ν₂)).continuousAt (x := 0))
    (1 / 2 : ℝ) (by norm_num)
  let δ : ℝ := min δ₁ δ₂; have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hne0 : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ < δ →
      charFun ν₁ w ≠ 0 ∧ charFun ν₂ w ≠ 0 := fun w hw ↦ by
    have hd1 := hδ₁ (by rw [dist_zero_right]; exact hw.trans_le (min_le_left _ _))
    have hd2 := hδ₂ (by rw [dist_zero_right]; exact hw.trans_le (min_le_right _ _))
    rw [charFun_zero, probReal_univ, Complex.ofReal_one, Complex.dist_eq] at hd1 hd2
    exact ⟨fun hz ↦ by rw [hz, zero_sub, norm_neg, norm_one] at hd1; linarith,
      fun hz ↦ by rw [hz, zero_sub, norm_neg, norm_one] at hd2; linarith⟩
  let Cw : ℝ := ‖d_i‖ + ‖LinearMap.adjoint (jordanNegOneOp m) d_i‖ + 1
  have hCw_pos : 0 < Cw := by positivity
  refine inner_self_eq_zero.mp (eq_zero_of_cexp_two_mul_eq_one (δ := δ / Cw) (by positivity)
    fun t ht0 htδ ↦ ?_)
  have hlt : ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ ≤ Cw → ‖t • z‖ < δ := fun z hz ↦ by
    rw [norm_smul, Real.norm_of_nonneg ht0.le]; nlinarith [div_mul_cancel₀ δ hCw_pos.ne']
  have hv : ‖t • d_i‖ < δ := hlt d_i
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) zero_le_one)
  have hadj_v : ‖LinearMap.adjoint (jordanNegOneOp m) (t • d_i)‖ < δ := by
    rw [map_smul]; exact hlt _
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) zero_le_one)
  have he1 : charFun (ν₁ ∗ Measure.dirac s₁) (t • d_i) *
      charFun (ν₂ ∗ Measure.dirac s₂) (LinearMap.adjoint (jordanNegOneOp m) (t • d_i)) =
      charFun (ν₁ ∗ Measure.dirac s₁) (-(t • d_i)) *
      charFun (ν₂ ∗ Measure.dirac s₂) (-LinearMap.adjoint (jordanNegOneOp m) (t • d_i)) := by
    rw [hρ₁, hρ₂, hρ_adj, ← map_neg, hρ_adj, neg_neg, mul_comm]
  have he2 := hν_heyde 0 (t • d_i)
  rw [zero_add, zero_add, zero_sub, zero_sub] at he2
  have hphase : ∀ u : EuclideanSpace ℝ (Fin m), Complex.exp ((⟪s₁, u⟫ : ℂ) * I) *
      Complex.exp ((⟪s₂, LinearMap.adjoint (jordanNegOneOp m) u⟫ : ℂ) * I) =
      Complex.exp ((⟪d_i, u⟫ : ℂ) * I) := fun u ↦ by
    rw [← Complex.exp_add, LinearMap.adjoint_inner_right, ← add_mul, ← Complex.ofReal_add,
      ← inner_add_left]
  have he1' : (charFun ν₁ (t • d_i) *
      charFun ν₂ (LinearMap.adjoint (jordanNegOneOp m) (t • d_i))) *
      Complex.exp ((⟪d_i, t • d_i⟫ : ℂ) * I) =
      (charFun ν₁ (-(t • d_i)) *
      charFun ν₂ (-LinearMap.adjoint (jordanNegOneOp m) (t • d_i))) *
      Complex.exp ((⟪d_i, -(t • d_i)⟫ : ℂ) * I) := by
    rw [← hphase (t • d_i), ← hphase (-(t • d_i))]
    calc _ = charFun (ν₁ ∗ Measure.dirac s₁) (t • d_i) *
            charFun (ν₂ ∗ Measure.dirac s₂)
              (LinearMap.adjoint (jordanNegOneOp m) (t • d_i)) := by
          rw [charFun_conv, charFun_conv, charFun_dirac, charFun_dirac]; ring
      _ = charFun (ν₁ ∗ Measure.dirac s₁) (-(t • d_i)) *
            charFun (ν₂ ∗ Measure.dirac s₂)
              (-LinearMap.adjoint (jordanNegOneOp m) (t • d_i)) := he1
      _ = _ := by
          rw [charFun_conv, charFun_conv, charFun_dirac, charFun_dirac, map_neg]; ring
  rw [inner_neg_right, Complex.ofReal_neg, neg_mul, he2] at he1'
  have hprod_ne : charFun ν₁ (-(t • d_i)) *
      charFun ν₂ (-LinearMap.adjoint (jordanNegOneOp m) (t • d_i)) ≠ 0 :=
    mul_ne_zero (hne0 _ (by rwa [norm_neg])).1 (hne0 _ (by rwa [norm_neg])).2
  have hmul := congrArg (· * Complex.exp ((⟪d_i, t • d_i⟫ : ℂ) * I))
    (mul_left_cancel₀ hprod_ne he1')
  simp only [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, real_inner_smul_right] at hmul
  have hexp : (((t * ⟪d_i, d_i⟫ : ℝ) : ℂ) * I + ((t * ⟪d_i, d_i⟫ : ℝ) : ℂ) * I) =
      ((2 * t * ⟪d_i, d_i⟫ : ℝ) : ℂ) * I := by
    push_cast; ring
  rwa [hexp] at hmul

/-- **Corollary 2.6 (`co1`, `main.tex:352-357`).** Let `α` be an invertible linear operator on a
finite-dimensional real inner-product space `E` with `K = ker(I + α) ≠ ⊥`, and let `ξ₁, ξ₂` be
independent `E`-valued random vectors such that the conditional distribution of `L₂ = ξ₁ + α ξ₂`
given `L₁ = ξ₁ + ξ₂` is symmetric. Then there exist an `α`-invariant subspace `G` with
`Disjoint K G` and `I + α` injective on `G`, and shifts `τ₁ = (P.map ξ₁) ∗ dirac t₁` and
`τ₂ = (P.map ξ₂) ∗ dirac t₂` supported in `K ⊔ G` that preserve conditional symmetry. -/
theorem exists_invariant_complement_supported_in_ker_add_complement
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (α : E ≃ₗ[ℝ] E)
    (_hK : LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) ≠ ⊥)
    {ξ₁ ξ₂ : Ω → E} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (G : Submodule ℝ E) (t₁ t₂ : E) (τ₁ τ₂ : Measure E),
      IsProbabilityMeasure τ₁ ∧ IsProbabilityMeasure τ₂ ∧
      (∀ x ∈ G, α x ∈ G) ∧
      Disjoint (LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap)) G ∧
      (∀ x ∈ G, ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) x = 0 → x = 0) ∧
      (P.map ξ₁) ∗ Measure.dirac t₁ = τ₁ ∧
      (P.map ξ₂) ∗ Measure.dirac t₂ = τ₂ ∧
      τ₁ ((LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) ⊔ G : Submodule ℝ E) :
        Set E)ᶜ = 0 ∧
      τ₂ ((LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) ⊔ G : Submodule ℝ E) :
        Set E)ᶜ = 0 ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {η₁ η₂ : Ω' → E},
        Measurable η₁ → Measurable η₂ → IndepFun η₁ η₂ P' →
        P'.map η₁ = τ₁ → P'.map η₂ = τ₂ →
        IsCondDistribSymmetric (fun ω ↦ η₁ ω + α (η₂ ω)) (fun ω ↦ η₁ ω + η₂ ω) P' := by
  let T : Module.End ℝ E := (LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap
  have hT_eq : T = α.toLinearMap - (-1 : ℝ) • (1 : Module.End ℝ E) := by ext x; simp [T, add_comm]
  let K : Submodule ℝ E := LinearMap.ker T
  let F : Submodule ℝ E := Module.End.maxGenEigenspace α.toLinearMap (-1)
  let G : Submodule ℝ E := Module.End.genEigenrange α.toLinearMap (-1) ⊤
  have hFG := Module.End.isCompl_maxGenEigenspace_genEigenrange_top α.toLinearMap (-1)
  have hKF : K ≤ F := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx; rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by rw [pow_one, ← hT_eq]; exact hx⟩
  have hG_inv : ∀ x ∈ G, α x ∈ G :=
    Module.End.mapsTo_genEigenrange_of_comm (Commute.refl α.toLinearMap) (-1) ⊤
  have hG_inj : ∀ x ∈ G, T x = 0 → x = 0 := fun x hx hTx ↦ by
    have h0 : ((α.toLinearMap - (-1 : ℝ) • (1 : Module.End ℝ E)).restrict
        (Module.End.mapsTo_sub_smul_genEigenrange_top α.toLinearMap (-1)) ⟨x, hx⟩) =
        ((α.toLinearMap - (-1 : ℝ) • (1 : Module.End ℝ E)).restrict
        (Module.End.mapsTo_sub_smul_genEigenrange_top α.toLinearMap (-1)) 0) :=
      Subtype.ext (by
        simp only [LinearMap.restrict_apply, ← hT_eq, Submodule.coe_zero, map_zero]
        exact hTx)
    exact congrArg Subtype.val
      ((Module.End.bijective_restrict_sub_smul_genEigenrange_top α.toLinearMap (-1)).1 h0)
  obtain ⟨ι, _, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis
    (isNilpotent_restrict_sub_smul_maxGenEigenspace α.toLinearMap (-1))
  let idJ (m : ℕ) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.id + jordanNegOneOp m
  let eFG : (F × G) ≃ₗ[ℝ] E := Submodule.prodEquivOfIsCompl F G hFG
  let projF : E →ₗ[ℝ] F := (LinearMap.fst ℝ F G).comp eFG.symm.toLinearMap
  let projG : E →ₗ[ℝ] G := (LinearMap.snd ℝ F G).comp eFG.symm.toLinearMap
  let Φ : (i : ι) → EuclideanSpace ℝ (Fin (c.len i)) →ₗ[ℝ] E := fun i ↦
    { toFun := fun u ↦ ∑ r : Fin (c.len i), u r • (c.basis ⟨i, Fin.rev r⟩ : E)
      map_add' := fun u v ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let projChain : (i : ι) → E →ₗ[ℝ] EuclideanSpace ℝ (Fin (c.len i)) := fun i ↦
    { toFun := fun x ↦ WithLp.toLp 2 fun r : Fin (c.len i) ↦ c.basis.repr (projF x) ⟨i, Fin.rev r⟩
      map_add' := fun x y ↦ by ext r; simp only [map_add, Finsupp.add_apply, PiLp.add_apply]
      map_smul' := fun a x ↦ by
        ext r; simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, PiLp.smul_apply,
          RingHom.id_apply] }
  have hΦ_single : ∀ (i : ι) (r : Fin (c.len i)),
      Φ i (EuclideanSpace.single r (1 : ℝ)) = (c.basis ⟨i, Fin.rev r⟩ : E) := fun i r ↦ by
    dsimp [Φ]; rw [Finset.sum_eq_single r] <;> simp +contextual
  have hΦ_intertwine : ∀ (i : ι) (u : EuclideanSpace ℝ (Fin (c.len i))),
      α (Φ i u) = Φ i (jordanNegOneOp (c.len i) u) := by
    intro i u
    have hu : u = ∑ r : Fin (c.len i), u r • EuclideanSpace.single r (1 : ℝ) := by
      ext s; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single s]
      · simp [EuclideanSpace.single]
      · intro j _ hjs; simp [EuclideanSpace.single, hjs]
      · intro hm; exact False.elim (hm (Finset.mem_univ s))
    conv_lhs => rw [hu, map_sum, map_sum]
    conv_rhs => rw [hu, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; simp only [map_smul]; congr 1
    rw [hΦ_single]; have hval := congrArg Subtype.val (c.apply_basis i (Fin.rev r))
    simp only [LinearMap.restrict_apply, neg_smul, one_smul, sub_neg_eq_add, add_comm] at hval
    by_cases hr0 : 0 < (r : ℕ)
    · have hrev_lt : 1 + (Fin.rev r : ℕ) < c.len i := by rw [Fin.val_rev]; omega
      rw [dite_eq_left hrev_lt] at hval; let r' : Fin (c.len i) := ⟨(r : ℕ) - 1, by omega⟩
      have hrev_r' : Fin.rev r' = ⟨1 + (Fin.rev r : ℕ), hrev_lt⟩ := by
        ext; simp only [Fin.val_rev, r']; omega
      have hop : jordanNegOneOp (c.len i) (EuclideanSpace.single r (1 : ℝ)) =
          EuclideanSpace.single r' (1 : ℝ) - EuclideanSpace.single r (1 : ℝ) := by
        ext j
        simp only [jordanNegOneOp_apply, PiLp.sub_apply, PiLp.single_apply, Fin.ext_iff]
        split_ifs <;> try (exfalso; dsimp [r'] at *; omega)
        all_goals ring
      rw [hop, map_sub, hΦ_single, hΦ_single, hrev_r']; exact eq_sub_of_add_eq hval
    · rw [dite_eq_right (by rw [Fin.val_rev]; omega), ZeroMemClass.coe_zero] at hval
      have hop : jordanNegOneOp (c.len i) (EuclideanSpace.single r (1 : ℝ)) =
          -EuclideanSpace.single r (1 : ℝ) := by
        ext j
        simp only [jordanNegOneOp_apply, PiLp.neg_apply, PiLp.single_apply, Fin.ext_iff]
        split_ifs <;> try (exfalso; omega)
        all_goals ring
      rw [hop, map_neg, hΦ_single]; exact eq_neg_of_add_eq_zero_left hval
  have hπ_Φ : ∀ (i i' : ι) (u : EuclideanSpace ℝ (Fin (c.len i'))),
      (∀ h : i' = i, projChain i (Φ i' u) = h ▸ u) ∧
      (i' ≠ i → projChain i (Φ i' u) = 0) := by
    intro i i' u
    have hmemF : Φ i' u ∈ F := by
      dsimp [Φ]; exact sum_mem fun r _ ↦ F.smul_mem (u r) (c.basis ⟨i', Fin.rev r⟩).2
    have hproj : projF (Φ i' u) = ⟨Φ i' u, hmemF⟩ := by
      dsimp [projF, eFG]
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left F G hFG ⟨Φ i' u, hmemF⟩]
    have hval : (⟨Φ i' u, hmemF⟩ : F) = ∑ r : Fin (c.len i'), u r • c.basis ⟨i', Fin.rev r⟩ := by
      ext; simp [Φ]
    have hcoord : ∀ s : Fin (c.len i), projChain i (Φ i' u) s = ∑ r : Fin (c.len i'), u r *
        (Finsupp.single (⟨i', Fin.rev r⟩ : Σ k, Fin (c.len k)) (1 : ℝ)) ⟨i, Fin.rev s⟩ := by
      intro s; dsimp [projChain]; rw [hproj, hval, map_sum]
      induction (Finset.univ : Finset (Fin (c.len i'))) using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih,
            map_smul, Finsupp.smul_apply, smul_eq_mul, c.basis.repr_self]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h; ext s; rw [hcoord s, Finset.sum_eq_single s]
      · simp
      · intro r _ hrs
        have hne : (⟨i', Fin.rev r⟩ : Σ k, Fin (c.len k)) ≠ ⟨i', Fin.rev s⟩ :=
          fun hm ↦ hrs (Fin.rev_injective (eq_of_heq (Sigma.mk.inj hm).2))
        rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ s))
    · ext s; rw [hcoord s]; simp only [PiLp.zero_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (⟨i', Fin.rev r⟩ : Σ k, Fin (c.len k)) ≠ ⟨i, Fin.rev s⟩ :=
        fun hm ↦ h (Sigma.mk.inj hm).1
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
  have hdecomp : ∀ x : E, x = (∑ i : ι, Φ i (projChain i x)) + (projG x : E) := fun x ↦ by
    have hxFG : x = (projF x : E) + (projG x : E) := by
      have h1 := eFG.apply_symm_apply x; dsimp [eFG, projF, projG] at h1 ⊢
      exact h1.symm
    have hval := congrArg Subtype.val (c.basis.sum_repr (projF x)).symm
    rw [Submodule.coe_sum, Fintype.sum_sigma] at hval
    simp only [Submodule.coe_smul] at hval
    conv_lhs => rw [hxFG, hval]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [Φ, projChain]
    exact (Equiv.sum_comp Fin.revPerm (fun j : Fin (c.len i) ↦
      c.basis.repr (projF x) ⟨i, j⟩ • (c.basis ⟨i, j⟩ : E))).symm
  have hπ_comm : ∀ i : ι,
      projChain i ∘ₗ α.toLinearMap = jordanNegOneOp (c.len i) ∘ₗ projChain i := fun i ↦ by
    ext x; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    nth_rw 1 [hdecomp x]; rw [map_add, map_sum, map_add, map_sum]
    have hG_zero : projChain i (α (projG x : E)) = 0 := by
      have hfst : projF (α (projG x : E)) = 0 := by
        change (LinearMap.fst ℝ F G)
          (eFG.symm (↑(⟨α (projG x : E), hG_inv _ (projG x).2⟩ : G) : E)) = 0
        dsimp [eFG]
        rw [Submodule.prodEquivOfIsCompl_symm_apply_right F G hFG
          ⟨α (projG x : E), hG_inv _ (projG x).2⟩]
      dsimp [projChain]; rw [hfst]; ext r; simp
    rw [hG_zero, add_zero, Finset.sum_eq_single i]
    · rw [hΦ_intertwine, (hπ_Φ i i _).1 rfl]
    · intro i' _ hi'; rw [hΦ_intertwine, (hπ_Φ i i' _).2 hi']
    · intro hm; exact False.elim (hm (Finset.mem_univ i))
  have hmem_KG : ∀ x : E,
      (∀ (i : ι), 2 ≤ c.len i → projChain i x ∈ LinearMap.ker (idJ (c.len i))) → x ∈ K ⊔ G := by
    intro x hker; rw [hdecomp x]; refine Submodule.add_mem_sup (sum_mem fun i _ ↦ ?_) (projG x).2
    rw [LinearMap.mem_ker, show T (Φ i (projChain i x)) = Φ i (idJ (c.len i) (projChain i x)) by
      dsimp [T, idJ]; simp [map_add, hΦ_intertwine]]
    by_cases hi2 : 2 ≤ c.len i
    · have h0 := hker i hi2; rw [LinearMap.mem_ker] at h0; rw [h0, map_zero]
    · have hi1 : c.len i = 1 := by have := c.len_pos i; omega
      have h0 : idJ (c.len i) (projChain i x) = 0 := by
        ext r; simp [idJ, jordanNegOneOp_apply, hi1]
      rw [h0, map_zero]
  let μ₁ : Measure E := P.map ξ₁; let μ₂ : Measure E := P.map ξ₂
  have _ : IsProbabilityMeasure μ₁ := inferInstance
  have _ : IsProbabilityMeasure μ₂ := inferInstance
  have hheyde := (isCondDistribSymmetric_iff_satisfiesHeydeEq α hξ₁ hξ₂ hind).mp hsymm
  have hblock : ∀ (i : ι) (hi : 2 ≤ c.len i),
      ∃ (s₁ s₂ : EuclideanSpace ℝ (Fin (c.len i)))
        (ρ : Measure (EuclideanSpace ℝ (Fin (c.len i)))),
        IsProbabilityMeasure ρ ∧ (μ₁.map (projChain i)) ∗ Measure.dirac s₁ = ρ ∧
        (μ₂.map (projChain i)) ∗ Measure.dirac s₂ = ρ ∧
        ρ (LinearMap.ker (idJ (c.len i)) : Set (EuclideanSpace ℝ (Fin (c.len i))))ᶜ = 0 ∧
        s₁ + jordanNegOneOp (c.len i) s₂ = 0 := by
    intro i hi
    have hπ_meas : Measurable (projChain i) :=
      (projChain i).continuous_of_finiteDimensional.measurable
    have hind_i := hind.comp hπ_meas hπ_meas
    let ν₁ := μ₁.map (projChain i); let ν₂ := μ₂.map (projChain i)
    have _ : IsProbabilityMeasure ν₁ := inferInstance
    have _ : IsProbabilityMeasure ν₂ := inferInstance
    have hν_heyde := satisfiesHeydeEq_map_of_comm (hπ_comm i) hheyde
    have hheyde_i : SatisfiesHeydeEq (jordanNegOneOp (c.len i))
        (P.map (projChain i ∘ ξ₁)) (P.map (projChain i ∘ ξ₂)) := by
      rwa [← Measure.map_map hπ_meas hξ₁, ← Measure.map_map hπ_meas hξ₂]
    obtain ⟨s₁, s₂, ρ, hρ_prob, hρ₁, hρ₂, hρ_supp, _⟩ :=
      exists_shift_supported_in_ker_jordanNegOneOp.{_, 0} hi (hπ_meas.comp hξ₁) (hπ_meas.comp hξ₂)
        hind_i ((isCondDistribSymmetric_iff_satisfiesHeydeEq (jordanNegOneEquiv (c.len i))
          (hπ_meas.comp hξ₁) (hπ_meas.comp hξ₂) hind_i).mpr hheyde_i)
    rw [← Measure.map_map hπ_meas hξ₁] at hρ₁; rw [← Measure.map_map hπ_meas hξ₂] at hρ₂
    exact ⟨s₁, s₂, ρ, hρ_prob, hρ₁, hρ₂, hρ_supp,
      jordan_block_shift_balance hρ₁ hρ₂ hρ_supp hν_heyde⟩
  let s₁_fn : (i : ι) → EuclideanSpace ℝ (Fin (c.len i)) := fun i ↦
    if hi : 2 ≤ c.len i then (hblock i hi).choose else 0
  let s₂_fn : (i : ι) → EuclideanSpace ℝ (Fin (c.len i)) := fun i ↦
    if hi : 2 ≤ c.len i then (hblock i hi).choose_spec.choose else 0
  have hs_spec : ∀ (i : ι) (hi : 2 ≤ c.len i),
      ∃ ρ : Measure (EuclideanSpace ℝ (Fin (c.len i))),
        IsProbabilityMeasure ρ ∧ (μ₁.map (projChain i)) ∗ Measure.dirac (s₁_fn i) = ρ ∧
        (μ₂.map (projChain i)) ∗ Measure.dirac (s₂_fn i) = ρ ∧
        ρ (LinearMap.ker (idJ (c.len i)) : Set (EuclideanSpace ℝ (Fin (c.len i))))ᶜ = 0 ∧
        s₁_fn i + jordanNegOneOp (c.len i) (s₂_fn i) = 0 := fun i hi ↦ by
    dsimp [s₁_fn, s₂_fn]; rw [dite_eq_left hi, dite_eq_left hi]
    exact (hblock i hi).choose_spec.choose_spec
  let t₁ : E := ∑ i : ι, Φ i (s₁_fn i); let t₂ : E := ∑ i : ι, Φ i (s₂_fn i)
  let τ₁ : Measure E := μ₁ ∗ Measure.dirac t₁; let τ₂ : Measure E := μ₂ ∗ Measure.dirac t₂
  have _ : IsProbabilityMeasure τ₁ := inferInstance
  have _ : IsProbabilityMeasure τ₂ := inferInstance
  have ht_rel : t₁ + α.toLinearMap t₂ = 0 := by
    dsimp [t₁, t₂]; rw [map_sum, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hΦ_intertwine, ← map_add]
    by_cases hi : 2 ≤ c.len i
    · obtain ⟨_, _, _, _, _, hsum0⟩ := hs_spec i hi; rw [hsum0, map_zero]
    · simp [s₁_fn, s₂_fn, hi]
  have hπ_sum : ∀ (s : (i : ι) → EuclideanSpace ℝ (Fin (c.len i))) (i : ι),
      projChain i (∑ k : ι, Φ k (s k)) = s i := fun s i ↦ by
    rw [map_sum, Finset.sum_eq_single i]
    · rw [(hπ_Φ i i _).1 rfl]
    · intro i' _ hi'; rw [(hπ_Φ i i' _).2 hi']
    · intro hm; exact False.elim (hm (Finset.mem_univ i))
  have hτ_supp : ∀ (μ : Measure E) [IsProbabilityMeasure μ] (t : E)
      (hρ_eq : ∀ (i : ι) (hi : 2 ≤ c.len i), ((μ.map (projChain i)) ∗ Measure.dirac (projChain i t))
        (LinearMap.ker (idJ (c.len i)) : Set (EuclideanSpace ℝ (Fin (c.len i))))ᶜ = 0),
      (μ ∗ Measure.dirac t) ((K ⊔ G : Submodule ℝ E) : Set E)ᶜ = 0 := fun μ _ t hρ_eq ↦ by
    have hsub : ((K ⊔ G : Submodule ℝ E) : Set E)ᶜ ⊆
        ⋃ (i : ι) (_ : 2 ≤ c.len i), {x : E | projChain i x ∉ LinearMap.ker (idJ (c.len i))} := by
      intro x hx; simp only [Set.mem_compl_iff, SetLike.mem_coe] at hx
      by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnot
      exact hx (hmem_KG x hnot)
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun hi ↦ ?_)
    have hmap_conv : (μ ∗ Measure.dirac t).map (projChain i) =
        (μ.map (projChain i)) ∗ Measure.dirac (projChain i t) := by
      have hmeas : Measurable (projChain i) :=
        (projChain i).continuous_of_finiteDimensional.measurable
      rw [Measure.conv_dirac, Measure.conv_dirac,
        Measure.map_map hmeas (measurable_add_const t),
        Measure.map_map (measurable_add_const _) hmeas]
      congr 1; ext x : 1; exact map_add (projChain i) x t
    change (μ ∗ Measure.dirac t)
      ((projChain i) ⁻¹' (LinearMap.ker (idJ (c.len i)) : Set _)ᶜ) = 0
    rw [← Measure.map_apply (projChain i).continuous_of_finiteDimensional.measurable
      (Submodule.isClosed_of_finiteDimensional _).isOpen_compl.measurableSet, hmap_conv]
    exact hρ_eq i hi
  have hτ₁_supp : τ₁ ((K ⊔ G : Submodule ℝ E) : Set E)ᶜ = 0 := by
    dsimp only [τ₁]
    exact hτ_supp μ₁ t₁ fun i hi ↦ by
      obtain ⟨ρ, _, hρ₁, _, hρ_supp, _⟩ := hs_spec i hi; rw [hπ_sum s₁_fn i, hρ₁]; exact hρ_supp
  have hτ₂_supp : τ₂ ((K ⊔ G : Submodule ℝ E) : Set E)ᶜ = 0 := by
    dsimp only [τ₂]
    exact hτ_supp μ₂ t₂ fun i hi ↦ by
      obtain ⟨ρ, _, _, hρ₂, hρ_supp, _⟩ := hs_spec i hi; rw [hπ_sum s₂_fn i, hρ₂]; exact hρ_supp
  refine ⟨G, t₁, t₂, τ₁, τ₂, (by dsimp [τ₁]; infer_instance), (by dsimp [τ₂]; infer_instance),
    hG_inv, hFG.disjoint.mono_left hKF, hG_inj,
    (by dsimp only [τ₁, μ₁]), (by dsimp only [τ₂, μ₂]),
    hτ₁_supp, hτ₂_supp, ?_⟩
  intro Ω' _ P' _ η₁ η₂ hη₁ hη₂ hind' hmap₁ hmap₂
  rw [isCondDistribSymmetric_iff_satisfiesHeydeEq α hη₁ hη₂ hind', hmap₁, hmap₂]
  exact (satisfiesHeydeEq_conv_dirac_iff α.toLinearMap μ₁ μ₂ ht_rel).mpr hheyde

/-- **Remark 2.7 (`re1`, `main.tex:366-369`).** Under the assumptions of Theorem 2.1, if
`K = ker(I + α) ≠ ⊥` and `K` is strictly smaller than the generalized `(-1)`-eigenspace
`ker((I + α) ^ dim E)`, then suitable shifts of `P.map ξ₁` and `P.map ξ₂` are supported in a
proper linear subspace `W < ⊤` of `E` (hence `P.map ξ₁` and `P.map ξ₂` are singular). -/
theorem singular_of_ker_lt_rootSubspace
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (α : E ≃ₗ[ℝ] E)
    (hK : LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) ≠ ⊥)
    (hlt : LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) <
      LinearMap.ker (((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) ^ Module.finrank ℝ E))
    {ξ₁ ξ₂ : Ω → E} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (W : Submodule ℝ E) (t₁ t₂ : E),
      W < ⊤ ∧
      ((P.map ξ₁) ∗ Measure.dirac t₁) (W : Set E)ᶜ = 0 ∧
      ((P.map ξ₂) ∗ Measure.dirac t₂) (W : Set E)ᶜ = 0 := by
  obtain ⟨G, t₁, t₂, τ₁, τ₂, _, _, hG_inv, _, hG_inj, hτ₁_eq, hτ₂_eq, hτ₁_supp, hτ₂_supp, _⟩ :=
    exists_invariant_complement_supported_in_ker_add_complement.{_, _, 0} α hK hξ₁ hξ₂ hind hsymm
  let T : Module.End ℝ E := (LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap
  refine ⟨LinearMap.ker T ⊔ G, t₁, t₂, ?_, hτ₁_eq.symm ▸ hτ₁_supp, hτ₂_eq.symm ▸ hτ₂_supp⟩
  rw [lt_top_iff_ne_top]; intro htop
  have hTy_G : ∀ y ∈ G, T y ∈ G := fun y hy ↦ G.add_mem hy (hG_inv y hy)
  have hpow_zero : ∀ (m : ℕ) (y : E), y ∈ G → (T ^ m) y = 0 → y = 0 := fun m ↦ by
    induction m with
    | zero => intro y _ hy0; simpa using hy0
    | succ m ih =>
        intro y hyG hy0; rw [pow_succ, mul_apply_eq_comp] at hy0
        exact hG_inj y hyG (ih (T y) (hTy_G y hyG) hy0)
  obtain ⟨v, hv_mem, hv_not_K⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨k, hk, g, hg, hkg⟩ :=
    Submodule.mem_sup.mp (show v ∈ (LinearMap.ker T ⊔ G : Submodule ℝ E) by rw [htop]; trivial)
  have hg_ker : (T ^ Module.finrank ℝ E) g = 0 := by
    have hsub : g ∈ LinearMap.ker (T ^ Module.finrank ℝ E) := by
      rw [show g = v - k by rw [← hkg]; abel]; exact Submodule.sub_mem _ hv_mem (hlt.le hk)
    rwa [LinearMap.mem_ker] at hsub
  have hg0 : g = 0 := hpow_zero (Module.finrank ℝ E) g hg hg_ker
  rw [hg0, add_zero] at hkg; exact hv_not_K (hkg ▸ hk)

end FittingJordanReduction

section ProductQuadrature

private lemma entire_pi_eq_of_eq_ofReal {q : ℕ} {f g : (Fin q → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (heq : ∀ s : EuclideanSpace ℝ (Fin q),
      f (fun j ↦ (s j : ℂ)) = g (fun j ↦ (s j : ℂ))) : f = g := by
  have hind : ∀ (k : ℕ) (hk : k ≤ q) (z : Fin q → ℂ),
      (∀ j : Fin q, k ≤ (j : ℕ) → ∃ r : ℝ, z j = (r : ℂ)) → f z = g z := by
    intro k; induction k with
    | zero =>
        intro _ z hz; choose r hr using fun j : Fin q ↦ hz j (Nat.zero_le _)
        exact (show z = fun j ↦ ((WithLp.toLp 2 r : EuclideanSpace ℝ (Fin q)) j : ℂ) from
          funext hr) ▸ heq _
    | succ k ih =>
        intro hk z hz; let idx : Fin q := ⟨k, hk⟩
        have hupd : Differentiable ℂ (fun w : ℂ ↦ Function.update z idx w) := by
          rw [differentiable_pi]; intro j; by_cases hji : j = idx
          · subst hji; simp
          · simp [Function.update_of_ne hji, differentiable_const]
        have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (0 : ℂ),
            f (Function.update z idx w) = g (Function.update z idx w) := by
          have hofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht
          exact hofReal.frequently ((Filter.Eventually.of_forall fun t : ℝ ↦
            ih (Nat.le_of_succ_le hk) (Function.update z idx (t : ℂ)) fun j hj ↦ by
              by_cases hji : j = idx
              · subst hji; exact ⟨t, Function.update_self _ _ _⟩
              · rw [Function.update_of_ne hji]
                exact hz j (by have : (j : ℕ) ≠ k := fun h ↦ hji (Fin.ext h); omega)).frequently)
        simpa [Function.update_eq_self] using
          (Complex.analyticOnNhd_univ_iff_differentiable.mpr
            (hf.comp hupd)).eqOn_of_preconnected_of_frequently_eq
            (Complex.analyticOnNhd_univ_iff_differentiable.mpr (hg.comp hupd))
            isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq (Set.mem_univ (z idx))
  ext z; exact hind q le_rfl z fun j hj ↦ False.elim (Nat.not_lt_of_ge hj j.2)

private lemma cexp_quadratic_eq_imp_coeff_eq {a₀ a₁ a₂ b₀ b₁ b₂ : ℂ}
    (h : ∀ t : ℂ,
      Complex.exp (a₀ + a₁ * t + a₂ * t ^ 2) = Complex.exp (b₀ + b₁ * t + b₂ * t ^ 2)) :
    Complex.exp a₀ = Complex.exp b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have h0 : Complex.exp a₀ = Complex.exp b₀ := by simpa using h 0
  have hd_at : ∀ (c₀ c₁ c₂ t : ℂ),
      HasDerivAt (fun w : ℂ ↦ Complex.exp (c₀ + c₁ * w + c₂ * w ^ 2))
        (Complex.exp (c₀ + c₁ * t + c₂ * t ^ 2) * (c₁ + 2 * c₂ * t)) t := fun c₀ c₁ c₂ t ↦ by
    have h01 : HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w) c₁ t := by
      simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀
    have h2 : HasDerivAt (fun w : ℂ ↦ c₂ * w ^ 2) (2 * c₂ * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul c₂ using 1; ring
    exact (h01.fun_add h2).cexp
  have hfun := funext h
  have hd1 : Complex.exp a₀ * a₁ = Complex.exp b₀ * b₁ := by
    have h1 := congrArg (fun f : ℂ → ℂ ↦ deriv f 0) hfun
    rw [(hd_at a₀ a₁ a₂ 0).deriv, (hd_at b₀ b₁ b₂ 0).deriv] at h1; simpa using h1
  have ha₁ : a₁ = b₁ := mul_left_cancel₀ (Complex.exp_ne_zero b₀) (h0 ▸ hd1)
  have hd2_fun : (fun t : ℂ ↦ Complex.exp (a₀ + a₁ * t + a₂ * t ^ 2) * (a₁ + 2 * a₂ * t)) =
      (fun t : ℂ ↦ Complex.exp (b₀ + b₁ * t + b₂ * t ^ 2) * (b₁ + 2 * b₂ * t)) :=
    funext fun t ↦ by rw [← (hd_at a₀ a₁ a₂ t).deriv, ← (hd_at b₀ b₁ b₂ t).deriv, hfun]
  have hd2_at : ∀ c₀ c₁ c₂ : ℂ,
      HasDerivAt (fun t : ℂ ↦ Complex.exp (c₀ + c₁ * t + c₂ * t ^ 2) * (c₁ + 2 * c₂ * t))
        (Complex.exp c₀ * (c₁ ^ 2 + 2 * c₂)) 0 := fun c₀ c₁ c₂ ↦ by
    have hlin : HasDerivAt (fun t : ℂ ↦ c₁ + 2 * c₂ * t) (2 * c₂) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * c₂)).const_add c₁
    convert (hd_at c₀ c₁ c₂ 0).fun_mul hlin using 1
    simp; ring
  have hd2 : Complex.exp a₀ * (a₁ ^ 2 + 2 * a₂) = Complex.exp b₀ * (b₁ ^ 2 + 2 * b₂) := by
    have h2 := congrArg (fun f : ℂ → ℂ ↦ deriv f 0) hd2_fun
    rw [(hd2_at a₀ a₁ a₂).deriv, (hd2_at b₀ b₁ b₂).deriv] at h2; exact h2
  have hd2' : Complex.exp b₀ * (b₁ ^ 2 + 2 * a₂) = Complex.exp b₀ * (b₁ ^ 2 + 2 * b₂) := by
    rwa [h0, ha₁] at hd2
  have hcancel : b₁ ^ 2 + 2 * a₂ = b₁ ^ 2 + 2 * b₂ :=
    mul_left_cancel₀ (Complex.exp_ne_zero b₀) hd2'
  exact ⟨h0, ha₁, mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination hcancel)⟩

private lemma solve_product_heyde_eq {p q : ℕ}
    (β_G : EuclideanSpace ℝ (Fin q) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin q))
    (hinv_G : Function.Bijective
      ((LinearMap.id : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) +
        β_G.toLinearMap))
    (μ₁ μ₂ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hheyde : ∀ (u₁ v₁ : EuclideanSpace ℝ (Fin p)) (u₂ v₂ : EuclideanSpace ℝ (Fin q)),
      charFun μ₁ (WithLp.toLp 2 (u₁ + v₁, u₂ + v₂)) *
        charFun μ₂ (WithLp.toLp 2 (u₁ - v₁, u₂ + LinearMap.adjoint β_G.toLinearMap v₂)) =
      charFun μ₁ (WithLp.toLp 2 (u₁ - v₁, u₂ - v₂)) *
        charFun μ₂ (WithLp.toLp 2 (u₁ + v₁, u₂ - LinearMap.adjoint β_G.toLinearMap v₂))) :
    ∃ (γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin q))) (ω : Measure (EuclideanSpace ℝ (Fin p)))
      (b₁ b₂ : EuclideanSpace ℝ (Fin q)),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧
      γ₁.map (-id) = γ₁ ∧ γ₂.map (-id) = γ₂ ∧
      IsProbabilityMeasure ω ∧
      b₁ + β_G b₂ = 0 ∧
      μ₁ = ((ω.prod γ₁).map (WithLp.toLp 2)) ∗ Measure.dirac (WithLp.toLp 2 (0, b₁)) ∧
      μ₂ = ((ω.prod γ₂).map (WithLp.toLp 2)) ∗ Measure.dirac (WithLp.toLp 2 (0, b₂)) := by
  let V₁ := EuclideanSpace ℝ (Fin p); let V₂ := EuclideanSpace ℝ (Fin q)
  let W := WithLp 2 (V₁ × V₂); let M_adj : V₂ →ₗ[ℝ] V₂ := LinearMap.adjoint β_G.toLinearMap
  let proj₂ : W →ₗ[ℝ] V₂ :=
    { toFun := fun w ↦ (WithLp.ofLp w).2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hchar_proj₂ : ∀ (μ : Measure W) [IsFiniteMeasure μ] (y₂ : V₂),
      charFun (μ.map proj₂) y₂ = charFun μ (WithLp.toLp 2 (0, y₂)) := fun μ _ y₂ ↦ by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
    congr with x; congr 2; rw [WithLp.prod_inner_apply]; simp [proj₂]
  have hheyde₂ : SatisfiesHeydeEq β_G.toLinearMap (μ₁.map proj₂) (μ₂.map proj₂) := by
    rw [satisfiesHeydeEq_iff]; intro u₂ v₂
    rw [hchar_proj₂, hchar_proj₂, hchar_proj₂, hchar_proj₂]; simpa using hheyde 0 0 u₂ v₂
  have _ : IsProbabilityMeasure (μ₁.map proj₂) := inferInstance
  have _ : IsProbabilityMeasure (μ₂.map proj₂) := inferInstance
  obtain ⟨hg1_2, hg2_2⟩ := isGaussian_of_satisfiesHeydeEq_of_bijective_one_add β_G hinv_G hheyde₂
  let b₁ : V₂ := ∫ x, x ∂(μ₁.map proj₂); let b₂ : V₂ := ∫ x, x ∂(μ₂.map proj₂)
  obtain ⟨A₁, hA₁_symm, hA₁_pos, hA₁_cf⟩ := ProbabilityTheory.isGaussian_charFun_exp_neg_inner_self
    ((μ₁.map proj₂).map (fun x ↦ x - b₁)) (isGaussian_sub_mean_symm (μ₁.map proj₂))
  obtain ⟨A₂, hA₂_symm, hA₂_pos, hA₂_cf⟩ := ProbabilityTheory.isGaussian_charFun_exp_neg_inner_self
    ((μ₂.map proj₂).map (fun x ↦ x - b₂)) (isGaussian_sub_mean_symm (μ₂.map proj₂))
  let A_fn : Fin 2 → V₂ →ₗ[ℝ] V₂ := fun j ↦ if j = 0 then A₁ else A₂
  let b_fn : Fin 2 → V₂ := fun j ↦ if j = 0 then b₁ else b₂
  let μ_fn : Fin 2 → Measure W := fun j ↦ if j = 0 then μ₁ else μ₂
  have hchar_slice0 : ∀ (j : Fin 2) (y₂ : V₂), charFun (μ_fn j) (WithLp.toLp 2 (0, y₂)) =
      Complex.exp (-⟪A_fn j y₂, y₂⟫ + (⟪b_fn j, y₂⟫ : ℂ) * I) := by
    have hback : ∀ (μ : Measure V₂) [IsFiniteMeasure μ] (b : V₂) (A : V₂ →ₗ[ℝ] V₂)
        (_ : ∀ y, charFun (μ.map (fun x ↦ x - b)) y = Complex.exp (-⟪A y, y⟫)) (y₂ : V₂),
        charFun μ y₂ = Complex.exp (-⟪A y₂, y₂⟫ + (⟪b, y₂⟫ : ℂ) * I) := fun μ _ b A hcf y₂ ↦ by
      have _ : IsFiniteMeasure (μ.map (fun x ↦ x - b)) :=
        Measure.isFiniteMeasure_map (f := fun x ↦ x - b) μ
      rw [show μ = (μ.map (fun x ↦ x - b)).map (fun x ↦ x + b) by
        rw [Measure.map_map (by fun_prop) (by fun_prop),
          show ((fun x ↦ x + b) ∘ (fun x ↦ x - b)) = id from funext fun _ ↦ sub_add_cancel _ _,
          Measure.map_id], charFun_map_add_const, hcf y₂, ← Complex.exp_add]
    intro j y₂; fin_cases j <;> dsimp [μ_fn, A_fn, b_fn] <;> rw [← hchar_proj₂ _ y₂]
    exacts [hback _ b₁ A₁ hA₁_cf y₂, hback _ b₂ A₂ hA₂_cf y₂]
  have hb_rel : b₁ + β_G b₂ = 0 := by
    refine inner_self_eq_zero.mp (eq_zero_of_cexp_two_mul_eq_one (δ := 1) zero_lt_one
      fun t _ _ ↦ ?_)
    let w := b₁ + β_G b₂; have heq := hheyde₂ 0 (t • w)
    rw [hchar_proj₂, hchar_proj₂, hchar_proj₂, hchar_proj₂] at heq
    have h01 := hchar_slice0 0; have h02 := hchar_slice0 1; dsimp [μ_fn, A_fn, b_fn] at h01 h02
    rw [h01, h02, h01, h02, ← Complex.exp_add, ← Complex.exp_add] at heq
    simp only [zero_add, zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg,
      Complex.ofReal_neg, neg_mul] at heq
    let z₁ : ℂ := -(⟪A₁ (t • w), t • w⟫ : ℂ)
    let z₂ : ℂ := -(⟪A₂ (M_adj (t • w)), M_adj (t • w)⟫ : ℂ)
    let p₁ : ℂ := (⟪b₁, t • w⟫ : ℂ) * I
    let p₂ : ℂ := (⟪b₂, M_adj (t • w)⟫ : ℂ) * I
    have hc := congrArg (· * Complex.exp (-(z₁ + z₂) + (p₁ + p₂)))
      (show Complex.exp (z₁ + p₁ + (z₂ + p₂)) = Complex.exp (z₁ + -p₁ + (z₂ + -p₂)) from heq)
    simp only [← Complex.exp_add] at hc
    have hp : p₁ + p₂ = ((t * ⟪w, w⟫ : ℝ) : ℂ) * I := by
      dsimp [p₁, p₂, M_adj, w]; rw [LinearMap.adjoint_inner_right]
      simp only [real_inner_smul_right, inner_add_left, Complex.ofReal_mul, Complex.ofReal_add]
      push_cast; ring
    have hlhs : z₁ + p₁ + (z₂ + p₂) + (-(z₁ + z₂) + (p₁ + p₂)) =
        ((2 * t * ⟪w, w⟫ : ℝ) : ℂ) * I := by
      calc z₁ + p₁ + (z₂ + p₂) + (-(z₁ + z₂) + (p₁ + p₂)) = 2 * (p₁ + p₂) := by ring
        _ = 2 * (((t * ⟪w, w⟫ : ℝ) : ℂ) * I) := by rw [hp]
        _ = ((2 * t * ⟪w, w⟫ : ℝ) : ℂ) * I := by push_cast; ring
    have hrhs : z₁ + -p₁ + (z₂ + -p₂) + (-(z₁ + z₂) + (p₁ + p₂)) = 0 := by ring
    rwa [hlhs, hrhs, Complex.exp_zero] at hc
  let ρ₁ : Measure W := μ₁ ∗ Measure.dirac (WithLp.toLp 2 (0, -b₁))
  let ρ₂ : Measure W := μ₂ ∗ Measure.dirac (WithLp.toLp 2 (0, -b₂))
  let ρ_fn : Fin 2 → Measure W := fun j ↦ if j = 0 then ρ₁ else ρ₂
  have _ : IsProbabilityMeasure ρ₁ := inferInstance
  have _ : IsProbabilityMeasure ρ₂ := inferInstance
  have hρ_cf : ∀ (j : Fin 2) (x₁ : V₁) (y₂ : V₂), charFun (ρ_fn j) (WithLp.toLp 2 (x₁, y₂)) =
      charFun (μ_fn j) (WithLp.toLp 2 (x₁, y₂)) * Complex.exp ((⟪-b_fn j, y₂⟫ : ℂ) * I) :=
    fun j x₁ y₂ ↦ by fin_cases j <;> dsimp [ρ_fn, μ_fn, b_fn, ρ₁, ρ₂] <;>
      rw [charFun_conv, charFun_dirac, WithLp.prod_inner_apply] <;> simp
  have hρ_heyde : ∀ (u₁ v₁ : V₁) (u₂ v₂ : V₂),
      charFun ρ₁ (WithLp.toLp 2 (u₁ + v₁, u₂ + v₂)) *
        charFun ρ₂ (WithLp.toLp 2 (u₁ - v₁, u₂ + M_adj v₂)) =
      charFun ρ₁ (WithLp.toLp 2 (u₁ - v₁, u₂ - v₂)) *
        charFun ρ₂ (WithLp.toLp 2 (u₁ + v₁, u₂ - M_adj v₂)) := by
    intro u₁ v₁ u₂ v₂; have h01 := hρ_cf 0; have h02 := hρ_cf 1
    dsimp [ρ_fn, μ_fn, b_fn] at h01 h02; rw [h01, h02, h01, h02]
    have hphase : ∀ w₂ : V₂,
        Complex.exp ((⟪-b₁, w₂⟫ : ℂ) * I) * Complex.exp ((⟪-b₂, M_adj w₂⟫ : ℂ) * I) = 1 :=
      fun w₂ ↦ by
        have hsum0 : -b₁ + -β_G b₂ = 0 := by
          calc -b₁ + -β_G b₂ = -(b₁ + β_G b₂) := by abel
            _ = 0 := by rw [hb_rel, neg_zero]
        rw [← Complex.exp_add, LinearMap.adjoint_inner_right, LinearEquiv.coe_coe,
          map_neg, ← add_mul, ← Complex.ofReal_add, ← inner_add_left, hsum0,
          inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have hsplit : ∀ (x₁ y₁ : V₁) (w₂ : V₂),
        charFun μ₁ (WithLp.toLp 2 (x₁, u₂ + w₂)) * Complex.exp ((⟪-b₁, u₂ + w₂⟫ : ℂ) * I) *
          (charFun μ₂ (WithLp.toLp 2 (y₁, u₂ + M_adj w₂)) *
            Complex.exp ((⟪-b₂, u₂ + M_adj w₂⟫ : ℂ) * I)) =
        (charFun μ₁ (WithLp.toLp 2 (x₁, u₂ + w₂)) *
            charFun μ₂ (WithLp.toLp 2 (y₁, u₂ + M_adj w₂))) *
          (Complex.exp ((⟪-b₁, u₂⟫ : ℂ) * I) * Complex.exp ((⟪-b₂, u₂⟫ : ℂ) * I)) *
          (Complex.exp ((⟪-b₁, w₂⟫ : ℂ) * I) * Complex.exp ((⟪-b₂, M_adj w₂⟫ : ℂ) * I)) :=
      fun _ _ _ ↦ by
        simp only [inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
    have h1 := hsplit (u₁ + v₁) (u₁ - v₁) v₂
    have h2 : charFun μ₁ (WithLp.toLp 2 (u₁ - v₁, u₂ - v₂)) *
          Complex.exp ((⟪-b₁, u₂ - v₂⟫ : ℂ) * I) *
        (charFun μ₂ (WithLp.toLp 2 (u₁ + v₁, u₂ - M_adj v₂)) *
          Complex.exp ((⟪-b₂, u₂ - M_adj v₂⟫ : ℂ) * I)) =
      (charFun μ₁ (WithLp.toLp 2 (u₁ - v₁, u₂ - v₂)) *
          charFun μ₂ (WithLp.toLp 2 (u₁ + v₁, u₂ - M_adj v₂))) *
        (Complex.exp ((⟪-b₁, u₂⟫ : ℂ) * I) * Complex.exp ((⟪-b₂, u₂⟫ : ℂ) * I)) *
        (Complex.exp ((⟪-b₁, -v₂⟫ : ℂ) * I) * Complex.exp ((⟪-b₂, M_adj (-v₂)⟫ : ℂ) * I)) := by
      simpa only [sub_eq_add_neg, map_neg] using hsplit (u₁ - v₁) (u₁ + v₁) (-v₂)
    rw [h1, h2, hheyde u₁ v₁ u₂ v₂, hphase v₂, hphase (-v₂)]
  have hρ_slice0 : ∀ (j : Fin 2) (y₂ : V₂),
      charFun (ρ_fn j) (WithLp.toLp 2 (0, y₂)) = Complex.exp (-⟪A_fn j y₂, y₂⟫) := fun j y₂ ↦ by
    rw [hρ_cf j 0 y₂, hchar_slice0 j y₂, ← Complex.exp_add]
    simp only [inner_neg_left, Complex.ofReal_neg, neg_mul, add_neg_cancel_right]
  have hbasis_v₂ : ∀ s₂ : V₂, s₂ = ∑ k : Fin q, s₂ k • EuclideanSpace.single k (1 : ℝ) :=
    fun s₂ ↦ by
      ext k; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [EuclideanSpace.single]
      · intro j _ hjk; simp [EuclideanSpace.single, hjk]
      · intro hm; exact False.elim (hm (Finset.mem_univ k))
  let B₀ : (Fin 2) → (Fin q → ℂ) →L[ℂ] (Fin q → ℂ) →L[ℂ] ℂ := fun j ↦
    ∑ k : Fin q, ∑ l : Fin q,
      (((⟪A_fn j (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫ : ℝ) : ℂ)) •
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin q ↦ ℂ) k).smulRight
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin q ↦ ℂ) l))
  have hB₀_symm : ∀ (j : Fin 2) (u v : Fin q → ℂ), B₀ j u v = B₀ j v u := fun j u v ↦ by
    dsimp [B₀]; simp only [sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Complex.real_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym : ⟪A_fn j (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫ =
        ⟪A_fn j (EuclideanSpace.single k 1), EuclideanSpace.single l 1⟫ := by
      fin_cases j <;> dsimp [A_fn] <;>
        [rw [hA₁_symm, real_inner_comm]; rw [hA₂_symm, real_inner_comm]]
    rw [hsym]; ring
  have hB₀_ofReal : ∀ (j : Fin 2) (s₂ : V₂),
      B₀ j (fun k ↦ (s₂ k : ℂ)) (fun k ↦ (s₂ k : ℂ)) = ((⟪A_fn j s₂, s₂⟫ : ℝ) : ℂ) := fun j s₂ ↦ by
    dsimp [B₀]; simp only [sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hinner_expand : ⟪A_fn j s₂, s₂⟫ = ∑ k : Fin q, ∑ l : Fin q,
        ⟪A_fn j (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫ * s₂ k * s₂ l := by
      nth_rw 1 [hbasis_v₂ s₂]; nth_rw 2 [hbasis_v₂ s₂]
      simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring
    rw [hinner_expand]; push_cast
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Complex.real_smul]; ring
  let F₀ : (Fin 2) → (Fin q → ℂ) → ℂ := fun j z ↦ Complex.exp (-B₀ j z z)
  have hF₀_diff : ∀ j : Fin 2, Differentiable ℂ (F₀ j) := fun j ↦
    ((B₀ j).isBoundedBilinearMap.differentiable.comp
      (differentiable_id.prodMk differentiable_id)).neg.cexp
  have hF₀_eq : ∀ (j : Fin 2) (s₂ : V₂),
      F₀ j (fun k ↦ (s₂ k : ℂ)) = charFun (ρ_fn j) (WithLp.toLp 2 (0, s₂)) := fun j s₂ ↦ by
    dsimp [F₀]; rw [hB₀_ofReal, hρ_slice0 j s₂]
  let Φ₁ : V₁ → (Fin q → ℂ) → ℂ := sliceEntireCharFun ρ₁
  let Φ₂ : V₁ → (Fin q → ℂ) → ℂ := sliceEntireCharFun ρ₂
  let Φ_fn : Fin 2 → V₁ → (Fin q → ℂ) → ℂ := fun j ↦ if j = 0 then Φ₁ else Φ₂
  have hΦ₁_diff := differentiable_sliceEntireCharFun ρ₁ (hF₀_diff 0) (hF₀_eq 0)
  have hΦ₂_diff := differentiable_sliceEntireCharFun ρ₂ (hF₀_diff 1) (hF₀_eq 1)
  have hΦ₁_0 : Φ₁ 0 = F₀ 0 := entire_pi_eq_of_eq_ofReal (hΦ₁_diff 0) (hF₀_diff 0)
    (fun s₂ ↦ (sliceEntireCharFun_ofReal ρ₁ 0 s₂).trans (hF₀_eq 0 s₂).symm)
  have hΦ₂_0 : Φ₂ 0 = F₀ 1 := entire_pi_eq_of_eq_ofReal (hΦ₂_diff 0) (hF₀_diff 1)
    (fun s₂ ↦ (sliceEntireCharFun_ofReal ρ₂ 0 s₂).trans (hF₀_eq 1 s₂).symm)
  let B_adj : (Fin q → ℂ) →ₗ[ℂ] Fin q → ℂ :=
    { toFun := fun z k ↦ ∑ l : Fin q,
        ((⟪M_adj (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫ : ℝ) : ℂ) * z l
      map_add' := fun u v ↦ by ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring }
  have hB_adj_ofReal : ∀ s₂ : V₂,
      B_adj (fun k ↦ (s₂ k : ℂ)) = fun k ↦ ((M_adj s₂ k : ℝ) : ℂ) := fun s₂ ↦ by
    ext k; dsimp [B_adj]; nth_rw 2 [hbasis_v₂ s₂]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]; push_cast
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_comm]
    congr 1
    rw [show M_adj (EuclideanSpace.single l 1) k =
      ⟪EuclideanSpace.single k (1 : ℝ), M_adj (EuclideanSpace.single l 1)⟫ by
      simp [EuclideanSpace.inner_single_left], real_inner_comm]
  have hI_add_M_adj_bij := bijective_one_add_adjoint_of_bijective hinv_G
  have hI_add_B_adj_bij :
      Function.Bijective ((LinearMap.id : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ)) + B_adj) := by
    refine (injective_iff_bijective_of_fd
      ((LinearMap.id : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ)) + B_adj)).mp fun u v huv ↦ ?_
    rw [← sub_eq_zero] at huv ⊢; rw [← map_sub] at huv; set z := u - v
    let z_re : V₂ := WithLp.toLp 2 fun k ↦ (z k).re
    let z_im : V₂ := WithLp.toLp 2 fun k ↦ (z k).im
    have hM_coord : ∀ (w : V₂) (k : Fin q), (M_adj w).ofLp k =
        ∑ l : Fin q, ⟪M_adj (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫ * w.ofLp l := by
      intro w k; nth_rw 1 [hbasis_v₂ w]
      rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      rw [show (M_adj (EuclideanSpace.single l 1)).ofLp k =
        ⟪EuclideanSpace.single k (1 : ℝ), M_adj (EuclideanSpace.single l 1)⟫ by
        simp [EuclideanSpace.inner_single_left], real_inner_comm]
    have hre_0 : ((LinearMap.id : V₂ →ₗ[ℝ] V₂) + M_adj) z_re = 0 := by
      ext k; dsimp [z_re]; rw [PiLp.add_apply, hM_coord]
      simpa [B_adj, Complex.re_sum, Complex.mul_re] using congrArg Complex.re (congrFun huv k)
    have him_0 : ((LinearMap.id : V₂ →ₗ[ℝ] V₂) + M_adj) z_im = 0 := by
      ext k; dsimp [z_im]; rw [PiLp.add_apply, hM_coord]
      simpa [B_adj, Complex.im_sum, Complex.mul_im] using congrArg Complex.im (congrFun huv k)
    ext k; exact Complex.ext
      (congrArg (fun w : V₂ ↦ w k) (hI_add_M_adj_bij.1 (hre_0.trans (map_zero _).symm)))
      (congrArg (fun w : V₂ ↦ w k) (hI_add_M_adj_bij.1 (him_0.trans (map_zero _).symm)))
  let invB : (Fin q → ℂ) ≃ₗ[ℂ] (Fin q → ℂ) := LinearEquiv.ofBijective _ hI_add_B_adj_bij
  have hB_comm_invB : ∀ z : Fin q → ℂ, B_adj (invB.symm z) = invB.symm (B_adj z) := fun z ↦ by
    apply invB.injective
    have hcomm : ((LinearMap.id : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ)) + B_adj) (B_adj (invB.symm z)) =
        B_adj (((LinearMap.id : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ)) + B_adj) (invB.symm z)) := by
      dsimp [LinearMap.add_apply, LinearMap.id_apply]; rw [map_add, add_comm]
    change ((LinearMap.id : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ)) + B_adj) (B_adj (invB.symm z)) =
      invB (invB.symm (B_adj z))
    rw [hcomm, invB.apply_symm_apply]
    change B_adj (invB (invB.symm z)) = B_adj z
    rw [invB.apply_symm_apply]
  have hcomplex_heyde : ∀ (u₁ v₁ : V₁) (u₂ v₂ : Fin q → ℂ),
      Φ₁ (u₁ + v₁) (u₂ + v₂) * Φ₂ (u₁ - v₁) (u₂ + B_adj v₂) =
        Φ₁ (u₁ - v₁) (u₂ - v₂) * Φ₂ (u₁ + v₁) (u₂ - B_adj v₂) := fun u₁ v₁ ↦ by
    have hreal_u₂ : ∀ (s₂ : V₂) (v₂ : Fin q → ℂ),
        Φ₁ (u₁ + v₁) ((fun k ↦ (s₂ k : ℂ)) + v₂) *
          Φ₂ (u₁ - v₁) ((fun k ↦ (s₂ k : ℂ)) + B_adj v₂) =
        Φ₁ (u₁ - v₁) ((fun k ↦ (s₂ k : ℂ)) - v₂) *
          Φ₂ (u₁ + v₁) ((fun k ↦ (s₂ k : ℂ)) - B_adj v₂) := fun s₂ ↦
      congrFun (entire_pi_eq_of_eq_ofReal
        (((hΦ₁_diff _).comp (differentiable_const _ |>.add differentiable_id)).mul
          ((hΦ₂_diff _).comp
            (differentiable_const _ |>.add B_adj.toContinuousLinearMap.differentiable)))
        (((hΦ₁_diff _).comp (differentiable_const _ |>.sub differentiable_id)).mul
          ((hΦ₂_diff _).comp
            (differentiable_const _ |>.sub B_adj.toContinuousLinearMap.differentiable)))
        fun t₂ ↦ by
          have ha : ∀ a b : V₂, (fun k ↦ (a k : ℂ)) + (fun k ↦ (b k : ℂ)) =
              fun k ↦ ((a + b) k : ℂ) := fun _ _ ↦ funext fun _ ↦ (Complex.ofReal_add _ _).symm
          have hs : ∀ a b : V₂, (fun k ↦ (a k : ℂ)) - (fun k ↦ (b k : ℂ)) =
              fun k ↦ ((a - b) k : ℂ) := fun _ _ ↦ funext fun _ ↦ (Complex.ofReal_sub _ _).symm
          rw [ha, hs, hB_adj_ofReal]; rw [ha, hs]
          change sliceEntireCharFun ρ₁ (u₁ + v₁) (fun k ↦ ↑((s₂ + t₂).ofLp k)) *
              sliceEntireCharFun ρ₂ (u₁ - v₁) (fun k ↦ ↑((s₂ + M_adj t₂).ofLp k)) =
            sliceEntireCharFun ρ₁ (u₁ - v₁) (fun k ↦ ↑((s₂ - t₂).ofLp k)) *
              sliceEntireCharFun ρ₂ (u₁ + v₁) (fun k ↦ ↑((s₂ - M_adj t₂).ofLp k))
          rw [sliceEntireCharFun_ofReal, sliceEntireCharFun_ofReal,
            sliceEntireCharFun_ofReal, sliceEntireCharFun_ofReal]
          exact hρ_heyde u₁ v₁ s₂ t₂)
    intro u₂ v₂
    exact congrFun (entire_pi_eq_of_eq_ofReal
      (((hΦ₁_diff _).comp (differentiable_id.add (differentiable_const _))).mul
        ((hΦ₂_diff _).comp (differentiable_id.add (differentiable_const _))))
      (((hΦ₁_diff _).comp (differentiable_id.sub (differentiable_const _))).mul
        ((hΦ₂_diff _).comp (differentiable_id.sub (differentiable_const _)))) (hreal_u₂ · v₂)) u₂
  have hdiag0 : ∀ y₁ : V₁,
      charFun ρ₁ (WithLp.toLp 2 (y₁, 0)) = charFun ρ₂ (WithLp.toLp 2 (y₁, 0)) := fun y₁ ↦ by
    have h1 := hρ_heyde ((1 / 2 : ℝ) • y₁) ((1 / 2 : ℝ) • y₁) 0 0
    have hhalf : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₁ = y₁ := by rw [← add_smul]; norm_num
    have h0_eq : WithLp.toLp 2 ((0 : V₁), (0 : V₂)) = (0 : W) := rfl
    simp only [hhalf, sub_self, add_zero, map_zero M_adj, h0_eq, charFun_zero, probReal_univ,
      Complex.ofReal_one, mul_one, one_mul] at h1
    exact h1
  have hslice_prod : ∀ (y₁ : V₁) (y₂ : V₂),
      charFun ρ₁ (WithLp.toLp 2 (y₁, y₂)) =
        Complex.exp (-⟪A₁ y₂, y₂⟫) * charFun ρ₁ (WithLp.toLp 2 (y₁, 0)) ∧
      charFun ρ₂ (WithLp.toLp 2 (y₁, y₂)) =
        Complex.exp (-⟪A₂ y₂, y₂⟫) * charFun ρ₁ (WithLp.toLp 2 (y₁, 0)) := fun y₁ y₂ ↦ by
    have hhalf : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₁ = y₁ := by rw [← add_smul]; norm_num
    by_cases hy₁_zero : charFun ρ₁ (WithLp.toLp 2 (y₁, 0)) = 0
    · have hy₂_zero : charFun ρ₂ (WithLp.toLp 2 (y₁, 0)) = 0 := by rw [← hdiag0 y₁, hy₁_zero]
      rw [hy₁_zero, mul_zero, mul_zero]; obtain ⟨v₂, hv₂⟩ := hI_add_M_adj_bij.2 y₂
      have hv₂' : v₂ + M_adj v₂ = y₂ := hv₂
      refine ⟨?_, ?_⟩
      · have heq := hρ_heyde ((1 / 2 : ℝ) • y₁) (-((1 / 2 : ℝ) • y₁)) (M_adj v₂) (-v₂)
        have hs1 := hρ_slice0 1 (M_adj v₂ + M_adj v₂); dsimp [ρ_fn, A_fn] at hs1
        rw [add_neg_cancel, sub_neg_eq_add, hhalf, map_neg M_adj, add_neg_cancel, sub_neg_eq_add,
          sub_neg_eq_add, add_comm _ v₂, hv₂', hy₂_zero, mul_zero, hs1] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_right (Complex.exp_ne_zero _)
      · have heq := hρ_heyde ((1 / 2 : ℝ) • y₁) ((1 / 2 : ℝ) • y₁) v₂ (-v₂)
        have hs0 := hρ_slice0 0 (v₂ + v₂); dsimp [ρ_fn, A_fn] at hs0
        rw [hhalf, sub_self, add_neg_cancel, hy₁_zero, zero_mul, map_neg M_adj, sub_neg_eq_add,
          sub_neg_eq_add, hv₂', hs0] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_left (Complex.exp_ne_zero _)
    · have hy₂_ne0 : charFun ρ₂ (WithLp.toLp 2 (y₁, 0)) ≠ 0 := by rw [← hdiag0 y₁]; exact hy₁_zero
      have hΦ₁_0_eq : Φ₁ y₁ 0 = charFun ρ₁ (WithLp.toLp 2 (y₁, 0)) := by
        have h := sliceEntireCharFun_ofReal ρ₁ y₁ 0
        exact (congrArg (Φ₁ y₁) (funext fun _ ↦ Complex.ofReal_zero)).symm.trans h
      have hΦ₂_0_eq : Φ₂ y₁ 0 = charFun ρ₂ (WithLp.toLp 2 (y₁, 0)) := by
        have h := sliceEntireCharFun_ofReal ρ₂ y₁ 0
        exact (congrArg (Φ₂ y₁) (funext fun _ ↦ Complex.ofReal_zero)).symm.trans h
      have hΦ₁_ne0 : ∀ z : Fin q → ℂ, Φ₁ y₁ z ≠ 0 := fun z hz ↦ by
        have h1 := hcomplex_heyde ((1 / 2 : ℝ) • y₁) ((1 / 2 : ℝ) • y₁)
          (B_adj (invB.symm z)) (invB.symm z)
        have hsum : B_adj (invB.symm z) + invB.symm z = z := by
          rw [add_comm]; exact invB.apply_symm_apply z
        have hdiff : B_adj (invB.symm z) - B_adj (invB.symm z) = 0 := sub_self _
        rw [hhalf, sub_self, hsum, hdiff, hz, zero_mul, hΦ₁_0, hΦ₂_0_eq] at h1
        dsimp [F₀] at h1
        exact mul_ne_zero (Complex.exp_ne_zero _) hy₂_ne0 h1.symm
      have hΦ₂_ne0 : ∀ z : Fin q → ℂ, Φ₂ y₁ z ≠ 0 := fun z hz ↦ by
        have h1 := hcomplex_heyde ((1 / 2 : ℝ) • y₁) (-((1 / 2 : ℝ) • y₁))
          (invB.symm z) (invB.symm z)
        have hsum : invB.symm z + B_adj (invB.symm z) = z := invB.apply_symm_apply z
        have hdiff : invB.symm z - invB.symm z = 0 := sub_self _
        rw [add_neg_cancel, sub_neg_eq_add, hhalf, hsum, hdiff, hz, mul_zero, hΦ₂_0, hΦ₁_0_eq] at h1
        dsimp [F₀] at h1
        exact mul_ne_zero hy₁_zero (Complex.exp_ne_zero _) h1.symm
      have hslice_growth : ∀ (j : Fin 2) (v : Fin q → ℂ),
          ∃ C A : ℝ, ∀ w : ℂ, ‖Φ_fn j y₁ (w • v)‖ ≤ C * Real.exp (A * ‖w‖ ^ 2) := fun j v ↦ by
        let M_op : ℝ := ∑ k : Fin q, ∑ l : Fin q,
          ‖((⟪A_fn j (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫ : ℝ) : ℂ)‖
        refine ⟨1, M_op * ‖v‖ ^ 2, fun w ↦ ?_⟩; rw [one_mul]
        have hmax : ∃ u : Fin q → ℂ, (∀ k : Fin q, ‖u k‖ ≤ ‖w • v‖) ∧
            ‖Φ_fn j y₁ (w • v)‖ ≤ ‖F₀ j u‖ := by
          fin_cases j
          · obtain ⟨u, hu, hle⟩ := norm_sliceEntireCharFun_le_zero_slice ρ₁ y₁ (w • v)
              (norm_le_pi_norm (w • v))
            refine ⟨u, hu, ?_⟩; dsimp [Φ_fn]; rw [← congrFun hΦ₁_0 u]; exact hle
          · obtain ⟨u, hu, hle⟩ := norm_sliceEntireCharFun_le_zero_slice ρ₂ y₁ (w • v)
              (norm_le_pi_norm (w • v))
            refine ⟨u, hu, ?_⟩; dsimp [Φ_fn]; rw [← congrFun hΦ₂_0 u]; exact hle
        obtain ⟨u, hu_le, hle⟩ := hmax; refine hle.trans ?_; dsimp [F₀]; rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr (le_trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) ?_)
        have hB_norm : ‖B₀ j u u‖ ≤ M_op * ‖w • v‖ ^ 2 := by
          dsimp [B₀, M_op]; simp only [Complex.norm_real, sum_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
            Finset.sum_mul, sq]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
          rw [norm_smul, norm_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hu_le k) (hu_le l) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        rw [norm_smul, mul_pow] at hB_norm
        linarith [show M_op * (‖w‖ ^ 2 * ‖v‖ ^ 2) = M_op * ‖v‖ ^ 2 * ‖w‖ ^ 2 by ring]
      obtain ⟨c₁, L₁, B₁, hB₁_symm, hΦ₁_repr⟩ :=
        (hΦ₁_diff y₁).exists_eq_cexp_quadratic_of_line_norm_le_exp_sq hΦ₁_ne0 (hslice_growth 0)
      obtain ⟨c₂, L₂, B₂, hB₂_symm, hΦ₂_repr⟩ :=
        (hΦ₂_diff y₁).exists_eq_cexp_quadratic_of_line_norm_le_exp_sq hΦ₂_ne0 (hslice_growth 1)
      have hquad_extract : ∀ (d₁ d₂ d₃ d₄ : ℂ) (M₁ M₂ M₃ M₄ : (Fin q → ℂ) →L[ℂ] ℂ)
          (Q₁ Q₂ Q₃ Q₄ : (Fin q → ℂ) →L[ℂ] (Fin q → ℂ) →L[ℂ] ℂ) (u₂ v₂ : Fin q → ℂ),
          (∀ t : ℂ,
            Complex.exp (d₁ + M₁ (t • (u₂ + v₂)) + Q₁ (t • (u₂ + v₂)) (t • (u₂ + v₂))) *
              Complex.exp (d₂ + M₂ (t • (u₂ + B_adj v₂)) +
                Q₂ (t • (u₂ + B_adj v₂)) (t • (u₂ + B_adj v₂))) =
            Complex.exp (d₃ + M₃ (t • (u₂ - v₂)) + Q₃ (t • (u₂ - v₂)) (t • (u₂ - v₂))) *
              Complex.exp (d₄ + M₄ (t • (u₂ - B_adj v₂)) +
                Q₄ (t • (u₂ - B_adj v₂)) (t • (u₂ - B_adj v₂)))) →
          Complex.exp (d₁ + d₂) = Complex.exp (d₃ + d₄) ∧
          M₁ (u₂ + v₂) + M₂ (u₂ + B_adj v₂) = M₃ (u₂ - v₂) + M₄ (u₂ - B_adj v₂) ∧
          Q₁ (u₂ + v₂) (u₂ + v₂) + Q₂ (u₂ + B_adj v₂) (u₂ + B_adj v₂) =
            Q₃ (u₂ - v₂) (u₂ - v₂) + Q₄ (u₂ - B_adj v₂) (u₂ - B_adj v₂) :=
        fun d₁ d₂ d₃ d₄ M₁ M₂ M₃ M₄ Q₁ Q₂ Q₃ Q₄ u₂ v₂ h ↦
          cexp_quadratic_eq_imp_coeff_eq fun t ↦ by
            have h1 := h t; rw [← Complex.exp_add, ← Complex.exp_add] at h1
            simp only [map_smul, smul_apply, smul_eq_mul] at h1
            convert h1 using 2 <;> ring
      have hquad_half : ∀ u₂ v₂ : Fin q → ℂ, Complex.exp c₁ = Complex.exp c₂ ∧
          L₁ (u₂ + v₂) = L₂ (u₂ - B_adj v₂) ∧
          B₁ (u₂ + v₂) (u₂ + v₂) - B₀ 1 (u₂ + B_adj v₂) (u₂ + B_adj v₂) =
            -B₀ 0 (u₂ - v₂) (u₂ - v₂) + B₂ (u₂ - B_adj v₂) (u₂ - B_adj v₂) := fun u₂ v₂ ↦ by
        simpa [sub_eq_add_neg] using
          hquad_extract c₁ 0 0 c₂ L₁ 0 0 L₂ B₁ (-B₀ 1) (-B₀ 0) B₂ u₂ v₂ fun t ↦ by
            have h1 := hcomplex_heyde ((1 / 2 : ℝ) • y₁) ((1 / 2 : ℝ) • y₁) (t • u₂) (t • v₂)
            simp only [Φ₁, Φ₂, hhalf, sub_self, hΦ₁_0, hΦ₂_0, hΦ₁_repr, hΦ₂_repr, map_smul,
              ← smul_add, ← smul_sub] at h1
            dsimp [F₀] at h1
            convert h1 using 3 <;>
              simp only [zero_apply, neg_apply, map_smul, smul_apply, smul_eq_mul] <;>
              ring
      have hc_eq := (hquad_half 0 0).1
      have hL_eq : ∀ u₂ : Fin q → ℂ, L₁ u₂ = L₂ u₂ :=
        fun u₂ ↦ by simpa using (hquad_half u₂ 0).2.1
      have hL₁_zero : L₁ = 0 := by
        ext v₂; obtain ⟨w₂, rfl⟩ := hI_add_B_adj_bij.2 v₂; have h0 := (hquad_half 0 w₂).2.1
        simp only [zero_add, zero_sub, map_neg, hL_eq] at h0
        dsimp [LinearMap.add_apply, LinearMap.id_apply]; rw [map_add, hL_eq, hL_eq]
        exact eq_neg_iff_add_eq_zero.mp h0
      have hL₂_zero : L₂ = 0 := by ext u₂; rw [← hL_eq, hL₁_zero]
      have hB_sum_eq : ∀ u v : Fin q → ℂ, (B₁ + B₀ 0) u v = (B₂ + B₀ 1) u v := by
        have hdiag : ∀ u : Fin q → ℂ, (B₁ + B₀ 0) u u = (B₂ + B₀ 1) u u := fun u ↦ by
          have h0 := (hquad_half u 0).2.2
          simp only [add_zero, sub_zero, map_zero, add_apply] at h0 ⊢
          linear_combination h0
        intro u v; have hp1 := hdiag (u + v); have hp2 := hdiag u; have hp3 := hdiag v
        simp only [add_apply, map_add] at hp1 hp2 hp3 ⊢
        have hs1 := hB₁_symm v u; have hs0 := hB₀_symm 0 v u
        have hs2 := hB₂_symm v u; have hs1' := hB₀_symm 1 v u
        linear_combination (hp1 - hp2 - hp3) / 2 - (hs1 - hs2 + hs0 - hs1') / 2
      have hquad_heyde : ∀ (Q₁ Q₂ : (Fin q → ℂ) →L[ℂ] (Fin q → ℂ) →L[ℂ] ℂ),
          (∀ u v, Q₁ u v = Q₁ v u) → (∀ u v, Q₂ u v = Q₂ v u) →
          (∀ u₂ v₂, Q₁ (u₂ + v₂) (u₂ + v₂) + Q₂ (u₂ + B_adj v₂) (u₂ + B_adj v₂) =
            Q₁ (u₂ - v₂) (u₂ - v₂) + Q₂ (u₂ - B_adj v₂) (u₂ - B_adj v₂)) →
          ∀ u₂ v₂, Q₁ u₂ v₂ + Q₂ u₂ (B_adj v₂) = 0 := fun Q₁ Q₂ hs1 hs2 heq u₂ v₂ ↦ by
        have h := heq u₂ v₂; simp only [map_add, map_sub, add_apply, sub_apply] at h
        have h1 := hs1 v₂ u₂; have h2 := hs2 (B_adj v₂) u₂
        linear_combination (h - 2 * h1 - 2 * h2) / 4
      have hB_heyde : ∀ u₂ v₂ : Fin q → ℂ, B₁ u₂ v₂ + B₂ u₂ (B_adj v₂) = 0 :=
        hquad_heyde B₁ B₂ hB₁_symm hB₂_symm fun u₂ v₂ ↦
          (hquad_extract c₁ c₂ c₁ c₂ 0 0 0 0 B₁ B₂ B₁ B₂ u₂ v₂ fun t ↦ by
            have h1 := hcomplex_heyde y₁ 0 (t • u₂) (t • v₂)
            simp only [Φ₁, Φ₂, add_zero, sub_zero, hΦ₁_repr, hΦ₂_repr, map_smul, ← smul_add,
              ← smul_sub] at h1
            convert h1 using 2 <;>
              simp only [hL₁_zero, hL₂_zero, zero_apply, map_smul, smul_apply, smul_eq_mul]).2.2
      have hB₀_heyde : ∀ u₂ v₂ : Fin q → ℂ, B₀ 0 u₂ v₂ + B₀ 1 u₂ (B_adj v₂) = 0 :=
        hquad_heyde (B₀ 0) (B₀ 1) (hB₀_symm 0) (hB₀_symm 1) fun u₂ v₂ ↦
          (hquad_extract 0 0 0 0 0 0 0 0 (B₀ 0) (B₀ 1) (B₀ 0) (B₀ 1) u₂ v₂ fun t ↦ by
            have h1 := hcomplex_heyde 0 0 (t • u₂) (t • v₂)
            rw [add_zero, sub_zero, hΦ₁_0, hΦ₂_0] at h1; dsimp [F₀] at h1
            simp only [map_smul, ← smul_add, ← smul_sub] at h1
            have hinv := congrArg Inv.inv h1
            simp only [mul_inv_rev, ← Complex.exp_neg, neg_neg] at hinv
            conv_lhs at hinv => rw [mul_comm]
            conv_rhs at hinv => rw [mul_comm]
            convert hinv using 3 <;>
              simp only [zero_apply, map_smul, smul_apply, smul_eq_mul] at hinv ⊢ <;>
              ring).2.2
      have hB₂_eq : ∀ u₂ v₂ : Fin q → ℂ, B₂ u₂ v₂ = -B₀ 1 u₂ v₂ := fun u₂ v₂ ↦ by
        obtain ⟨w₂, rfl⟩ := hI_add_B_adj_bij.2 v₂
        have hsum1 := hB_sum_eq u₂ w₂; have hsum2 := hB_heyde u₂ w₂; have hsum3 := hB₀_heyde u₂ w₂
        simp only [add_apply, LinearMap.add_apply, LinearMap.id_apply,
          map_add] at hsum1 hsum2 hsum3 ⊢; linear_combination -hsum1 + hsum2 + hsum3
      have hB₁_eq : ∀ u₂ v₂ : Fin q → ℂ, B₁ u₂ v₂ = -B₀ 0 u₂ v₂ := fun u₂ v₂ ↦ by
        have hsum1 := hB_sum_eq u₂ v₂; have h2 := hB₂_eq u₂ v₂
        simp only [add_apply] at hsum1; linear_combination hsum1 + h2
      have hc₁_val : Complex.exp c₁ = charFun ρ₁ (WithLp.toLp 2 (y₁, 0)) := by
        rw [← sliceEntireCharFun_ofReal ρ₁ y₁ 0,
          show (fun j : Fin q ↦ ((0 : V₂) j : ℂ)) = 0 from funext fun _ ↦ Complex.ofReal_zero,
          hΦ₁_repr 0]; simp
      refine ⟨?_, ?_⟩
      · rw [← sliceEntireCharFun_ofReal ρ₁ y₁ y₂, hΦ₁_repr, hL₁_zero, zero_apply, add_zero,
          hB₁_eq, hB₀_ofReal, Complex.exp_add, hc₁_val, mul_comm]; rfl
      · rw [← sliceEntireCharFun_ofReal ρ₂ y₁ y₂, hΦ₂_repr, hL₂_zero, zero_apply, add_zero,
          hB₂_eq, hB₀_ofReal, Complex.exp_add, ← hc_eq, hc₁_val, mul_comm]; rfl
  obtain ⟨γ₁, ⟨hγ₁_gauss, hγ₁_symm, hγ₁_cf⟩, _⟩ :=
    ProbabilityTheory.existsUnique_isGaussian_charFun_exp_neg_inner_self A₁ hA₁_symm hA₁_pos
  obtain ⟨γ₂, ⟨hγ₂_gauss, hγ₂_symm, hγ₂_cf⟩, _⟩ :=
    ProbabilityTheory.existsUnique_isGaussian_charFun_exp_neg_inner_self A₂ hA₂_symm hA₂_pos
  let proj₁ : W →ₗ[ℝ] V₁ :=
    { toFun := fun w ↦ (WithLp.ofLp w).1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ω : Measure V₁ := ρ₁.map proj₁; have _ : IsProbabilityMeasure ω := inferInstance
  have hω_cf : ∀ y₁ : V₁, charFun ω y₁ = charFun ρ₁ (WithLp.toLp 2 (y₁, 0)) := fun y₁ ↦ by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
    congr with x; congr 3
    have hx : x = WithLp.toLp 2 ((WithLp.ofLp x).1, (WithLp.ofLp x).2) := rfl
    nth_rw 2 [hx]; rw [WithLp.prod_inner_apply]; simp [proj₁]
  have hρ₁_prod : ρ₁ = (ω.prod γ₁).map (WithLp.toLp 2) := by
    apply Measure.ext_of_charFun; ext y
    have hy : y = WithLp.toLp 2 ((WithLp.ofLp y).1, (WithLp.ofLp y).2) := rfl
    rw [hy, MeasureTheory.charFun_prod, hω_cf, hγ₁_cf, mul_comm]; exact (hslice_prod _ _).1
  have hρ₂_prod : ρ₂ = (ω.prod γ₂).map (WithLp.toLp 2) := by
    apply Measure.ext_of_charFun; ext y
    have hy : y = WithLp.toLp 2 ((WithLp.ofLp y).1, (WithLp.ofLp y).2) := rfl
    rw [hy, MeasureTheory.charFun_prod, hω_cf, hγ₂_cf, mul_comm]; exact (hslice_prod _ _).2
  refine ⟨γ₁, γ₂, ω, b₁, b₂, hγ₁_gauss, hγ₂_gauss, hγ₁_symm, hγ₂_symm, inferInstance,
    hb_rel, ?_, ?_⟩
  · rw [← hρ₁_prod, conv_dirac_add_dirac,
      show (WithLp.toLp 2 ((0 : V₁), -b₁) : W) + (WithLp.toLp 2 ((0 : V₁), b₁) : W) = 0 from
        congrArg (WithLp.toLp 2) (Prod.ext (add_zero _) (neg_add_cancel _)),
      conv_dirac_zero_eq]
  · rw [← hρ₂_prod, conv_dirac_add_dirac,
      show (WithLp.toLp 2 ((0 : V₁), -b₂) : W) + (WithLp.toLp 2 ((0 : V₁), b₂) : W) = 0 from
        congrArg (WithLp.toLp 2) (Prod.ext (add_zero _) (neg_add_cancel _)),
      conv_dirac_zero_eq]

end ProductQuadrature

section MainCharacterization

/-- **Theorem 2.1 (`th1`, `main.tex:143-147` & `370-469`).** Let `α` be an invertible linear
operator on a finite-dimensional real inner-product space `E`, put `K = ker(I + α)`, and let
`ξ₁, ξ₂` be independent `E`-valued random vectors such that the conditional distribution of
`L₂ = ξ₁ + α ξ₂` given `L₁ = ξ₁ + ξ₂` is symmetric. Then there exist an `α`-invariant subspace
`G` with `Disjoint K G`, symmetric Gaussian measures `γ₁, γ₂` supported in `G`, a probability
measure `ω` supported in `K`, and vectors `x₁, x₂ : E` such that
`P.map ξ₁ = (γ₁ ∗ ω) ∗ dirac x₁` and `P.map ξ₂ = (γ₂ ∗ ω) ∗ dirac x₂`. -/
theorem heyde_characterization_rn
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (α : E ≃ₗ[ℝ] E)
    {ξ₁ ξ₂ : Ω → E} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (G : Submodule ℝ E) (γ₁ γ₂ ω : Measure E) (x₁ x₂ : E),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧
      γ₁.map (-id) = γ₁ ∧ γ₂.map (-id) = γ₂ ∧
      IsProbabilityMeasure ω ∧
      (∀ x ∈ G, α x ∈ G) ∧
      Disjoint (LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap)) G ∧
      γ₁ (G : Set E)ᶜ = 0 ∧ γ₂ (G : Set E)ᶜ = 0 ∧
      ω ((LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) : Set E)ᶜ) = 0 ∧
      P.map ξ₁ = (γ₁ ∗ ω) ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = (γ₂ ∗ ω) ∗ Measure.dirac x₂ := by
  let K : Submodule ℝ E := LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap)
  by_cases hK : K = ⊥
  · obtain ⟨hg1, hg2⟩ := heyde_theorem_B_dual α
      ((injective_iff_bijective_of_fd _).mp (LinearMap.ker_eq_bot.mp hK)) hξ₁ hξ₂ hind hsymm
    let x₁ : E := ∫ x, x ∂(P.map ξ₁); let x₂ : E := ∫ x, x ∂(P.map ξ₂)
    have hconv_eq : ∀ (μ : Measure E) [IsProbabilityMeasure μ] (m : E),
        μ = ((μ.map (fun x ↦ x - m)) ∗ Measure.dirac 0) ∗ Measure.dirac m := fun μ _ m ↦ by
      rw [conv_dirac_zero_eq]; apply Measure.ext_of_charFun; ext y
      rw [charFun_conv, charFun_dirac,
        show (fun x : E ↦ x - m) = (fun x : E ↦ x + (-m)) from funext fun _ ↦ sub_eq_add_neg _ _,
        charFun_map_add_const, mul_assoc, ← Complex.exp_add]
      simp [inner_neg_left]
    refine ⟨⊤, (P.map ξ₁).map (fun x ↦ x - x₁), (P.map ξ₂).map (fun x ↦ x - x₂),
      Measure.dirac 0, x₁, x₂, inferInstance, inferInstance,
      isGaussian_sub_mean_symm _, isGaussian_sub_mean_symm _, inferInstance,
      fun _ _ ↦ trivial, show Disjoint K ⊤ by rw [hK]; exact disjoint_bot_left,
      by simp, by simp, ?_, hconv_eq _ x₁, hconv_eq _ x₂⟩
    rw [Measure.dirac_apply' _
      (Submodule.isClosed_of_finiteDimensional _).isOpen_compl.measurableSet]
    simp
  · obtain ⟨G, t₁, t₂, τ₁, τ₂, hτ₁_prob, hτ₂_prob, hG_inv, hKG_disj, hG_inj, hτ₁_eq, hτ₂_eq,
      hτ₁_supp, hτ₂_supp, hτ_symm⟩ :=
      exists_invariant_complement_supported_in_ker_add_complement α hK hξ₁ hξ₂ hind hsymm
    let p : ℕ := Module.finrank ℝ K; let q : ℕ := Module.finrank ℝ G
    let V₁ := EuclideanSpace ℝ (Fin p); let V₂ := EuclideanSpace ℝ (Fin q)
    let W := WithLp 2 (V₁ × V₂)
    let bK := stdOrthonormalBasis ℝ K; let bG := stdOrthonormalBasis ℝ G
    let ιK : V₁ →ₗ[ℝ] E := K.subtype.comp bK.repr.symm.toLinearMap
    let ιG : V₂ →ₗ[ℝ] E := G.subtype.comp bG.repr.symm.toLinearMap
    let ιKG : W →ₗ[ℝ] E :=
      { toFun := fun w ↦ ιK (WithLp.ofLp w).1 + ιG (WithLp.ofLp w).2
        map_add' := fun u v ↦ by
          have h1 : (WithLp.ofLp (u + v)).1 = (WithLp.ofLp u).1 + (WithLp.ofLp v).1 := rfl
          have h2 : (WithLp.ofLp (u + v)).2 = (WithLp.ofLp u).2 + (WithLp.ofLp v).2 := rfl
          rw [h1, h2, map_add, map_add]; abel
        map_smul' := fun r u ↦ by
          have h1 : (WithLp.ofLp (r • u)).1 = r • (WithLp.ofLp u).1 := rfl
          have h2 : (WithLp.ofLp (r • u)).2 = r • (WithLp.ofLp u).2 := rfl
          simp only [RingHom.id_apply]
          rw [h1, h2, map_smul, map_smul, smul_add] }
    have hιKG_inj : Function.Injective ιKG := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; rintro ⟨⟨w₁, w₂⟩⟩ hw
      rw [LinearMap.mem_ker] at hw; rw [Submodule.mem_bot]
      have heq : ιK w₁ = -ιG w₂ := eq_neg_of_add_eq_zero_left hw
      have hG0 : ιG w₂ = 0 := Submodule.disjoint_def.mp hKG_disj (ιG w₂)
        (by
          have hmem : -ιG w₂ ∈ K := by
            rw [← heq]; exact (bK.repr.symm w₁).2
          have hmem2 := K.neg_mem hmem; rwa [neg_neg] at hmem2)
        (bG.repr.symm w₂).2
      have hw₁ : w₁ = 0 := bK.repr.symm.injective
        (Subtype.ext (show (bK.repr.symm w₁ : E) = (bK.repr.symm 0 : E) by
          rw [map_zero]; change ιK w₁ = (0 : E); rw [heq, hG0, neg_zero]))
      have hw₂ : w₂ = 0 := bG.repr.symm.injective
        (Subtype.ext (show (bG.repr.symm w₂ : E) = (bG.repr.symm 0 : E) by
          rw [map_zero]; exact hG0))
      rw [hw₁, hw₂]; rfl
    let eKG : W ≃ₗ[ℝ] (K ⊔ G : Submodule ℝ E) := LinearEquiv.ofBijective
      (ιKG.codRestrict (K ⊔ G) fun w ↦ Submodule.add_mem_sup
        (bK.repr.symm (WithLp.ofLp w).1).2 (bG.repr.symm (WithLp.ofLp w).2).2)
      ⟨fun _ _ h ↦ hιKG_inj (congrArg Subtype.val h), by
        rintro ⟨x, hx⟩; obtain ⟨k, hk, g, hg, rfl⟩ := Submodule.mem_sup.mp hx
        exact ⟨WithLp.toLp 2 (bK.repr ⟨k, hk⟩, bG.repr ⟨g, hg⟩), by ext; simp [ιKG, ιK, ιG]⟩⟩
    let πKG : E →ₗ[ℝ] W := eKG.symm.toLinearMap.comp
      (((K ⊔ G).starProjection.toLinearMap).codRestrict (K ⊔ G)
        (fun x ↦ Submodule.starProjection_apply_mem (K ⊔ G) x))
    let mu1 : Measure W := τ₁.map πKG; let mu2 : Measure W := τ₂.map πKG
    have _ : IsProbabilityMeasure mu1 := inferInstance
    have _ : IsProbabilityMeasure mu2 := inferInstance
    have hmu_map : mu1.map ιKG = τ₁ ∧ mu2.map ιKG = τ₂ := by
      have hback : ∀ (τ : Measure E) [IsProbabilityMeasure τ],
          τ ((K ⊔ G : Submodule ℝ E) : Set E)ᶜ = 0 → (τ.map πKG).map ιKG = τ := fun τ _ hs ↦ by
        rw [Measure.map_map ιKG.continuous_of_finiteDimensional.measurable
          πKG.continuous_of_finiteDimensional.measurable]
        have hcongr : (ιKG ∘ πKG) =ᵐ[τ] id := by
          filter_upwards [ae_iff.mpr hs] with x hx
          have hp : ((K ⊔ G).starProjection.toLinearMap.codRestrict (K ⊔ G)
              (fun y ↦ Submodule.starProjection_apply_mem (K ⊔ G) y)) x = ⟨x, hx⟩ :=
            Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hx)
          change (eKG (πKG x) : E) = x; dsimp [πKG]; rw [hp, eKG.apply_symm_apply]
        rw [Measure.map_congr hcongr, Measure.map_id]
      exact ⟨hback τ₁ hτ₁_supp, hback τ₂ hτ₂_supp⟩
    let α_G : G ≃ₗ[ℝ] G := LinearEquiv.ofBijective (α.toLinearMap.restrict hG_inv)
      ((injective_iff_bijective_of_fd _).mp fun _ _ h ↦
        Subtype.ext (α.injective (congrArg Subtype.val h)))
    let β_G : V₂ ≃ₗ[ℝ] V₂ := bG.repr.symm.toLinearEquiv.trans (α_G.trans bG.repr.toLinearEquiv)
    have hinv_G : Function.Bijective ((LinearMap.id : V₂ →ₗ[ℝ] V₂) + β_G.toLinearMap) := by
      refine (injective_iff_bijective_of_fd _).mp fun v₁ v₂ hv ↦ ?_
      rw [← sub_eq_zero] at hv ⊢
      have hv0 : ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) (bG.repr.symm (v₁ - v₂) : E) = 0 := by
        have h1 : (bG.repr.symm
            (((LinearMap.id : V₂ →ₗ[ℝ] V₂) + β_G.toLinearMap) (v₁ - v₂)) : E) = 0 := by
          rw [map_sub, hv, map_zero]; rfl
        simpa [β_G, α_G] using h1
      exact bG.repr.symm.injective
        (Subtype.ext (show (bG.repr.symm (v₁ - v₂) : E) = (bG.repr.symm 0 : E) by
          rw [map_zero]; exact hG_inj _ (bG.repr.symm (v₁ - v₂)).2 hv0))
    have hα_ιKG : ∀ (u₁ : V₁) (u₂ : V₂),
        α (ιKG (WithLp.toLp 2 (u₁, u₂))) = ιKG (WithLp.toLp 2 (-u₁, β_G u₂)) := fun u₁ u₂ ↦ by
      change α (ιK u₁ + ιG u₂) = ιK (-u₁) + ιG (β_G u₂)
      rw [map_add]; congr 1
      · dsimp [ιK]; rw [map_neg, Submodule.coe_neg, eq_neg_iff_add_eq_zero, add_comm]
        have hk := (bK.repr.symm u₁).2
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hk
        exact hk
      · dsimp [ιG, β_G, α_G]; simp
    have hτ_heyde : SatisfiesHeydeEq α.toLinearMap τ₁ τ₂ := by
      let P' : Measure (E × E) := τ₁.prod τ₂; have _ : IsProbabilityMeasure P' := inferInstance
      have hind_prod : IndepFun Prod.fst Prod.snd P' := by
        rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable]
        have hpair : (fun x : E × E ↦ (x.1, x.2)) = id := rfl
        dsimp [P']
        rw [hpair, Measure.map_id, Measure.map_fst_prod, Measure.map_snd_prod,
          measure_univ, measure_univ, one_smul, one_smul]
      have hs := hτ_symm (Ω' := E × E) (P' := P') (η₁ := Prod.fst) (η₂ := Prod.snd)
        measurable_fst measurable_snd hind_prod
        (by dsimp [P']; rw [Measure.map_fst_prod, measure_univ, one_smul])
        (by dsimp [P']; rw [Measure.map_snd_prod, measure_univ, one_smul])
      have h1 := (isCondDistribSymmetric_iff_satisfiesHeydeEq α measurable_fst measurable_snd
        hind_prod).mp hs
      dsimp [P'] at h1
      rwa [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ,
        one_smul, one_smul] at h1
    have hadj_ιKG_surj : Function.Surjective (LinearMap.adjoint ιKG) := by
      rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
      intro w hw; rw [Submodule.mem_bot]
      have h0 : LinearMap.adjoint (LinearMap.adjoint ιKG) w = 0 := by
        apply ext_inner_left ℝ; intro x
        rw [LinearMap.adjoint_inner_right, inner_zero_right]
        exact (Submodule.mem_orthogonal _ w).mp hw (LinearMap.adjoint ιKG x) ⟨x, rfl⟩
      rw [LinearMap.adjoint_adjoint] at h0; exact hιKG_inj (h0.trans (map_zero ιKG).symm)
    have hprod_heyde : ∀ (u₁ v₁ : V₁) (u₂ v₂ : V₂),
        charFun mu1 (WithLp.toLp 2 (u₁ + v₁, u₂ + v₂)) *
          charFun mu2 (WithLp.toLp 2 (u₁ - v₁, u₂ + LinearMap.adjoint β_G.toLinearMap v₂)) =
        charFun mu1 (WithLp.toLp 2 (u₁ - v₁, u₂ - v₂)) *
          charFun mu2 (WithLp.toLp 2 (u₁ + v₁, u₂ - LinearMap.adjoint β_G.toLinearMap v₂)) := by
      intro u₁ v₁ u₂ v₂
      obtain ⟨yu, hyu⟩ := hadj_ιKG_surj (WithLp.toLp 2 (u₁, u₂))
      obtain ⟨yv, hyv⟩ := hadj_ιKG_surj (WithLp.toLp 2 (v₁, v₂))
      have hadj_α : LinearMap.adjoint ιKG (LinearMap.adjoint α.toLinearMap yv) =
          WithLp.toLp 2 (-v₁, LinearMap.adjoint β_G.toLinearMap v₂) := by
        apply ext_inner_left ℝ; rintro ⟨⟨w₁, w₂⟩⟩
        rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right, LinearEquiv.coe_coe,
          hα_ιKG w₁ w₂, ← LinearMap.adjoint_inner_right, hyv,
          WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        simp [inner_neg_left, inner_neg_right, LinearMap.adjoint_inner_right]
      have h1 := hτ_heyde yu yv
      simp only [← hmu_map.1, ← hmu_map.2, charFun_map_linear, map_add, map_sub,
        hyu, hyv, hadj_α] at h1
      have hadd : ∀ (a₁ b₁ : V₁) (a₂ b₂ : V₂),
          WithLp.toLp 2 (a₁, a₂) + WithLp.toLp 2 (b₁, b₂) = WithLp.toLp 2 (a₁ + b₁, a₂ + b₂) :=
        fun _ _ _ _ ↦ rfl
      have hsub : ∀ (a₁ b₁ : V₁) (a₂ b₂ : V₂),
          WithLp.toLp 2 (a₁, a₂) - WithLp.toLp 2 (b₁, b₂) = WithLp.toLp 2 (a₁ - b₁, a₂ - b₂) :=
        fun _ _ _ _ ↦ rfl
      rw [hadd, hadd, hsub, hsub] at h1
      simp only [sub_eq_add_neg, neg_neg] at h1 ⊢
      exact h1
    obtain ⟨gam1, gam2, om0, b₁, b₂, hgam1_gauss, hgam2_gauss, hgam1_symm, hgam2_symm, _, _,
      hmu1_eq, hmu2_eq⟩ := solve_product_heyde_eq β_G hinv_G mu1 mu2 hprod_heyde
    let γ₁ : Measure E := gam1.map ιG; let γ₂ : Measure E := gam2.map ιG
    let ω : Measure E := om0.map ιK
    have _ : IsGaussian γ₁ := isGaussian_map ιG.toContinuousLinearMap
    have _ : IsGaussian γ₂ := isGaussian_map ιG.toContinuousLinearMap
    have _ : IsProbabilityMeasure ω := inferInstance
    have hγ_symm_E : ∀ (gam : Measure V₂) [IsGaussian gam],
        gam.map (-id) = gam → (gam.map ιG).map (-id) = gam.map ιG := fun gam _ hsym ↦ by
      apply Measure.ext_of_charFun; ext y
      rw [charFun_neg_id, charFun_map_linear, charFun_map_linear, map_neg, ← charFun_neg_id, hsym]
    have hsupp_map : ∀ {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
        [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
        (ν : Measure U) (S : Submodule ℝ E) (ι : U →ₗ[ℝ] E),
        (∀ u : U, ι u ∈ S) → (ν.map ι) (S : Set E)ᶜ = 0 := fun ν S ι hmem ↦ by
      rw [Measure.map_apply ι.continuous_of_finiteDimensional.measurable
        (Submodule.isClosed_of_finiteDimensional _).isOpen_compl.measurableSet,
        show (ι ⁻¹' (S : Set E)ᶜ) = ∅ by ext u; simp [hmem u], measure_empty]
    have hpush_prod : ∀ (gam : Measure V₂) [IsGaussian gam] (b : V₂),
        (((om0.prod gam).map (WithLp.toLp 2)) ∗ Measure.dirac (WithLp.toLp 2 (0, b))).map ιKG =
          ((gam.map ιG) ∗ (om0.map ιK)) ∗ Measure.dirac (ιG b) := fun gam _ b ↦ by
      apply Measure.ext_of_charFun; ext y
      rw [charFun_map_linear, charFun_conv, charFun_conv, charFun_conv, charFun_dirac,
        charFun_dirac, MeasureTheory.charFun_prod, charFun_map_linear, charFun_map_linear]
      have hadj1 : (WithLp.ofLp (LinearMap.adjoint ιKG y)).1 = LinearMap.adjoint ιK y := by
        apply ext_inner_left ℝ; intro v₁; rw [LinearMap.adjoint_inner_right]
        have h1 := LinearMap.adjoint_inner_right ιKG (WithLp.toLp 2 (v₁, (0 : V₂))) y
        rw [WithLp.prod_inner_apply] at h1; simpa [ιKG, ιK] using h1
      have hadj2 : (WithLp.ofLp (LinearMap.adjoint ιKG y)).2 = LinearMap.adjoint ιG y := by
        apply ext_inner_left ℝ; intro v₂; rw [LinearMap.adjoint_inner_right]
        have h1 := LinearMap.adjoint_inner_right ιKG (WithLp.toLp 2 ((0 : V₁), v₂)) y
        rw [WithLp.prod_inner_apply] at h1; simpa [ιKG, ιG] using h1
      rw [hadj1, hadj2, LinearMap.adjoint_inner_right]
      simp only [ιKG, ιG, ιK, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add]; ring
    have hunshift : ∀ (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (t s : E), μ ∗ Measure.dirac t = ν ∗ Measure.dirac s →
          μ = ν ∗ Measure.dirac (s - t) := fun μ ν _ _ t s heq ↦ by
      have h1 := congrArg (· ∗ Measure.dirac (-t)) heq
      rwa [conv_dirac_add_dirac, conv_dirac_add_dirac, add_neg_cancel, conv_dirac_zero_eq,
        ← sub_eq_add_neg] at h1
    refine ⟨G, γ₁, γ₂, ω, ιG b₁ - t₁, ιG b₂ - t₂, inferInstance, inferInstance,
      hγ_symm_E gam1 hgam1_symm, hγ_symm_E gam2 hgam2_symm, inferInstance, hG_inv, hKG_disj,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact hsupp_map gam1 G ιG (fun v ↦ (bG.repr.symm v).2)
    · exact hsupp_map gam2 G ιG (fun v ↦ (bG.repr.symm v).2)
    · exact hsupp_map om0 (LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap))
        ιK (fun v ↦ (bK.repr.symm v).2)
    · exact hunshift (P.map ξ₁) (γ₁ ∗ ω) t₁ (ιG b₁)
        (hτ₁_eq.trans (by rw [← hmu_map.1, hmu1_eq]; exact hpush_prod gam1 b₁))
    · exact hunshift (P.map ξ₂) (γ₂ ∗ ω) t₂ (ιG b₂)
        (hτ₂_eq.trans (by rw [← hmu_map.2, hmu2_eq]; exact hpush_prod gam2 b₂))

/-- **Theorem 2.1 sharpness converse (`main.tex:475-490`).** For any invertible linear operator `α`
on `E`, any `α`-invariant subspace `G`, any symmetric Gaussian distributions `γ₁, γ₂` supported in
`G` with characteristic functions `charFun γⱼ y = exp(-⟪Aⱼ y, y⟫)` where `A₁, A₂` are symmetric and
`⟪A₁ u, v⟫ + ⟪A₂ u, LinearMap.adjoint α v⟫ = 0` for `u, v ∈ G`, any probability measure `ω`
supported in `K = ker(I + α)`, and any shift vectors `x₁, x₂ : E` with `x₁ + α x₂ = 0`, the
distributions `(γ₁ ∗ ω) ∗ dirac x₁` and `(γ₂ ∗ ω) ∗ dirac x₂` satisfy Heyde's functional
equation. -/
theorem heyde_characterization_rn_converse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (α : E ≃ₗ[ℝ] E)
    (G : Submodule ℝ E) (hG_inv : ∀ x ∈ G, α x ∈ G)
    (γ₁ γ₂ ω : Measure E) [IsGaussian γ₁] [IsGaussian γ₂] [IsProbabilityMeasure ω]
    (hγ₁_symm : γ₁.map (-id) = γ₁) (hγ₂_symm : γ₂.map (-id) = γ₂)
    (hγ₁_supp : γ₁ (G : Set E)ᶜ = 0) (hγ₂_supp : γ₂ (G : Set E)ᶜ = 0)
    (A₁ A₂ : E →ₗ[ℝ] E) (hA₁_symm : A₁.IsSymmetric) (hA₂_symm : A₂.IsSymmetric)
    (hA₁_cf : ∀ y : E, charFun γ₁ y = Complex.exp (-⟪A₁ y, y⟫))
    (hA₂_cf : ∀ y : E, charFun γ₂ y = Complex.exp (-⟪A₂ y, y⟫))
    (hA_rel : ∀ u ∈ G, ∀ v ∈ G, ⟪A₁ u, v⟫ + ⟪A₂ u, LinearMap.adjoint α.toLinearMap v⟫ = 0)
    (hω_supp : ω ((LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) + α.toLinearMap) : Set E)ᶜ) = 0)
    {x₁ x₂ : E} (hx : x₁ + α x₂ = 0) :
    SatisfiesHeydeEq α.toLinearMap ((γ₁ ∗ ω) ∗ Measure.dirac x₁) ((γ₂ ∗ ω) ∗ Measure.dirac x₂) := by
  rw [satisfiesHeydeEq_conv_dirac_iff α.toLinearMap (γ₁ ∗ ω) (γ₂ ∗ ω) hx, satisfiesHeydeEq_iff]
  intro u v; rw [charFun_conv, charFun_conv, charFun_conv, charFun_conv]
  let α_adj : E →ₗ[ℝ] E := LinearMap.adjoint α.toLinearMap
  have hω_eq : charFun ω (u + v) * charFun ω (u + α_adj v) =
      charFun ω (u - v) * charFun ω (u - α_adj v) := by
    have h1 : charFun ω (u + v) = charFun ω (u - α_adj v) := by
      rw [charFun_apply, charFun_apply]; refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hω_supp] with x hxK
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hxK
      have hαx : α x = -x := eq_neg_of_add_eq_zero_right hxK
      congr 2; rw [inner_add_right, inner_sub_right, LinearMap.adjoint_inner_right,
        LinearEquiv.coe_coe, hαx, inner_neg_left, sub_neg_eq_add]
    have h2 : charFun ω (u + α_adj v) = charFun ω (u - v) := by
      rw [charFun_apply, charFun_apply]; refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hω_supp] with x hxK
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hxK
      have hαx : α x = -x := eq_neg_of_add_eq_zero_right hxK
      congr 2; rw [inner_add_right, inner_sub_right, LinearMap.adjoint_inner_right,
        LinearEquiv.coe_coe, hαx, inner_neg_left, ← sub_eq_add_neg]
    rw [h1, h2, mul_comm]
  have hA_orth : ∀ (γ : Measure E) [IsGaussian γ] (A : E →ₗ[ℝ] E),
      A.IsSymmetric → (∀ y : E, charFun γ y = Complex.exp (-⟪A y, y⟫)) →
      γ (G : Set E)ᶜ = 0 → ∀ z ∈ Gᗮ, A z = 0 := fun γ _ A hsymm hcf hsupp z hz ↦ by
    refine (ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff γ A hsymm
      (fun y ↦ ?_) hcf G).mp hsupp z hz
    have hn := norm_charFun_le_one (μ := γ) y
    rw [hcf y, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_le_one_iff] at hn
    linarith
  have hA₁_orth := hA_orth γ₁ A₁ hA₁_symm hA₁_cf hγ₁_supp
  have hA₂_orth := hA_orth γ₂ A₂ hA₂_symm hA₂_cf hγ₂_supp
  have hadj_G_orth : ∀ z ∈ Gᗮ, α_adj z ∈ Gᗮ := fun z hz ↦
    (Submodule.mem_orthogonal G (α_adj z)).mpr fun g hg ↦ by
      rw [LinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal G z).mp hz (α g) (hG_inv g hg)
  have hA_heyde : ⟪A₁ (u + v), u + v⟫ + ⟪A₂ (u + α_adj v), u + α_adj v⟫ =
      ⟪A₁ (u - v), u - v⟫ + ⟪A₂ (u - α_adj v), u - α_adj v⟫ := by
    obtain ⟨uG, huG, uO, huO, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := G) u
    obtain ⟨vG, hvG, vO, hvO, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := G) v
    obtain ⟨wG, hwG, wO, hwO, hw_eq⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := G) (α_adj vG)
    have h1_bilin : ⟪A₁ uG, vG⟫ = ⟪A₁ (uG + uO), vG + vO⟫ := by
      simp only [map_add, inner_add_left, inner_add_right, hA₁_orth uO huO, inner_zero_left]
      rw [hA₁_symm uG vO, hA₁_orth vO hvO, inner_zero_right]; ring
    have h2_bilin : ⟪A₂ uG, wG⟫ = ⟪A₂ (uG + uO), α_adj (vG + vO)⟫ := by
      rw [map_add α_adj, hw_eq]
      simp only [map_add, inner_add_left, inner_add_right, hA₂_orth uO huO, inner_zero_left]
      rw [hA₂_symm uG wO, hA₂_orth wO hwO, inner_zero_right,
        hA₂_symm uG (α_adj vO), hA₂_orth (α_adj vO) (hadj_G_orth vO hvO),
        inner_zero_right]; ring
    have h2_rel : ⟪A₂ uG, wG⟫ = ⟪A₂ uG, α_adj vG⟫ := by
      rw [hw_eq, inner_add_right, hA₂_symm uG wO, hA₂_orth wO hwO, inner_zero_right, add_zero]
    have hcross : ⟪A₁ (uG + uO), vG + vO⟫ + ⟪A₂ (uG + uO), α_adj (vG + vO)⟫ = 0 := by
      rw [← h1_bilin, ← h2_bilin, h2_rel]; exact hA_rel uG huG vG hvG
    have hpolar : ∀ (A : E →ₗ[ℝ] E), A.IsSymmetric → ∀ x y : E,
        ⟪A (x + y), x + y⟫ - ⟪A (x - y), x - y⟫ = 4 * ⟪A x, y⟫ := fun A hsym x y ↦ by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      have hs : ⟪A y, x⟫ = ⟪A x, y⟫ := by rw [hsym y x, real_inner_comm]
      linarith
    have hexp1 := hpolar A₁ hA₁_symm (uG + uO) (vG + vO)
    have hexp2 := hpolar A₂ hA₂_symm (uG + uO) (α_adj (vG + vO)); linarith
  have hγ_eq : charFun γ₁ (u + v) * charFun γ₂ (u + α_adj v) =
      charFun γ₁ (u - v) * charFun γ₂ (u - α_adj v) := by
    rw [← hγ₁_symm, ← hγ₂_symm, charFun_neg_id, charFun_neg_id, charFun_neg_id, charFun_neg_id,
      hA₁_cf, hA₂_cf, hA₁_cf, hA₂_cf, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg,
      ← Complex.ofReal_neg, ← Complex.ofReal_add]; congr 1; linarith
  calc charFun γ₁ (u + v) * charFun ω (u + v) *
        (charFun γ₂ (u + α_adj v) * charFun ω (u + α_adj v))
    _ = (charFun γ₁ (u + v) * charFun γ₂ (u + α_adj v)) *
          (charFun ω (u + v) * charFun ω (u + α_adj v)) := by ring
    _ = (charFun γ₁ (u - v) * charFun γ₂ (u - α_adj v)) *
          (charFun ω (u - v) * charFun ω (u - α_adj v)) := by rw [hγ_eq, hω_eq]
    _ = charFun γ₁ (u - v) * charFun ω (u - v) *
          (charFun γ₂ (u - α_adj v) * charFun ω (u - α_adj v)) := by ring

end MainCharacterization

end Papers.arxiv_2307_01132
