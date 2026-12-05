module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2303_02301.QuantumComplexityDefs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.Instances.Rat

/-!
# Section 3 Main Result: Theorem 15 and Non-Vacuity

This module proves Theorem 15 (`\\label{KEP4}`, `main.tex:568–578`) and its Kirchberg Embedding
Problem specialization, together with a non-degenerate joint non-vacuity witness for Section 3 of
Fox, Goldbring, and Hart (`arXiv:2303.02301`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra

section Theorem15KEP4

private lemma truncateVars_gameOpTemplatePoly (E : EncodedNonlocalGame) :
    truncateVars (2 * E.n * E.k) (gameOpTemplatePoly E) = gameOpTemplatePoly E := by
  have hadd_tr : ∀ (l : ℕ) (p₁ p₂ : RatStarPoly ℕ),
      truncateVars l p₁ = p₁ → truncateVars l p₂ = p₂ →
      truncateVars l (RatStarPoly.add p₁ p₂) = RatStarPoly.add p₁ p₂ := by
    intro l p₁ p₂ h1 h2
    rw [truncateVars_add, h1, h2]
  have hsmul_tr : ∀ (l : ℕ) (c : GaussianRat) (p : RatStarPoly ℕ),
      truncateVars l p = p →
        truncateVars l (RatStarPoly.smul c p) = RatStarPoly.smul c p := by
    intro l c p hp
    rw [truncateVars_smul, hp]
  have hmul_tr : ∀ (l : ℕ) (p₁ p₂ : RatStarPoly ℕ),
      truncateVars l p₁ = p₁ → truncateVars l p₂ = p₂ →
      truncateVars l (RatStarPoly.mul p₁ p₂) = RatStarPoly.mul p₁ p₂ := by
    intro l p₁ p₂ h1 h2
    refine truncateVars_eq_self_of_forall_lt fun t ht lit hlit ↦ ?_
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := RatStarPoly.mem_mul_iff.mp ht
    rcases List.mem_append.mp hlit with h | h
    · exact (mem_truncateVars_iff.mp (h1.symm ▸ ht₁)).2 lit h
    · exact (mem_truncateVars_iff.mp (h2.symm ▸ ht₂)).2 lit h
  have hsub_tr : ∀ (l : ℕ) (p₁ p₂ : RatStarPoly ℕ),
      truncateVars l p₁ = p₁ → truncateVars l p₂ = p₂ →
      truncateVars l (RatStarPoly.sub p₁ p₂) = RatStarPoly.sub p₁ p₂ := by
    intro l p₁ p₂ h1 h2
    rw [truncateVars_sub, h1, h2]
  have hsqrt_tr : ∀ (l rr : ℕ) (p : RatStarPoly ℕ),
      truncateVars l p = p → truncateVars l (sqrtPoly rr p) = sqrtPoly rr p := by
    intro l rr p hp
    induction rr with
    | zero => exact truncateVars_nil l
    | succ rr ih =>
      exact hadd_tr l _ _ ih (hsmul_tr l _ _ (hsub_tr l p _ hp (hmul_tr l _ _ ih ih)))
  have hoz_tr : ∀ (l rr : ℕ) (p₁ p₂ : RatStarPoly ℕ),
      truncateVars l p₁ = p₁ → truncateVars l p₂ = p₂ →
      truncateVars l (ozawaPoly rr p₁ p₂) = ozawaPoly rr p₁ p₂ := by
    intro l rr p₁ p₂ h1 h2
    exact hsmul_tr l _ _ (hadd_tr l _ _
      (hmul_tr l _ _ (hmul_tr l _ _ (hsqrt_tr l rr p₁ h1) h2) (hsqrt_tr l rr p₁ h1))
      (hmul_tr l _ _ (hmul_tr l _ _ (hsqrt_tr l rr p₂ h2) h1) (hsqrt_tr l rr p₂ h2)))
  have hfold_tr : ∀ (l m : ℕ) (f : ℕ → RatStarPoly ℕ),
      (∀ i < m, truncateVars l (f i) = f i) →
      truncateVars l ((List.range m).foldr (fun i acc ↦ RatStarPoly.add (f i) acc) []) =
        (List.range m).foldr (fun i acc ↦ RatStarPoly.add (f i) acc) [] := by
    intro l m f hf
    have : ∀ L : List ℕ, (∀ i ∈ L, truncateVars l (f i) = f i) →
        truncateVars l (L.foldr (fun i acc ↦ RatStarPoly.add (f i) acc) []) =
          L.foldr (fun i acc ↦ RatStarPoly.add (f i) acc) [] := by
      intro L hL
      induction L with
      | nil => exact truncateVars_nil l
      | cons i tl ih =>
        exact hadd_tr l _ _ (hL i List.mem_cons_self)
          (ih fun j hj ↦ hL j (List.mem_cons_of_mem i hj))
    exact this (List.range m) fun i hi ↦ hf i (List.mem_range.mp hi)
  rw [gameOpTemplatePoly_eq]
  refine hfold_tr _ E.n _ fun x hx ↦ hfold_tr _ E.n _ fun y hy ↦
    hsmul_tr _ _ _ (hfold_tr _ E.k _ fun a ha ↦ hfold_tr _ E.k _ fun b hb ↦ ?_)
  have h2nk : 2 * E.n * E.k = E.n * E.k + E.n * E.k := by ring
  split_ifs
  · refine hoz_tr _ _ _ _ ?_ ?_
    · have hlt : aliceVarIdx E.k x a < 2 * E.n * E.k := by
        rw [aliceVarIdx_eq, h2nk]
        have : x * E.k + a < E.n * E.k := by
          calc
            x * E.k + a < x * E.k + E.k := Nat.add_lt_add_left ha _
            _ = (x + 1) * E.k := by ring
            _ ≤ E.n * E.k := Nat.mul_le_mul_right E.k hx
        omega
      exact truncateVars_var_of_lt hlt
    · have hlt : bobVarIdx E.n E.k y b < 2 * E.n * E.k := by
        rw [bobVarIdx_eq, h2nk]
        have : y * E.k + b < E.n * E.k := by
          calc
            y * E.k + b < y * E.k + E.k := Nat.add_lt_add_left hb _
            _ = (y + 1) * E.k := by ring
            _ ≤ E.n * E.k := Nat.mul_le_mul_right E.k hy
        omega
      exact truncateVars_var_of_lt hlt
  · exact truncateVars_nil _

private lemma exists_pos_slack {α : Type*} [Finite α] {B : ℝ} {f : α → ℝ}
    (h : ∀ a : α, f a < B) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ a : α, f a ≤ B - 4 * γ := by
  have := Fintype.ofFinite α
  by_cases hne : Nonempty α
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ (fun a ↦ (B - f a) / 4)
      ⟨hne.some, Finset.mem_univ _⟩
    refine ⟨(B - f a₀) / 4, by linarith [h a₀], fun a ↦ ?_⟩
    have hle := ha₀ a (Finset.mem_univ a)
    linarith
  · exact ⟨1, zero_lt_one, fun a ↦ (hne ⟨a⟩).elim⟩

private lemma list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_castSucc]
    rfl

universe u

/-- **Theorem 15** (`\label{KEP4}`, `main.tex:568–578`): If there exists a locally universal unital
C\*-algebra `C` that has a computable presentation `PC`, then for every computable function
`δ : ℕ → ℝ` (in particular any computable `δ : ℕ → [0, 1]`), every language `L ∈ MIP^{co}_{δ, op}`
is recursively enumerable. -/
theorem rePred_of_mem_MIP_co_delta_op_of_locallyUniversal
    {C : Type u} [CStarAlgebra C] (hCU : IsLocallyUniversal C)
    (PC : Presentation C) (hPC : IsComputablePresentation PC)
    (δ : ℕ → ℝ) (hδ_comp : IsComputableRealSeq δ)
    {L : Set (List Bool)} (hL : L ∈ MIP_co_delta_op δ) :
    REPred (fun z : List Bool ↦ z ∈ L) := by
  -- Step 0: Reflect `(C, PC)` to `Type 0` and equip `C₀` with its spectral C*-order:
  let C₀ : Type := PresentationType0 PC
  let eC : C₀ ≃⋆ₐ[ℂ] C := presentationEquivType0 PC
  let PC₀ : Presentation C₀ := presentationType0 PC
  have hC₀U : IsLocallyUniversal C₀ := isLocallyUniversal_of_starAlgEquiv eC.symm hCU
  have : Nontrivial C₀ := hC₀U.nontrivial
  have hPC₀ : IsComputablePresentation PC₀ :=
    isComputablePresentation_of_starAlgEquiv eC.symm
      (fun m ↦ by
        dsimp only [eC, PC₀]
        rw [← presentationEquivType0_gen PC m, StarAlgEquiv.symm_apply_apply]) hPC
  let _ : PartialOrder C₀ := CStarAlgebra.spectralOrder C₀
  have : StarOrderedRing C₀ := CStarAlgebra.spectralOrderedRing C₀
  -- Step 1: Extract computable game reduction `g` and upper/lower norm enumerators for `PC₀`:
  obtain ⟨g, hg_poly, hg_yes, hg_no⟩ := hL
  have hcomp_g : _root_.Computable g :=
    computable_of_computableInPolyTime hg_poly Primrec.id.to_comp
      computable_encEncodedNonlocalGame
  obtain ⟨approxΔ, hcompΔ, hspecΔ⟩ := hδ_comp
  obtain ⟨c_up, hc_up⟩ := rePred_iff_exists_code.mp
    (rePred_norm_lt_of_isComputablePresentation hPC₀)
  obtain ⟨c_lo, hc_lo⟩ := rePred_iff_exists_code.mp
    (rePred_norm_gt_of_isComputablePresentation hPC₀)
  -- Step 2: Define the computable witness verifier `checkWitness z w` (`main.tex:573–574`):
  have hcomp_check :
      ComputablePred (Function.uncurry (checkGameCertWitness g approxΔ c_up c_lo)) :=
    computablePred_checkGameCertWitness hcomp_g hcompΔ c_up c_lo
  refine REPred.of_eq (ComputablePred.rePred_exists hcomp_check) fun z ↦ Iff.symm ?_
  simp_rw [checkGameCertWitness_eq]
  set E := g z
  set G := E.toNonlocalGame
  constructor
  · -- Step 3 (Completeness, `main.tex:575`): `z ∈ L → ∃ w, checkWitness z w`!
    intro hzL
    have hval1 : deltaOpCommutingValue G (δ z.length) = 1 := hg_yes z hzL
    obtain ⟨ℋ, σ, hσ_ac, hσ_val⟩ :=
      exists_hilbert_deltaOp_strategy_gt G (c := 15 / 16) (by norm_num)
        (by rw [hval1]; norm_num)
    have hk_ge1 : 1 ≤ E.k := by
      by_contra hk0
      have hk_eq0 : E.k = 0 := by omega
      have hsub : Subsingleton ℋ.toCStarAlg.carrier := by
        let x₀ : Fin E.n := ⟨0, G.n_pos⟩
        have h1 := (σ.alice x₀).sum_effect
        rw [Finset.sum_eq_zero fun a _ ↦ Fin.elim0 (hk_eq0 ▸ a)] at h1
        exact subsingleton_of_zero_eq_one h1
      have h0 : strategyValue G σ = 0 := by
        rw [strategyValue_eq_re_state_gameOperator,
          Subsingleton.elim (gameOperator G σ.alice σ.bob) 0, map_zero, Complex.zero_re]
      linarith
    have hnorm_G_gt : (15 / 16 : ℝ) < ‖gameOperator G σ.alice σ.bob‖ :=
      hσ_val.trans_le (strategyValue_le_norm_gameOperator G σ)
    -- Build the separable C*-subalgebra `D` of `B(ℋ)` generated by `{√A^x_a, √B^y_b}`:
    let sqrtGen : ℕ → ℋ.toCStarAlg.carrier :=
      assignAB (fun x a ↦ CFC.sqrt ((σ.alice x).effect a))
        (fun y b ↦ CFC.sqrt ((σ.bob y).effect b))
    let DSub := (StarAlgebra.adjoin ℂ (Set.range sqrtGen)).topologicalClosure
    have : IsClosed (DSub : Set ℋ.toCStarAlg.carrier) := by
      rw [StarSubalgebra.topologicalClosure_coe]; exact isClosed_closure
    have hH_nontriv : Nontrivial ℋ.toCStarAlg.carrier := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      have h0 : strategyValue G σ = 0 := by
        rw [strategyValue_eq_re_state_gameOperator,
          Subsingleton.elim (gameOperator G σ.alice σ.bob) 0, map_zero, Complex.zero_re]
      linarith
    have : Nontrivial DSub :=
      ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℋ.toCStarAlg.carrier) (congrArg Subtype.val h)⟩⟩
    let _ : PartialOrder DSub := CStarAlgebra.spectralOrder DSub
    have : StarOrderedRing DSub := CStarAlgebra.spectralOrderedRing DSub
    have : TopologicalSpace.SeparableSpace DSub := separableSpace_topologicalClosure_adjoin sqrtGen
    have hsqrtA_mem : ∀ (x : Fin E.n) (a : Fin E.k),
        CFC.sqrt ((σ.alice x).effect a) ∈ DSub := fun x a ↦ by
      refine subset_closure (StarAlgebra.subset_adjoin ℂ (Set.range sqrtGen)
        ⟨aliceVarIdx E.k x.val a.val, ?_⟩)
      exact assignAB_aliceVarIdx _ _ x a
    have hsqrtB_mem : ∀ (y : Fin E.n) (b : Fin E.k),
        CFC.sqrt ((σ.bob y).effect b) ∈ DSub := fun y b ↦ by
      refine subset_closure (StarAlgebra.subset_adjoin ℂ (Set.range sqrtGen)
        ⟨bobVarIdx E.n E.k y.val b.val, ?_⟩)
      exact assignAB_bobVarIdx _ _ y b
    let wAD (x : Fin E.n) (a : Fin E.k) : DSub :=
      ⟨CFC.sqrt ((σ.alice x).effect a), hsqrtA_mem x a⟩
    let wBD (y : Fin E.n) (b : Fin E.k) : DSub :=
      ⟨CFC.sqrt ((σ.bob y).effect b), hsqrtB_mem y b⟩
    have hwAD_sq : ∀ x a, (star (wAD x a) * wAD x a : DSub).1 = (σ.alice x).effect a := by
      intro x a
      change star (CFC.sqrt ((σ.alice x).effect a)) * CFC.sqrt ((σ.alice x).effect a) = _
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self _ ((σ.alice x).nonneg a)]
    have hwBD_sq : ∀ y b, (star (wBD y b) * wBD y b : DSub).1 = (σ.bob y).effect b := by
      intro y b
      change star (CFC.sqrt ((σ.bob y).effect b)) * CFC.sqrt ((σ.bob y).effect b) = _
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self _ ((σ.bob y).nonneg b)]
    let AD : GameMeasurement G DSub := fun x ↦
      { effect := fun a ↦ star (wAD x a) * wAD x a
        nonneg := fun a ↦ star_mul_self_nonneg (wAD x a)
        sum_effect := Subtype.ext <| by
          rw [← DSub.coe_subtype, map_sum, map_one]
          simp_rw [DSub.coe_subtype, hwAD_sq]
          exact (σ.alice x).sum_effect }
    let BD : GameMeasurement G DSub := fun y ↦
      { effect := fun b ↦ star (wBD y b) * wBD y b
        nonneg := fun b ↦ star_mul_self_nonneg (wBD y b)
        sum_effect := Subtype.ext <| by
          rw [← DSub.coe_subtype, map_sum, map_one]
          simp_rw [DSub.coe_subtype, hwBD_sq]
          exact (σ.bob y).sum_effect }
    have hmap_AD : (fun x ↦ mapMeasurement DSub.subtype (AD x)) = σ.alice := by
      funext x; ext a; exact hwAD_sq x a
    have hmap_BD : (fun y ↦ mapMeasurement DSub.subtype (BD y)) = σ.bob := by
      funext y; ext b; exact hwBD_sq y b
    have hnorm_GD : (15 / 16 : ℝ) < ‖gameOperator G AD BD‖ := by
      have h1 : ‖gameOperator G AD BD‖ = ‖DSub.subtype (gameOperator G AD BD)‖ :=
        (NonUnitalStarAlgHom.norm_map DSub.subtype Subtype.val_injective _).symm
      rw [h1, map_gameOperator G DSub.subtype AD BD, hmap_AD, hmap_BD]
      exact hnorm_G_gt
    have hpoly_D_gt : (13 / 16 : ℝ) <
        ‖(gameOpTemplatePoly E).eval
          (assignAB (fun x a ↦ (AD x).effect a) (fun y b ↦ (BD y).effect b))‖ := by
      have herr := norm_gameOperator_sub_eval_gameOpTemplatePoly_le E AD BD
      have htri : ‖gameOperator G AD BD‖ ≤
          ‖(gameOpTemplatePoly E).eval
            (assignAB (fun x a ↦ (AD x).effect a) (fun y b ↦ (BD y).effect b))‖ +
          ‖gameOperator G AD BD -
            (gameOpTemplatePoly E).eval
              (assignAB (fun x a ↦ (AD x).effect a) (fun y b ↦ (BD y).effect b))‖ := by
        have : gameOperator G AD BD =
            (gameOpTemplatePoly E).eval
              (assignAB (fun x a ↦ (AD x).effect a) (fun y b ↦ (BD y).effect b)) +
            (gameOperator G AD BD -
              (gameOpTemplatePoly E).eval
                (assignAB (fun x a ↦ (AD x).effect a) (fun y b ↦ (BD y).effect b))) := by abel
        exact (congrArg norm this).le.trans (norm_add_le _ _)
      linarith
    -- Embed `DSub` into an ultrapower `Ultrapower 𝒰 C₀` via `hC₀U`:
    obtain ⟨𝒰, -, ψ, hψ_inj⟩ := hC₀U.exists_embedding DSub
    let _ : PartialOrder (Ultrapower 𝒰 C₀) := CStarAlgebra.spectralOrder (Ultrapower 𝒰 C₀)
    have : StarOrderedRing (Ultrapower 𝒰 C₀) := CStarAlgebra.spectralOrderedRing (Ultrapower 𝒰 C₀)
    have hψ_isom : ∀ d : DSub, ‖ψ d‖ = ‖d‖ := NonUnitalStarAlgHom.norm_map ψ hψ_inj
    -- Lift `ψ (wAD x a)` and `ψ (wBD y b)` to unit-ball bounded families in `C₀`:
    have clampUnit : ∀ u : Ultrapower 𝒰 C₀, ‖u‖ ≤ 1 →
        ∃ fam : BoundedFamily (fun _ : ℕ ↦ C₀),
          Ultraproduct.mk 𝒰 fam = u ∧ ∀ m, ‖fam m‖ ≤ 1 := by
      intro u hu
      obtain ⟨f₀, rfl⟩ := Ultraproduct.mk_surjective 𝒰 u
      let fam : BoundedFamily (fun _ : ℕ ↦ C₀) :=
        BoundedFamily.ofBounded
          (fun m ↦ (((max 1 ‖f₀ m‖)⁻¹ : ℝ) : ℂ) • f₀ m) 1 fun m ↦ by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact (inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr (by simp)
      refine ⟨fam, ?_, fun m ↦ ?_⟩
      · apply eq_of_sub_eq_zero
        rw [← map_sub, Ultraproduct.mk_eq_zero_iff]
        have hdiff_norm : ∀ m, ‖(fam - f₀) m‖ = max 1 ‖f₀ m‖ - 1 := fun m ↦ by
          dsimp only [fam]
          rw [BoundedFamily.sub_apply, BoundedFamily.ofBounded_apply]
          by_cases hle : ‖f₀ m‖ ≤ 1
          · rw [max_eq_left hle]; simp
          · push Not at hle
            rw [max_eq_right hle.le]
            have hsub : ((((‖f₀ m‖)⁻¹ : ℝ) : ℂ) • f₀ m) - f₀ m =
                ((((‖f₀ m‖)⁻¹ - 1 : ℝ) : ℂ)) • f₀ m := by
              push_cast; module
            rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonpos (by have := inv_le_one_of_one_le₀ hle.le; linarith)]
            field_simp [hle.ne']; ring
        simp_rw [hdiff_norm]
        have hg_cont : Continuous (fun t : ℝ ↦ max 1 t - 1) :=
          ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).max continuous_id).sub
            continuous_const
        have ht := (hg_cont.tendsto ‖Ultraproduct.mk 𝒰 f₀‖).comp
          (Ultraproduct.tendsto_norm (𝒰 := 𝒰) f₀)
        simpa [Function.comp_def, max_eq_left hu] using ht
      · dsimp only [fam]
        rw [BoundedFamily.ofBounded_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact (inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr (by simp)
    have hwAD_le1 : ∀ x a, ‖ψ (wAD x a)‖ ≤ 1 := fun x a ↦ by
      rw [hψ_isom]
      have hsq : ‖wAD x a‖ ^ 2 ≤ 1 := by
        rw [sq, ← CStarRing.norm_star_mul_self]
        exact norm_le_one_of_zero_le_le_one ((AD x).nonneg a) ((AD x).effect_le_one a)
      nlinarith [norm_nonneg (wAD x a)]
    have hwBD_le1 : ∀ y b, ‖ψ (wBD y b)‖ ≤ 1 := fun y b ↦ by
      rw [hψ_isom]
      have hsq : ‖wBD y b‖ ^ 2 ≤ 1 := by
        rw [sq, ← CStarRing.norm_star_mul_self]
        exact norm_le_one_of_zero_le_le_one ((BD y).nonneg b) ((BD y).effect_le_one b)
      nlinarith [norm_nonneg (wBD y b)]
    let uAFam (x : Fin E.n) (a : Fin E.k) := (clampUnit (ψ (wAD x a)) (hwAD_le1 x a)).choose
    let uBFam (y : Fin E.n) (b : Fin E.k) := (clampUnit (ψ (wBD y b)) (hwBD_le1 y b)).choose
    let XAFam (x : Fin E.n) (a : Fin E.k) : BoundedFamily (fun _ : ℕ ↦ C₀) :=
      star (uAFam x a) * uAFam x a
    let XBFam (y : Fin E.n) (b : Fin E.k) : BoundedFamily (fun _ : ℕ ↦ C₀) :=
      star (uBFam y b) * uBFam y b
    have hXA_mk : ∀ x a, Ultraproduct.mk 𝒰 (XAFam x a) = ψ ((AD x).effect a) := fun x a ↦ by
      dsimp [XAFam, AD]
      rw [map_mul, map_star, (clampUnit (ψ (wAD x a)) (hwAD_le1 x a)).choose_spec.1,
        map_mul, map_star]
    have hXB_mk : ∀ y b, Ultraproduct.mk 𝒰 (XBFam y b) = ψ ((BD y).effect b) := fun y b ↦ by
      dsimp [XBFam, BD]
      rw [map_mul, map_star, (clampUnit (ψ (wBD y b)) (hwBD_le1 y b)).choose_spec.1,
        map_mul, map_star]
    have hXA_ball : ∀ x a m, ‖XAFam x a m‖ ≤ 1 := fun x a m ↦ by
      dsimp only [XAFam]
      rw [BoundedFamily.mul_apply, BoundedFamily.star_apply, CStarRing.norm_star_mul_self]
      have h1 := (clampUnit (ψ (wAD x a)) (hwAD_le1 x a)).choose_spec.2 m
      nlinarith [norm_nonneg (uAFam x a m)]
    have hXB_ball : ∀ y b m, ‖XBFam y b m‖ ≤ 1 := fun y b m ↦ by
      dsimp only [XBFam]
      rw [BoundedFamily.mul_apply, BoundedFamily.star_apply, CStarRing.norm_star_mul_self]
      have h1 := (clampUnit (ψ (wBD y b)) (hwBD_le1 y b)).choose_spec.2 m
      nlinarith [norm_nonneg (uBFam y b m)]
    -- Choose commutator slack `γ > 0` across all `(x, y) ∈ Fin E.n × Fin E.n`:
    obtain ⟨γ, hγ_pos, hγ_prod⟩ := exists_pos_slack (α := Fin E.n × Fin E.n)
      (fun xy ↦ hσ_ac xy.1 xy.2)
    have hγ_le : ∀ x y : Fin E.n,
        ∑ a : Fin E.k, ∑ b : Fin E.k,
          ‖(σ.alice x).effect a * (σ.bob y).effect b -
            (σ.bob y).effect b * (σ.alice x).effect a‖ ≤ δ z.length - 4 * γ :=
      fun x y ↦ hγ_prod (x, y)
    -- Choose Lipschitz tolerance `η_step > 0` for BOTH Lemma 12 (`lemma_definable`) and rational
    -- POVM density (`exists_povmPoly_near`):
    let GFinPoly := toFinPoly (2 * E.n * E.k) (gameOpTemplatePoly E)
    let L_G : ℝ := 1 + (GFinPoly.lipschitzConst 2 : ℝ)
    have hLG_pos : 0 < L_G := by
      have : 0 ≤ (GFinPoly.lipschitzConst 2 : ℝ) :=
        by exact_mod_cast GFinPoly.lipschitzConst_nonneg 2
      dsimp [L_G]; linarith
    let η_step : ℝ :=
      min 1 (min (1 / (64 * L_G)) (γ / (8 * ((E.k : ℝ) ^ 2 + 1))))
    have hη_step_pos : 0 < η_step :=
      lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    obtain ⟨δ_def, hδ_def_pos, hdefinable⟩ := lemma_definable hη_step_pos hk_ge1
    have hk_ne : (Finset.univ : Finset (Fin E.k)).Nonempty := ⟨⟨0, hk_ge1⟩, Finset.mem_univ _⟩
    -- Along `𝒰`, pick `m₀ : ℕ` where `XAFam · · m₀` and `XBFam · · m₀` have `povmFormula < δ_def`,
    -- commutator sum `< δ |z| - 3 γ`, and `‖GFinPoly‖ > 13 / 16 - 1 / 64 = 51 / 64`:
    have hev_povmA : ∀ x : Fin E.n, ∀ᶠ m in (𝒰 : Filter ℕ),
        povmFormula E.k (fun a ↦ XAFam x a m) < δ_def := by
      intro x
      have hdefect_le : ∀ m, povmFormula E.k (fun a ↦ XAFam x a m) ≤
          ‖(∑ a : Fin E.k, XAFam x a m) - 1‖ := by
        intro m
        change povmDefect (fun a ↦ XAFam x a m) ≤ _
        rw [povmDefect_eq_max_sup' hk_ne]
        refine max_le (Finset.sup'_le hk_ne _ fun a _ ↦ ?_) le_rfl
        calc
          posDefect (XAFam x a m)
              ≤ ‖star (uAFam x a m) * uAFam x a m - XAFam x a m‖ :=
                posDefect_le _ (uAFam x a m)
          _ = 0 := by
            dsimp only [XAFam]
            rw [← BoundedFamily.star_apply, ← BoundedFamily.mul_apply, sub_self, norm_zero]
          _ ≤ ‖(∑ a : Fin E.k, XAFam x a m) - 1‖ := norm_nonneg _
      let sumFam : BoundedFamily (fun _ : ℕ ↦ C₀) := (∑ a : Fin E.k, XAFam x a) - 1
      have hsum_mk : Ultraproduct.mk 𝒰 sumFam = 0 := by
        dsimp [sumFam]
        rw [map_sub, map_sum, map_one]
        simp_rw [hXA_mk]
        rw [← map_sum, (AD x).sum_effect, map_one, sub_self]
      have ht := Ultraproduct.tendsto_norm (𝒰 := 𝒰) sumFam
      rw [hsum_mk, norm_zero] at ht
      filter_upwards [ht.eventually (isOpen_Iio.mem_nhds hδ_def_pos)] with m hm
      have hval_sum : sumFam m = (∑ a : Fin E.k, XAFam x a m) - 1 := by
        dsimp [sumFam]
        rw [BoundedFamily.sub_apply, BoundedFamily.one_apply]
        have hfn : ∀ (S : Finset (Fin E.k)), (∑ a ∈ S, XAFam x a) m = ∑ a ∈ S, XAFam x a m := by
          intro S
          induction S using Finset.induction_on with
          | empty => exact BoundedFamily.zero_apply m
          | insert u T hu ih =>
            rw [Finset.sum_insert hu, Finset.sum_insert hu, BoundedFamily.add_apply, ih]
        rw [hfn]
      exact (hdefect_le m).trans_lt (hval_sum ▸ hm)
    have hev_povmB : ∀ y : Fin E.n, ∀ᶠ m in (𝒰 : Filter ℕ),
        povmFormula E.k (fun b ↦ XBFam y b m) < δ_def := by
      intro y
      have hdefect_le : ∀ m, povmFormula E.k (fun b ↦ XBFam y b m) ≤
          ‖(∑ b : Fin E.k, XBFam y b m) - 1‖ := by
        intro m
        change povmDefect (fun b ↦ XBFam y b m) ≤ _
        rw [povmDefect_eq_max_sup' hk_ne]
        refine max_le (Finset.sup'_le hk_ne _ fun b _ ↦ ?_) le_rfl
        calc
          posDefect (XBFam y b m)
              ≤ ‖star (uBFam y b m) * uBFam y b m - XBFam y b m‖ :=
                posDefect_le _ (uBFam y b m)
          _ = 0 := by
            dsimp only [XBFam]
            rw [← BoundedFamily.star_apply, ← BoundedFamily.mul_apply, sub_self, norm_zero]
          _ ≤ ‖(∑ b : Fin E.k, XBFam y b m) - 1‖ := norm_nonneg _
      let sumFam : BoundedFamily (fun _ : ℕ ↦ C₀) := (∑ b : Fin E.k, XBFam y b) - 1
      have hsum_mk : Ultraproduct.mk 𝒰 sumFam = 0 := by
        dsimp [sumFam]
        rw [map_sub, map_sum, map_one]
        simp_rw [hXB_mk]
        rw [← map_sum, (BD y).sum_effect, map_one, sub_self]
      have ht := Ultraproduct.tendsto_norm (𝒰 := 𝒰) sumFam
      rw [hsum_mk, norm_zero] at ht
      filter_upwards [ht.eventually (isOpen_Iio.mem_nhds hδ_def_pos)] with m hm
      have hval_sum : sumFam m = (∑ b : Fin E.k, XBFam y b m) - 1 := by
        dsimp [sumFam]
        rw [BoundedFamily.sub_apply, BoundedFamily.one_apply]
        have hfn : ∀ (S : Finset (Fin E.k)), (∑ b ∈ S, XBFam y b) m = ∑ b ∈ S, XBFam y b m := by
          intro S
          induction S using Finset.induction_on with
          | empty => exact BoundedFamily.zero_apply m
          | insert u T hu ih =>
            rw [Finset.sum_insert hu, Finset.sum_insert hu, BoundedFamily.add_apply, ih]
        rw [hfn]
      exact (hdefect_le m).trans_lt (hval_sum ▸ hm)
    have hev_comm : ∀ x y : Fin E.n, ∀ᶠ m in (𝒰 : Filter ℕ),
        (∑ a : Fin E.k, ∑ b : Fin E.k,
          ‖XAFam x a m * XBFam y b m - XBFam y b m * XAFam x a m‖) <
            δ z.length - 3 * γ := by
      intro x y
      have hfin_tendsto : ∀ {α : Type} [DecidableEq α] (S : Finset α) (F : α → ℕ → ℝ)
          (L : α → ℝ),
          (∀ i ∈ S, Tendsto (F i) (𝒰 : Filter ℕ) (𝓝 (L i))) →
          Tendsto (fun m ↦ ∑ i ∈ S, F i m) (𝒰 : Filter ℕ) (𝓝 (∑ i ∈ S, L i)) := by
        intro α _ S F L hF
        induction S using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hF a (Finset.mem_insert_self a T)).add
            (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))
      have ht_sum : Tendsto
          (fun m : ℕ ↦ ∑ a : Fin E.k, ∑ b : Fin E.k,
            ‖XAFam x a m * XBFam y b m - XBFam y b m * XAFam x a m‖)
          (𝒰 : Filter ℕ)
          (𝓝 (∑ a : Fin E.k, ∑ b : Fin E.k,
            ‖(σ.alice x).effect a * (σ.bob y).effect b -
              (σ.bob y).effect b * (σ.alice x).effect a‖)) := by
        refine hfin_tendsto _ _ _ fun a _ ↦ hfin_tendsto _ _ _ fun b _ ↦ ?_
        let cFam := XAFam x a * XBFam y b - XBFam y b * XAFam x a
        have hc_norm : ‖Ultraproduct.mk 𝒰 cFam‖ =
            ‖(σ.alice x).effect a * (σ.bob y).effect b -
              (σ.bob y).effect b * (σ.alice x).effect a‖ := by
          have hc_mk : Ultraproduct.mk 𝒰 cFam =
              ψ ((AD x).effect a * (BD y).effect b - (BD y).effect b * (AD x).effect a) := by
            dsimp only [cFam]
            rw [map_sub, map_mul _ (XAFam x a) (XBFam y b),
              map_mul _ (XBFam y b) (XAFam x a), hXA_mk, hXB_mk, ← map_mul, ← map_mul, ← map_sub]
          rw [hc_mk, hψ_isom, ← NonUnitalStarAlgHom.norm_map DSub.subtype Subtype.val_injective,
            map_sub, map_mul _ ((AD x).effect a) ((BD y).effect b),
            map_mul _ ((BD y).effect b) ((AD x).effect a)]
          simp only [StarSubalgebra.coe_subtype, AD, BD, hwAD_sq, hwBD_sq]
        have ht_c := Ultraproduct.tendsto_norm (𝒰 := 𝒰) cFam
        rw [hc_norm] at ht_c
        simpa only [cFam, BoundedFamily.sub_apply, BoundedFamily.mul_apply] using ht_c
      have hlt : (∑ a : Fin E.k, ∑ b : Fin E.k,
          ‖(σ.alice x).effect a * (σ.bob y).effect b -
            (σ.bob y).effect b * (σ.alice x).effect a‖) < δ z.length - 3 * γ := by
        linarith [hγ_le x y]
      exact ht_sum.eventually (isOpen_Iio.mem_nhds hlt)
    let abFam (i : Fin (2 * E.n * E.k)) : BoundedFamily (fun _ : ℕ ↦ C₀) :=
      BoundedFamily.ofBounded
        (fun m ↦ assignAB (fun x a ↦ XAFam x a m) (fun y b ↦ XBFam y b m) i.val) 1 fun m ↦ by
          rw [assignAB_eq]
          split_ifs with h1 hk1 h2 hk2
          · exact hXA_ball _ _ m
          · rw [norm_zero]; exact zero_le_one
          · exact hXB_ball _ _ m
          · rw [norm_zero]; exact zero_le_one
          · rw [norm_zero]; exact zero_le_one
    have habFam_mk : ∀ i : Fin (2 * E.n * E.k),
        Ultraproduct.mk 𝒰 (abFam i) =
          assignAB (fun x a ↦ ψ ((AD x).effect a)) (fun y b ↦ ψ ((BD y).effect b)) i.val := by
      intro i
      rw [assignAB_eq]
      have h2eq : 2 * (E.n * E.k) = 2 * E.n * E.k := by ring
      by_cases h1 : i.val < E.n * E.k
      · have hk_pos : 0 < E.k := by omega
        rw [dite_eq_left h1, dite_eq_left hk_pos]
        have hfn : abFam i = XAFam ⟨i.val / E.k, (Nat.div_lt_iff_lt_mul hk_pos).mpr h1⟩
            ⟨i.val % E.k, Nat.mod_lt _ hk_pos⟩ := by
          apply DFunLike.ext; intro m; dsimp only [abFam]
          rw [BoundedFamily.ofBounded_apply, assignAB_eq, dite_eq_left h1, dite_eq_left hk_pos]
        rw [hfn, hXA_mk]
      · have h2 : i.val < 2 * (E.n * E.k) := by rw [h2eq]; exact i.isLt
        have hk_pos : 0 < E.k := by omega
        rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left hk_pos]
        have hfn : abFam i = XBFam
            ⟨(i.val - E.n * E.k) / E.k, (Nat.div_lt_iff_lt_mul hk_pos).mpr (by omega)⟩
            ⟨(i.val - E.n * E.k) % E.k, Nat.mod_lt _ hk_pos⟩ := by
          apply DFunLike.ext; intro m; dsimp only [abFam]
          rw [BoundedFamily.ofBounded_apply, assignAB_eq, dite_eq_right h1, dite_eq_left h2,
            dite_eq_left hk_pos]
        rw [hfn, hXB_mk]
    have hev_Gpoly : ∀ᶠ m in (𝒰 : Filter ℕ),
        (51 / 64 : ℝ) < ‖GFinPoly.eval (fun i ↦ abFam i m)‖ := by
      have hlim : ‖TauCeti.StarPolynomial.lift (fun i ↦ Ultraproduct.mk 𝒰 (abFam i))
          GFinPoly.toStarPolynomial‖ =
          ‖(gameOpTemplatePoly E).eval
            (assignAB (fun x a ↦ (AD x).effect a) (fun y b ↦ (BD y).effect b))‖ := by
        rw [← RatStarPoly.eval_eq_lift_toStarPolynomial, eval_toFinPoly _ (gameOpTemplatePoly E)]
        have hext_ψ : extendFin (fun i ↦ Ultraproduct.mk 𝒰 (abFam i)) =
            fun v ↦ ψ (assignAB (fun x a ↦ (AD x).effect a) (fun y b ↦ (BD y).effect b) v) := by
          have h2eq : 2 * E.n * E.k = 2 * (E.n * E.k) := by ring
          funext v
          by_cases hv : v < 2 * E.n * E.k
          · simp only [extendFin_lt _ hv, habFam_mk]
            rw [assignAB_eq, assignAB_eq]
            split_ifs <;> simp
          · have hv2 : ¬ (v < 2 * (E.n * E.k)) := by rw [← h2eq]; exact hv
            have hv1 : ¬ (v < E.n * E.k) := by omega
            rw [extendFin_not_lt _ hv, assignAB_eq, dite_eq_right hv1, dite_eq_right hv2, map_zero]
        rw [hext_ψ, ← RatStarPoly.map_eval ψ, hψ_isom]
      have ht :=
        Ultraproduct.tendsto_norm_starPolynomial_lift (𝒰 := 𝒰) abFam GFinPoly.toStarPolynomial
      rw [hlim] at ht
      simp_rw [← RatStarPoly.eval_eq_lift_toStarPolynomial] at ht
      have hmem : Set.Ioi (51 / 64 : ℝ) ∈ 𝓝
          ‖(gameOpTemplatePoly E).eval
            (assignAB (fun x a ↦ (AD x).effect a) (fun y b ↦ (BD y).effect b))‖ :=
        isOpen_Ioi.mem_nhds (show (51 / 64 : ℝ) < _ by linarith [hpoly_D_gt])
      exact ht.eventually hmem
    obtain ⟨m₀, ⟨⟨hm₀_A, hm₀_B⟩, hm₀_comm⟩, hm₀_G⟩ :=
      ((((Filter.eventually_all.mpr hev_povmA).and
        (Filter.eventually_all.mpr hev_povmB)).and
        (Filter.eventually_all.mpr (fun x ↦ Filter.eventually_all.mpr (hev_comm x)))).and
        hev_Gpoly).exists
    -- Apply Lemma 12 (`lemma_definable`) at `m₀` to get exact POVMs `Ā, B̄` in `C₀`:
    have hex_Abar : ∀ x : Fin E.n, ∃ B_x : Fin E.k → C₀,
        IsPOVM B_x ∧ ∀ a, ‖XAFam x a m₀ - B_x a‖ < η_step :=
      fun x ↦ hdefinable (fun a ↦ XAFam x a m₀) (fun a ↦ hXA_ball x a m₀) (hm₀_A x)
    have hex_Bbar : ∀ y : Fin E.n, ∃ B_y : Fin E.k → C₀,
        IsPOVM B_y ∧ ∀ b, ‖XBFam y b m₀ - B_y b‖ < η_step :=
      fun y ↦ hdefinable (fun b ↦ XBFam y b m₀) (fun b ↦ hXB_ball y b m₀) (hm₀_B y)
    let Abar : GameMeasurement G C₀ := fun x ↦
      { effect := (hex_Abar x).choose
        nonneg := (hex_Abar x).choose_spec.1.1
        sum_effect := (hex_Abar x).choose_spec.1.2 }
    let Bbar : GameMeasurement G C₀ := fun y ↦
      { effect := (hex_Bbar y).choose
        nonneg := (hex_Bbar y).choose_spec.1.1
        sum_effect := (hex_Bbar y).choose_spec.1.2 }
    -- Apply rational POVM density (`exists_povmPoly_near`) to `Abar x` and `Bbar y`:
    have hex_ZA : ∀ x : Fin E.n, ∃ Z : List (RatStarPoly ℕ),
        ‖(sumSqPoly E.k Z).eval PC₀.gen‖ < 1 ∧
        ∀ a : Fin E.k, ‖(Abar x).effect a - (povmPoly E.k Z a.val).eval PC₀.gen‖ < η_step :=
      fun x ↦ exists_povmPoly_near hk_ge1 PC₀ (Abar x) hη_step_pos
    have hex_ZB : ∀ y : Fin E.n, ∃ Z : List (RatStarPoly ℕ),
        ‖(sumSqPoly E.k Z).eval PC₀.gen‖ < 1 ∧
        ∀ b : Fin E.k, ‖(Bbar y).effect b - (povmPoly E.k Z b.val).eval PC₀.gen‖ < η_step :=
      fun y ↦ exists_povmPoly_near hk_ge1 PC₀ (Bbar y) hη_step_pos
    let ZA : List (List (RatStarPoly ℕ)) := (List.finRange E.n).map fun x ↦ (hex_ZA x).choose
    let ZB : List (List (RatStarPoly ℕ)) := (List.finRange E.n).map fun y ↦ (hex_ZB y).choose
    have hZA_get : ∀ x : Fin E.n, ZA.getD x.val [] = (hex_ZA x).choose := fun x ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [ZA])]
      simp [ZA]
    have hZB_get : ∀ y : Fin E.n, ZB.getD y.val [] = (hex_ZB y).choose := fun y ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [ZB])]
      simp [ZB]
    let RA : GameMeasurement G C₀ := fun x ↦
      measurementOfPovmPoly hk_ge1 PC₀.gen (ZA.getD x.val [])
        (by rw [hZA_get x]; exact (hex_ZA x).choose_spec.1.le)
    let RB : GameMeasurement G C₀ := fun y ↦
      measurementOfPovmPoly hk_ge1 PC₀.gen (ZB.getD y.val [])
        (by rw [hZB_get y]; exact (hex_ZB y).choose_spec.1.le)
    have hdist_RA : ∀ x a, ‖XAFam x a m₀ - (RA x).effect a‖ < 2 * η_step := fun x a ↦ by
      have h1 : ‖XAFam x a m₀ - (Abar x).effect a‖ < η_step := (hex_Abar x).choose_spec.2 a
      have h2 : ‖(Abar x).effect a - (RA x).effect a‖ < η_step := by
        dsimp [RA]; rw [measurementOfPovmPoly_effect, hZA_get x]; exact (hex_ZA x).choose_spec.2 a
      have hsplit : XAFam x a m₀ - (RA x).effect a =
          (XAFam x a m₀ - (Abar x).effect a) + ((Abar x).effect a - (RA x).effect a) := by abel
      rw [hsplit]
      linarith [norm_add_le (XAFam x a m₀ - (Abar x).effect a) ((Abar x).effect a -
        (RA x).effect a)]
    have hdist_RB : ∀ y b, ‖XBFam y b m₀ - (RB y).effect b‖ < 2 * η_step := fun y b ↦ by
      have h1 : ‖XBFam y b m₀ - (Bbar y).effect b‖ < η_step := (hex_Bbar y).choose_spec.2 b
      have h2 : ‖(Bbar y).effect b - (RB y).effect b‖ < η_step := by
        dsimp [RB]; rw [measurementOfPovmPoly_effect, hZB_get y]; exact (hex_ZB y).choose_spec.2 b
      have hsplit : XBFam y b m₀ - (RB y).effect b =
          (XBFam y b m₀ - (Bbar y).effect b) + ((Bbar y).effect b - (RB y).effect b) := by abel
      rw [hsplit]
      linarith [norm_add_le (XBFam y b m₀ - (Bbar y).effect b) ((Bbar y).effect b -
        (RB y).effect b)]
    -- Verify `(RA, RB)` satisfies `‖gSub.eval PC₀.gen‖ > 3 / 4` and commutator sum `< δ |z| - 2 γ`:
    let rAssign (i : Fin (2 * E.n * E.k)) : C₀ :=
      assignAB (fun x a ↦ (RA x).effect a) (fun y b ↦ (RB y).effect b) i.val
    have hrAssign_le3 : ∀ i, ‖rAssign i‖ ≤ (2 + 1 : ℝ) := fun i ↦ by
      dsimp [rAssign]
      rw [assignAB_eq]
      split_ifs with h1 hk1 h2 hk2
      · exact (norm_le_one_of_zero_le_le_one ((RA _).nonneg _) ((RA _).effect_le_one _)).trans
          (by norm_num)
      · rw [norm_zero]; norm_num
      · exact (norm_le_one_of_zero_le_le_one ((RB _).nonneg _) ((RB _).effect_le_one _)).trans
          (by norm_num)
      · rw [norm_zero]; norm_num
      · rw [norm_zero]; norm_num
    have habFam_le3 : ∀ i, ‖abFam i m₀‖ ≤ (2 + 1 : ℝ) := fun i ↦ by
      dsimp only [abFam]
      rw [BoundedFamily.ofBounded_apply, assignAB_eq]
      split_ifs
      · exact (hXA_ball _ _ m₀).trans (by norm_num)
      · rw [norm_zero]; norm_num
      · exact (hXB_ball _ _ m₀).trans (by norm_num)
      · rw [norm_zero]; norm_num
      · rw [norm_zero]; norm_num
    have hab_r_diff : ∀ i, ‖abFam i m₀ - rAssign i‖ ≤ 2 * η_step := fun i ↦ by
      dsimp [abFam, rAssign]
      rw [BoundedFamily.ofBounded_apply, assignAB_eq, assignAB_eq]
      split_ifs with h1 hk1 h2 hk2
      · exact (hdist_RA _ _).le
      · rw [sub_self, norm_zero]; positivity
      · exact (hdist_RB _ _).le
      · rw [sub_self, norm_zero]; positivity
      · rw [sub_self, norm_zero]; positivity
    have hgSub_eval_eq :
        (substList (abListOf E.n E.k ZA ZB) (gameOpTemplatePoly E)).eval PC₀.gen =
          GFinPoly.eval rAssign := by
      rw [eval_substList, eval_toFinPoly rAssign (gameOpTemplatePoly E)]
      -- Both assignments agree on all variables `< 2 * E.n * E.k`, and `gameOpTemplatePoly E`
      -- only uses variables `< 2 * E.n * E.k`!
      have hvars : truncateVars (2 * E.n * E.k) (gameOpTemplatePoly E) = gameOpTemplatePoly E :=
        truncateVars_gameOpTemplatePoly E
      rw [← hvars, ← eval_truncateVars_extendFin rAssign (truncateVars (2 * E.n * E.k) _)]
      rw [eval_truncateVars_extendFin, hvars]
      congr 1
      funext v
      have hlenA : ((List.range E.n).flatMap fun ux ↦
          (List.range E.k).map fun ua ↦ povmPoly E.k (ZA.getD ux []) ua).length = E.n * E.k := by
        clear * -
        induction E.n with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, ih, List.length_map, List.length_range,
            Nat.succ_mul]
      have hlenB : ((List.range E.n).flatMap fun uy ↦
          (List.range E.k).map fun ub ↦ povmPoly E.k (ZB.getD uy []) ub).length = E.n * E.k := by
        clear * -
        induction E.n with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, ih, List.length_map, List.length_range,
            Nat.succ_mul]
      have hk_pos : 0 < E.k := by omega
      by_cases hv : v < 2 * E.n * E.k
      · rw [extendFin_lt _ hv]
        dsimp [rAssign]
        rw [abListOf_eq, assignAB_eq]
        by_cases h1 : v < E.n * E.k
        · rw [dite_eq_left h1, dite_eq_left hk_pos]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hlenA]; exact h1),
            ← List.getD_eq_getElem?_getD]
          have hdiv_lt : v / E.k < E.n := (Nat.div_lt_iff_lt_mul hk_pos).mpr h1
          have hmod_lt : v % E.k < E.k := Nat.mod_lt v hk_pos
          have hdecomp : (v / E.k) * E.k + v % E.k = v := by
            rw [mul_comm, Nat.div_add_mod]
          conv_lhs => rw [← hdecomp]
          rw [getD_flatMap_range_map E.n E.k [] _ (v / E.k) (v % E.k) hdiv_lt hmod_lt]
          rfl
        · have h2eq : 2 * E.n * E.k = 2 * (E.n * E.k) := by ring
          have h2 : v < 2 * (E.n * E.k) := by rw [← h2eq]; exact hv
          rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left hk_pos]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [hlenA]; omega),
            hlenA, ← List.getD_eq_getElem?_getD]
          let w := v - E.n * E.k
          have hw_lt : w < E.n * E.k := by omega
          have hdiv_lt : w / E.k < E.n := (Nat.div_lt_iff_lt_mul hk_pos).mpr hw_lt
          have hmod_lt : w % E.k < E.k := Nat.mod_lt w hk_pos
          have hdecomp : v - E.n * E.k = (w / E.k) * E.k + w % E.k := by
            rw [mul_comm (w / E.k) E.k]; exact (Nat.div_add_mod w E.k).symm
          conv_lhs => rw [hdecomp]
          rw [getD_flatMap_range_map E.n E.k [] _ (w / E.k) (w % E.k) hdiv_lt hmod_lt]
          rfl
      · rw [extendFin_not_lt _ hv]
        have hlen_tot : (abListOf E.n E.k ZA ZB).length = 2 * E.n * E.k := by
          rw [abListOf_eq, List.length_append, hlenA, hlenB]; ring
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [hlen_tot]; omega)]
        exact RatStarPoly.eval_nil PC₀.gen
    have hgSub_gt : (((⟨3 / 4⟩ : RatCode).val : ℝ)) <
        ‖(substList (abListOf E.n E.k ZA ZB) (gameOpTemplatePoly E)).eval PC₀.gen‖ := by
      rw [hgSub_eval_eq]
      have hlip := GFinPoly.norm_eval_sub_le_lipschitzConst 2 (fun i ↦ abFam i m₀) rAssign
        habFam_le3 hrAssign_le3 (by positivity) hab_r_diff
      have hprod_le : (GFinPoly.lipschitzConst 2 : ℝ) * (2 * η_step) ≤ 1 / 32 := by
        have h1 : (GFinPoly.lipschitzConst 2 : ℝ) ≤ L_G := by dsimp [L_G]; linarith
        have h2 : η_step ≤ 1 / (64 * L_G) := (min_le_right _ _).trans (min_le_left _ _)
        calc
          (GFinPoly.lipschitzConst 2 : ℝ) * (2 * η_step)
              ≤ L_G * (2 * (1 / (64 * L_G))) :=
                mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 zero_le_two)
                  (by positivity) hLG_pos.le
          _ = 1 / 32 := by field_simp [hLG_pos.ne']; ring
      have htri : ‖GFinPoly.eval (fun i ↦ abFam i m₀)‖ ≤
          ‖GFinPoly.eval rAssign‖ +
            ‖GFinPoly.eval (fun i ↦ abFam i m₀) - GFinPoly.eval rAssign‖ := by
        have : GFinPoly.eval (fun i ↦ abFam i m₀) =
            GFinPoly.eval rAssign +
              (GFinPoly.eval (fun i ↦ abFam i m₀) - GFinPoly.eval rAssign) := by abel
        exact (congrArg norm this).le.trans (norm_add_le _ _)
      have hthree_quarter : (((⟨3 / 4⟩ : RatCode).val : ℝ)) = 3 / 4 := by norm_num
      linarith
    have hcomm_RA_RB : ∀ x y : Fin E.n,
        (∑ a : Fin E.k, ∑ b : Fin E.k,
          ‖(RA x).effect a * (RB y).effect b - (RB y).effect b * (RA x).effect a‖) <
            δ z.length - 2 * γ := by
      intro x y
      have hsingle : ∀ (a b : Fin E.k),
          ‖(RA x).effect a * (RB y).effect b - (RB y).effect b * (RA x).effect a‖ ≤
            ‖XAFam x a m₀ * XBFam y b m₀ - XBFam y b m₀ * XAFam x a m₀‖ + 8 * η_step := by
        intro a b
        set u := XAFam x a m₀
        set v := XBFam y b m₀
        set u' := (RA x).effect a
        set v' := (RB y).effect b
        have hu : ‖u‖ ≤ 1 := hXA_ball x a m₀
        have hv : ‖v‖ ≤ 1 := hXB_ball y b m₀
        have hu' : ‖u'‖ ≤ 1 :=
          norm_le_one_of_zero_le_le_one ((RA x).nonneg a) ((RA x).effect_le_one a)
        have hv' : ‖v'‖ ≤ 1 :=
          norm_le_one_of_zero_le_le_one ((RB y).nonneg b) ((RB y).effect_le_one b)
        have huu' : ‖u - u'‖ ≤ 2 * η_step := (hdist_RA x a).le
        have hvv' : ‖v - v'‖ ≤ 2 * η_step := (hdist_RB y b).le
        have hsplit : (u' * v' - v' * u') =
            (u * v - v * u) - (u - u') * v - u' * (v - v') + (v - v') * u + v' * (u - u') := by
          noncomm_ring
        rw [hsplit]
        have b1 : ‖(u - u') * v‖ ≤ 2 * η_step :=
          (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv |>.trans huu')
        have b2 : ‖u' * (v - v')‖ ≤ 2 * η_step :=
          (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu' |>.trans hvv')
        have b3 : ‖(v - v') * u‖ ≤ 2 * η_step :=
          (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu |>.trans hvv')
        have b4 : ‖v' * (u - u')‖ ≤ 2 * η_step :=
          (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv' |>.trans huu')
        have htri1 := norm_add_le
          ((u * v - v * u) - (u - u') * v - u' * (v - v') + (v - v') * u) (v' * (u - u'))
        have htri2 := norm_add_le
          ((u * v - v * u) - (u - u') * v - u' * (v - v')) ((v - v') * u)
        have htri3 := norm_sub_le ((u * v - v * u) - (u - u') * v) (u' * (v - v'))
        have htri4 := norm_sub_le (u * v - v * u) ((u - u') * v)
        linarith
      have hsum_le : (∑ a : Fin E.k, ∑ b : Fin E.k,
          ‖(RA x).effect a * (RB y).effect b - (RB y).effect b * (RA x).effect a‖) ≤
          (∑ a : Fin E.k, ∑ b : Fin E.k,
            ‖XAFam x a m₀ * XBFam y b m₀ - XBFam y b m₀ * XAFam x a m₀‖) +
          ((E.k : ℝ) ^ 2) * (8 * η_step) := by
        calc
          (∑ a : Fin E.k, ∑ b : Fin E.k,
              ‖(RA x).effect a * (RB y).effect b - (RB y).effect b * (RA x).effect a‖)
              ≤ ∑ a : Fin E.k, ∑ b : Fin E.k,
                  (‖XAFam x a m₀ * XBFam y b m₀ - XBFam y b m₀ * XAFam x a m₀‖ + 8 * η_step) :=
                Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hsingle a b
          _ = (∑ a : Fin E.k, ∑ b : Fin E.k,
                ‖XAFam x a m₀ * XBFam y b m₀ - XBFam y b m₀ * XAFam x a m₀‖) +
              ((E.k : ℝ) ^ 2) * (8 * η_step) := by
            simp [Finset.sum_add_distrib, sq, mul_assoc]
      have hη_γ : ((E.k : ℝ) ^ 2) * (8 * η_step) ≤ γ := by
        have hle : η_step ≤ γ / (8 * ((E.k : ℝ) ^ 2 + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        calc
          ((E.k : ℝ) ^ 2) * (8 * η_step)
              = (8 * (E.k : ℝ) ^ 2) * η_step := by ring
          _ ≤ (8 * ((E.k : ℝ) ^ 2 + 1)) * (γ / (8 * ((E.k : ℝ) ^ 2 + 1))) :=
              mul_le_mul (by linarith) hle (by positivity) (by positivity)
          _ = γ := mul_div_cancel₀ _ (by positivity)
      linarith [hm₀_comm x y]
    -- Choose precision `k_prec` so `2 * 2^(-k_prec) < γ`, and rational upper bounds `qTable`:
    obtain ⟨k_prec, hk_gt⟩ := exists_nat_gt (2 / γ)
    have h2k_lt : 2 * (2 : ℝ) ^ (-(k_prec : ℤ)) < γ := by
      rw [zpow_neg, zpow_natCast]
      have hpow : (k_prec : ℝ) < (2 : ℝ) ^ k_prec :=
        by exact_mod_cast Nat.lt_two_pow_self (n := k_prec)
      have h1 : 2 < (2 : ℝ) ^ k_prec * γ := (div_lt_iff₀ hγ_pos).mp (hk_gt.trans hpow)
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      linarith
    have hex_q : ∀ idx : Fin (E.n * E.n * E.k * E.k), ∃ q : RatCode,
        let b := idx.val % E.k
        let a := (idx.val / E.k) % E.k
        let y := ((idx.val / E.k) / E.k) % E.n
        let x := ((idx.val / E.k) / E.k) / E.n
        let pA := povmPoly E.k (ZA.getD x []) a
        let pB := povmPoly E.k (ZB.getD y []) b
        let cNorm :=
          ‖(RatStarPoly.sub (RatStarPoly.mul pA pB) (RatStarPoly.mul pB pA)).eval PC₀.gen‖
        cNorm < (q.val : ℝ) ∧ (q.val : ℝ) < cNorm + γ / ((E.k : ℝ) ^ 2 + 1) := by
      intro idx
      set b := idx.val % E.k
      set a := (idx.val / E.k) % E.k
      set y := ((idx.val / E.k) / E.k) % E.n
      set x := ((idx.val / E.k) / E.k) / E.n
      set pA := povmPoly E.k (ZA.getD x []) a
      set pB := povmPoly E.k (ZB.getD y []) b
      set cNorm := ‖(RatStarPoly.sub (RatStarPoly.mul pA pB) (RatStarPoly.mul pB pA)).eval PC₀.gen‖
      have hpos_step : 0 < γ / ((E.k : ℝ) ^ 2 + 1) := by positivity
      obtain ⟨q, hq1, hq2⟩ :=
        exists_rat_btwn (by linarith [hpos_step] : cNorm < cNorm + γ / ((E.k : ℝ) ^ 2 + 1))
      exact ⟨⟨q⟩, hq1, hq2⟩
    let qTable : List RatCode :=
      (List.finRange (E.n * E.n * E.k * E.k)).map fun idx ↦ (hex_q idx).choose
    have hqTable_spec : ∀ (x y a b : ℕ), x < E.n → y < E.n → a < E.k → b < E.k →
        let idx := (((x * E.n + y) * E.k + a) * E.k + b)
        let q := qTable.getD idx ⟨0⟩
        let pA := povmPoly E.k (ZA.getD x []) a
        let pB := povmPoly E.k (ZB.getD y []) b
        let cNorm :=
          ‖(RatStarPoly.sub (RatStarPoly.mul pA pB) (RatStarPoly.mul pB pA)).eval PC₀.gen‖
        cNorm < (q.val : ℝ) ∧ (q.val : ℝ) < cNorm + γ / ((E.k : ℝ) ^ 2 + 1) := by
      intro x y a b hx hy ha hb
      have hk_pos : 0 < E.k := by omega
      have hn_pos : 0 < E.n := by omega
      have hxy : x * E.n + y < E.n * E.n := by
        calc
          x * E.n + y < x * E.n + E.n := Nat.add_lt_add_left hy _
          _ = (x + 1) * E.n := by ring
          _ ≤ E.n * E.n := Nat.mul_le_mul_right E.n hx
      have hxya : (x * E.n + y) * E.k + a < E.n * E.n * E.k := by
        calc
          (x * E.n + y) * E.k + a < (x * E.n + y) * E.k + E.k := Nat.add_lt_add_left ha _
          _ = (x * E.n + y + 1) * E.k := by ring
          _ ≤ (E.n * E.n) * E.k := Nat.mul_le_mul_right E.k hxy
      have hidx_lt : (((x * E.n + y) * E.k + a) * E.k + b) < E.n * E.n * E.k * E.k := by
        calc
          ((x * E.n + y) * E.k + a) * E.k + b
              < ((x * E.n + y) * E.k + a) * E.k + E.k := Nat.add_lt_add_left hb _
          _ = (((x * E.n + y) * E.k + a) + 1) * E.k := by ring
          _ ≤ (E.n * E.n * E.k) * E.k := Nat.mul_le_mul_right E.k hxya
      let idxFin : Fin (E.n * E.n * E.k * E.k) := ⟨_, hidx_lt⟩
      have hget : qTable.getD idxFin.val ⟨0⟩ = (hex_q idxFin).choose := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [qTable])]
        simp [qTable, idxFin]
      have hb_eq : idxFin.val % E.k = b := by
        change (((x * E.n + y) * E.k + a) * E.k + b) % E.k = b
        rw [mul_comm _ E.k, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hdiv1 : idxFin.val / E.k = (x * E.n + y) * E.k + a := by
        change (((x * E.n + y) * E.k + a) * E.k + b) / E.k = _
        rw [mul_comm _ E.k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hb, add_zero]
      have ha_eq : (idxFin.val / E.k) % E.k = a := by
        rw [hdiv1, mul_comm _ E.k, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      have hdiv2 : (idxFin.val / E.k) / E.k = x * E.n + y := by
        rw [hdiv1, mul_comm _ E.k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt ha, add_zero]
      have hy_eq : ((idxFin.val / E.k) / E.k) % E.n = y := by
        rw [hdiv2, mul_comm _ E.n, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
      have hx_eq : ((idxFin.val / E.k) / E.k) / E.n = x := by
        rw [hdiv2, mul_comm _ E.n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hy, add_zero]
      have hspec := (hex_q idxFin).choose_spec
      dsimp at hspec ⊢
      rw [hget]
      simpa only [hb_eq, ha_eq, hy_eq, hx_eq] using hspec
    -- Verify all `upperGoalsOf E ZA ZB qTable` hold in `C₀`:
    have hup_holds : ∀ goal ∈ upperGoalsOf E ZA ZB qTable,
        ‖goal.1.eval PC₀.gen‖ < (goal.2.val : ℝ) := by
      intro goal hgoal
      rw [upperGoalsOf_eq] at hgoal
      rcases List.mem_append.mp hgoal with hAB | hC
      · rcases List.mem_append.mp hAB with hA | hB
        · rcases List.mem_map.mp hA with ⟨x, hx, rfl⟩
          have hlt : x < E.n := List.mem_range.mp hx
          rw [hZA_get ⟨x, hlt⟩, Rat.cast_one]
          exact (hex_ZA ⟨x, hlt⟩).choose_spec.1
        · rcases List.mem_map.mp hB with ⟨y, hy, rfl⟩
          have hlt : y < E.n := List.mem_range.mp hy
          rw [hZB_get ⟨y, hlt⟩, Rat.cast_one]
          exact (hex_ZB ⟨y, hlt⟩).choose_spec.1
      · rcases List.mem_flatMap.mp hC with ⟨x, hx, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨y, hy, h2⟩
        rcases List.mem_flatMap.mp h2 with ⟨a, ha, h3⟩
        rcases List.mem_map.mp h3 with ⟨b, hb, rfl⟩
        exact (hqTable_spec x y a b (List.mem_range.mp hx) (List.mem_range.mp hy)
          (List.mem_range.mp ha) (List.mem_range.mp hb)).1
    -- Verify `qSumXY E.n E.k qTable x y ≤ boundRat`:
    have hqSum_le : ∀ xy ∈ (List.range E.n).flatMap (fun x ↦ (List.range E.n).map (x, ·)),
        (qSumXY E.n E.k qTable xy.1 xy.2).val ≤
          (approxΔ z.length k_prec).val - (DyadicRat.twoPowNeg k_prec).toRat := by
      intro xy hxy
      rcases List.mem_flatMap.mp hxy with ⟨x, hx_mem, hy_map⟩
      rcases List.mem_map.mp hy_map with ⟨y, hy_mem, hxy_eq⟩
      subst hxy_eq
      have hx : x < E.n := List.mem_range.mp hx_mem
      have hy : y < E.n := List.mem_range.mp hy_mem
      suffices (((qSumXY E.n E.k qTable x y).val : ℚ) : ℝ) ≤
          (((approxΔ z.length k_prec).val - (DyadicRat.twoPowNeg k_prec).toRat : ℚ) : ℝ) by
        exact_mod_cast this
      rw [Rat.cast_sub, DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal]
      have hfold_sum : ∀ L : List RatCode,
          (((L.foldr (fun q acc ↦ (⟨q.val + acc.val⟩ : RatCode)) ⟨0⟩).val : ℚ) : ℝ) =
            (L.map fun q ↦ (q.val : ℝ)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons hd tl ih => simp [Rat.cast_add, ih]
      rw [qSumXY_eq, hfold_sum]
      have hflat_sum : ∀ (la : List ℕ),
          (((la.flatMap fun a ↦ (List.range E.k).map fun b ↦
              qTable.getD (((x * E.n + y) * E.k + a) * E.k + b) ⟨0⟩).map
            fun q ↦ (q.val : ℝ)).sum) =
            (la.map fun a ↦
              ((List.range E.k).map fun b ↦
                ((qTable.getD (((x * E.n + y) * E.k + a) * E.k + b) ⟨0⟩).val : ℝ)).sum).sum := by
        intro la
        induction la with
        | nil => simp
        | cons a tl ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
            List.sum_cons, List.map_map]
          rfl
      rw [hflat_sum, list_sum_map_range]
      have hfin_eq : (∑ a : Fin E.k,
          ((List.range E.k).map fun b ↦
            ((qTable.getD (((x * E.n + y) * E.k + a.val) * E.k + b) ⟨0⟩).val : ℝ)).sum) =
          ∑ a : Fin E.k, ∑ b : Fin E.k,
            ((qTable.getD (((x * E.n + y) * E.k + a.val) * E.k + b.val) ⟨0⟩).val : ℝ) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact list_sum_map_range E.k _
      rw [hfin_eq]
      have hsum_q_le : (∑ a : Fin E.k, ∑ b : Fin E.k,
          ((qTable.getD (((x * E.n + y) * E.k + a.val) * E.k + b.val) ⟨0⟩).val : ℝ)) ≤
          (∑ a : Fin E.k, ∑ b : Fin E.k,
            ‖(RA ⟨x, hx⟩).effect a * (RB ⟨y, hy⟩).effect b -
              (RB ⟨y, hy⟩).effect b * (RA ⟨x, hx⟩).effect a‖) + γ := by
        have h1 : (∑ a : Fin E.k, ∑ b : Fin E.k,
            ((qTable.getD (((x * E.n + y) * E.k + a.val) * E.k + b.val) ⟨0⟩).val : ℝ)) ≤
            ∑ a : Fin E.k, ∑ b : Fin E.k,
              (‖(RA ⟨x, hx⟩).effect a * (RB ⟨y, hy⟩).effect b -
                (RB ⟨y, hy⟩).effect b * (RA ⟨x, hx⟩).effect a‖ +
                γ / ((E.k : ℝ) ^ 2 + 1)) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          have hsp := (hqTable_spec x y a.val b.val hx hy a.isLt b.isLt).2.le
          simpa [RA, RB, RatStarPoly.eval_sub, RatStarPoly.eval_mul]
            using hsp
        have h2 : ((E.k : ℝ) ^ 2) * (γ / ((E.k : ℝ) ^ 2 + 1)) ≤ γ := by
          calc
            ((E.k : ℝ) ^ 2) * (γ / ((E.k : ℝ) ^ 2 + 1))
                ≤ ((E.k : ℝ) ^ 2 + 1) * (γ / ((E.k : ℝ) ^ 2 + 1)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = γ := mul_div_cancel₀ _ (by positivity)
        have h3 : (∑ a : Fin E.k, ∑ b : Fin E.k,
            (‖(RA ⟨x, hx⟩).effect a * (RB ⟨y, hy⟩).effect b -
              (RB ⟨y, hy⟩).effect b * (RA ⟨x, hx⟩).effect a‖ +
              γ / ((E.k : ℝ) ^ 2 + 1))) =
            (∑ a : Fin E.k, ∑ b : Fin E.k,
              ‖(RA ⟨x, hx⟩).effect a * (RB ⟨y, hy⟩).effect b -
                (RB ⟨y, hy⟩).effect b * (RA ⟨x, hx⟩).effect a‖) +
            ((E.k : ℝ) ^ 2) * (γ / ((E.k : ℝ) ^ 2 + 1)) := by
          simp [Finset.sum_add_distrib, sq, mul_assoc]
        linarith
      have hδ_approx := (abs_lt.mp (hspecΔ z.length k_prec)).2
      linarith [hcomm_RA_RB ⟨x, hx⟩ ⟨y, hy⟩, h2k_lt]
    -- Pick a common step `t_step` for `c_lo` and `c_up`:
    obtain ⟨v₀, hv₀⟩ := Part.dom_iff_mem.mp
      ((hc_lo (substList (abListOf E.n E.k ZA ZB) (gameOpTemplatePoly E), ⟨3 / 4⟩)).mp hgSub_gt)
    obtain ⟨t₀, ht₀⟩ := Nat.Partrec.Code.evaln_complete.mp hv₀
    have hex_tup : ∀ L : List (RatStarPoly ℕ × RatCode),
        (∀ gl ∈ L, ‖gl.1.eval PC₀.gen‖ < (gl.2.val : ℝ)) →
        ∃ t_up : ℕ, ∀ gl ∈ L,
          (Nat.Partrec.Code.evaln t_up c_up (primEncode gl)).isSome = true := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0, by simp⟩
      | cons gl tl ih =>
        intro hL
        obtain ⟨vgl, hvgl⟩ := Part.dom_iff_mem.mp ((hc_up gl).mp (hL gl List.mem_cons_self))
        obtain ⟨tgl, htgl⟩ := Nat.Partrec.Code.evaln_complete.mp hvgl
        obtain ⟨ttl, httl⟩ := ih fun x hx ↦ hL x (List.mem_cons_of_mem gl hx)
        refine ⟨max tgl ttl, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact Option.isSome_iff_exists.mpr
            ⟨vgl, Nat.Partrec.Code.evaln_mono (le_max_left _ _) htgl⟩
        · obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp (httl x hxtl)
          exact Option.isSome_iff_exists.mpr
            ⟨vx, Nat.Partrec.Code.evaln_mono (le_max_right _ _) hvx⟩
    obtain ⟨t_up, ht_up⟩ := hex_tup _ hup_holds
    refine ⟨((max t₀ t_up, k_prec), ((ZA, ZB), qTable)), hk_ge1, ?_, ?_, hqSum_le⟩
    · exact Option.isSome_iff_exists.mpr
        ⟨v₀, Nat.Partrec.Code.evaln_mono (le_max_left _ _) ht₀⟩
    · intro gl hgl
      obtain ⟨vgl, hvgl⟩ := Option.isSome_iff_exists.mp (ht_up gl hgl)
      exact Option.isSome_iff_exists.mpr
        ⟨vgl, Nat.Partrec.Code.evaln_mono (le_max_right _ _) hvgl⟩
  · -- Step 4 (Soundness, `main.tex:577`): `(∃ w, checkWitness z w) → z ∈ L`!
    rintro ⟨⟨⟨t_step, k_prec⟩, ⟨⟨ZA, ZB⟩, qTable⟩⟩, hk_ge1, hlo_some, hup_all, hqsum_ok⟩
    have hZA_sq : ∀ x : Fin E.n, ‖(sumSqPoly E.k (ZA.getD x.val [])).eval PC₀.gen‖ < 1 := by
      intro x
      have hmem : (sumSqPoly E.k (ZA.getD x.val []), (⟨1⟩ : RatCode)) ∈
          upperGoalsOf E ZA ZB qTable := by
        rw [upperGoalsOf_eq]
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_range.mpr x.isLt)))
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hup_all _ hmem)
      have hlt := (hc_up _).mpr (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
      rwa [Rat.cast_one] at hlt
    have hZB_sq : ∀ y : Fin E.n, ‖(sumSqPoly E.k (ZB.getD y.val [])).eval PC₀.gen‖ < 1 := by
      intro y
      have hmem : (sumSqPoly E.k (ZB.getD y.val []), (⟨1⟩ : RatCode)) ∈
          upperGoalsOf E ZA ZB qTable := by
        rw [upperGoalsOf_eq]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_range.mpr y.isLt)))
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hup_all _ hmem)
      have hlt := (hc_up _).mpr (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
      rwa [Rat.cast_one] at hlt
    let RA : GameMeasurement G C₀ := fun x ↦
      measurementOfPovmPoly hk_ge1 PC₀.gen (ZA.getD x.val []) (hZA_sq x).le
    let RB : GameMeasurement G C₀ := fun y ↦
      measurementOfPovmPoly hk_ge1 PC₀.gen (ZB.getD y.val []) (hZB_sq y).le
    -- Verify `(RA, RB)` is a `δ(|z|)`-op-almost commuting pair in `C₀`:
    have hRA_RB_ac : IsDeltaOpAlmostCommutingPair (δ z.length) RA RB := by
      intro x y
      have hpair_lt : ∀ (a b : Fin E.k),
          ‖(RA x).effect a * (RB y).effect b - (RB y).effect b * (RA x).effect a‖ <
            ((qTable.getD (((x.val * E.n + y.val) * E.k + a.val) * E.k + b.val) ⟨0⟩).val : ℝ) := by
        intro a b
        have hmem :
            (RatStarPoly.sub
              (RatStarPoly.mul (povmPoly E.k (ZA.getD x.val []) a.val)
                (povmPoly E.k (ZB.getD y.val []) b.val))
              (RatStarPoly.mul (povmPoly E.k (ZB.getD y.val []) b.val)
                (povmPoly E.k (ZA.getD x.val []) a.val)),
             qTable.getD (((x.val * E.n + y.val) * E.k + a.val) * E.k + b.val) ⟨0⟩) ∈
            upperGoalsOf E ZA ZB qTable := by
          rw [upperGoalsOf_eq]
          refine List.mem_append_right _ ?_
          exact List.mem_flatMap.mpr ⟨x.val, List.mem_range.mpr x.isLt,
            List.mem_flatMap.mpr ⟨y.val, List.mem_range.mpr y.isLt,
              List.mem_flatMap.mpr ⟨a.val, List.mem_range.mpr a.isLt,
                List.mem_map_of_mem (List.mem_range.mpr b.isLt)⟩⟩⟩
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hup_all _ hmem)
        have hlt := (hc_up _).mpr (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
        simpa [RA, RB, RatStarPoly.eval_sub, RatStarPoly.eval_mul] using hlt
      have hsum_le_q : (∑ a : Fin E.k, ∑ b : Fin E.k,
          ‖(RA x).effect a * (RB y).effect b - (RB y).effect b * (RA x).effect a‖) ≤
          (((qSumXY E.n E.k qTable x.val y.val).val : ℚ) : ℝ) := by
        have hfold_sum : ∀ L : List RatCode,
            (((L.foldr (fun q acc ↦ (⟨q.val + acc.val⟩ : RatCode)) ⟨0⟩).val : ℚ) : ℝ) =
              (L.map fun q ↦ (q.val : ℝ)).sum := by
          intro L; induction L with | nil => simp | cons hd tl ih => simp [Rat.cast_add, ih]
        have hflat_sum : ∀ (la : List ℕ),
            (((la.flatMap fun a ↦ (List.range E.k).map fun b ↦
                qTable.getD (((x.val * E.n + y.val) * E.k + a) * E.k + b) ⟨0⟩).map
              fun q ↦ (q.val : ℝ)).sum) =
              (la.map fun a ↦
                ((List.range E.k).map fun b ↦
                  ((qTable.getD (((x.val * E.n + y.val) * E.k + a) * E.k +
                    b) ⟨0⟩).val : ℝ)).sum).sum := by
          intro la
          induction la with
          | nil => simp
          | cons a tl ih =>
            rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
              List.sum_cons, List.map_map]
            rfl
        rw [qSumXY_eq, hfold_sum, hflat_sum, list_sum_map_range]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [list_sum_map_range]
        exact Finset.sum_le_sum fun b _ ↦ (hpair_lt a b).le
      have hxy_mem : (x.val, y.val) ∈
          (List.range E.n).flatMap (fun ux ↦ (List.range E.n).map (ux, ·)) :=
        List.mem_flatMap.mpr ⟨x.val, List.mem_range.mpr x.isLt,
          List.mem_map_of_mem (List.mem_range.mpr y.isLt)⟩
      have hq_le_bound : (((qSumXY E.n E.k qTable x.val y.val).val : ℚ) : ℝ) ≤
          ((approxΔ z.length k_prec).val : ℝ) - (2 : ℝ) ^ (-(k_prec : ℤ)) := by
        have hrat := hqsum_ok _ hxy_mem
        have hreal : (((qSumXY E.n E.k qTable x.val y.val).val : ℚ) : ℝ) ≤
            (((approxΔ z.length k_prec).val - (DyadicRat.twoPowNeg k_prec).toRat : ℚ) : ℝ) :=
          by exact_mod_cast hrat
        rwa [Rat.cast_sub, DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal] at hreal
      have hδ_approx := (abs_lt.mp (hspecΔ z.length k_prec)).1
      linarith
    -- Verify `‖gameOperator G RA RB‖ > 5 / 8 > 1 / 2`:
    obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp hlo_some
    have hgSub_gt : (3 / 4 : ℝ) <
        ‖(substList (abListOf E.n E.k ZA ZB) (gameOpTemplatePoly E)).eval PC₀.gen‖ := by
      have hgt := (hc_lo _).mpr (Part.dom_iff_mem.mpr ⟨v₀, Nat.Partrec.Code.evaln_sound hv₀⟩)
      norm_num at hgt
      exact hgt
    have hgSub_eq_eval :
        (substList (abListOf E.n E.k ZA ZB) (gameOpTemplatePoly E)).eval PC₀.gen =
          (gameOpTemplatePoly E).eval
            (assignAB (fun x a ↦ (RA x).effect a) (fun y b ↦ (RB y).effect b)) := by
      rw [eval_substList]
      have hlenA : ((List.range E.n).flatMap fun ux ↦
          (List.range E.k).map fun ua ↦ povmPoly E.k (ZA.getD ux []) ua).length = E.n * E.k := by
        clear * -
        induction E.n with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, ih, List.length_map, List.length_range,
            Nat.succ_mul]
      have hlenB : ((List.range E.n).flatMap fun uy ↦
          (List.range E.k).map fun ub ↦ povmPoly E.k (ZB.getD uy []) ub).length = E.n * E.k := by
        clear * -
        induction E.n with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, ih, List.length_map, List.length_range,
            Nat.succ_mul]
      have hk_pos : 0 < E.k := by omega
      congr 1; funext v
      rw [abListOf_eq, assignAB_eq]
      by_cases h1 : v < E.n * E.k
      · rw [dite_eq_left h1, dite_eq_left hk_pos]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hlenA]; exact h1),
          ← List.getD_eq_getElem?_getD]
        have hdiv_lt : v / E.k < E.n := (Nat.div_lt_iff_lt_mul hk_pos).mpr h1
        have hmod_lt : v % E.k < E.k := Nat.mod_lt v hk_pos
        have hdecomp : (v / E.k) * E.k + v % E.k = v := by
          rw [mul_comm, Nat.div_add_mod]
        conv_lhs => rw [← hdecomp]
        rw [getD_flatMap_range_map E.n E.k [] _ (v / E.k) (v % E.k) hdiv_lt hmod_lt]
        rfl
      · by_cases h2 : v < 2 * (E.n * E.k)
        · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left hk_pos]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [hlenA]; omega),
            hlenA, ← List.getD_eq_getElem?_getD]
          let w := v - E.n * E.k
          have hw_lt : w < E.n * E.k := by omega
          have hdiv_lt : w / E.k < E.n := (Nat.div_lt_iff_lt_mul hk_pos).mpr hw_lt
          have hmod_lt : w % E.k < E.k := Nat.mod_lt w hk_pos
          have hdecomp : v - E.n * E.k = (w / E.k) * E.k + w % E.k := by
            rw [mul_comm (w / E.k) E.k]; exact (Nat.div_add_mod w E.k).symm
          conv_lhs => rw [hdecomp]
          rw [getD_flatMap_range_map E.n E.k [] _ (w / E.k) (w % E.k) hdiv_lt hmod_lt]
          rfl
        · rw [dite_eq_right h1, dite_eq_right h2]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [List.length_append, hlenA, hlenB]; omega)]
          exact RatStarPoly.eval_nil PC₀.gen
    rw [hgSub_eq_eval] at hgSub_gt
    have herr := norm_gameOperator_sub_eval_gameOpTemplatePoly_le E RA RB
    have hnorm_G_gt : (1 / 2 : ℝ) < ‖gameOperator G RA RB‖ := by
      have htri : ‖(gameOpTemplatePoly E).eval
          (assignAB (fun x a ↦ (RA x).effect a) (fun y b ↦ (RB y).effect b))‖ ≤
          ‖gameOperator G RA RB‖ +
          ‖gameOperator G RA RB -
            (gameOpTemplatePoly E).eval
              (assignAB (fun x a ↦ (RA x).effect a) (fun y b ↦ (RB y).effect b))‖ := by
        have : (gameOpTemplatePoly E).eval
            (assignAB (fun x a ↦ (RA x).effect a) (fun y b ↦ (RB y).effect b)) =
            gameOperator G RA RB -
            (gameOperator G RA RB -
              (gameOpTemplatePoly E).eval
                (assignAB (fun x a ↦ (RA x).effect a) (fun y b ↦ (RB y).effect b))) := by abel
        exact (congrArg norm this).le.trans (norm_sub_le _ _)
      linarith
    have hval_gt : (1 / 2 : ℝ) < deltaOpCommutingValue G (δ z.length) :=
      hnorm_G_gt.trans_le (norm_gameOperator_le_deltaOpCommutingValue G hRA_RB_ac)
    by_contra hz_not
    linarith [hg_no z hz_not]

/-- **Theorem 15** (Kirchberg Embedding Conjecture specialization, `main.tex:569`): If KEP holds,
then for every computable function `δ : ℕ → ℝ` (in particular any computable `δ : ℕ → [0, 1]`),
every language `L ∈ MIP^{co}_{δ, op}` is recursively enumerable. -/
theorem rePred_of_mem_MIP_co_delta_op_of_kep
    (hKEP : KirchbergEmbeddingConjecture)
    (δ : ℕ → ℝ) (hδ_comp : IsComputableRealSeq δ)
    {L : Set (List Bool)} (hL : L ∈ MIP_co_delta_op δ) :
    REPred (fun z : List Bool ↦ z ∈ L) :=
  rePred_of_mem_MIP_co_delta_op_of_locallyUniversal
    (kirchbergEmbeddingConjecture_iff.mp hKEP)
    (cuntzStandardPresentation 2) isComputablePresentation_cuntzAlgebra_two δ hδ_comp hL

end Theorem15KEP4

section Section3NonVacuity

private def yesEncodedGame : EncodedNonlocalGame where
  n := 2
  k := 2
  piRat := List.replicate 4 ⟨1 / 4⟩
  decList := List.replicate 16 true
  valid := isValidRawGameTuple_eq_true (by simp)
    (fun r hr ↦ by
      rw [(List.mem_replicate.mp hr).2]
      exact RatCode.negPart_eq_zero_of_nonneg (by norm_num))
    (by simp [List.replicate]; norm_num) (by simp)

private def noEncodedGame : EncodedNonlocalGame where
  n := 2
  k := 2
  piRat := List.replicate 4 ⟨1 / 4⟩
  decList := List.replicate 8 true ++ List.replicate 8 false
  valid := isValidRawGameTuple_eq_true (by simp)
    (fun r hr ↦ by
      rw [(List.mem_replicate.mp hr).2]
      exact RatCode.negPart_eq_zero_of_nonneg (by norm_num))
    (by simp [List.replicate]; norm_num) (by simp)

/-- Non-degenerate joint non-vacuity witness for Section 3: the nontrivial language
`L₀ = {z : List Bool | z.headD false = true}` (`[true] ∈ L₀`, `[] ∉ L₀`) and the computable
function `δ₀ = fun _ ↦ 1 / 2` jointly satisfy the hypotheses of Definitions 13--14 and
Theorem 15. -/
theorem section3_joint_nonvacuity_witness :
    ∃ (δ₀ : ℕ → ℝ) (L₀ : Set (List Bool)),
      (∀ m, δ₀ m ∈ Set.Icc (0 : ℝ) 1) ∧
      IsComputableRealSeq δ₀ ∧
      [true] ∈ L₀ ∧ [] ∉ L₀ ∧
      L₀ ∈ MIP_co ∧ L₀ ∈ MIP_co_delta_op δ₀ := by
  let δ₀ : ℕ → ℝ := fun _ ↦ 1 / 2
  let L₀ : Set (List Bool) := {z : List Bool | z.headD false = true}
  have hδ_range : ∀ m, δ₀ m ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by dsimp [δ₀]; constructor <;> norm_num
  have hδ_comp : IsComputableRealSeq δ₀ :=
    ⟨fun _ _ ↦ ⟨1 / 2⟩,
      _root_.Computable.to₂ (_root_.Computable.const (⟨1 / 2⟩ : RatCode)),
      fun _ _ ↦ by dsimp [δ₀]; norm_num⟩
  let g₀ : List Bool → EncodedNonlocalGame :=
    (fun b : Bool ↦ if b then yesEncodedGame else noEncodedGame) ∘
      (fun z : List Bool ↦ z.headD false)
  have hg₀_poly : Turing.MultiTapeTM.ComputableInPolyTime g₀
      Turing.MultiTapeTM.encBits encEncodedNonlocalGame := by
    have h1 : Turing.MultiTapeTM.ComputableInPolyTime (fun z : List Bool ↦ z.headD false)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.headD false
    have h2 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun b : Bool ↦ if b then yesEncodedGame else noEncodedGame)
        Turing.MultiTapeTM.encBool encEncodedNonlocalGame :=
      Turing.MultiTapeTM.ComputableInPolyTime.of_finite _
    exact h2.comp h1
  -- Build a concrete commuting strategy on `ℋ₁ := ⟨ℂ⟩` to witness lower bounds:
  let ℋ₁ : HilbertSpace0 := ⟨ℂ⟩
  let φ₁ : Cslib.Quantum.AlgState ℋ₁.toCStarAlg.carrier :=
    hilbertVectorState ℋ₁ (1 : ℂ) (by simp)
  let M₁ : Cslib.Quantum.Measurement (Fin 2) ℋ₁.toCStarAlg.carrier :=
    Cslib.Quantum.Measurement.const 0
  have hcomm_M₁ : ∀ {G : NonlocalGame 2 2},
      (⟨fun _ ↦ M₁, fun _ ↦ M₁, φ₁⟩ : GameStrategy G ℋ₁.toCStarAlg.carrier).IsCommuting := by
    intro G _ _ a b
    dsimp [M₁, Cslib.Quantum.Measurement.const]
    split_ifs <;> simp [Commute, SemiconjBy]
  have hyes_gameOp : ∀ {C : Type} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
      (A B : GameMeasurement yesEncodedGame.toNonlocalGame C),
      gameOperator yesEncodedGame.toNonlocalGame A B = 1 := by
    intro C _ _ _ A B
    have hinner : ∀ x y : Fin yesEncodedGame.n,
        (∑ a : Fin yesEncodedGame.k, ∑ b : Fin yesEncodedGame.k,
          if yesEncodedGame.toNonlocalGame.D x y a b then
            ozawaBullet ((A x).effect a) ((B y).effect b) else 0) = 1 := by
      intro x y
      have hD : ∀ a b : Fin yesEncodedGame.k, yesEncodedGame.toNonlocalGame.D x y a b = true := by
        revert x y
        change ∀ x y a b : Fin 2, yesEncodedGame.toNonlocalGame.D x y a b = true
        intro x y a b; fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> rfl
      simp only [hD, ↓reduceIte, sum_ozawaBullet_eq_one]
    rw [gameOperator_eq]
    simp only [hinner]
    rw [← Fintype.sum_prod_type', ← Finset.sum_smul, ← Complex.ofReal_sum,
      yesEncodedGame.toNonlocalGame.sum_pi_eq_one, Complex.ofReal_one, one_smul]
  have hno_gameOp : ∀ {C : Type} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
      (A B : GameMeasurement noEncodedGame.toNonlocalGame C),
      gameOperator noEncodedGame.toNonlocalGame A B = ((1 / 2 : ℝ) : ℂ) • (1 : C) := by
    intro C _ _ _ A B
    let x0 : Fin noEncodedGame.n := ⟨0, by decide⟩
    let x1 : Fin noEncodedGame.n := ⟨1, by decide⟩
    have hsum_n : ∀ f : Fin noEncodedGame.n → C, ∑ x : Fin noEncodedGame.n, f x = f x0 + f x1 :=
      fun f ↦ Fin.sum_univ_two f
    have hinner0 : ∀ y : Fin noEncodedGame.n,
        (∑ a : Fin noEncodedGame.k, ∑ b : Fin noEncodedGame.k,
          if noEncodedGame.toNonlocalGame.D x0 y a b then
            ozawaBullet ((A x0).effect a) ((B y).effect b) else 0) = 1 := by
      intro y
      have hD0 : ∀ a b : Fin noEncodedGame.k, noEncodedGame.toNonlocalGame.D x0 y a b = true := by
        revert y
        change ∀ y a b : Fin 2, noEncodedGame.toNonlocalGame.D (0 : Fin 2) y a b = true
        intro y a b; fin_cases y <;> fin_cases a <;> fin_cases b <;> rfl
      simp only [hD0, ↓reduceIte, sum_ozawaBullet_eq_one]
    have hinner1 : ∀ y : Fin noEncodedGame.n,
        (∑ a : Fin noEncodedGame.k, ∑ b : Fin noEncodedGame.k,
          if noEncodedGame.toNonlocalGame.D x1 y a b then
            ozawaBullet ((A x1).effect a) ((B y).effect b) else 0) = 0 := by
      intro y
      have hD1 : ∀ a b : Fin noEncodedGame.k, noEncodedGame.toNonlocalGame.D x1 y a b = false := by
        revert y
        change ∀ y a b : Fin 2, noEncodedGame.toNonlocalGame.D (1 : Fin 2) y a b = false
        intro y a b; fin_cases y <;> fin_cases a <;> fin_cases b <;> rfl
      simp only [hD1, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
    have hpi : ∀ x y : Fin noEncodedGame.n, noEncodedGame.toNonlocalGame.pi (x, y) = 1 / 4 := by
      change ∀ x y : Fin 2, noEncodedGame.toNonlocalGame.pi (x, y) = 1 / 4
      intro x y
      fin_cases x <;> fin_cases y <;> (change (((1 / 4 : ℚ) : ℝ) = 1 / 4); norm_num)
    rw [gameOperator_eq, hsum_n]
    simp only [hinner0, hinner1, smul_zero, add_zero, hpi, hsum_n]
    rw [← add_smul]
    congr 1
    push_cast
    norm_num
  have hyes_co : commutingValue yesEncodedGame.toNonlocalGame = 1 := by
    apply le_antisymm (commutingValue_le_one _)
    let σ : GameStrategy yesEncodedGame.toNonlocalGame ℋ₁.toCStarAlg.carrier :=
      ⟨fun _ ↦ M₁, fun _ ↦ M₁, φ₁⟩
    have hval : strategyValue yesEncodedGame.toNonlocalGame σ = 1 := by
      rw [strategyValue_eq_re_state_gameOperator, hyes_gameOp σ.alice σ.bob,
        Cslib.Quantum.AlgState.map_one, Complex.one_re]
    rw [← hval]
    exact strategyValue_le_commutingValue _ ℋ₁ σ hcomm_M₁
  have hyes_ac : ∀ m, deltaOpCommutingValue yesEncodedGame.toNonlocalGame (δ₀ m) = 1 := fun m ↦ by
    apply le_antisymm (deltaOpCommutingValue_le_one _ _)
    calc
      (1 : ℝ) = commutingValue yesEncodedGame.toNonlocalGame := hyes_co.symm
      _ ≤ deltaOpCommutingValue yesEncodedGame.toNonlocalGame (δ₀ m) :=
        commutingValue_le_deltaOpCommutingValue _ (by dsimp [δ₀]; norm_num)
  have hno_ac_le : ∀ m, deltaOpCommutingValue noEncodedGame.toNonlocalGame (δ₀ m) ≤ 1 / 2 :=
    fun m ↦ by
      by_contra hlt
      push Not at hlt
      obtain ⟨_, σ, -, hgt⟩ := exists_hilbert_deltaOp_strategy_gt
        noEncodedGame.toNonlocalGame (by norm_num : (0 : ℝ) ≤ 1 / 2) hlt
      rw [strategyValue_eq_re_state_gameOperator, hno_gameOp σ.alice σ.bob, map_smul,
        Cslib.Quantum.AlgState.map_one, smul_eq_mul, mul_one, Complex.ofReal_re] at hgt
      exact lt_irrefl _ hgt
  have hno_co_le : commutingValue noEncodedGame.toNonlocalGame ≤ 1 / 2 :=
    (commutingValue_le_deltaOpCommutingValue _ (δ := δ₀ 0) (by dsimp [δ₀]; norm_num)).trans
      (hno_ac_le 0)
  refine ⟨δ₀, L₀, hδ_range, hδ_comp, rfl, by simp [L₀], ?_, ?_⟩
  · refine ⟨g₀, hg₀_poly, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hb : z.headD false = true := hz
      have hgz : g₀ z = yesEncodedGame := by dsimp only [g₀, Function.comp_def]; rw [hb]; rfl
      rw [hgz]; exact hyes_co
    · have hb : z.headD false = false := Bool.eq_false_iff.mpr hz
      have hgz : g₀ z = noEncodedGame := by dsimp only [g₀, Function.comp_def]; rw [hb]; rfl
      rw [hgz]; exact hno_co_le
  · refine ⟨g₀, hg₀_poly, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hb : z.headD false = true := hz
      have hgz : g₀ z = yesEncodedGame := by dsimp only [g₀, Function.comp_def]; rw [hb]; rfl
      rw [hgz]; exact hyes_ac z.length
    · have hb : z.headD false = false := Bool.eq_false_iff.mpr hz
      have hgz : g₀ z = noEncodedGame := by dsimp only [g₀, Function.comp_def]; rw [hb]; rfl
      rw [hgz]; exact hno_ac_le z.length

end Section3NonVacuity

end Papers.arxiv_2303_02301
