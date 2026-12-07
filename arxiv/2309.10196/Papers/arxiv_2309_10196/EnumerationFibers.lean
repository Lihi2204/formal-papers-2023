module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir R. Ghorpade, Rati Ludhani, "On the
   Minimum Distance, Minimum Weight Codewords, and the Dimension of Projective Reed-Muller
   Codes", arXiv:2309.10196 (v2), https://arxiv.org/abs/2309.10196, DOI:
   https://doi.org/10.3934/amc.2023035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10196.MinimumWeight
public import PaperLib.LinearAlgebra.Grassmannian.FiniteCard

import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Enumeration of Minimum Weight Codewords: Configurations and Fibers

Formalizes Section 5 (Part 1: setup, Eq. (5.2), Lemma 5.2, Lemma 5.3, the configuration space
`EnumTuple`, the support map `psiMap`, and the fiber-cardinality Lemmas 5.4–5.7) of Sudhir R.
Ghorpade and Rati Ludhani, *"On the Minimum Distance, Minimum Weight Codewords, and the Dimension
of Projective Reed-Muller Codes"* (`arXiv:2309.10196v2`), under standard Lean axioms. -/

public section

namespace Papers.arxiv_2309_10196

open Finset MvPolynomial ReedMuller TauCeti
open scoped BigOperators LinearAlgebra.Projectivization

private abbrev MvP (F : Type*) [CommSemiring F] (k : ℕ) := MvPolynomial (Fin k) F

private abbrev snoc1 {F : Type*} [CommSemiring F] {k r : ℕ}
    (L : Fin r → MvP F k) (M : MvP F k) : Fin (r + 1) → MvP F k :=
  Fin.snoc (α := fun _ ↦ MvP F k) L M

/-! ### 1. Minimum-weight codewords, supports, and the scalar-fiber identity (5.2) -/

/-- The finite set $\mathcal{M}_q(d, m)$ of all minimum-weight codewords of
`projectiveReedMullerCode F d m`. -/
noncomputable def minWeightCodewords (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d m : ℕ) : Finset (ℙ F (Fin (m + 1) → F) → F) := by
  classical
  exact Finset.univ.filter fun c ↦ IsMinWeightCodeword (projectiveReedMullerCode F d m) c

/-- Unfolding equation for `minWeightCodewords`. -/
theorem minWeightCodewords_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d m : ℕ) :
    minWeightCodewords F d m = by
      classical
      exact Finset.univ.filter fun c ↦ IsMinWeightCodeword (projectiveReedMullerCode F d m) c :=
  by rfl

/-- Membership criterion for `minWeightCodewords`. -/
@[simp, grind =]
theorem mem_minWeightCodewords_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d m : ℕ}
    {c : ℙ F (Fin (m + 1) → F) → F} :
    c ∈ minWeightCodewords F d m ↔ IsMinWeightCodeword (projectiveReedMullerCode F d m) c := by
  classical simp [minWeightCodewords]

/-- The finite set $\Phi(\mathcal{M}_q(d, m))$ of supports of minimum-weight codewords in
$\mathbb{P}^m(F)$. -/
noncomputable def minWeightSupports (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d m : ℕ) : Finset (Finset (ℙ F (Fin (m + 1) → F))) := by
  classical
  exact (minWeightCodewords F d m).image codewordSupport

/-- Unfolding equation for `minWeightSupports`. -/
theorem minWeightSupports_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d m : ℕ) :
    minWeightSupports F d m = by
      classical
      exact (minWeightCodewords F d m).image codewordSupport :=
  by rfl

/-- Membership criterion for `minWeightSupports`. -/
@[simp, grind =]
theorem mem_minWeightSupports_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d m : ℕ}
    {σ : Finset (ℙ F (Fin (m + 1) → F))} :
    σ ∈ minWeightSupports F d m ↔
      ∃ c, IsMinWeightCodeword (projectiveReedMullerCode F d m) c ∧ codewordSupport c = σ := by
  classical simp [minWeightSupports]

/-- **Eq. (`eq:MphiM`)**: the number of minimum-weight codewords equals $(q - 1)$ times the number
of distinct minimum-weight codeword supports. -/
theorem card_minWeightCodewords_eq_sub_one_mul_card_minWeightSupports (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] (d m : ℕ) :
    #(minWeightCodewords F d m) = (Fintype.card F - 1) * #(minWeightSupports F d m) := by
  classical
  have hfib : #(minWeightCodewords F d m) =
      ∑ σ ∈ minWeightSupports F d m,
        #((minWeightCodewords F d m).filter fun c ↦ codewordSupport c = σ) :=
    Finset.card_eq_sum_card_fiberwise (fun _ hc ↦ by
      rw [minWeightSupports_def]; exact mem_image_of_mem _ hc)
  have hconst : ∀ σ ∈ minWeightSupports F d m,
      #((minWeightCodewords F d m).filter fun c ↦ codewordSupport c = σ) =
        Fintype.card F - 1 := by
    intro σ hσ
    obtain ⟨c₀, hc₀, rfl⟩ := mem_minWeightSupports_iff.mp hσ
    rw [isMinWeightCodeword_def] at hc₀
    obtain ⟨F_poly, hF_hom, hF_cw⟩ := mem_projectiveReedMullerCode_iff.mp hc₀.1
    rw [← hF_cw] at hc₀ ⊢
    have hcard_u : #(Finset.univ.erase (0 : F)) = Fintype.card F - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
    rw [← hcard_u]
    symm
    refine card_bij (fun u _ ↦ u • codeword F F_poly) ?_ ?_ ?_
    · intro u hu
      have hu0 : u ≠ 0 := (mem_erase.mp hu).1
      have hcw_mem := (projectiveReedMullerCode F d m).smul_mem u hc₀.1
      have hcw_ne : u • codeword F F_poly ≠ 0 := smul_ne_zero hu0 hc₀.2.1
      have hcw_wt : hammingNorm (u • codeword F F_poly) =
          (projectiveReedMullerCode F d m : Set (ℙ F (Fin (m + 1) → F) → F)).hammingMinDist := by
        rw [← card_codewordSupport_eq_hammingNorm, codewordSupport_smul hu0,
          card_codewordSupport_eq_hammingNorm, hc₀.2.2]
      exact mem_filter.mpr ⟨mem_minWeightCodewords_iff.mpr
        (by rw [isMinWeightCodeword_def]; exact ⟨hcw_mem, hcw_ne, hcw_wt⟩),
        codewordSupport_smul hu0 _⟩
    · intro u₁ _ u₂ _ heq
      obtain ⟨P, hP⟩ := Function.ne_iff.mp hc₀.2.1
      have hPt := congr_fun heq P
      simp only [Pi.smul_apply, smul_eq_mul] at hPt
      exact mul_right_cancel₀ hP hPt
    · intro c hc
      obtain ⟨hcM, hcsupp⟩ := mem_filter.mp hc
      have hcmw := mem_minWeightCodewords_iff.mp hcM
      rw [isMinWeightCodeword_def] at hcmw
      obtain ⟨G_poly, _, hG_cw⟩ := mem_projectiveReedMullerCode_iff.mp hcmw.1
      have hcG : IsMinWeightCodeword (projectiveReedMullerCode F d m) (codeword F G_poly) := by
        rwa [hG_cw, isMinWeightCodeword_def]
      rw [← hG_cw] at hcsupp
      obtain ⟨lam, hlam, hlam_eq⟩ :=
        (codewordSupport_eq_iff_exists_smul_of_isMinWeightCodeword hF_hom hcG).mp hcsupp
      refine ⟨lam, mem_erase.mpr ⟨hlam, mem_univ lam⟩, ?_⟩
      rw [← hG_cw, hlam_eq, codeword_C_mul]
  rw [hfib, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 2. Linear-form / dual-space correspondence and Lemma 5.2 -/

private lemma coeff0_of_hom1 {F : Type*} [CommSemiring F] {k : ℕ} {L : MvP F k}
    (hL : L.IsHomogeneous 1) : L.coeff 0 = 0 :=
  by_contra fun h0 ↦ absurd (hL h0) (by simp)

private lemma totalDegree_le_of_hom1 {F : Type*} [CommSemiring F] {k : ℕ} {L : MvP F k}
    (hL : L.IsHomogeneous 1) : L.totalDegree ≤ 1 := by
  classical
  refine Finset.sup_le fun _ ha ↦ le_of_eq ?_
  simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using hL (mem_support_iff.mp ha)

private lemma eq_affinePoly_zero_of_hom1 {F : Type*} [CommSemiring F] {k : ℕ} {L : MvP F k}
    (hL : L.IsHomogeneous 1) : L = affinePoly (linearPart L) 0 := by
  conv_lhs => rw [eq_affinePoly_of_totalDegree_le_one (totalDegree_le_of_hom1 hL),
    coeff0_of_hom1 hL]

private lemma eval_eq_linearPart_of_hom1 {F : Type*} [CommSemiring F] {k : ℕ} {L : MvP F k}
    (hL : L.IsHomogeneous 1) (x : Fin k → F) : MvPolynomial.eval x L = linearPart L x := by
  rw [eval_eq_linearPart_add_coeff_zero (totalDegree_le_of_hom1 hL), coeff0_of_hom1 hL, add_zero]

private lemma isHomogeneous_affinePoly_zero {F : Type*} [CommSemiring F] {k : ℕ}
    (φ : Module.Dual F (Fin k → F)) : (affinePoly φ 0).IsHomogeneous 1 := by
  rw [affinePoly_def, map_zero, add_zero]
  exact IsHomogeneous.sum Finset.univ _ 1 fun _ _ ↦ isHomogeneous_C_mul_X _ _

private noncomputable def hom1EquivDual (F : Type*) [CommRing F] (k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin k) F 1 ≃ₗ[F] Module.Dual F (Fin k → F) where
  toFun L := linearPart L.1
  invFun φ :=
    ⟨affinePoly φ 0, (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_affinePoly_zero φ)⟩
  map_add' L₁ L₂ := linearPart_add L₁.1 L₂.1
  map_smul' c L := linearPart_smul c L.1
  left_inv L :=
    Subtype.ext (eq_affinePoly_zero_of_hom1 ((mem_homogeneousSubmodule _ _).mp L.2)).symm
  right_inv φ := linearPart_affinePoly φ 0

private lemma linearIndependent_iff_linearPart {F ι : Type*} [CommRing F] {k : ℕ}
    {K : ι → MvP F k} (hK : ∀ i, (K i).IsHomogeneous 1) :
    LinearIndependent F K ↔ LinearIndependent F (fun i ↦ linearPart (K i)) := by
  let V₁ := MvPolynomial.homogeneousSubmodule (Fin k) F 1
  let K' : ι → V₁ := fun i ↦ ⟨K i, (mem_homogeneousSubmodule _ _).mpr (hK i)⟩
  have h1 : LinearIndependent F K ↔ LinearIndependent F K' := by
    change LinearIndependent F (V₁.subtype ∘ K') ↔ LinearIndependent F K'
    exact V₁.subtype.linearIndependent_iff_of_injOn V₁.injective_subtype.injOn
  have h2 : LinearIndependent F K' ↔ LinearIndependent F (fun i ↦ linearPart (K i)) :=
    ((hom1EquivDual F k).toLinearMap.linearIndependent_iff (hom1EquivDual F k).ker).symm
  exact h1.trans h2

private lemma mem_projZeroFinset_iff_mem_ker {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {L : MvP F (m + 1)} (hL : L.IsHomogeneous 1) {P : ℙ F (Fin (m + 1) → F)} :
    P ∈ projZeroFinset L ↔ P.submodule ≤ LinearMap.ker (linearPart L) := by
  rw [mem_projZeroFinset_iff_eval_normRep hL, eval_eq_linearPart_of_hom1 hL,
    submodule_eq_span_normRep, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]

private lemma surjective_pi_dual {F : Type*} [Field F] {k r : ℕ}
    {ψ : Fin r → Module.Dual F (Fin k → F)} (hlin : LinearIndependent F ψ) :
    Function.Surjective (LinearMap.pi ψ) := by
  let L := LinearMap.pi ψ
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  obtain ⟨α, hα_zero, hα_v⟩ :=
    LinearMap.exists_extend_of_notMem (0 : LinearMap.range L →ₗ[F] F) hv (1 : F)
  have hcomb : ∑ i : Fin r, α (Pi.single i 1) • ψ i = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have h0 : α (L x) = 0 := by
      simpa using LinearMap.congr_fun hα_zero ⟨L x, L.mem_range_self x⟩
    rw [show L x = ∑ i : Fin r, ψ i x • Pi.single i (1 : F) from
      funext fun _ ↦ by simp [L, Pi.single_apply], map_sum] at h0
    simpa [LinearMap.smul_apply, smul_eq_mul, mul_comm] using h0
  have hα_single : ∀ i, α (Pi.single i 1) = 0 := fun i ↦
    linearIndependent_iff'.mp hlin Finset.univ (fun i ↦ α (Pi.single i 1)) hcomb i
      (Finset.mem_univ i)
  rw [show v = ∑ i : Fin r, v i • Pi.single i (1 : F) from
    funext fun _ ↦ by simp [Pi.single_apply], map_sum] at hα_v
  simp [hα_single] at hα_v

/-- **Lemma 5.2 (`lem:thetaTrick`)**: if `K : Fin r → MvPolynomial (Fin (m + 1)) F` consists of
linearly independent homogeneous linear polynomials, then the evaluation map
`a ↦ (i ↦ eval a (K i))` from `Fin (m + 1) → F` to `Fin r → F` is surjective. -/
theorem surjective_eval_of_linearIndependent {F : Type*} [Field F] {m r : ℕ}
    {K : Fin r → MvPolynomial (Fin (m + 1)) F}
    (hK1 : ∀ i, (K i).IsHomogeneous 1) (hK_lin : LinearIndependent F K) :
    Function.Surjective (fun (a : Fin (m + 1) → F) (i : Fin r) ↦ MvPolynomial.eval a (K i)) := by
  have hlin' := (linearIndependent_iff_linearPart hK1).mp hK_lin
  intro y
  obtain ⟨a, ha⟩ := surjective_pi_dual hlin' y
  refine ⟨a, funext fun i ↦ ?_⟩
  dsimp only
  rw [eval_eq_linearPart_of_hom1 (hK1 i)]
  exact congrFun ha i

/-- Vector form of Lemma 5.2: for any nonzero target `y : Fin r → F`, there exists a nonzero
`a : Fin (m + 1) → F` satisfying `eval a (K i) = y i` for all `i`. -/
theorem exists_ne_zero_eval_eq_of_linearIndependent {F : Type*} [Field F] {m r : ℕ}
    {K : Fin r → MvPolynomial (Fin (m + 1)) F}
    (hK1 : ∀ i, (K i).IsHomogeneous 1) (hK_lin : LinearIndependent F K)
    {y : Fin r → F} (hy : y ≠ 0) :
    ∃ a : Fin (m + 1) → F, a ≠ 0 ∧ ∀ i, MvPolynomial.eval a (K i) = y i := by
  obtain ⟨a, ha⟩ := surjective_eval_of_linearIndependent hK1 hK_lin y
  refine ⟨a, fun h0 ↦ hy (funext fun i ↦ ?_), fun i ↦ congrFun ha i⟩
  have h0i := congrFun ha i
  dsimp only at h0i
  rw [← h0i, h0, eval_eq_linearPart_of_hom1 (hK1 i), map_zero, Pi.zero_apply]

/-- Projective form of Lemma 5.2: for any nonzero target `y : Fin r → F`, there exist
`P : ℙ F (Fin (m + 1) → F)` and `c ≠ 0` such that `eval (normRep P) (K i) = c * y i` for all
`i`. -/
theorem exists_normRep_eval_eq_smul_of_linearIndependent {F : Type*} [Field F] {m r : ℕ}
    {K : Fin r → MvPolynomial (Fin (m + 1)) F}
    (hK1 : ∀ i, (K i).IsHomogeneous 1) (hK_lin : LinearIndependent F K)
    {y : Fin r → F} (hy : y ≠ 0) :
    ∃ (P : ℙ F (Fin (m + 1) → F)) (c : F),
      c ≠ 0 ∧ ∀ i, MvPolynomial.eval (normRep P) (K i) = c * y i := by
  obtain ⟨a, ha, ha_eq⟩ := exists_ne_zero_eval_eq_of_linearIndependent hK1 hK_lin hy
  let P := Projectivization.mk F a ha
  obtain ⟨u, hu, hua⟩ := exists_ne_zero_smul_normRep ha (P := P) rfl
  refine ⟨P, u⁻¹, inv_ne_zero hu, fun i ↦ ?_⟩
  have hnorm : normRep P = u⁻¹ • a := by rw [hua, smul_smul, inv_mul_cancel₀ hu, one_smul]
  rw [hnorm, (hK1 i).eval_smul, pow_one, ha_eq i]

/-! ### 3. Subspace / linear-form incidence helpers -/

private lemma card_le_of_linearIndependent_hom1 {F : Type*} [Field F] {m r : ℕ}
    {K : Fin r → MvP F (m + 1)} (hK1 : ∀ i, (K i).IsHomogeneous 1)
    (hlin : LinearIndependent F K) : r ≤ m + 1 := by
  have h := ((linearIndependent_iff_linearPart hK1).mp hlin).fintype_card_le_finrank
  rwa [Fintype.card_fin, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at h

private lemma finrank_iInf_ker_linearPart {F : Type*} [Field F] {m r : ℕ}
    {L : Fin r → MvP F (m + 1)} (hL1 : ∀ i, (L i).IsHomogeneous 1)
    (hlin : LinearIndependent F L) :
    Module.finrank F ↥(⨅ i : Fin r, LinearMap.ker (linearPart (L i))) = m + 1 - r := by
  have hker : (⨅ i : Fin r, LinearMap.ker (linearPart (L i))) =
      LinearMap.ker (LinearMap.pi fun i ↦ linearPart (L i)) := by
    ext x; simp [LinearMap.mem_ker, funext_iff]
  have hadd := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi fun i ↦ linearPart (L i))
  rw [LinearMap.range_eq_top.mpr
      (surjective_pi_dual ((linearIndependent_iff_linearPart hL1).mp hlin)),
    finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun, ← hker] at hadd
  exact Nat.eq_sub_of_add_eq' hadd

private lemma exists_hom1_eq_iInf_ker {F : Type*} [Field F] {m t : ℕ}
    {W : Submodule F (Fin (m + 1) → F)} (hW : Module.finrank F W = m + 1 - t) (ht : t ≤ m + 1) :
    ∃ L : Fin t → MvP F (m + 1),
      (∀ i, (L i).IsHomogeneous 1) ∧ LinearIndependent F L ∧
        W = ⨅ i : Fin t, LinearMap.ker (linearPart (L i)) := by
  have hd := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [hW, Module.finrank_fin_fun] at hd
  have hdim : Module.finrank F W.dualAnnihilator = t := by omega
  let b := Module.finBasisOfFinrankEq F W.dualAnnihilator hdim
  let L : Fin t → MvP F (m + 1) := fun i ↦ affinePoly (b i).1 0
  have hL1 : ∀ i, (L i).IsHomogeneous 1 := fun i ↦ isHomogeneous_affinePoly_zero _
  have hlin : LinearIndependent F L := by
    refine (linearIndependent_iff_linearPart hL1).mpr ?_
    have hsub : LinearIndependent F (fun i ↦ (b i).1) :=
      b.linearIndependent.map' W.dualAnnihilator.subtype
        (LinearMap.ker_eq_bot.mpr W.dualAnnihilator.injective_subtype)
    simpa [L] using hsub
  have hle : W ≤ ⨅ i : Fin t, LinearMap.ker (linearPart (L i)) := by
    refine le_iInf fun i w hw ↦ LinearMap.mem_ker.mpr ?_
    simpa [L] using (Submodule.mem_dualAnnihilator _).mp (b i).2 w hw
  have hfin := finrank_iInf_ker_linearPart hL1 hlin
  exact ⟨L, hL1, hlin, Submodule.eq_of_le_of_finrank_eq hle (hW.trans hfin.symm)⟩

private lemma hom1_snoc {F : Type*} [CommSemiring F] {k r : ℕ} {L : Fin r → MvP F k}
    (hL1 : ∀ i, (L i).IsHomogeneous 1) {M : MvP F k} (hM1 : M.IsHomogeneous 1) :
    ∀ j : Fin (r + 1), (snoc1 L M j).IsHomogeneous 1 :=
  Fin.lastCases (motive := fun j ↦ (snoc1 L M j).IsHomogeneous 1)
    (by simpa using hM1) fun i ↦ by simpa using hL1 i

private lemma iInf_ker_snoc {F : Type*} [CommRing F] {m r : ℕ}
    (L : Fin r → MvP F (m + 1)) (M : MvP F (m + 1)) :
    (⨅ k : Fin (r + 1), LinearMap.ker (linearPart (snoc1 L M k))) =
      (⨅ i : Fin r, LinearMap.ker (linearPart (L i))) ⊓ LinearMap.ker (linearPart M) := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Fin.forall_fin_succ']
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa using h1 i, by simpa using h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa using h1 i, by simpa using h2⟩⟩

private lemma linearIndependent_snoc_iff_not_le_ker {F : Type*} [Field F] {m r : ℕ}
    {L : Fin r → MvP F (m + 1)} (hL1 : ∀ i, (L i).IsHomogeneous 1)
    (hlin : LinearIndependent F L) {M : MvP F (m + 1)} (hM1 : M.IsHomogeneous 1) :
    LinearIndependent F (snoc1 L M) ↔
      ¬ ((⨅ i : Fin r, LinearMap.ker (linearPart (L i))) ≤ LinearMap.ker (linearPart M)) := by
  let W := ⨅ i : Fin r, LinearMap.ker (linearPart (L i))
  have hsn1 := hom1_snoc hL1 hM1
  constructor
  · intro hsn hle
    have hkr := card_le_of_linearIndependent_hom1 hsn1 hsn
    have hiInf : (⨅ k : Fin (r + 1), LinearMap.ker (linearPart (snoc1 L M k))) = W := by
      rw [iInf_ker_snoc, inf_eq_left.mpr hle]
    have h1 := finrank_iInf_ker_linearPart hsn1 hsn
    have h2 := finrank_iInf_ker_linearPart hL1 hlin
    rw [hiInf, h2] at h1
    omega
  · intro hnot
    obtain ⟨w, hwW, hwM⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    rw [LinearMap.mem_ker] at hwM
    rw [Fintype.linearIndependent_iff]
    intro α hsum
    have hα_last : α (Fin.last r) = 0 := by
      have happ := congrArg (fun p ↦ eval w p) hsum
      rw [map_zero, map_sum, Fin.sum_univ_castSucc] at happ
      have hwi : ∀ i : Fin r, eval w (L i) = 0 := fun i ↦ by
        rw [eval_eq_linearPart_of_hom1 (hL1 i)]
        exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hwW i)
      simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_eq_C_mul, map_mul, eval_C, hwi,
        mul_zero, sum_const_zero, zero_add, eval_eq_linearPart_of_hom1 hM1, mul_eq_zero] at happ
      exact happ.resolve_right hwM
    have hα_init : ∀ i : Fin r, α i.castSucc = 0 := by
      refine Fintype.linearIndependent_iff.mp hlin (fun i ↦ α i.castSucc) ?_
      have hsum' := hsum
      rw [Fin.sum_univ_castSucc] at hsum'
      simpa [hα_last] using hsum'
    exact Fin.lastCases hα_last hα_init

private lemma eq_sum_of_not_linearIndependent_snoc {F : Type*} [Field F] {m r : ℕ}
    {L : Fin r → MvP F (m + 1)} (hlin : LinearIndependent F L) {M : MvP F (m + 1)}
    (hnot : ¬ LinearIndependent F (snoc1 L M)) :
    ∃ c : Fin r → F, M = ∑ i : Fin r, c i • L i := by
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨α, hsum, k, hk⟩ := hnot
  have hlast : α (Fin.last r) ≠ 0 := fun h0 ↦ hk <| by
    have hsum' : ∑ i : Fin r, α i.castSucc • L i = 0 := by
      rw [Fin.sum_univ_castSucc] at hsum
      simpa [h0] using hsum
    have hinit := Fintype.linearIndependent_iff.mp hlin (fun i ↦ α i.castSucc) hsum'
    exact Fin.lastCases h0 hinit k
  refine ⟨fun i ↦ -(α (Fin.last r))⁻¹ * α i.castSucc, ?_⟩
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  have hM : α (Fin.last r) • M = -(∑ i : Fin r, α i.castSucc • L i) :=
    eq_neg_of_add_eq_zero_right hsum
  have hM' := congrArg ((α (Fin.last r))⁻¹ • ·) hM
  rw [smul_smul, inv_mul_cancel₀ hlast, one_smul, smul_neg, Finset.smul_sum,
    ← Finset.sum_neg_distrib] at hM'
  refine hM'.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [smul_smul, ← neg_smul, ← neg_mul]

private lemma linearIndependent_init_of_snoc {F : Type*} [CommRing F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module F V] {L : Fin r → V} {M : V}
    (hsn : LinearIndependent F (Fin.snoc (α := fun _ ↦ V) L M)) : LinearIndependent F L := by
  simpa using hsn.comp Fin.castSucc (Fin.castSucc_injective r)

private lemma exists_normRep_snoc2 {F : Type*} [Field F] {m t : ℕ}
    {L : Fin t → MvP F (m + 1)} (hL1 : ∀ i, (L i).IsHomogeneous 1)
    {Lt Ln : MvP F (m + 1)} (hLt1 : Lt.IsHomogeneous 1) (hLn1 : Ln.IsHomogeneous 1)
    (hsn : LinearIndependent F (snoc1 (snoc1 L Lt) Ln)) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (P : ℙ F (Fin (m + 1) → F)) (d : F), d ≠ 0 ∧
      (∀ i : Fin t, eval (normRep P) (L i) = 0) ∧
      eval (normRep P) Lt = d * a ∧ eval (normRep P) Ln = d * b := by
  have hK1 := hom1_snoc (hom1_snoc hL1 hLt1) hLn1
  let target : Fin (t + 2) → F := Fin.snoc (Fin.snoc (fun _ ↦ 0) a) b
  have htar : target ≠ 0 := fun h0 ↦ hab.elim
    (fun ha ↦ ha <| by simpa [target] using congr_fun h0 (Fin.last t).castSucc)
    (fun hb ↦ hb <| by simpa [target] using congr_fun h0 (Fin.last (t + 1)))
  obtain ⟨P, d, hd, hP⟩ := exists_normRep_eval_eq_smul_of_linearIndependent hK1 hsn htar
  exact ⟨P, d, hd, fun i ↦ by simpa [target] using hP i.castSucc.castSucc,
    by simpa [target] using hP (Fin.last t).castSucc,
    by simpa [target] using hP (Fin.last (t + 1))⟩

private lemma mem_E_iff_forall_eval {F : Type*} [Field F] {m t : ℕ}
    {E : Projectivization.Subspace F (Fin (m + 1) → F)} {L : Fin t → MvP F (m + 1)}
    (hL1 : ∀ i, (L i).IsHomogeneous 1)
    (hE : E.submodule = ⨅ i : Fin t, LinearMap.ker (linearPart (L i)))
    {P : ℙ F (Fin (m + 1) → F)} :
    P ∈ E ↔ ∀ i : Fin t, eval (normRep P) (L i) = 0 := by
  rw [Projectivization.Subspace.mem_iff_submodule_le, hE, le_iInf_iff]
  refine forall_congr' fun i ↦ ?_
  rw [submodule_eq_span_normRep, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
    eval_eq_linearPart_of_hom1 (hL1 i)]

private noncomputable abbrev mkPoly {F : Type*} [CommRing F] {m t : ℕ}
    (L : Fin t → MvP F (m + 1)) (Lt Ln : MvP F (m + 1)) (b : Fin t → F) (bt bt1 : F) :
    MvP F (m + 1) :=
  (∑ i : Fin t, b i • L i) + bt • Lt + bt1 • Ln

private lemma linearPart_mkPoly_of_mem {F : Type*} [CommRing F] {m t : ℕ}
    {L : Fin t → MvP F (m + 1)} {Lt Ln : MvP F (m + 1)} (b : Fin t → F) (bt bt1 : F)
    {w : Fin (m + 1) → F} (hw : w ∈ ⨅ i : Fin t, LinearMap.ker (linearPart (L i))) :
    linearPart (mkPoly L Lt Ln b bt bt1) w =
      bt * linearPart Lt w + bt1 * linearPart Ln w := by
  have hwL : ∀ i : Fin t, linearPart (L i) w = 0 := fun i ↦
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw i)
  simp [linearPart_add, linearPart_sum, linearPart_smul, hwL]

private lemma eval_mkPoly_of_mem {F : Type*} [Field F] {m t : ℕ}
    {E : Projectivization.Subspace F (Fin (m + 1) → F)} {L : Fin t → MvP F (m + 1)}
    (hL1 : ∀ i, (L i).IsHomogeneous 1)
    (hE : E.submodule = ⨅ i : Fin t, LinearMap.ker (linearPart (L i)))
    (Lt Ln : MvP F (m + 1)) (b : Fin t → F) (bt bt1 : F)
    {P : ℙ F (Fin (m + 1) → F)} (hPE : P ∈ E) :
    eval (normRep P) (mkPoly L Lt Ln b bt bt1) =
      bt * eval (normRep P) Lt + bt1 * eval (normRep P) Ln := by
  have hPL := (mem_E_iff_forall_eval hL1 hE).mp hPE
  simp [smul_eq_C_mul, hPL]

private lemma qBinom_succ_succ_mul_sub_one (q m t : ℕ) (hq : 1 ≤ q) (ht : t ≤ m) :
    qBinom q (m + 1) (t + 1) * (q ^ (t + 1) - 1) = (q ^ (m + 1) - 1) * qBinom q m t := by
  have h1 := qBinom_mul_pow_sub_one q m t
  have hp1 : 1 ≤ q ^ (t + 1) := Nat.one_le_pow _ _ hq
  have hp2 : 1 ≤ q ^ (m - t) := Nat.one_le_pow _ _ hq
  have hp3 : 1 ≤ q ^ (m + 1) := Nat.one_le_pow _ _ hq
  rw [qBinom_succ_succ]
  zify [hp1, hp2, hp3] at h1 ⊢
  have hexp : (q : ℤ) ^ (t + 1) * (q : ℤ) ^ (m - t) = (q : ℤ) ^ (m + 1) := by
    rw [← pow_add, show t + 1 + (m - t) = m + 1 by omega]
  linear_combination (q : ℤ) ^ (t + 1) * h1 + ((qBinom q m t : ℕ) : ℤ) * hexp

/-! ### 4. Lemma 5.3 (enumeration for s = 0) -/

private lemma card_minWeightCodewords_of_t_eq_zero (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) :
    #(minWeightCodewords F 1 m) = Fintype.card F ^ (m + 1) - 1 := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm_le : 1 ≤ m * (Fintype.card F - 1) + 1 := Nat.le_add_left 1 _
  have hmem : ∀ c : ℙ F (Fin (m + 1) → F) → F,
      c ∈ minWeightCodewords F 1 m ↔ c ∈ projectiveReedMullerCode F 1 m ∧ c ≠ 0 := by
    intro c
    rw [mem_minWeightCodewords_iff, isMinWeightCodeword_def]
    refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    obtain ⟨L, hL1, hcw⟩ := mem_projectiveReedMullerCode_iff.mp h1
    have hL0 : L ≠ 0 := fun h0 ↦ h2 (by rw [← hcw, h0, codeword_zero])
    have hlin : LinearIndependent F (Fin.snoc (α := fun _ ↦ MvP F (m + 1)) Fin.elim0 L) := by
      rw [Fintype.linearIndependent_iff]
      intro α hsum i
      rw [Fin.eq_zero i]
      rw [Fin.sum_univ_one] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hL0
    have hQ : IsPrmMinWeightPoly F m 0 0 L :=
      (isPrmMinWeightPoly_zero_iff F).mpr ⟨Fin.elim0, L, fun i ↦ Fin.elim0 i, hL1, hlin, by simp⟩
    have hmw := (isMinWeightCodeword_of_isPrmMinWeightPoly le_rfl hm_le (by simp)
      (by omega : 0 < Fintype.card F - 1) hQ).2
    rw [hcw] at hmw
    rwa [← isMinWeightCodeword_def]
  let e1 : projReducedSubmodule F 1 m ≃ₗ[F] MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F 1 :=
    { toFun := fun G ↦ ⟨G.1, (mem_homogeneousSubmodule _ _).mpr
        ((mem_projReducedSubmodule_iff.mp G.2).1)⟩
      invFun := fun G ↦ ⟨G.1, mem_projReducedSubmodule_iff.mpr
        ⟨(mem_homogeneousSubmodule _ _).mp G.2,
          isProjectivelyReduced_of_isHomogeneous_of_le_card
            ((mem_homogeneousSubmodule _ _).mp G.2) (by omega)⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eDual : projectiveReedMullerCode F 1 m ≃ Module.Dual F (Fin (m + 1) → F) :=
    ((projReducedEvalEquiv F 1 m).symm.trans (e1.trans (hom1EquivDual F (m + 1)))).toEquiv
  have : Finite (Module.Dual F (Fin (m + 1) → F)) := Module.finite_of_finite F
  have : Finite (projectiveReedMullerCode F 1 m) := Finite.of_equiv _ eDual.symm
  cases nonempty_fintype (Module.Dual F (Fin (m + 1) → F))
  have hcard_dual : Nat.card (Module.Dual F (Fin (m + 1) → F)) = Fintype.card F ^ (m + 1) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), Subspace.dual_finrank_eq,
      Module.finrank_fin_fun]
  have hcard_prm : Nat.card (projectiveReedMullerCode F 1 m) = Fintype.card F ^ (m + 1) :=
    (Nat.card_congr eDual).trans hcard_dual
  have hsum : Nat.card {c : projectiveReedMullerCode F 1 m // c = 0} +
      Nat.card {c : projectiveReedMullerCode F 1 m // c ≠ 0} =
      Nat.card (projectiveReedMullerCode F 1 m) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun c : projectiveReedMullerCode F 1 m ↦ c = 0)
  have hzero : Nat.card {c : projectiveReedMullerCode F 1 m // c = 0} = 1 :=
    @Nat.card_unique _ ⟨⟨0, rfl⟩⟩ ⟨fun x y ↦ Subtype.ext (x.2.trans y.2.symm)⟩
  have hmin_eq : Nat.card (↥(minWeightCodewords F 1 m)) =
      Nat.card {c : projectiveReedMullerCode F 1 m // c ≠ 0} :=
    Nat.card_congr
      { toFun := fun c ↦ ⟨⟨c.1, ((hmem c.1).mp c.2).1⟩,
          fun h ↦ ((hmem c.1).mp c.2).2 (congrArg Subtype.val h)⟩
        invFun := fun c ↦ ⟨c.1.1, (hmem c.1.1).mpr ⟨c.1.2, fun h ↦ c.2 (Subtype.ext h)⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, hmin_eq]
  omega

/-- **Lemma 5.3 (`lem:EnumZero-s`)**: when $s = 0$ (i.e. $d - 1 = t(q - 1)$ with $1 \le d \le
m(q - 1) + 1$), the number of minimum-weight codewords of `projectiveReedMullerCode F d m` equals
$(q^{m+1} - 1)\binom{m}{t}_q$. -/
theorem card_minWeightCodewords_of_s_eq_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m d t : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1)) :
    #(minWeightCodewords F d m) =
      (Fintype.card F ^ (m + 1) - 1) * qBinom (Fintype.card F) m t := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · have hd1 : d = 1 := by omega
    subst hd1
    rw [qBinom_zero_right, mul_one]
    exact card_minWeightCodewords_of_t_eq_zero F m
  · have htm : t ≤ m := by
      by_contra hgt
      have := Nat.mul_le_mul_right (q - 1) (by omega : m + 1 ≤ t)
      rw [Nat.add_mul, one_mul] at this
      omega
    let V := Fin (m + 1) → F
    let Flag := {p : Grassmannian F (m + 1 - t) V × Grassmannian F (m - t) V //
      p.2.submodule ≤ p.1.submodule}
    let τ_fun (p : Flag) : Finset (ℙ F V) := by
      classical
      exact Finset.univ.filter fun P ↦
        P.submodule ≤ p.1.1.submodule ∧ ¬ P.submodule ≤ p.1.2.submodule
    have hflag_rep : ∀ p : Flag, ∃ (L : Fin t → MvP F (m + 1)) (Lt : MvP F (m + 1)),
        (∀ i, (L i).IsHomogeneous 1) ∧ Lt.IsHomogeneous 1 ∧
        LinearIndependent F (snoc1 L Lt) ∧
        p.1.1.submodule = (⨅ i : Fin t, LinearMap.ker (linearPart (L i))) ∧
        p.1.2.submodule = p.1.1.submodule ⊓ LinearMap.ker (linearPart Lt) := by
      intro p
      obtain ⟨L, hL1, hL_lin, hE_eq⟩ := exists_hom1_eq_iInf_ker p.1.1.finrank_submodule (by omega)
      have hE_ann : Module.finrank F p.1.1.submodule.dualAnnihilator = t := by
        have h1 := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq p.1.1.submodule
        rw [p.1.1.finrank_submodule, Module.finrank_fin_fun] at h1; omega
      have hH_ann : Module.finrank F p.1.2.submodule.dualAnnihilator = t + 1 := by
        have h1 := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq p.1.2.submodule
        rw [p.1.2.finrank_submodule, Module.finrank_fin_fun] at h1; omega
      have hann_le : p.1.1.submodule.dualAnnihilator ≤ p.1.2.submodule.dualAnnihilator :=
        fun φ hφ ↦ (Submodule.mem_dualAnnihilator _).mpr fun v hv ↦
          (Submodule.mem_dualAnnihilator _).mp hφ v (p.2 hv)
      have hlt : p.1.1.submodule.dualAnnihilator < p.1.2.submodule.dualAnnihilator :=
        lt_of_le_of_ne hann_le fun heq ↦ by
          have := congrArg (fun S : Submodule F (Module.Dual F V) ↦ Module.finrank F S) heq
          omega
      obtain ⟨φ, hφH, hφE⟩ := IsConcreteLE.exists_of_lt hlt
      let Lt := affinePoly φ 0
      have hLt1 : Lt.IsHomogeneous 1 := isHomogeneous_affinePoly_zero φ
      have hnot : ¬ (p.1.1.submodule ≤ LinearMap.ker (linearPart Lt)) := by
        intro hle; apply hφE; rw [Submodule.mem_dualAnnihilator]
        intro v hv; simpa [Lt] using LinearMap.mem_ker.mp (hle hv)
      have hsn := (linearIndependent_snoc_iff_not_le_ker hL1 hL_lin hLt1).mpr (hE_eq ▸ hnot)
      have hH_le : p.1.2.submodule ≤ p.1.1.submodule ⊓ LinearMap.ker (linearPart Lt) :=
        le_inf p.2 fun v hv ↦ by simpa [Lt] using (Submodule.mem_dualAnnihilator _).mp hφH v hv
      have hinf_fin : Module.finrank F ↥(p.1.1.submodule ⊓ LinearMap.ker (linearPart Lt)) =
          m - t := by
        rw [Grassmannian.finrank_inf_ker_of_not_le hnot, p.1.1.finrank_submodule]; omega
      exact ⟨L, Lt, hL1, hLt1, hsn, hE_eq,
        Submodule.eq_of_le_of_finrank_eq hH_le (p.1.2.finrank_submodule.trans hinf_fin.symm)⟩
    have hτ_eq_supp : ∀ {p : Flag} {L : Fin t → MvP F (m + 1)} {Lt : MvP F (m + 1)},
        (∀ i, (L i).IsHomogeneous 1) → Lt.IsHomogeneous 1 →
        p.1.1.submodule = (⨅ i : Fin t, LinearMap.ker (linearPart (L i))) →
        p.1.2.submodule = p.1.1.submodule ⊓ LinearMap.ker (linearPart Lt) →
        τ_fun p = codewordSupport (codeword F (prmMinWeightPoly F q L Lt 0 Fin.elim0)) := by
      intro p L Lt hL1 hLt1 hE_eq hH_eq
      classical
      ext P
      rw [mem_filter, codewordSupport_prmMinWeightPoly F Fin.elim0 hL1 hLt1 (Or.inl rfl)]
      simp only [mem_univ, true_and, hE_eq, hH_eq, le_inf_iff]
      have hPE : P.submodule ≤ (⨅ i : Fin t, LinearMap.ker (linearPart (L i))) ↔
          ∀ i, P ∈ projZeroFinset (L i) := by
        simp only [le_iInf_iff, mem_projZeroFinset_iff_mem_ker (hL1 _)]
      rw [hPE, ← mem_projZeroFinset_iff_mem_ker hLt1]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun htP ↦ h2 ⟨h1, htP⟩, fun j ↦ j.elim0⟩,
        fun ⟨h1, h2, _⟩ ↦ ⟨h1, fun ⟨_, htP⟩ ↦ h2 htP⟩⟩
    have hτ_mem : ∀ p : Flag, τ_fun p ∈ minWeightSupports F d m := by
      intro p
      obtain ⟨L, Lt, hL1, hLt1, hsn, hE_eq, hH_eq⟩ := hflag_rep p
      have hQ : IsPrmMinWeightPoly F m t 0 (prmMinWeightPoly F q L Lt 0 Fin.elim0) :=
        (isPrmMinWeightPoly_zero_iff F).mpr
          ⟨L, Lt, hL1, hLt1, hsn, by simp [prmMinWeightPoly_def, q]⟩
      have hmw := (isMinWeightCodeword_of_isPrmMinWeightPoly hd hd_le
        (by rw [hd_eq, add_zero]) (by omega : 0 < q - 1) hQ).2
      exact mem_minWeightSupports_iff.mpr ⟨_, hmw, (hτ_eq_supp hL1 hLt1 hE_eq hH_eq).symm⟩
    let τ : Flag → {σ : Finset (ℙ F V) // σ ∈ minWeightSupports F d m} :=
      fun p ↦ ⟨τ_fun p, hτ_mem p⟩
    have hτ_inj : Function.Injective τ := by
      intro p p' hpp'
      have hτ_eq : τ_fun p = τ_fun p' := congrArg Subtype.val hpp'
      obtain ⟨L, Lt, hL1, hLt1, hsn, hE_eq, hH_eq⟩ := hflag_rep p
      obtain ⟨L', Lt', hL1', hLt1', _, hE_eq', hH_eq'⟩ := hflag_rep p'
      have hH_eq_sub : p.1.2.submodule = p'.1.2.submodule := by
        by_contra hne
        have hnot_le : ¬ p.1.2.submodule ≤ p'.1.2.submodule := fun hle ↦
          hne (Submodule.eq_of_le_of_finrank_eq hle
            (p.1.2.finrank_submodule.trans p'.1.2.finrank_submodule.symm))
        have hH'_iInf : p'.1.2.submodule = ⨅ k : Fin (t + 1),
            LinearMap.ker (linearPart (snoc1 L' Lt' k)) := by
          rw [hH_eq', hE_eq', iInf_ker_snoc]
        rw [hH'_iInf] at hnot_le
        have hex : ∃ j : Fin (t + 1),
            ¬ (p.1.2.submodule ≤ LinearMap.ker (linearPart (snoc1 L' Lt' j))) := by
          by_contra hall; push Not at hall; exact hnot_le (le_iInf hall)
        obtain ⟨j, hj⟩ := hex
        have hH_iInf : p.1.2.submodule = ⨅ k : Fin (t + 1),
            LinearMap.ker (linearPart (snoc1 L Lt k)) := by
          rw [hH_eq, hE_eq, iInf_ker_snoc]
        have hPin : ∀ (P : ℙ F V) (c : F), c ≠ 0 →
            (∀ i, eval (normRep P) (L i) = 0) → eval (normRep P) Lt = c → P ∈ τ_fun p' := by
          intro P c hc hPL hPt
          rw [← hτ_eq, hτ_eq_supp hL1 hLt1 hE_eq hH_eq,
            codewordSupport_prmMinWeightPoly F Fin.elim0 hL1 hLt1 (Or.inl rfl)]
          exact ⟨fun i ↦ (mem_projZeroFinset_iff_eval_normRep (hL1 i)).mpr (hPL i),
            fun h ↦ hc (hPt ▸ (mem_projZeroFinset_iff_eval_normRep hLt1).mp h), fun k ↦ k.elim0⟩
        have hKsn : ∀ M : MvP F (m + 1), M.IsHomogeneous 1 →
            ¬ (p.1.2.submodule ≤ LinearMap.ker (linearPart M)) →
            LinearIndependent F (snoc1 (snoc1 L Lt) M) := fun M hM1 hnotM ↦ by
          simpa [snoc1] using
            (linearIndependent_snoc_iff_not_le_ker (hom1_snoc hL1 hLt1) hsn hM1).mpr
              (hH_iInf ▸ by simpa [snoc1] using hnotM)
        rcases Fin.lastCases (motive := fun k ↦ (k = Fin.last t ∨ ∃ i : Fin t, k = i.castSucc))
            (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) j with rfl | ⟨i₀, rfl⟩
        · obtain ⟨P, c, hc, hPL, hPt, hPL'⟩ := exists_normRep_snoc2 hL1 hLt1 hLt1'
            (hKsn _ hLt1' (by simpa [snoc1] using hj)) (Or.inl one_ne_zero) (a := 1) (b := 0)
          have hP := hPin P c hc hPL (by simpa using hPt)
          rw [hτ_eq_supp hL1' hLt1' hE_eq' hH_eq',
            codewordSupport_prmMinWeightPoly F Fin.elim0 hL1' hLt1' (Or.inl rfl)] at hP
          exact hP.2.1 ((mem_projZeroFinset_iff_eval_normRep hLt1').mpr (by simpa using hPL'))
        · obtain ⟨P, c, hc, hPL, hPt, hPL'⟩ := exists_normRep_snoc2 hL1 hLt1 (hL1' i₀)
            (hKsn _ (hL1' i₀) (by simpa [snoc1] using hj)) (Or.inl one_ne_zero) (a := 1) (b := 1)
          have hP := hPin P c hc hPL (by simpa using hPt)
          rw [hτ_eq_supp hL1' hLt1' hE_eq' hH_eq',
            codewordSupport_prmMinWeightPoly F Fin.elim0 hL1' hLt1' (Or.inl rfl)] at hP
          have h1 : eval (normRep P) (L' i₀) = c := by simpa using hPL'
          exact hc (h1.symm.trans ((mem_projZeroFinset_iff_eval_normRep (hL1' i₀)).mp (hP.1 i₀)))
      have hE_eq_sub : p.1.1.submodule = p'.1.1.submodule := by
        ext v
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · let P := Projectivization.mk F v hv
          have hPv : ∀ W : Submodule F V, P.submodule ≤ W ↔ v ∈ W := fun W ↦ by
            rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
          have hP_iff : (P.submodule ≤ p.1.1.submodule ∧ ¬ P.submodule ≤ p.1.2.submodule) ↔
              (P.submodule ≤ p'.1.1.submodule ∧ ¬ P.submodule ≤ p'.1.2.submodule) := by
            have := Finset.ext_iff.mp hτ_eq P
            classical simpa [τ_fun] using this
          simp only [hPv, hH_eq_sub] at hP_iff
          by_cases hvH : v ∈ p'.1.2.submodule
          · exact ⟨fun _ ↦ p'.2 hvH, fun _ ↦ p.2 (hH_eq_sub ▸ hvH)⟩
          · exact ⟨fun hvE ↦ (hP_iff.mp ⟨hvE, hvH⟩).1, fun hvE' ↦ (hP_iff.mpr ⟨hvE', hvH⟩).1⟩
      exact Subtype.ext (Prod.ext (Grassmannian.ext hE_eq_sub) (Grassmannian.ext hH_eq_sub))
    have hτ_surj : Function.Surjective τ := by
      intro ⟨σ, hσ⟩
      obtain ⟨c, hc, rfl⟩ := mem_minWeightSupports_iff.mp hσ
      obtain ⟨Q, -, hQ_prm, rfl⟩ :=
        exists_isPrmMinWeightPoly_of_isMinWeightCodeword hd hd_le (by rw [hd_eq, add_zero])
          (by omega : 0 < q - 1) hc
      obtain ⟨L, Lt, hL1, hLt1, hsn, rfl⟩ := (isPrmMinWeightPoly_zero_iff F).mp hQ_prm
      have hL_lin := linearIndependent_init_of_snoc hsn
      let E_sub : Submodule F V := ⨅ i : Fin t, LinearMap.ker (linearPart (L i))
      have hE_fin : Module.finrank F E_sub = m + 1 - t := finrank_iInf_ker_linearPart hL1 hL_lin
      have hnot : ¬ (E_sub ≤ LinearMap.ker (linearPart Lt)) :=
        (linearIndependent_snoc_iff_not_le_ker hL1 hL_lin hLt1).mp hsn
      let H_sub : Submodule F V := E_sub ⊓ LinearMap.ker (linearPart Lt)
      have hH_fin : Module.finrank F H_sub = m - t := by
        rw [Grassmannian.finrank_inf_ker_of_not_le hnot, hE_fin]; omega
      let E_g : Grassmannian F (m + 1 - t) V :=
        ⟨E_sub, (Submodule.isGrassmannianSubspace_iff _ _).mpr ⟨inferInstance, hE_fin⟩⟩
      let H_g : Grassmannian F (m - t) V :=
        ⟨H_sub, (Submodule.isGrassmannianSubspace_iff _ _).mpr ⟨inferInstance, hH_fin⟩⟩
      have hH_le_E : H_g.submodule ≤ E_g.submodule := by
        rw [Grassmannian.submodule_def, Grassmannian.submodule_def]; exact inf_le_left
      let p : Flag := ⟨(E_g, H_g), hH_le_E⟩
      refine ⟨p, Subtype.ext ?_⟩
      dsimp only [τ]
      rw [hτ_eq_supp (p := p) hL1 hLt1 (Grassmannian.submodule_def E_g)
        (by rw [Grassmannian.submodule_def, Grassmannian.submodule_def])]
      simp [prmMinWeightPoly_def, q]
    have hcard_supp : #(minWeightSupports F d m) =
        qBinom q (m + 1) (m + 1 - t) * qBinom q (m + 1 - t) (m - t) := by
      have hnc : Nat.card Flag = #(minWeightSupports F d m) := by
        rw [Nat.card_congr (Equiv.ofBijective τ ⟨hτ_inj, hτ_surj⟩), Nat.card_eq_fintype_card,
          Fintype.card_coe]
      rw [← hnc, Grassmannian.natCard_flag_le, Module.finrank_fin_fun, Nat.card_eq_fintype_card]
    rw [card_minWeightCodewords_eq_sub_one_mul_card_minWeightSupports, hcard_supp]
    let k := m - t
    have hk1 : m + 1 - t = k + 1 := by omega
    have hk2 : m + 1 - k = t + 1 := by omega
    have hsymm : qBinom q (m + 1) (t + 1) = qBinom q (m + 1) k := by
      have h := (qBinom_symm q (by omega : t + 1 ≤ m + 1)).symm
      rwa [show m + 1 - (t + 1) = k by omega] at h
    calc (q - 1) * (qBinom q (m + 1) (m + 1 - t) * qBinom q (m + 1 - t) (m - t))
        = qBinom q (m + 1) (k + 1) * (qBinom q (k + 1) k * (q - 1)) := by rw [hk1]; ring
      _ = qBinom q (m + 1) (k + 1) * (q ^ (k + 1) - 1) := by rw [qBinom_succ_self_mul_sub_one]
      _ = qBinom q (m + 1) k * (q ^ (t + 1) - 1) := by rw [qBinom_mul_pow_sub_one, hk2]
      _ = qBinom q (m + 1) (t + 1) * (q ^ (t + 1) - 1) := by rw [hsymm]
      _ = (q ^ (m + 1) - 1) * qBinom q m t := qBinom_succ_succ_mul_sub_one q m t (by omega) htm

/-! ### 5. Configuration space `EnumTuple` ($\mathcal{J}$), cardinality, and `psiMap` ($\Psi$) -/

/-- The configuration space $\mathcal{J}$ of quadruples $(E, L_t, L_{t+1}, S)$ parametrizing
minimum-weight codeword supports when $0 < s < q - 1$ and $t < m$. -/
@[ext]
structure EnumTuple (F : Type*) [Field F] [Fintype F] (m t s : ℕ) where
  /-- The projective subspace $E \subseteq \mathbb{P}^m(F)$ of vector dimension $m + 1 - t$. -/
  E : Projectivization.Subspace F (Fin (m + 1) → F)
  hE : Module.finrank F E.submodule = m + 1 - t
  /-- Homogeneous linear form $L_t$ not vanishing identically on $E$. -/
  Lt : MvPolynomial (Fin (m + 1)) F
  hLt : Lt.IsHomogeneous 1
  /-- Homogeneous linear form $L_{t+1}$ not vanishing identically on $E \cap V(L_t)$. -/
  Lnext : MvPolynomial (Fin (m + 1)) F
  hLnext : Lnext.IsHomogeneous 1
  /-- Subset $S \subseteq F$ of size $s$. -/
  S : Finset F
  hS : S.card = s
  h_not_Lt : ¬ (E.submodule ≤ LinearMap.ker (ReedMuller.linearPart Lt))
  h_not_Lnext :
    ¬ (E.submodule ⊓ LinearMap.ker (ReedMuller.linearPart Lt) ≤
        LinearMap.ker (ReedMuller.linearPart Lnext))

private noncomputable def enumTupleEquiv (F : Type*) [Field F] [Fintype F] (m t s : ℕ) :
    EnumTuple F m t s ≃
      (Σ (E : {E : Projectivization.Subspace F (Fin (m + 1) → F) //
          Module.finrank F E.submodule = m + 1 - t}),
        {p : Module.Dual F (Fin (m + 1) → F) × Module.Dual F (Fin (m + 1) → F) //
          ¬ (E.1.submodule ≤ LinearMap.ker p.1) ∧
            ¬ (E.1.submodule ⊓ LinearMap.ker p.1 ≤ LinearMap.ker p.2)}) ×
        {S : Finset F // S.card = s} where
  toFun x :=
    (⟨⟨x.E, x.hE⟩, ⟨(linearPart x.Lt, linearPart x.Lnext), ⟨x.h_not_Lt, x.h_not_Lnext⟩⟩⟩,
      ⟨x.S, x.hS⟩)
  invFun p :=
    { E := p.1.1.1, hE := p.1.1.2
      Lt := affinePoly p.1.2.1.1 0, hLt := isHomogeneous_affinePoly_zero _
      Lnext := affinePoly p.1.2.1.2 0, hLnext := isHomogeneous_affinePoly_zero _
      S := p.2.1, hS := p.2.2
      h_not_Lt := by simpa using p.1.2.2.1
      h_not_Lnext := by simpa using p.1.2.2.2 }
  left_inv x :=
    EnumTuple.ext rfl (eq_affinePoly_zero_of_hom1 x.hLt).symm
      (eq_affinePoly_zero_of_hom1 x.hLnext).symm rfl
  right_inv p := by ext <;> simp

instance instFinite_enumTuple (F : Type*) [Field F] [Fintype F] (m t s : ℕ) :
    Finite (EnumTuple F m t s) := by
  have : Finite {E : Projectivization.Subspace F (Fin (m + 1) → F) //
      Module.finrank F E.submodule = m + 1 - t} :=
    Finite.of_equiv _ (Projectivization.Subspace.equivGrassmannian F (m + 1 - t)
      (Fin (m + 1) → F)).symm
  have : Finite (Module.Dual F (Fin (m + 1) → F)) := Module.finite_of_finite F
  exact Finite.of_equiv _ (enumTupleEquiv F m t s).symm

/-- Exact cardinality of `EnumTuple F m t s` for $t < m$:
$|\mathcal{J}| = \binom{m+1}{m+1-t}_q (q^{m+1} - q^t)(q^{m+1} - q^{t+1})\binom{q}{s}$. -/
theorem natCard_enumTuple (F : Type*) [Field F] [Fintype F] {m t s : ℕ} (htm : t < m) :
    Nat.card (EnumTuple F m t s) =
      qBinom (Fintype.card F) (m + 1) (m + 1 - t) *
        (Fintype.card F ^ (m + 1) - Fintype.card F ^ t) *
        (Fintype.card F ^ (m + 1) - Fintype.card F ^ (t + 1)) *
        (Fintype.card F).choose s := by
  classical
  let V := Fin (m + 1) → F
  let E_type := {E : Projectivization.Subspace F V // Module.finrank F E.submodule = m + 1 - t}
  let eE := Projectivization.Subspace.equivGrassmannian F (m + 1 - t) V
  have : Finite E_type := Finite.of_equiv _ eE.symm
  have : Finite (Module.Dual F V) := Module.finite_of_finite F
  let e_fib (E : E_type) :
      {p : Module.Dual F V × Module.Dual F V //
        ¬ (E.1.submodule ≤ LinearMap.ker p.1) ∧
          ¬ (E.1.submodule ⊓ LinearMap.ker p.1 ≤ LinearMap.ker p.2)} ≃
      {p : Module.Dual F V × Module.Dual F V //
        ¬ ((eE E).submodule ≤ LinearMap.ker p.1) ∧
          ¬ ((eE E).submodule ⊓ LinearMap.ker p.1 ≤ LinearMap.ker p.2)} :=
    Equiv.subtypeEquivRight fun _ ↦ by
      rw [Projectivization.Subspace.submodule_equivGrassmannian_apply]
  have hfib_card : ∀ E : E_type,
      Nat.card {p : Module.Dual F V × Module.Dual F V //
        ¬ (E.1.submodule ≤ LinearMap.ker p.1) ∧
          ¬ (E.1.submodule ⊓ LinearMap.ker p.1 ≤ LinearMap.ker p.2)} =
        (Fintype.card F ^ (m + 1) - Fintype.card F ^ t) *
          (Fintype.card F ^ (m + 1) - Fintype.card F ^ (t + 1)) := by
    intro E
    rw [Nat.card_congr (e_fib E), Grassmannian.natCard_dual_pair_not_ker_ge_submodule (eE E),
      Module.finrank_fin_fun, Nat.card_eq_fintype_card, show m + 1 - (m + 1 - t) = t by omega]
  have hset_card : Nat.card {S : Finset F // S.card = s} = (Fintype.card F).choose s := by
    rw [Nat.card_congr (⟨fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩,
          fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          {S : Finset F // S.card = s} ≃ ↥(Finset.powersetCard s (Finset.univ : Finset F))),
      Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  have hsig : Nat.card (Σ (E : E_type),
      {p : Module.Dual F V × Module.Dual F V //
        ¬ (E.1.submodule ≤ LinearMap.ker p.1) ∧
          ¬ (E.1.submodule ⊓ LinearMap.ker p.1 ≤ LinearMap.ker p.2)}) =
      qBinom (Fintype.card F) (m + 1) (m + 1 - t) *
        ((Fintype.card F ^ (m + 1) - Fintype.card F ^ t) *
          (Fintype.card F ^ (m + 1) - Fintype.card F ^ (t + 1))) := by
    let _ : Fintype E_type := Fintype.ofFinite E_type
    rw [Nat.card_sigma]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card]
    dsimp only [E_type]
    rw [Projectivization.Subspace.natCard_of_finrank_eq, Module.finrank_fin_fun,
      Nat.card_eq_fintype_card]
  rw [Nat.card_congr (enumTupleEquiv F m t s), Nat.card_prod, hsig, hset_card]
  ring

/-- The projective support map $\Psi : \mathcal{J} \to \mathcal{P}(\mathbb{P}^m(F))$ sending
$(E, L_t, L_{t+1}, S)$ to $(E \setminus V(L_t)) \cap \bigcup_{\mu \in \mathbb{F}_q \setminus S}
V(L_{t+1} - \mu L_t)$. -/
noncomputable def psiMap {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m t s : ℕ}
    (x : EnumTuple F m t s) : Finset (ℙ F (Fin (m + 1) → F)) := by
  classical
  exact Finset.univ.filter fun P ↦
    P ∈ x.E ∧ P ∉ projZeroFinset x.Lt ∧
      ∃ μ ∈ Finset.univ \ x.S, P ∈ projZeroFinset (x.Lnext - MvPolynomial.C μ * x.Lt)

/-- Unfolding equation for `psiMap`. -/
theorem psiMap_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m t s : ℕ}
    (x : EnumTuple F m t s) :
    psiMap x = by
      classical
      exact Finset.univ.filter fun P ↦
        P ∈ x.E ∧ P ∉ projZeroFinset x.Lt ∧
          ∃ μ ∈ Finset.univ \ x.S, P ∈ projZeroFinset (x.Lnext - MvPolynomial.C μ * x.Lt) :=
  by rfl

/-- Membership criterion for `psiMap`. -/
@[simp, grind =]
theorem mem_psiMap_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m t s : ℕ}
    {x : EnumTuple F m t s} {P : ℙ F (Fin (m + 1) → F)} :
    P ∈ psiMap x ↔
      P ∈ x.E ∧ P ∉ projZeroFinset x.Lt ∧
        ∃ μ ∉ x.S, P ∈ projZeroFinset (x.Lnext - MvPolynomial.C μ * x.Lt) := by
  classical simp [psiMap]

private lemma mem_psiMap_iff_eval {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m t s : ℕ}
    {x : EnumTuple F m t s} {P : ℙ F (Fin (m + 1) → F)} :
    P ∈ psiMap x ↔
      P ∈ x.E ∧ eval (normRep P) x.Lt ≠ 0 ∧
        ∃ μ ∉ x.S, eval (normRep P) x.Lnext = μ * eval (normRep P) x.Lt := by
  rw [mem_psiMap_iff, mem_projZeroFinset_iff_eval_normRep x.hLt]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun μ ↦
    and_congr_right fun _ ↦ ?_
  have hhom : (x.Lnext - MvPolynomial.C μ * x.Lt).IsHomogeneous 1 :=
    x.hLnext.sub (by simpa using x.hLt.C_mul μ)
  rw [mem_projZeroFinset_iff_eval_normRep hhom, map_sub, map_mul, eval_C, sub_eq_zero]

private lemma enumTuple_t_lt_m {F : Type*} [Field F] [Fintype F] {m t s : ℕ}
    (x : EnumTuple F m t s) : t < m := by
  have h1 := Grassmannian.finrank_inf_ker_of_not_le x.h_not_Lt
  have hnt : Nontrivial ↥(x.E.submodule ⊓ LinearMap.ker (linearPart x.Lt)) :=
    Submodule.nontrivial_iff_ne_bot.mpr fun hbot ↦ x.h_not_Lnext (hbot ▸ bot_le)
  have hpos : 0 < Module.finrank F ↥(x.E.submodule ⊓ LinearMap.ker (linearPart x.Lt)) :=
    Module.finrank_pos
  rw [h1, x.hE] at hpos
  omega

private lemma enumTuple_basis {F : Type*} [Field F] [Fintype F] {m t s : ℕ}
    (x : EnumTuple F m t s) :
    ∃ L : Fin t → MvP F (m + 1),
      (∀ i, (L i).IsHomogeneous 1) ∧ LinearIndependent F L ∧
      x.E.submodule = (⨅ i : Fin t, LinearMap.ker (linearPart (L i))) ∧
      LinearIndependent F (snoc1 (snoc1 L x.Lt) x.Lnext) := by
  have htm := enumTuple_t_lt_m x
  obtain ⟨L, hL1, hL_lin, hE_eq⟩ := exists_hom1_eq_iInf_ker x.hE (by omega)
  have hsn1 := (linearIndependent_snoc_iff_not_le_ker hL1 hL_lin x.hLt).mpr (hE_eq ▸ x.h_not_Lt)
  have hK1 := hom1_snoc hL1 x.hLt
  have hiInf : (⨅ k : Fin (t + 1), LinearMap.ker (linearPart (snoc1 L x.Lt k))) =
      x.E.submodule ⊓ LinearMap.ker (linearPart x.Lt) := by
    rw [iInf_ker_snoc, hE_eq]
  have hsn2 := (linearIndependent_snoc_iff_not_le_ker hK1 hsn1 x.hLnext).mpr
    (hiInf ▸ x.h_not_Lnext)
  exact ⟨L, hL1, hL_lin, hE_eq, hsn2⟩

private lemma psiMap_eq_codewordSupport_prmMinWeightPoly {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m t s : ℕ} {x : EnumTuple F m t s}
    {L : Fin t → MvP F (m + 1)} (hL1 : ∀ i, (L i).IsHomogeneous 1)
    (hE_eq : x.E.submodule = ⨅ i : Fin t, LinearMap.ker (linearPart (L i)))
    {ω : Fin s → F} (hω_range : ∀ a : F, a ∈ x.S ↔ ∃ j : Fin s, ω j = a) :
    psiMap x =
      codewordSupport (codeword F (prmMinWeightPoly F (Fintype.card F) L x.Lt x.Lnext ω)) := by
  classical
  ext P
  rw [mem_psiMap_iff_eval, codewordSupport_prmMinWeightPoly F ω hL1 x.hLt (Or.inr x.hLnext)]
  simp only [Projectivization.Subspace.mem_iff_submodule_le, hE_eq, le_iInf_iff,
    ← mem_projZeroFinset_iff_mem_ker (hL1 _), mem_projZeroFinset_iff_eval_normRep x.hLt]
  refine and_congr_right fun _ ↦ and_congr_right fun hLt_ne ↦ ?_
  have hhom : ∀ a : F, (x.Lnext - MvPolynomial.C a * x.Lt).IsHomogeneous 1 := fun a ↦
    x.hLnext.sub (by simpa using x.hLt.C_mul a)
  simp_rw [mem_projZeroFinset_iff_eval_normRep (hhom _), map_sub, map_mul, eval_C, sub_ne_zero]
  constructor
  · rintro ⟨μ, hμ, heq⟩ j hωj
    rw [heq] at hωj
    exact hμ ((mul_right_cancel₀ hLt_ne hωj) ▸ (hω_range (ω j)).mpr ⟨j, rfl⟩)
  · intro hall
    let μ := eval (normRep P) x.Lnext * (eval (normRep P) x.Lt)⁻¹
    refine ⟨μ, fun hμS ↦ ?_, by simp [μ, mul_assoc, inv_mul_cancel₀ hLt_ne]⟩
    obtain ⟨j, hj⟩ := (hω_range μ).mp hμS
    apply hall j
    rw [hj, mul_assoc, inv_mul_cancel₀ hLt_ne, mul_one]

/-- Every element of `EnumTuple F m t s` maps under `psiMap` into `minWeightSupports F d m`. -/
theorem psiMap_mem_minWeightSupports {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs0 : 0 < s) (hs : s < Fintype.card F - 1)
    (x : EnumTuple F m t s) :
    psiMap x ∈ minWeightSupports F d m := by
  classical
  obtain ⟨L, hL1, _, hE_eq, hsn2⟩ := enumTuple_basis x
  let eS : Fin s ≃ x.S := (Fintype.equivFinOfCardEq (by simp [x.hS])).symm
  let ω : Fin s → F := fun j ↦ (eS j).1
  have hω_inj : Function.Injective ω := Subtype.coe_injective.comp eS.injective
  have hω_range : ∀ a : F, a ∈ x.S ↔ ∃ j : Fin s, ω j = a := fun a ↦
    ⟨fun ha ↦ ⟨eS.symm ⟨a, ha⟩, by simp [ω]⟩, fun ⟨j, hj⟩ ↦ hj ▸ (eS j).2⟩
  have hQ : IsPrmMinWeightPoly F m t s (prmMinWeightPoly F (Fintype.card F) L x.Lt x.Lnext ω) :=
    (isPrmMinWeightPoly_pos_iff F hs0).mpr
      ⟨L, x.Lt, x.Lnext, ω, hL1, x.hLt, x.hLnext, hsn2, hω_inj, rfl⟩
  have hmw := (isMinWeightCodeword_of_isPrmMinWeightPoly hd hd_le hd_eq hs hQ).2
  exact mem_minWeightSupports_iff.mpr
    ⟨_, hmw, (psiMap_eq_codewordSupport_prmMinWeightPoly hL1 hE_eq hω_range).symm⟩

/-- `psiMap` surjects onto `minWeightSupports F d m` when `0 < s < q - 1` and `t < m`. -/
theorem psiMap_surjective {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d t s : ℕ}
    (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs0 : 0 < s) (hs : s < Fintype.card F - 1) :
    ∀ σ ∈ minWeightSupports F d m, ∃ x : EnumTuple F m t s, psiMap x = σ := by
  classical
  intro σ hσ
  obtain ⟨c, hc, rfl⟩ := mem_minWeightSupports_iff.mp hσ
  obtain ⟨Q, -, hQ_prm, rfl⟩ :=
    exists_isPrmMinWeightPoly_of_isMinWeightCodeword hd hd_le hd_eq hs hc
  obtain ⟨L, Lt, Lnext, ω, hL1, hLt1, hLn1, hsn2, hω_inj, rfl⟩ :=
    (isPrmMinWeightPoly_pos_iff F hs0).mp hQ_prm
  have hsn1 := linearIndependent_init_of_snoc hsn2
  have hL_lin := linearIndependent_init_of_snoc hsn1
  let E_sub : Submodule F (Fin (m + 1) → F) := ⨅ i : Fin t, LinearMap.ker (linearPart (L i))
  have hE_fin : Module.finrank F E_sub = m + 1 - t := finrank_iInf_ker_linearPart hL1 hL_lin
  have hnot1 : ¬ (E_sub ≤ LinearMap.ker (linearPart Lt)) :=
    (linearIndependent_snoc_iff_not_le_ker hL1 hL_lin hLt1).mp hsn1
  have hnot2 : ¬ (E_sub ⊓ LinearMap.ker (linearPart Lt) ≤ LinearMap.ker (linearPart Lnext)) :=
    (iInf_ker_snoc L Lt) ▸
      (linearIndependent_snoc_iff_not_le_ker (hom1_snoc hL1 hLt1) hsn1 hLn1).mp hsn2
  let E := E_sub.projectivization
  have hE_sub : E.submodule = E_sub := by simp [E]
  let x : EnumTuple F m t s :=
    { E := E, hE := hE_sub ▸ hE_fin, Lt := Lt, hLt := hLt1, Lnext := Lnext, hLnext := hLn1
      S := Finset.univ.image ω
      hS := by rw [Finset.card_image_of_injective _ hω_inj, Finset.card_univ, Fintype.card_fin]
      h_not_Lt := hE_sub ▸ hnot1, h_not_Lnext := hE_sub ▸ hnot2 }
  refine ⟨x, psiMap_eq_codewordSupport_prmMinWeightPoly hL1 hE_sub fun a ↦ ?_⟩
  simp [x, eq_comm]

/-! ### 6. Fibers of `Ψ` (Lemmas 5.4–5.7) -/

private lemma exists_mem_psiMap_of_enumTuple {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m t s : ℕ} {x : EnumTuple F m t s} {L : Fin t → MvP F (m + 1)}
    (hL1 : ∀ i, (L i).IsHomogeneous 1)
    (hEx : x.E.submodule = ⨅ i : Fin t, LinearMap.ker (linearPart (L i)))
    (hsn : LinearIndependent F (snoc1 (snoc1 L x.Lt) x.Lnext)) {μ : F} (hμ : μ ∉ x.S) :
    ∃ (P : ℙ F (Fin (m + 1) → F)) (d : F),
      d ≠ 0 ∧ P ∈ psiMap x ∧ (∀ i : Fin t, eval (normRep P) (L i) = 0) ∧
        eval (normRep P) x.Lt = d ∧ eval (normRep P) x.Lnext = d * μ := by
  obtain ⟨P, d, hd, hPL, hPt, hPnext⟩ :=
    exists_normRep_snoc2 hL1 x.hLt x.hLnext hsn (Or.inl one_ne_zero) (a := 1) (b := μ)
  rw [mul_one] at hPt
  have hPx : P ∈ psiMap x := mem_psiMap_iff_eval.mpr
    ⟨(mem_E_iff_forall_eval hL1 hEx).mpr hPL, by rwa [hPt], μ, hμ, by rw [hPt, hPnext, mul_comm]⟩
  exact ⟨P, d, hd, hPx, hPL, hPt, hPnext⟩

private lemma exists_mem_psiMap_of_linearIndependent_snoc {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m t s : ℕ} {x : EnumTuple F m t s} {L : Fin t → MvP F (m + 1)}
    (hL1 : ∀ i, (L i).IsHomogeneous 1)
    (hEx : x.E.submodule = ⨅ i : Fin t, LinearMap.ker (linearPart (L i)))
    {M : MvP F (m + 1)} (hM1 : M.IsHomogeneous 1)
    (hlin : LinearIndependent F (snoc1 (snoc1 (snoc1 L x.Lt) x.Lnext) M))
    {μ : F} (hμ : μ ∉ x.S) (ν : F) :
    ∃ (P : ℙ F (Fin (m + 1) → F)) (d : F),
      d ≠ 0 ∧ P ∈ psiMap x ∧ eval (normRep P) x.Lt = d ∧ eval (normRep P) M = d * ν := by
  have hK1 := hom1_snoc (hom1_snoc (hom1_snoc hL1 x.hLt) x.hLnext) hM1
  let target : Fin (t + 3) → F := Fin.snoc (Fin.snoc (Fin.snoc (fun _ ↦ 0) 1) μ) ν
  have htar : target ≠ 0 := fun h0 ↦ one_ne_zero (α := F) <| by
    have := congr_fun h0 (Fin.last t).castSucc.castSucc; simp [target] at this
  obtain ⟨P, d, hd, hP⟩ := exists_normRep_eval_eq_smul_of_linearIndependent hK1 hlin htar
  have hPL : ∀ i : Fin t, eval (normRep P) (L i) = 0 := fun i ↦ by
    simpa [target] using hP i.castSucc.castSucc.castSucc
  have hPt : eval (normRep P) x.Lt = d := by
    simpa [target] using hP (Fin.last t).castSucc.castSucc
  have hPnext : eval (normRep P) x.Lnext = d * μ := by
    simpa [target] using hP (Fin.last (t + 1)).castSucc
  have hPM : eval (normRep P) M = d * ν := by simpa [target] using hP (Fin.last (t + 2))
  have hPx : P ∈ psiMap x := mem_psiMap_iff_eval.mpr
    ⟨(mem_E_iff_forall_eval hL1 hEx).mpr hPL, by rwa [hPt], μ, hμ, by rw [hPt, hPnext, mul_comm]⟩
  exact ⟨P, d, hd, hPx, hPt, hPM⟩

private lemma exists_notMem_set {F : Type*} [Fintype F] {S : Finset F}
    (hS : S.card < Fintype.card F) : ∃ μ : F, μ ∉ S := by
  classical
  obtain ⟨μ, hμ⟩ := Finset.card_pos.mp
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
      0 < #(Finset.univ \ S))
  exact ⟨μ, (Finset.mem_sdiff.mp hμ).2⟩

/-- **Lemma 5.4 (`lem:PsiLem1`)**: if two configurations in $\mathcal{J}$ have the same image
under $\Psi$ (when $s < q - 1$), then their first components $E$ and $E'$ coincide. -/
theorem psi_fst_eq_of_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m t s : ℕ}
    (hs : s < Fintype.card F - 1) {x y : EnumTuple F m t s} (hxy : psiMap x = psiMap y) :
    x.E = y.E := by
  classical
  by_contra hne
  have hE_ne : x.E.submodule ≠ y.E.submodule := fun h ↦
    hne (Projectivization.Subspace.submodule.injective h)
  have hnot_le : ¬ x.E.submodule ≤ y.E.submodule := fun hle ↦
    hE_ne (Submodule.eq_of_le_of_finrank_eq hle (x.hE.trans y.hE.symm))
  obtain ⟨L, hL1, _, hEx, hsn_x⟩ := enumTuple_basis x
  obtain ⟨L', hL1', _, hEy, _⟩ := enumTuple_basis y
  rw [hEy] at hnot_le
  have hex : ∃ i₀ : Fin t, ¬ x.E.submodule ≤ LinearMap.ker (linearPart (L' i₀)) := by
    by_contra hall; push Not at hall; exact hnot_le (le_iInf hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let K := snoc1 (snoc1 L x.Lt) x.Lnext
  by_cases hlin : LinearIndependent F (snoc1 K (L' i₀))
  · obtain ⟨μ, hμ⟩ := exists_notMem_set (by rw [x.hS]; omega : x.S.card < Fintype.card F)
    obtain ⟨P, d, hd, hPx, -, hPM⟩ :=
      exists_mem_psiMap_of_linearIndependent_snoc hL1 hEx (hL1' i₀) hlin hμ 1
    rw [hxy, mem_psiMap_iff_eval] at hPx
    have hPi₀ := (mem_E_iff_forall_eval hL1' hEy).mp hPx.1 i₀
    exact hd (by simpa [hPi₀] using hPM.symm)
  · obtain ⟨c, hc_eq⟩ := eq_sum_of_not_linearIndependent_snoc hsn_x hlin
    let ct := c (Fin.last t).castSucc
    let cnext := c (Fin.last (t + 1))
    have hct_ne : ct ≠ 0 ∨ cnext ≠ 0 := by
      by_contra h0; push Not at h0; apply hi₀
      have hL'eq : L' i₀ = ∑ i : Fin t, c i.castSucc.castSucc • L i := by
        rw [hc_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp [ct, cnext, h0.1, h0.2]
      intro v hv
      rw [LinearMap.mem_ker, hL'eq, linearPart_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hvi := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hEx ▸ hv) i)
      simp [hvi]
    have hcard_diff : 2 ≤ #(Finset.univ \ x.S) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, x.hS]; omega
    obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hμ_ne⟩ :=
      Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hcard_diff)
    have hrel : ∀ μ ∉ x.S, ct + cnext * μ = 0 := by
      intro μ hμS
      obtain ⟨P, d, hd, hPx, hPL, hPt, hPnext⟩ := exists_mem_psiMap_of_enumTuple hL1 hEx hsn_x hμS
      rw [hxy, mem_psiMap_iff_eval] at hPx
      have hPi₀ := (mem_E_iff_forall_eval hL1' hEy).mp hPx.1 i₀
      rw [hc_eq, map_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hPi₀
      simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_eq_C_mul, map_mul, eval_C, hPL, mul_zero,
        sum_const_zero, zero_add, hPt, hPnext] at hPi₀
      exact (mul_eq_zero.mp
        (by linear_combination hPi₀ : (ct + cnext * μ) * d = 0)).resolve_right hd
    have h1 := hrel μ₁ (Finset.mem_sdiff.mp hμ₁).2
    have h2 := hrel μ₂ (Finset.mem_sdiff.mp hμ₂).2
    have hcnext0 : cnext = 0 := (mul_eq_zero.mp (by linear_combination h1 - h2 :
      cnext * (μ₁ - μ₂) = 0)).resolve_right (sub_ne_zero.mpr hμ_ne)
    have hct0 : ct = 0 := by rw [hcnext0, zero_mul, add_zero] at h1; exact h1
    exact hct_ne.elim (fun h ↦ h hct0) (fun h ↦ h hcnext0)

/-- **Lemma 5.5 (`lem:PsiLem2`)**: if two configurations in $\mathcal{J}$ have identical
`(E, Lt, Lnext)` and the same image under $\Psi$, then `S = S'`. -/
theorem psi_set_eq_of_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m t s : ℕ}
    {x y : EnumTuple F m t s} (hE : x.E = y.E) (hLt : x.Lt = y.Lt) (hLn : x.Lnext = y.Lnext)
    (hxy : psiMap x = psiMap y) : x.S = y.S := by
  by_contra hne
  have hnot_sub : ¬ x.S ⊆ y.S := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [x.hS, y.hS]))
  obtain ⟨ω, hωx, hωy⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨L, hL1, _, hEx, hsn_x⟩ := enumTuple_basis x
  obtain ⟨P, c, hc, hPL, hPt, hPnext⟩ :=
    exists_normRep_snoc2 hL1 x.hLt x.hLnext hsn_x (Or.inl one_ne_zero) (a := 1) (b := ω)
  rw [mul_one] at hPt
  have hPE : P ∈ x.E := (mem_E_iff_forall_eval hL1 hEx).mpr hPL
  have hPy : P ∈ psiMap y := mem_psiMap_iff_eval.mpr
    ⟨hE ▸ hPE, by rwa [← hLt, hPt], ω, hωy, by rw [← hLn, ← hLt, hPt, hPnext, mul_comm]⟩
  rw [← hxy, mem_psiMap_iff_eval] at hPy
  obtain ⟨_, _, μ, hμx, heq⟩ := hPy
  rw [hPt, hPnext] at heq
  exact hμx ((mul_right_cancel₀ hc ((mul_comm c ω).symm.trans heq)) ▸ hωx)

private lemma mkPoly_hom1 {F : Type*} [CommRing F] {m t : ℕ} {L : Fin t → MvP F (m + 1)}
    (hL1 : ∀ i, (L i).IsHomogeneous 1) {Lt Lnext : MvP F (m + 1)}
    (hLt : Lt.IsHomogeneous 1) (hLn : Lnext.IsHomogeneous 1)
    (b : Fin t → F) (bt bt1 : F) : (mkPoly L Lt Lnext b bt bt1).IsHomogeneous 1 :=
  ((IsHomogeneous.sum Finset.univ _ 1 fun i _ ↦ by
    rw [smul_eq_C_mul]; simpa using (hL1 i).C_mul (b i)).add
    (by rw [smul_eq_C_mul]; simpa using hLt.C_mul bt)).add
    (by rw [smul_eq_C_mul]; simpa using hLn.C_mul bt1)

private lemma mkPoly_inj {F : Type*} [Field F] {m t : ℕ} {L : Fin t → MvP F (m + 1)}
    {Lt Lnext : MvP F (m + 1)} (hsn : LinearIndependent F (snoc1 (snoc1 L Lt) Lnext))
    {b₁ b₂ : Fin t → F} {bt₁ bt₂ bt1₁ bt1₂ : F}
    (heq : mkPoly L Lt Lnext b₁ bt₁ bt1₁ = mkPoly L Lt Lnext b₂ bt₂ bt1₂) :
    b₁ = b₂ ∧ bt₁ = bt₂ ∧ bt1₁ = bt1₂ := by
  let α : Fin (t + 2) → F :=
    Fin.snoc (Fin.snoc (fun i ↦ b₁ i - b₂ i) (bt₁ - bt₂)) (bt1₁ - bt1₂)
  have hsum : ∑ k : Fin (t + 2), α k • snoc1 (snoc1 L Lt) Lnext k = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [α, Fin.snoc_castSucc, Fin.snoc_last, sub_smul, Finset.sum_sub_distrib]
    have h0 := sub_eq_zero.mpr heq; dsimp only [mkPoly] at h0; rw [← h0]; abel
  have hα := Fintype.linearIndependent_iff.mp hsn α hsum
  exact ⟨funext fun i ↦ sub_eq_zero.mp (by simpa [α] using hα i.castSucc.castSucc),
    sub_eq_zero.mp (by simpa [α] using hα (Fin.last t).castSucc),
    sub_eq_zero.mp (by simpa [α] using hα (Fin.last (t + 1)))⟩

private lemma natCard_ne_zero (F : Type*) [Field F] [Fintype F] :
    Nat.card {c : F // c ≠ 0} = Fintype.card F - 1 := by
  classical
  rw [Nat.card_congr (⟨fun c ↦ ⟨c.1, Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩⟩,
        fun c ↦ ⟨c.1, (Finset.mem_erase.mp c.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        {c : F // c ≠ 0} ≃ ↥(Finset.univ.erase (0 : F))),
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

/-- **Lemma 5.6 (`lem:PsiLem3`)**: fixing `(x.E, x.Lt)` for `x : EnumTuple F m t s` (with
`0 < s < q`), there are exactly `q ^ (t + 1) * (q - 1)` configurations `y` satisfying `y.E = x.E`,
`y.Lt = x.Lt`, and `psiMap y = psiMap x`. -/
theorem natCard_psiMap_fiber_Lnext {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m t s : ℕ}
    (hs0 : 0 < s) (hs : s < Fintype.card F) (x : EnumTuple F m t s) :
    Nat.card {y : EnumTuple F m t s // y.E = x.E ∧ y.Lt = x.Lt ∧ psiMap y = psiMap x} =
      Fintype.card F ^ (t + 1) * (Fintype.card F - 1) := by
  classical
  obtain ⟨L, hL1, _, hEx, hsn_x⟩ := enumTuple_basis x
  let K := snoc1 (snoc1 L x.Lt) x.Lnext
  let Params := (Fin t → F) × F × {c : F // c ≠ 0}
  let f : Params → {y : EnumTuple F m t s // y.E = x.E ∧ y.Lt = x.Lt ∧ psiMap y = psiMap x} :=
    fun ⟨c, ct, ⟨ct1, hct1⟩⟩ ↦
      let Ln' := mkPoly L x.Lt x.Lnext c ct ct1
      have hLn'1 := mkPoly_hom1 hL1 x.hLt x.hLnext c ct ct1
      let S' : Finset F := x.S.image fun ω ↦ ct1 * ω + ct
      have hS'_card : S'.card = s := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦
          mul_left_cancel₀ hct1 (add_right_cancel hab)), x.hS]
      have hnot_Ln' : ¬ (x.E.submodule ⊓ LinearMap.ker (linearPart x.Lt) ≤
          LinearMap.ker (linearPart Ln')) := by
        obtain ⟨w, hw, hwLn⟩ := IsConcreteLE.not_le_iff_exists.mp x.h_not_Lnext
        rw [LinearMap.mem_ker] at hwLn
        intro hle
        have h0 := LinearMap.mem_ker.mp (hle hw)
        rw [linearPart_mkPoly_of_mem c ct ct1 (hEx ▸ (Submodule.mem_inf.mp hw).1),
          LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).2, mul_zero, zero_add] at h0
        exact (mul_ne_zero hct1 hwLn) h0
      have hpsi : psiMap
          { E := x.E, hE := x.hE, Lt := x.Lt, hLt := x.hLt, Lnext := Ln', hLnext := hLn'1,
            S := S', hS := hS'_card, h_not_Lt := x.h_not_Lt, h_not_Lnext := hnot_Ln' } =
          psiMap x := by
        ext P
        rw [mem_psiMap_iff_eval, mem_psiMap_iff_eval]
        refine and_congr_right fun hPE ↦ and_congr_right fun _ ↦ ?_
        have hPLn' := eval_mkPoly_of_mem hL1 hEx x.Lt x.Lnext c ct ct1 hPE
        constructor
        · rintro ⟨μ', hμ', heq⟩
          refine ⟨ct1⁻¹ * (μ' - ct), fun hmem ↦ hμ' ?_, ?_⟩
          · refine Finset.mem_image.mpr ⟨ct1⁻¹ * (μ' - ct), hmem, ?_⟩
            rw [← mul_assoc, mul_inv_cancel₀ hct1, one_mul, sub_add_cancel]
          · rw [hPLn'] at heq
            have h1 : ct1 * eval (normRep P) x.Lnext = (μ' - ct) * eval (normRep P) x.Lt := by
              linear_combination heq
            rw [← one_mul (eval (normRep P) x.Lnext), ← inv_mul_cancel₀ hct1, mul_assoc, h1,
              ← mul_assoc]
        · rintro ⟨μ, hμ, heq⟩
          refine ⟨ct1 * μ + ct, fun hmem ↦ hμ ?_, ?_⟩
          · obtain ⟨ω, _, hω_eq⟩ := Finset.mem_image.mp hmem
            rwa [← mul_left_cancel₀ hct1 (add_right_cancel hω_eq)]
          · rw [hPLn', heq]; ring
      ⟨{ E := x.E, hE := x.hE, Lt := x.Lt, hLt := x.hLt, Lnext := Ln', hLnext := hLn'1,
         S := S', hS := hS'_card, h_not_Lt := x.h_not_Lt, h_not_Lnext := hnot_Ln' },
        rfl, rfl, hpsi⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨c₁, ct₁, ⟨ct1₁, h1⟩⟩ ⟨c₂, ct₂, ⟨ct1₂, h2⟩⟩ heq
    obtain ⟨hc, hct, hct1⟩ := mkPoly_inj hsn_x (congrArg (fun z ↦ z.1.Lnext) heq)
    subst hc; subst hct; subst hct1; rfl
  have hf_surj : Function.Surjective f := by
    intro ⟨y, hyE, hyLt, hypsi⟩
    have hnot_lin : ¬ LinearIndependent F (snoc1 K y.Lnext) := by
      intro hlin
      obtain ⟨μ, hμ⟩ := exists_notMem_set (by rw [x.hS]; exact hs : x.S.card < Fintype.card F)
      obtain ⟨ω, hω⟩ := Finset.card_pos.mp (y.hS.symm ▸ hs0)
      obtain ⟨P, d, hd, hPx, hPt, hPM⟩ :=
        exists_mem_psiMap_of_linearIndependent_snoc hL1 hEx y.hLnext hlin hμ ω
      rw [← hypsi, mem_psiMap_iff_eval] at hPx
      obtain ⟨_, _, μ', hμ', heq⟩ := hPx
      rw [hyLt, hPt] at heq
      exact hμ' ((mul_right_cancel₀ hd ((mul_comm d ω).symm.trans (hPM.symm.trans heq))) ▸ hω)
    obtain ⟨c, hc_eq⟩ := eq_sum_of_not_linearIndependent_snoc hsn_x hnot_lin
    let b : Fin t → F := fun i ↦ c i.castSucc.castSucc
    let bt : F := c (Fin.last t).castSucc
    let bt1 : F := c (Fin.last (t + 1))
    have hLn_eq : y.Lnext = mkPoly L x.Lt x.Lnext b bt bt1 := by
      rw [hc_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [b, bt, bt1]
    have hbt1_ne : bt1 ≠ 0 := by
      intro h0; apply y.h_not_Lnext; rw [hyE, hyLt]; intro w hw
      rw [LinearMap.mem_ker, hLn_eq, linearPart_mkPoly_of_mem b bt bt1
          (hEx ▸ (Submodule.mem_inf.mp hw).1),
        LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).2, h0, mul_zero, zero_mul, add_zero]
    let z := f (b, bt, ⟨bt1, hbt1_ne⟩)
    have hzS : z.1.S = y.S :=
      psi_set_eq_of_eq (z.2.1.trans hyE.symm) (z.2.2.1.trans hyLt.symm) hLn_eq.symm
        (z.2.2.2.trans hypsi.symm)
    refine ⟨(b, bt, ⟨bt1, hbt1_ne⟩), Subtype.ext ?_⟩
    exact EnumTuple.ext (z.2.1.trans hyE.symm) (z.2.2.1.trans hyLt.symm) hLn_eq.symm hzS
  have hcardP : Nat.card Params = Fintype.card F ^ (t + 1) * (Fintype.card F - 1) := by
    rw [Nat.card_prod, Nat.card_prod, natCard_ne_zero F, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card (α := Fin t), Fintype.card_fin, pow_succ]
    ring
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm.trans hcardP

private lemma validLt_case1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m t s : ℕ}
    {x : EnumTuple F m t s} {L : Fin t → MvP F (m + 1)} (hL1 : ∀ i, (L i).IsHomogeneous 1)
    (hEx : x.E.submodule = ⨅ i : Fin t, LinearMap.ker (linearPart (L i)))
    (b : Fin t → F) {bt : F} (hbt : bt ≠ 0) :
    ∃ y : EnumTuple F m t s,
      y.E = x.E ∧ y.Lt = mkPoly L x.Lt x.Lnext b bt 0 ∧ psiMap y = psiMap x := by
  classical
  let Lt' := mkPoly L x.Lt x.Lnext b bt 0
  have hLt'1 := mkPoly_hom1 hL1 x.hLt x.hLnext b bt 0
  have hnot1 : ¬ (x.E.submodule ≤ LinearMap.ker (linearPart Lt')) := by
    obtain ⟨w, hwE, hwLt⟩ := IsConcreteLE.not_le_iff_exists.mp x.h_not_Lt
    intro hle
    have h0 := LinearMap.mem_ker.mp (hle hwE)
    rw [linearPart_mkPoly_of_mem b bt 0 (hEx ▸ hwE), zero_mul, add_zero] at h0
    exact (mul_ne_zero hbt (LinearMap.mem_ker.not.mp hwLt)) h0
  have hnot2 : ¬ (x.E.submodule ⊓ LinearMap.ker (linearPart Lt') ≤
      LinearMap.ker (linearPart x.Lnext)) := by
    have hinf : x.E.submodule ⊓ LinearMap.ker (linearPart Lt') =
        x.E.submodule ⊓ LinearMap.ker (linearPart x.Lt) := by
      ext w; simp only [Submodule.mem_inf, LinearMap.mem_ker]; refine and_congr_right fun hwE ↦ ?_
      rw [linearPart_mkPoly_of_mem b bt 0 (hEx ▸ hwE), zero_mul, add_zero, mul_eq_zero,
        or_iff_right hbt]
    rw [hinf]; exact x.h_not_Lnext
  let S_star : Finset F := x.S.image (fun ω ↦ bt⁻¹ * ω)
  have hS_card : S_star.card = s := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦
      mul_left_cancel₀ (inv_ne_zero hbt) hab), x.hS]
  let y_star : EnumTuple F m t s :=
    { E := x.E, hE := x.hE, Lt := Lt', hLt := hLt'1, Lnext := x.Lnext, hLnext := x.hLnext,
      S := S_star, hS := hS_card, h_not_Lt := hnot1, h_not_Lnext := hnot2 }
  refine ⟨y_star, rfl, rfl, ?_⟩
  ext P
  rw [mem_psiMap_iff_eval, mem_psiMap_iff_eval]
  refine and_congr_right fun hPE ↦ ?_
  have hPLt' : eval (normRep P) Lt' = bt * eval (normRep P) x.Lt := by
    rw [eval_mkPoly_of_mem hL1 hEx x.Lt x.Lnext b bt 0 hPE, zero_mul, add_zero]
  rw [show y_star.Lt = Lt' from rfl, show y_star.Lnext = x.Lnext from rfl,
    show y_star.S = S_star from rfl, hPLt', mul_ne_zero_iff, and_iff_right hbt]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨lam, hlam, heq⟩
    refine ⟨lam * bt, fun hmem ↦ hlam ?_, by rw [heq, mul_assoc]⟩
    refine Finset.mem_image.mpr ⟨lam * bt, hmem, ?_⟩
    rw [mul_left_comm, inv_mul_cancel₀ hbt, mul_one]
  · rintro ⟨μ, hμ, heq⟩
    refine ⟨bt⁻¹ * μ, fun hmem ↦ hμ ?_, ?_⟩
    · obtain ⟨ω, _, hω_eq⟩ := Finset.mem_image.mp hmem
      rwa [← mul_left_cancel₀ (inv_ne_zero hbt) hω_eq]
    · rw [heq]; field_simp [hbt]

private lemma validLt_case2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m t s : ℕ}
    {x : EnumTuple F m t s} {L : Fin t → MvP F (m + 1)} (hL1 : ∀ i, (L i).IsHomogeneous 1)
    (hEx : x.E.submodule = ⨅ i : Fin t, LinearMap.ker (linearPart (L i)))
    (hsn_x : LinearIndependent F (snoc1 (snoc1 L x.Lt) x.Lnext))
    (b : Fin t → F) {bt1 ω₀ : F} (hbt1 : bt1 ≠ 0) (hω₀ : ω₀ ∈ x.S) :
    ∃ y : EnumTuple F m t s,
      y.E = x.E ∧ y.Lt = mkPoly L x.Lt x.Lnext b (-(ω₀ * bt1)) bt1 ∧ psiMap y = psiMap x := by
  classical
  let bt := -(ω₀ * bt1)
  let Lt' := mkPoly L x.Lt x.Lnext b bt bt1
  have hLt'1 := mkPoly_hom1 hL1 x.hLt x.hLnext b bt bt1
  have hnot1 : ¬ (x.E.submodule ≤ LinearMap.ker (linearPart Lt')) := by
    obtain ⟨P, d, hd, hPL, hPt, hPn⟩ :=
      exists_normRep_snoc2 hL1 x.hLt x.hLnext hsn_x (Or.inr one_ne_zero) (a := 0) (b := 1)
    have hPE : P ∈ x.E := (mem_E_iff_forall_eval hL1 hEx).mpr hPL
    intro hle
    have hw : normRep P ∈ LinearMap.ker (linearPart Lt') :=
      hle (Projectivization.Subspace.mem_iff_submodule_le.mp hPE <|
        by rw [submodule_eq_span_normRep]; exact Submodule.subset_span (Set.mem_singleton _))
    have h0 : eval (normRep P) Lt' = 0 := by
      rw [eval_eq_linearPart_of_hom1 hLt'1]; exact LinearMap.mem_ker.mp hw
    rw [eval_mkPoly_of_mem hL1 hEx x.Lt x.Lnext b bt bt1 hPE, hPt, hPn, mul_zero,
      mul_zero, zero_add, mul_one] at h0
    exact (mul_ne_zero hbt1 hd) h0
  have hnot2 : ¬ (x.E.submodule ⊓ LinearMap.ker (linearPart Lt') ≤
      LinearMap.ker (linearPart x.Lt)) := by
    obtain ⟨P, d, hd, hPL, hPt, hPn⟩ :=
      exists_normRep_snoc2 hL1 x.hLt x.hLnext hsn_x (Or.inl one_ne_zero) (a := 1) (b := ω₀)
    have hPE : P ∈ x.E := (mem_E_iff_forall_eval hL1 hEx).mpr hPL
    have hwE : normRep P ∈ x.E.submodule :=
      Projectivization.Subspace.mem_iff_submodule_le.mp hPE <| by
        rw [submodule_eq_span_normRep]; exact Submodule.subset_span (Set.mem_singleton _)
    have hwLt' : normRep P ∈ LinearMap.ker (linearPart Lt') := by
      rw [LinearMap.mem_ker, ← eval_eq_linearPart_of_hom1 hLt'1,
        eval_mkPoly_of_mem hL1 hEx x.Lt x.Lnext b bt bt1 hPE, hPt, hPn]
      simp [bt]; ring
    intro hle
    have h0 := LinearMap.mem_ker.mp (hle (Submodule.mem_inf.mpr ⟨hwE, hwLt'⟩))
    rw [← eval_eq_linearPart_of_hom1 x.hLt, hPt, mul_one] at h0
    exact hd h0
  have hden_ne : ∀ μ ∉ x.S, bt + μ * bt1 ≠ 0 := fun μ hμ h0 ↦ by
    have hmu : (μ - ω₀) * bt1 = 0 := by linear_combination h0
    exact hμ ((sub_eq_zero.mp ((mul_eq_zero.mp hmu).resolve_right hbt1)) ▸ hω₀)
  let invMap : F → F := fun μ ↦ (bt + μ * bt1)⁻¹
  have hinv_inj : Set.InjOn invMap ↑(Finset.univ \ x.S) := fun μ₁ _ μ₂ _ heq ↦
    mul_right_cancel₀ hbt1 (add_left_cancel (inv_injective heq))
  let S_star : Finset F := Finset.univ \ (Finset.univ \ x.S).image invMap
  have hS_card : S_star.card = s := by
    have himg : ((Finset.univ \ x.S).image invMap).card = Fintype.card F - s := by
      rw [Finset.card_image_of_injOn hinv_inj, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, x.hS]
    have hle : s ≤ Fintype.card F := by rw [← x.hS]; exact Finset.card_le_univ _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, himg]; omega
  let y_star : EnumTuple F m t s :=
    { E := x.E, hE := x.hE, Lt := Lt', hLt := hLt'1, Lnext := x.Lt, hLnext := x.hLt,
      S := S_star, hS := hS_card, h_not_Lt := hnot1, h_not_Lnext := hnot2 }
  refine ⟨y_star, rfl, rfl, ?_⟩
  ext P
  rw [mem_psiMap_iff_eval, mem_psiMap_iff_eval]
  refine and_congr_right fun hPE ↦ ?_
  have hPLt' := eval_mkPoly_of_mem hL1 hEx x.Lt x.Lnext b bt bt1 hPE
  rw [show y_star.Lt = Lt' from rfl, show y_star.Lnext = x.Lt from rfl,
    show y_star.S = S_star from rfl]
  constructor
  · rintro ⟨hLt'_ne, μ_star, hμ_star, heq⟩
    have hmem : μ_star ∈ (Finset.univ \ x.S).image invMap := by
      by_contra hnot; exact hμ_star (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hmem
    have hμS : μ ∉ x.S := (Finset.mem_sdiff.mp hμ).2
    have hden : bt + μ * bt1 ≠ 0 := hden_ne μ hμS
    rw [hPLt'] at heq
    have hmul : (bt + μ * bt1) * eval (normRep P) x.Lt =
        bt * eval (normRep P) x.Lt + bt1 * eval (normRep P) x.Lnext := by
      conv_lhs => rw [heq]
      dsimp only [invMap]
      rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]
    have hdiff : bt1 * (μ * eval (normRep P) x.Lt - eval (normRep P) x.Lnext) = 0 := by
      linear_combination hmul
    have hnext_eq : eval (normRep P) x.Lnext = μ * eval (normRep P) x.Lt :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hbt1)).symm
    have ht_ne : eval (normRep P) x.Lt ≠ 0 := fun h0 ↦ hLt'_ne <| by
      rw [hPLt', hnext_eq, h0]; ring
    exact ⟨ht_ne, μ, hμS, hnext_eq⟩
  · rintro ⟨ht_ne, μ, hμS, heq⟩
    have hden : bt + μ * bt1 ≠ 0 := hden_ne μ hμS
    have hPLt'_eq : eval (normRep P) Lt' = (bt + μ * bt1) * eval (normRep P) x.Lt := by
      rw [hPLt', heq]; ring
    refine ⟨by rw [hPLt'_eq]; exact mul_ne_zero hden ht_ne, invMap μ, fun hmem ↦ ?_, ?_⟩
    · exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hμS⟩))
    · rw [hPLt'_eq]; dsimp only [invMap]; rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]

/-- **Lemma 5.7 (`lem:PsiLem4`)**: for every configuration `x : EnumTuple F m t s` (with
`0 < s < q - 1`), the fiber `{y // psiMap y = psiMap x}` has cardinality
`(s + 1) * (q - 1) ^ 2 * q ^ (2 * t + 1)`. -/
theorem natCard_psiMap_fiber {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m t s : ℕ}
    (hs0 : 0 < s) (hs : s < Fintype.card F - 1) (x : EnumTuple F m t s) :
    Nat.card {y : EnumTuple F m t s // psiMap y = psiMap x} =
      (s + 1) * (Fintype.card F - 1) ^ 2 * Fintype.card F ^ (2 * t + 1) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hs_lt_q : s < Fintype.card F := by omega
  obtain ⟨L, hL1, _, hEx, hsn_x⟩ := enumTuple_basis x
  let K := snoc1 (snoc1 L x.Lt) x.Lnext
  let ValidLt := {Lt' : MvP F (m + 1) //
    ∃ y : EnumTuple F m t s, y.E = x.E ∧ y.Lt = Lt' ∧ psiMap y = psiMap x}
  let eFib : {y : EnumTuple F m t s // psiMap y = psiMap x} ≃
      Σ u : ValidLt, {y : EnumTuple F m t s // y.E = x.E ∧ y.Lt = u.1 ∧ psiMap y = psiMap x} :=
    { toFun := fun y ↦ ⟨⟨y.1.Lt, ⟨y.1, psi_fst_eq_of_eq hs y.2, rfl, y.2⟩⟩,
        ⟨y.1, psi_fst_eq_of_eq hs y.2, rfl, y.2⟩⟩
      invFun := fun s ↦ ⟨s.2.1, s.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨Lt', _⟩, ⟨y, hyE, hyLt, hypsi⟩⟩
        dsimp only at hyLt ⊢; cases hyLt; rfl }
  have hfib_const : ∀ u : ValidLt,
      Nat.card {y : EnumTuple F m t s // y.E = x.E ∧ y.Lt = u.1 ∧ psiMap y = psiMap x} =
        Fintype.card F ^ (t + 1) * (Fintype.card F - 1) := by
    intro u; obtain ⟨y₀, hyE, hyLt, hypsi⟩ := u.2
    have hsub : {y : EnumTuple F m t s // y.E = x.E ∧ y.Lt = u.1 ∧ psiMap y = psiMap x} ≃
        {y : EnumTuple F m t s // y.E = y₀.E ∧ y.Lt = y₀.Lt ∧ psiMap y = psiMap y₀} :=
      Equiv.subtypeEquivRight fun y ↦ by rw [hyE, hyLt, hypsi]
    exact (Nat.card_congr hsub).trans (natCard_psiMap_fiber_Lnext hs0 hs_lt_q y₀)
  let Case1 := (Fin t → F) × {bt : F // bt ≠ 0}
  let Case2 := (Fin t → F) × {bt1 : F // bt1 ≠ 0} × {ω : F // ω ∈ x.S}
  let g : Case1 ⊕ Case2 → ValidLt := fun p ↦ match p with
    | Sum.inl ⟨b, ⟨bt, hbt⟩⟩ => ⟨mkPoly L x.Lt x.Lnext b bt 0, validLt_case1 hL1 hEx b hbt⟩
    | Sum.inr ⟨b, ⟨bt1, hbt1⟩, ⟨ω₀, hω₀⟩⟩ =>
      ⟨mkPoly L x.Lt x.Lnext b (-(ω₀ * bt1)) bt1, validLt_case2 hL1 hEx hsn_x b hbt1 hω₀⟩
  have hg_inj : Function.Injective g := by
    intro p₁ p₂ heq
    have hval : (g p₁).1 = (g p₂).1 := congrArg Subtype.val heq
    rcases p₁ with ⟨b₁, ⟨bt₁, hbt₁⟩⟩ | ⟨b₁, ⟨bt1₁, hbt1₁⟩, ⟨ω₁, hω₁⟩⟩ <;>
    rcases p₂ with ⟨b₂, ⟨bt₂, hbt₂⟩⟩ | ⟨b₂, ⟨bt1₂, hbt1₂⟩, ⟨ω₂, hω₂⟩⟩
    · obtain ⟨hb, hbt, -⟩ := mkPoly_inj hsn_x hval; subst hb; subst hbt; rfl
    · obtain ⟨-, -, h0⟩ := mkPoly_inj hsn_x hval; exact absurd h0.symm hbt1₂
    · obtain ⟨-, -, h0⟩ := mkPoly_inj hsn_x hval; exact absurd h0 hbt1₁
    · obtain ⟨hb, hbt, hbt1⟩ := mkPoly_inj hsn_x hval
      subst hb; subst hbt1
      have hω : ω₁ = ω₂ := mul_right_cancel₀ hbt1₁ (neg_inj.mp hbt)
      subst hω; rfl
  have hg_surj : Function.Surjective g := by
    intro ⟨Lt', y, hyE, hyLt, hypsi⟩
    have hnot_lin : ¬ LinearIndependent F (snoc1 K Lt') := by
      intro hlin
      obtain ⟨μ, hμ⟩ := exists_notMem_set
        (by rw [x.hS]; exact hs_lt_q : x.S.card < Fintype.card F)
      obtain ⟨P, _, _, hPx, _, hPLt'⟩ :=
        exists_mem_psiMap_of_linearIndependent_snoc hL1 hEx (hyLt ▸ y.hLt) hlin hμ 0
      rw [← hypsi, mem_psiMap_iff_eval] at hPx
      exact hPx.2.1 (by simpa [hyLt] using hPLt')
    obtain ⟨c, hc_eq⟩ := eq_sum_of_not_linearIndependent_snoc hsn_x hnot_lin
    let b : Fin t → F := fun i ↦ c i.castSucc.castSucc
    let bt : F := c (Fin.last t).castSucc
    let bt1 : F := c (Fin.last (t + 1))
    have hLt'_eq : Lt' = mkPoly L x.Lt x.Lnext b bt bt1 := by
      rw [hc_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [b, bt, bt1]
    by_cases hbt1 : bt1 = 0
    · have hbt : bt ≠ 0 := by
        intro hbt0; apply y.h_not_Lt; rw [hyE, hyLt, hLt'_eq, hbt1, hbt0]
        intro w hw; rw [LinearMap.mem_ker, linearPart_mkPoly_of_mem b 0 0 (hEx ▸ hw)]
        simp
      refine ⟨Sum.inl ⟨b, ⟨bt, hbt⟩⟩, Subtype.ext ?_⟩
      simpa [g, hbt1] using hLt'_eq.symm
    · have hmem : -(bt / bt1) ∈ x.S := by
        by_contra hnot
        obtain ⟨P, d, hd, hPx, hPL, hPt, hPnext⟩ :=
          exists_mem_psiMap_of_enumTuple hL1 hEx hsn_x hnot
        rw [← hypsi, mem_psiMap_iff_eval] at hPx
        apply hPx.2.1
        rw [hyLt, hLt'_eq, eval_mkPoly_of_mem hL1 hEx x.Lt x.Lnext b bt bt1
          ((mem_E_iff_forall_eval hL1 hEx).mpr hPL), hPt, hPnext]
        field_simp [hbt1]; ring
      refine ⟨Sum.inr ⟨b, ⟨bt1, hbt1⟩, ⟨-(bt / bt1), hmem⟩⟩, Subtype.ext ?_⟩
      dsimp only [g]
      have hbt_eq : -(-(bt / bt1) * bt1) = bt := by field_simp [hbt1]
      rw [hbt_eq]
      exact hLt'_eq.symm
  have hvalid_card : Nat.card ValidLt =
      (s + 1) * (Fintype.card F - 1) * Fintype.card F ^ t := by
    have hc1 : Nat.card Case1 = Fintype.card F ^ t * (Fintype.card F - 1) := by
      rw [Nat.card_prod, natCard_ne_zero F, Nat.card_fun, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card (α := Fin t), Fintype.card_fin]
    have hc2 : Nat.card Case2 = Fintype.card F ^ t * ((Fintype.card F - 1) * s) := by
      rw [Nat.card_prod, Nat.card_prod, natCard_ne_zero F, Nat.card_fun, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card (α := Fin t), Fintype.card_fin, Nat.card_eq_fintype_card,
        Fintype.card_coe, x.hS]
    rw [← Nat.card_congr (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩), Nat.card_sum, hc1, hc2]
    ring
  have : Finite ValidLt := Finite.of_equiv _ (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)
  let _ : Fintype ValidLt := Fintype.ofFinite ValidLt
  rw [Nat.card_congr eFib, Nat.card_sigma]
  simp_rw [hfib_const, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, hvalid_card, show 2 * t + 1 = t + (t + 1) by omega, pow_add]
  ring

end Papers.arxiv_2309_10196
