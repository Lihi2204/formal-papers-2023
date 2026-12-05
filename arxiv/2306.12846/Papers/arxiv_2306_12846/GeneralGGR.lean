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

public import Papers.arxiv_2306_12846.FiniteGGR
public import Papers.arxiv_2306_12846.DihedralInfiniteClassification
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.GroupTheory.Coxeter.Graph

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# General GGR-Data, Associated Graphs, and Construction (`m_{rt} = ∞` Allowed)

Formalizes the general dihedral parameter set, associated graph, and GGR construction in §5.1 of
Hongsheng Hu, *"Reflection Representations of Coxeter Groups and Homology of Coxeter Graphs"*
(`arXiv:2306.12846`), permitting `M r t = 0` (`m_{rt} = ∞`): `GenDihedralParam` (`P_{rt}`),
`dihedralCoeff`, `repOfParam`, `repOfParamEquivSwap`, Lemma 5.1(1) (`repOfParam_equiv_iff`),
`GenGGRShape`, `GenGGRCoeff`, `assocCoxeterMatrix`, `assocGraph`, Lemma 5.1(2)
(`isOfRealType_repOfParam_of_adj`), `genSimpleEnd`, `genGGRRep`, `repOfParamEquivGenGgrPair`, and
`exists_genGgrCoeff_equiv_of_isGeneralizedGeometricRep`.

Source discrepancies: None. All proofs use standard Lean axioms.
-/

public section
namespace Papers.arxiv_2306_12846
/-! ### Private Helpers -/
private lemma range_fin_two_pair_gen {α : Type*} (x y : α) : Set.range ![x, y] = {x, y} := by
  ext z; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
private lemma linearIndependent_pair_of_basis {B V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis B ℂ V) {r t : B} (hrt : r ≠ t) : LinearIndependent ℂ ![b r, b t] := by
  have hinj : Function.Injective ![r, t] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [← show b ∘ ![r, t] = ![b r, b t] by ext i; fin_cases i <;> rfl]
  exact b.linearIndependent.comp ![r, t] hinj
private lemma linearIndependent_single_pair_gen {B : Type*} {r t : B} (hrt : r ≠ t) :
    LinearIndependent ℂ ![Finsupp.single r (1 : ℂ), Finsupp.single t 1] := by
  simpa using
    linearIndependent_pair_of_basis (Finsupp.basisSingleOne : Module.Basis B ℂ (B →₀ ℂ)) hrt
private lemma cos_pos_of_two_mul_lt {k m : ℕ} (hkm : 2 * k < m) :
    0 < Real.cos ((k : ℝ) * Real.pi / m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine Real.cos_pos_of_mem_Ioo
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) (by positivity), ?_⟩
  rw [div_lt_div_iff₀ hm zero_lt_two]
  have : (2 * k : ℝ) < m := by exact_mod_cast hkm
  nlinarith [Real.pi_pos]
private lemma mulVec_varrhoXYMatR (x : ℂ) (v : Fin 2 → ℂ) :
    Matrix.mulVec (varrhoXYMatR x) v = ![-v 0 + x * v 1, v 1] :=
  funext_fin_two (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
private lemma mulVec_varrhoXYMatT (y : ℂ) (v : Fin 2 → ℂ) :
    Matrix.mulVec (varrhoXYMatT y) v = ![v 0, y * v 0 - v 1] :=
  funext_fin_two (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
/-! ### General Dihedral Parameter Set `GenDihedralParam` (`P_{rt}`) and Lemma 5.1(1) -/
/-- Parameter set `P_{rt}` indexing generalized geometric representations of `DihedralGroup m`. -/
inductive GenDihedralParam (m : ℕ) : Type
  /-- Finite-order dihedral parameter `k` (`1 ≤ k`, `2 * k ≤ m`) for `m ≠ 0`. -/
  | fin (hm : m ≠ 0) (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
  /-- Asymmetric upper-triangular dihedral representation `varrhoRT` when `m = 0`. -/
  | infRT (hm : m = 0)
  /-- Asymmetric lower-triangular dihedral representation `varrhoTR` when `m = 0`. -/
  | infTR (hm : m = 0)
  /-- Symmetric-parameter infinite dihedral representation `varrhoZ z` (`z ∈ ℂ`) when `m = 0`. -/
  | infZ (hm : m = 0) (z : ℂ)
section GenDihedralParamAPI
/-- Transport a parameter in `GenDihedralParam` along an equality `m₁ = m₂`. -/
@[expose] def GenDihedralParam.cast {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    GenDihedralParam m₁ → GenDihedralParam m₂
  | .fin hm k hk hkm => .fin (h ▸ hm) k hk (h ▸ hkm)
  | .infRT hm => .infRT (h ▸ hm) | .infTR hm => .infTR (h ▸ hm) | .infZ hm z => .infZ (h ▸ hm) z
@[simp] theorem GenDihedralParam.cast_rfl {m : ℕ} (p : GenDihedralParam m) : p.cast rfl = p := by
  cases p <;> rfl
@[simp] theorem GenDihedralParam.cast_cast {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    (p : GenDihedralParam m₁) : (p.cast h₁).cast h₂ = p.cast (h₁.trans h₂) := by subst h₁ h₂; simp
@[simp] theorem GenDihedralParam.cast_fin {m₁ m₂ : ℕ} (h : m₁ = m₂) (hm : m₁ ≠ 0) (k : ℕ)
    (hk : 1 ≤ k) (hkm : 2 * k ≤ m₁) :
    (GenDihedralParam.fin hm k hk hkm).cast h = .fin (h ▸ hm) k hk (h ▸ hkm) := rfl
@[simp] theorem GenDihedralParam.cast_infRT {m₁ m₂ : ℕ} (h : m₁ = m₂) (hm : m₁ = 0) :
    (GenDihedralParam.infRT hm).cast h = .infRT (h ▸ hm) := rfl
@[simp] theorem GenDihedralParam.cast_infTR {m₁ m₂ : ℕ} (h : m₁ = m₂) (hm : m₁ = 0) :
    (GenDihedralParam.infTR hm).cast h = .infTR (h ▸ hm) := rfl
@[simp] theorem GenDihedralParam.cast_infZ {m₁ m₂ : ℕ} (h : m₁ = m₂) (hm : m₁ = 0) (z : ℂ) :
    (GenDihedralParam.infZ hm z).cast h = .infZ (h ▸ hm) z := rfl
/-- Swap involution on `GenDihedralParam m`, exchanging `infRT` and `infTR`. -/
@[expose] def GenDihedralParam.swap {m : ℕ} : GenDihedralParam m → GenDihedralParam m
  | .fin hm k hk hkm => .fin hm k hk hkm | .infRT hm => .infTR hm | .infTR hm => .infRT hm
  | .infZ hm z => .infZ hm z
@[simp] theorem GenDihedralParam.swap_fin {m : ℕ} (hm : m ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    (hkm : 2 * k ≤ m) : (GenDihedralParam.fin hm k hk hkm).swap = .fin hm k hk hkm := rfl
@[simp] theorem GenDihedralParam.swap_infRT {m : ℕ} (hm : m = 0) :
    (GenDihedralParam.infRT hm).swap = .infTR hm := rfl
@[simp] theorem GenDihedralParam.swap_infTR {m : ℕ} (hm : m = 0) :
    (GenDihedralParam.infTR hm).swap = .infRT hm := rfl
@[simp] theorem GenDihedralParam.swap_infZ {m : ℕ} (hm : m = 0) (z : ℂ) :
    (GenDihedralParam.infZ hm z).swap = .infZ hm z := rfl
@[simp] theorem GenDihedralParam.swap_swap {m : ℕ} (p : GenDihedralParam m) :
    p.swap.swap = p := by cases p <;> rfl
@[simp] theorem GenDihedralParam.swap_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : GenDihedralParam m₁) :
    (p.cast h).swap = p.swap.cast h := by cases p <;> rfl
/-- Off-diagonal entry coefficient `c` in `sr 0 • β_t = β_t + c • β_r` associated to `p`. -/
@[expose] noncomputable def dihedralCoeff {m : ℕ} : GenDihedralParam m → ℂ
  | .fin _ k _ _ => 2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) | .infRT _ => 1 | .infTR _ => 0
  | .infZ _ z => canonicalSqrt z
@[simp] theorem dihedralCoeff_fin {m : ℕ} (hm : m ≠ 0) (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    dihedralCoeff (.fin hm k hk hkm) = 2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) := rfl
@[simp] theorem dihedralCoeff_infRT {m : ℕ} (hm : m = 0) : dihedralCoeff (.infRT hm) = 1 := rfl
@[simp] theorem dihedralCoeff_infTR {m : ℕ} (hm : m = 0) : dihedralCoeff (.infTR hm) = 0 := rfl
@[simp] theorem dihedralCoeff_infZ {m : ℕ} (hm : m = 0) (z : ℂ) :
    dihedralCoeff (.infZ hm z) = canonicalSqrt z := rfl
@[simp] theorem dihedralCoeff_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : GenDihedralParam m₁) :
    dihedralCoeff (p.cast h) = dihedralCoeff p := by subst h; simp
/-- Representation of `DihedralGroup m` on `Fin 2 → ℂ` associated to `p : GenDihedralParam m`. -/
@[expose] noncomputable def repOfParam {m : ℕ} :
    GenDihedralParam m → Representation ℂ (DihedralGroup m) (Fin 2 → ℂ)
  | .fin _ k hk hkm => rhoK m k hk hkm | .infRT hm => hm.symm ▸ varrhoRT
  | .infTR hm => hm.symm ▸ varrhoTR | .infZ hm z => hm.symm ▸ varrhoZ z
theorem repOfParam_fin {m : ℕ} (hm : m ≠ 0) (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    repOfParam (.fin hm k hk hkm) = rhoK m k hk hkm := rfl
@[simp] theorem repOfParam_infRT (hm : (0 : ℕ) = 0) : repOfParam (.infRT hm) = varrhoRT := by
  rw [Subsingleton.elim hm rfl]; rfl
@[simp] theorem repOfParam_infTR (hm : (0 : ℕ) = 0) : repOfParam (.infTR hm) = varrhoTR := by
  rw [Subsingleton.elim hm rfl]; rfl
@[simp] theorem repOfParam_infZ (hm : (0 : ℕ) = 0) (z : ℂ) :
    repOfParam (.infZ hm z) = varrhoZ z := by rw [Subsingleton.elim hm rfl]; rfl
@[simp] theorem repOfParam_sr_zero {m : ℕ} (p : GenDihedralParam m) :
    repOfParam p (.sr 0) = (varrhoXYMatR (dihedralCoeff p)).toLin' := by
  cases p with
  | fin _ k hk hkm => rw [repOfParam_fin, rhoK_sr_zero, dihedralCoeff_fin]; rfl
  | infRT hm => cases hm; simp [varrhoRT_sr_zero]
  | infTR hm => cases hm; simp [varrhoTR_sr_zero]
  | infZ hm z => cases hm; simp [varrhoZ_def, varrhoXY_sr_zero]
@[simp] theorem repOfParam_sr_one {m : ℕ} (p : GenDihedralParam m) :
    repOfParam p (.sr 1) = (varrhoXYMatT (dihedralCoeff p.swap)).toLin' := by
  cases p with
  | fin _ k hk hkm =>
    rw [repOfParam_fin, rhoK_sr_one, GenDihedralParam.swap_fin, dihedralCoeff_fin]; rfl
  | infRT hm => cases hm; simp [varrhoRT_sr_one]
  | infTR hm => cases hm; simp [varrhoTR_sr_one]
  | infZ hm z => cases hm; simp [varrhoZ_def, varrhoXY_sr_one]
theorem repOfParam_sr_zero_single_zero {m : ℕ} (p : GenDihedralParam m) :
    repOfParam p (.sr 0) (Pi.single 0 1) = -(Pi.single 0 1) := by
  rw [repOfParam_sr_zero, Matrix.toLin'_apply, mulVec_varrhoXYMatR]
  exact funext_fin_two (by simp) (by simp)
theorem repOfParam_sr_zero_single_one {m : ℕ} (p : GenDihedralParam m) :
    repOfParam p (.sr 0) (Pi.single 1 1) = dihedralCoeff p • Pi.single 0 1 + Pi.single 1 1 := by
  rw [repOfParam_sr_zero, Matrix.toLin'_apply, mulVec_varrhoXYMatR]
  exact funext_fin_two (by simp) (by simp)
theorem repOfParam_sr_one_single_zero {m : ℕ} (p : GenDihedralParam m) :
    repOfParam p (.sr 1) (Pi.single 0 1) =
      Pi.single 0 1 + dihedralCoeff p.swap • Pi.single 1 1 := by
  rw [repOfParam_sr_one, Matrix.toLin'_apply, mulVec_varrhoXYMatT]
  exact funext_fin_two (by simp) (by simp)
theorem repOfParam_sr_one_single_one {m : ℕ} (p : GenDihedralParam m) :
    repOfParam p (.sr 1) (Pi.single 1 1) = -(Pi.single 1 1) := by
  rw [repOfParam_sr_one, Matrix.toLin'_apply, mulVec_varrhoXYMatT]
  exact funext_fin_two (by simp) (by simp)
/-- Multiplicative automorphism of `DihedralGroup m` swapping the reflections `.sr 0 ↔ .sr 1`. -/
@[expose] def dihedralSwapHom (m : ℕ) : DihedralGroup m ≃* DihedralGroup m where
  toFun | .r i => .r (-i) | .sr i => .sr (1 - i)
  invFun | .r i => .r (-i) | .sr i => .sr (1 - i)
  left_inv x := by cases x <;> dsimp <;> congr 1 <;> ring
  right_inv x := by cases x <;> dsimp <;> congr 1 <;> ring
  map_mul' x y := by
    cases x <;> cases y <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> ring_nf
@[simp] theorem dihedralSwapHom_r (m : ℕ) (i : ZMod m) : dihedralSwapHom m (.r i) = .r (-i) := rfl
@[simp] theorem dihedralSwapHom_sr (m : ℕ) (i : ZMod m) :
    dihedralSwapHom m (.sr i) = .sr (1 - i) := rfl
private def swapFinTwoEquiv : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 1, v 0]; invFun v := ![v 1, v 0]; map_add' _ _ := funext_fin_two rfl rfl
  map_smul' _ _ := funext_fin_two rfl rfl; left_inv _ := funext_fin_two rfl rfl
  right_inv _ := funext_fin_two rfl rfl
private lemma swapFinTwoEquiv_apply (v : Fin 2 → ℂ) : swapFinTwoEquiv v = ![v 1, v 0] := rfl
/-- Equivalence between `repOfParam p` and `(repOfParam p.swap).comp (dihedralSwapHom m)`. -/
noncomputable def repOfParamEquivSwap {m : ℕ} (p : GenDihedralParam m) : (repOfParam p).Equiv
    ((repOfParam p.swap).comp (dihedralSwapHom m : DihedralGroup m →* DihedralGroup m)) :=
  Representation.Equiv.mk swapFinTwoEquiv fun g ↦
    isIntertwiningMap_of_sr_zero_sr_one swapFinTwoEquiv.toLinearMap
      (LinearMap.ext fun v ↦ by
        change swapFinTwoEquiv (repOfParam p (.sr 0) v) =
          repOfParam p.swap (dihedralSwapHom m (.sr 0)) (swapFinTwoEquiv v)
        rw [dihedralSwapHom_sr, sub_zero, repOfParam_sr_zero, repOfParam_sr_one,
          GenDihedralParam.swap_swap, Matrix.toLin'_apply, Matrix.toLin'_apply,
          swapFinTwoEquiv_apply, swapFinTwoEquiv_apply, mulVec_varrhoXYMatR, mulVec_varrhoXYMatT]
        exact funext_fin_two rfl (by dsimp; ring))
      (LinearMap.ext fun v ↦ by
        change swapFinTwoEquiv (repOfParam p (.sr 1) v) =
          repOfParam p.swap (dihedralSwapHom m (.sr 1)) (swapFinTwoEquiv v)
        rw [dihedralSwapHom_sr, sub_self, repOfParam_sr_one, repOfParam_sr_zero,
          Matrix.toLin'_apply, Matrix.toLin'_apply, swapFinTwoEquiv_apply,
          swapFinTwoEquiv_apply, mulVec_varrhoXYMatT, mulVec_varrhoXYMatR]
        exact funext_fin_two (by dsimp; ring) rfl) g
theorem repOfParam_equiv_swap_comp {m : ℕ} (p : GenDihedralParam m) :
    Nonempty ((repOfParam p).Equiv
      ((repOfParam p.swap).comp (dihedralSwapHom m : DihedralGroup m →* DihedralGroup m))) :=
  ⟨repOfParamEquivSwap p⟩
private lemma isEmpty_equiv_of_r_one_eq_neg_one_ne
    {ρ σ : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ)}
    (hρ : ρ (.r 1) ≠ -1) (hσ : σ (.r 1) = -1) : IsEmpty (ρ.Equiv σ) := by
  refine ⟨fun e ↦ hρ (LinearMap.ext fun v ↦ e.injective ?_)⟩
  have hi := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (.r 1)) v
  simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap, hσ,
    LinearMap.neg_apply, one_apply_eq_self] at hi ⊢; simpa [map_neg] using hi
private lemma varrhoZ_zero_r_one : varrhoZ 0 (.r 1) = -1 := by
  rw [varrhoZ_def, canonicalSqrt_zero, varrhoXY_r_one]
  refine LinearMap.ext fun v ↦ funext_fin_two ?_ ?_ <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem isEmpty_equiv_varrhoRT_varrhoZ_zero : IsEmpty (varrhoRT.Equiv (varrhoZ 0)) :=
  isEmpty_equiv_of_r_one_eq_neg_one_ne (fun h ↦ by
    have hv := congrFun (DFunLike.congr_fun h (Pi.single 1 1)) 0
    simp [varrhoRT_r_one, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv)
    varrhoZ_zero_r_one
theorem isEmpty_equiv_varrhoTR_varrhoZ_zero : IsEmpty (varrhoTR.Equiv (varrhoZ 0)) :=
  isEmpty_equiv_of_r_one_eq_neg_one_ne (fun h ↦ by
    have hv := congrFun (DFunLike.congr_fun h (Pi.single 0 1)) 1
    simp [varrhoTR_r_one, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv)
    varrhoZ_zero_r_one
/-- Distinct parameters in `GenDihedralParam m` yield non-isomorphic dihedral representations. -/
theorem repOfParam_equiv_iff {m : ℕ} {p₁ p₂ : GenDihedralParam m} :
    Nonempty ((repOfParam p₁).Equiv (repOfParam p₂)) ↔ p₁ = p₂ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have h_rt_z : ∀ z : ℂ, IsEmpty (varrhoRT.Equiv (varrhoZ z)) := fun z ↦
      if hz : z = 0 then hz ▸ isEmpty_equiv_varrhoRT_varrhoZ_zero
      else (infDihedral_list_pairwise_nonEquiv.2.2.2.1 hz).1
    have h_tr_z : ∀ z : ℂ, IsEmpty (varrhoTR.Equiv (varrhoZ z)) := fun z ↦
      if hz : z = 0 then hz ▸ isEmpty_equiv_varrhoTR_varrhoZ_zero
      else (infDihedral_list_pairwise_nonEquiv.2.2.2.1 hz).2.1
    have hn := infDihedral_list_pairwise_nonEquiv.2.2.1.1
    refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Representation.Equiv.refl _⟩⟩
    cases p₁ with
    | fin hm₁ _ _ _ => exact absurd rfl hm₁
    | infRT hm₁ =>
      rw [repOfParam_infRT hm₁] at e; cases p₂ with
      | fin hm₂ _ _ _ => exact absurd rfl hm₂ | infRT _ => rfl
      | infTR hm₂ => rw [repOfParam_infTR hm₂] at e; exact hn.elim e
      | infZ hm₂ z₂ => rw [repOfParam_infZ hm₂ z₂] at e; exact (h_rt_z z₂).elim e
    | infTR hm₁ =>
      rw [repOfParam_infTR hm₁] at e; cases p₂ with
      | fin hm₂ _ _ _ => exact absurd rfl hm₂ | infTR _ => rfl
      | infRT hm₂ => rw [repOfParam_infRT hm₂] at e; exact hn.elim e.symm
      | infZ hm₂ z₂ => rw [repOfParam_infZ hm₂ z₂] at e; exact (h_tr_z z₂).elim e
    | infZ hm₁ z₁ =>
      rw [repOfParam_infZ hm₁ z₁] at e; cases p₂ with
      | fin hm₂ _ _ _ => exact absurd rfl hm₂
      | infRT hm₂ => rw [repOfParam_infRT hm₂] at e; exact (h_rt_z z₁).elim e.symm
      | infTR hm₂ => rw [repOfParam_infTR hm₂] at e; exact (h_tr_z z₁).elim e.symm
      | infZ hm₂ z₂ =>
        rw [repOfParam_infZ hm₂ z₂] at e
        have hz : z₁ = z₂ := (varrhoZ_equiv_iff z₁ z₂).mp ⟨e⟩; subst hz; rfl
  · refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Representation.Equiv.refl _⟩⟩
    cases p₁ with
    | infRT hm₁ | infTR hm₁ | infZ hm₁ _ => exact absurd hm₁ hm0
    | fin hm₁ k₁ hk₁ hkm₁ =>
      cases p₂ with
      | infRT hm₂ | infTR hm₂ | infZ hm₂ _ => exact absurd hm₂ hm0
      | fin hm₂ k₂ hk₂ hkm₂ =>
        have hk : k₁ = k₂ := (rhoK_equiv_rhoK_iff hk₁ hkm₁ hk₂ hkm₂).mp ⟨e⟩; subst hk; rfl
end GenDihedralParamAPI
/-! ### `GenGGRShape`, `GenGGRCoeff`, Reduced Matrix `\widetilde{M}`, and Graph `\widetilde{G}` -/

theorem cos_sq_eq_cos_sq_inj {k₁ m₁ k₂ m₂ : ℕ}
    (hcop₁ : Nat.Coprime k₁ m₁) (hk₁ : 1 ≤ k₁) (hkm₁ : 2 * k₁ < m₁)
    (hcop₂ : Nat.Coprime k₂ m₂) (hk₂ : 1 ≤ k₂) (hkm₂ : 2 * k₂ < m₂)
    (heq : 4 * (Real.cos ((k₁ : ℝ) * Real.pi / m₁) : ℂ) ^ 2 =
      4 * (Real.cos ((k₂ : ℝ) * Real.pi / m₂) : ℂ) ^ 2) : k₁ = k₂ ∧ m₁ = m₂ := by
  have hθ_mem : ∀ {k m : ℕ}, 2 * k < m → (k : ℝ) * Real.pi / m ∈ Set.Icc 0 Real.pi := by
    intro k m hkm; have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    refine ⟨by positivity, (div_le_iff₀ hm).mpr ?_⟩
    have : (k : ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
    nlinarith [Real.pi_pos]
  have hm₁ : (0 : ℝ) < m₁ := by exact_mod_cast (by omega : 0 < m₁)
  have hm₂ : (0 : ℝ) < m₂ := by exact_mod_cast (by omega : 0 < m₂)
  have hr : 4 * Real.cos ((k₁ : ℝ) * Real.pi / m₁) ^ 2 =
      4 * Real.cos ((k₂ : ℝ) * Real.pi / m₂) ^ 2 := Complex.ofReal_injective (by simpa using heq)
  have hcos_eq : Real.cos ((k₁ : ℝ) * Real.pi / m₁) = Real.cos ((k₂ : ℝ) * Real.pi / m₂) :=
    (sq_eq_sq₀ (cos_pos_of_two_mul_lt hkm₁).le (cos_pos_of_two_mul_lt hkm₂).le).mp (by linarith)
  have hθ_eq := Real.strictAntiOn_cos.injOn (hθ_mem hkm₁) (hθ_mem hkm₂) hcos_eq
  have hreal : (k₁ : ℝ) * m₂ = k₂ * m₁ := by
    have := congrArg (fun x : ℝ ↦ x * m₁ * m₂ / Real.pi) hθ_eq
    field_simp [hm₁.ne', hm₂.ne', Real.pi_ne_zero] at this; linarith
  have hnat : k₁ * m₂ = k₂ * m₁ := by exact_mod_cast hreal
  have hk_eq : k₁ = k₂ := Nat.dvd_antisymm
    (hcop₁.dvd_of_dvd_mul_right ⟨m₂, by linarith⟩) (hcop₂.dvd_of_dvd_mul_right ⟨m₁, by linarith⟩)
  subst hk_eq; exact ⟨rfl, mul_left_cancel₀ (by omega : k₁ ≠ 0) hnat.symm⟩

/-- Reduced Coxeter order `\widetilde{m}_{rt}` associated to `p : GenDihedralParam m`. -/
@[expose] noncomputable def GenDihedralParam.order {m : ℕ} : GenDihedralParam m → ℕ
  | .fin _ k _ _ => m / Nat.gcd m k | .infRT _ | .infTR _ => 0 | .infZ _ z => by
    classical
    exact if h : ∃ k n : ℕ, Nat.Coprime k n ∧ 1 ≤ k ∧ 2 * k < n ∧
        z = 4 * (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) ^ 2 then h.choose_spec.choose
    else if z = 0 then 2 else 0
theorem GenDihedralParam.order_fin {m : ℕ} (hm : m ≠ 0) (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    (GenDihedralParam.fin hm k hk hkm).order = m / Nat.gcd m k := rfl
theorem GenDihedralParam.order_infRT {m : ℕ} (hm : m = 0) :
    (GenDihedralParam.infRT hm).order = 0 := rfl
theorem GenDihedralParam.order_infTR {m : ℕ} (hm : m = 0) :
    (GenDihedralParam.infTR hm).order = 0 := rfl
theorem GenDihedralParam.order_infZ_cos {m : ℕ} (hm : m = 0) {k n : ℕ}
    (hcop : Nat.Coprime k n) (hk : 1 ≤ k) (hkn : 2 * k < n) :
    (GenDihedralParam.infZ hm (4 * (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) ^ 2)).order = n := by
  classical dsimp only [GenDihedralParam.order]; split_ifs with h hz
  · exact (cos_sq_eq_cos_sq_inj hcop hk hkn h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2.1
      h.choose_spec.choose_spec.2.2.2).2.symm
  · exact absurd ⟨k, n, hcop, hk, hkn, rfl⟩ h
  · exact absurd ⟨k, n, hcop, hk, hkn, rfl⟩ h
theorem GenDihedralParam.order_infZ_zero {m : ℕ} (hm : m = 0) :
    (GenDihedralParam.infZ hm 0).order = 2 := by
  classical dsimp only [GenDihedralParam.order]; split_ifs with h hz
  · rcases h with ⟨_, _, _, _, hkn, hz'⟩
    exact absurd hz'.symm (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (cos_pos_of_two_mul_lt hkn).ne')))
  · rfl
  · exact absurd rfl hz
theorem GenDihedralParam.order_infZ_otherwise {m : ℕ} (hm : m = 0) {z : ℂ} (hz0 : z ≠ 0)
    (hcos : ¬ ∃ k n : ℕ, Nat.Coprime k n ∧ 1 ≤ k ∧ 2 * k < n ∧
      z = 4 * (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) ^ 2) :
    (GenDihedralParam.infZ hm z).order = 0 := by
  classical dsimp only [GenDihedralParam.order]; split_ifs with h
  · exact absurd h hcos
  · rfl
@[simp] theorem GenDihedralParam.order_swap {m : ℕ} (p : GenDihedralParam m) :
    p.swap.order = p.order := by cases p <;> rfl
@[simp] theorem GenDihedralParam.order_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : GenDihedralParam m₁) :
    (p.cast h).order = p.order := by subst h; simp
theorem GenDihedralParam.order_ne_one {m : ℕ} (p : GenDihedralParam m) : p.order ≠ 1 := by
  cases p with
  | fin _ k hk hkm =>
    rw [GenDihedralParam.order_fin]
    have hdk : Nat.gcd m k ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)
    have hmul : Nat.gcd m k * (m / Nat.gcd m k) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    intro h1; rw [h1, mul_one] at hmul; linarith
  | infRT _ | infTR _ => dsimp only [GenDihedralParam.order]; decide
  | infZ _ _ =>
    dsimp only [GenDihedralParam.order]; split_ifs with h _
    · have := h.choose_spec.choose_spec.2.1; have := h.choose_spec.choose_spec.2.2.1; omega
    · decide
    · decide
theorem GenDihedralParam.order_eq_two_iff {m : ℕ} (p : GenDihedralParam m) : p.order = 2 ↔
    (∃ (hm : m ≠ 0) (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m),
      p = .fin hm k hk hkm ∧ 2 * k = m) ∨ ∃ (hm : m = 0), p = .infZ hm 0 := by
  cases p with
  | fin hm k hk hkm =>
    rw [GenDihedralParam.order_fin]
    have hdk : Nat.gcd m k ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)
    have hmulM : Nat.gcd m k * (m / Nat.gcd m k) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    refine ⟨fun h2 ↦ Or.inl ⟨hm, k, hk, hkm, rfl, by rw [h2] at hmulM; omega⟩, ?_⟩
    rintro (⟨_, _, _, _, hfin, h2k⟩ | ⟨hm0, _⟩)
    · cases hfin; rw [Nat.gcd_eq_right ⟨2, by linarith⟩, ← h2k, Nat.mul_div_cancel _ hk]
    · exact absurd hm0 hm
  | infRT hm | infTR hm =>
    simp only [GenDihedralParam.order_infRT, GenDihedralParam.order_infTR]
    exact ⟨by simp, fun h ↦ by rcases h with ⟨hm0, _⟩ | ⟨_, h⟩ <;> [exact absurd hm hm0; cases h]⟩
  | infZ hm z =>
    constructor
    · intro h2; dsimp only [GenDihedralParam.order] at h2; split_ifs at h2 with hcos hz
      · have := hcos.choose_spec.choose_spec.2.1
        have := hcos.choose_spec.choose_spec.2.2.1; omega
      · subst hz; exact Or.inr ⟨hm, rfl⟩
    · rintro (⟨hm0, _⟩ | ⟨_, h⟩)
      · exact absurd hm hm0
      · cases h; exact order_infZ_zero hm
/-- Discrete parameter tuple `(δ_{rt})_{r ≠ t}` satisfying `δ_{tr} = δ_{rt}.swap`. -/
@[ext] structure GenGGRShape {B : Type*} (M : CoxeterMatrix B) where
  /-- Dihedral parameter `δ_{rt} ∈ P_{rt}` for `r ≠ t` in the ordered `(r, t)` basis. -/
  δ : ∀ {r t : B}, r ≠ t → GenDihedralParam (M r t)
  /-- Symmetry `δ_{tr} = δ_{rt}.swap` under swapping `r` and `t`. -/
  δ_symm : ∀ {r t : B} (hrt : r ≠ t), δ hrt.symm = (δ hrt).swap.cast (M.symmetric r t)
/-- Full general GGR datum `(δ_{rt}, a_r^t)` on `B →₀ ℂ` without assuming `M r t ≠ 0`. -/
@[ext] structure GenGGRCoeff {B : Type*} (M : CoxeterMatrix B) extends GenGGRShape M where
  /-- Nonzero gluing scalar `a_r^t ∈ ℂˣ`. -/
  a : B → B → ℂˣ
  /-- Canonical diagonal normalization `a_r^r = 1`. -/
  a_diag : ∀ r, a r r = 1
section ShapeAndCoeffAPI
variable {B : Type*} {M : CoxeterMatrix B}
theorem GenGGRShape.ext_iff' {s₁ s₂ : GenGGRShape M} :
    s₁ = s₂ ↔ ∀ {r t : B} (hrt : r ≠ t), s₁.δ hrt = s₂.δ hrt :=
  ⟨fun h {r t} hrt ↦ by subst h; rfl, fun h ↦ by ext r t hrt; exact h hrt⟩
theorem GenGGRCoeff.ext_iff' {c₁ c₂ : GenGGRCoeff M} :
    c₁ = c₂ ↔ (∀ {r t : B} (hrt : r ≠ t), c₁.δ hrt = c₂.δ hrt) ∧ (∀ r t, c₁.a r t = c₂.a r t) :=
  ⟨fun h ↦ ⟨fun {r t} hrt ↦ by subst h; rfl, fun _ _ ↦ by subst h; rfl⟩, fun ⟨hδ, ha⟩ ↦ by
    ext r t hrt; exacts [hδ hrt, Units.val_inj.mpr (ha r t)]⟩
@[simp] theorem GenGGRCoeff.a_diag_eq (c : GenGGRCoeff M) (r : B) : c.a r r = 1 := c.a_diag r
theorem dihedralCoeff_δ_symm (s : GenGGRShape M) {r t : B} (hrt : r ≠ t) :
    dihedralCoeff (s.δ hrt.symm) = dihedralCoeff (s.δ hrt).swap := by
  rw [s.δ_symm hrt, dihedralCoeff_cast]
/-- Reduced Coxeter matrix `\widetilde{M}` associated to `s : GenGGRShape M`. -/
@[expose] noncomputable def GenGGRShape.assocCoxeterMatrix (s : GenGGRShape M) :
    CoxeterMatrix B where
  M := by classical exact Matrix.of fun r t ↦ if h : r = t then 1 else (s.δ h).order
  isSymm := by
    classical
    ext r t; simp only [Matrix.transpose_apply, Matrix.of_apply]; by_cases h : r = t
    · subst h; simp
    · have h' : t ≠ r := Ne.symm h; simp only [h, h', ↓reduceDIte]
      rw [s.δ_symm h', GenDihedralParam.order_cast, GenDihedralParam.order_swap]
  diagonal r := by classical simp
  off_diagonal r t hrt := by
    classical simp only [Matrix.of_apply, hrt, ↓reduceDIte]; exact (s.δ hrt).order_ne_one
theorem GenGGRShape.assocCoxeterMatrix_apply_self (s : GenGGRShape M) (r : B) :
    s.assocCoxeterMatrix r r = 1 := s.assocCoxeterMatrix.diagonal r
theorem GenGGRShape.assocCoxeterMatrix_apply_of_ne (s : GenGGRShape M) {r t : B} (hrt : r ≠ t) :
    s.assocCoxeterMatrix r t = (s.δ hrt).order := by
  classical simp [GenGGRShape.assocCoxeterMatrix, hrt]
theorem GenGGRShape.assocCoxeterMatrix_apply_fin (s : GenGGRShape M) {r t : B} (hrt : r ≠ t)
    {hm : M r t ≠ 0} {k : ℕ} {hk : 1 ≤ k} {hkm : 2 * k ≤ M r t}
    (hδ : s.δ hrt = .fin hm k hk hkm) :
    s.assocCoxeterMatrix r t = M r t / Nat.gcd (M r t) k := by
  rw [s.assocCoxeterMatrix_apply_of_ne hrt, hδ, GenDihedralParam.order_fin]
theorem GenGGRShape.assocCoxeterMatrix_apply_infZ_cos (s : GenGGRShape M) {r t : B} (hrt : r ≠ t)
    {hm : M r t = 0} {k n : ℕ} (hcop : Nat.Coprime k n) (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hδ : s.δ hrt = .infZ hm (4 * (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) ^ 2)) :
    s.assocCoxeterMatrix r t = n := by
  rw [s.assocCoxeterMatrix_apply_of_ne hrt, hδ, GenDihedralParam.order_infZ_cos hm hcop hk hkn]
theorem GenGGRShape.assocCoxeterMatrix_apply_infZ_zero (s : GenGGRShape M) {r t : B} (hrt : r ≠ t)
    {hm : M r t = 0} (hδ : s.δ hrt = .infZ hm 0) : s.assocCoxeterMatrix r t = 2 := by
  rw [s.assocCoxeterMatrix_apply_of_ne hrt, hδ, GenDihedralParam.order_infZ_zero hm]
theorem GenGGRShape.assocCoxeterMatrix_apply_inf_otherwise (s : GenGGRShape M) {r t : B}
    (hrt : r ≠ t) {hm : M r t = 0} (h1 : s.δ hrt = .infRT hm ∨ s.δ hrt = .infTR hm ∨
      ∃ z : ℂ, z ≠ 0 ∧ s.δ hrt = .infZ hm z ∧ ¬ ∃ k n : ℕ, Nat.Coprime k n ∧ 1 ≤ k ∧ 2 * k < n ∧
          z = 4 * (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) ^ 2) :
    s.assocCoxeterMatrix r t = 0 := by
  rw [s.assocCoxeterMatrix_apply_of_ne hrt]
  rcases h1 with h | h | ⟨z, hz0, hδ, hcos⟩
  · rw [h, GenDihedralParam.order_infRT]
  · rw [h, GenDihedralParam.order_infTR]
  · rw [hδ, GenDihedralParam.order_infZ_otherwise hm hz0 hcos]

/-- Associated Coxeter graph `\widetilde{G}` of `s : GenGGRShape M`. -/
@[expose] noncomputable def GenGGRShape.assocGraph (s : GenGGRShape M) : SimpleGraph B :=
  s.assocCoxeterMatrix.graph
theorem GenGGRShape.assocGraph_def (s : GenGGRShape M) :
    s.assocGraph = s.assocCoxeterMatrix.graph := rfl
theorem GenGGRShape.assocGraph_adj_iff (s : GenGGRShape M) {r t : B} : s.assocGraph.Adj r t ↔
    ∃ h : r ≠ t, ¬ ((∃ (hm : M r t ≠ 0) (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ M r t),
      s.δ h = .fin hm k hk hkm ∧ 2 * k = M r t) ∨ ∃ (hm : M r t = 0), s.δ h = .infZ hm 0) := by
  rw [GenGGRShape.assocGraph_def, CoxeterMatrix.graph_adj]
  refine ⟨fun ⟨hrt, hne2⟩ ↦ ⟨hrt, fun h ↦ hne2 ?_⟩, fun ⟨hrt, hnot⟩ ↦ ⟨hrt, fun h2 ↦ hnot ?_⟩⟩
  · rw [s.assocCoxeterMatrix_apply_of_ne hrt]; exact (s.δ hrt).order_eq_two_iff.mpr h
  · rw [s.assocCoxeterMatrix_apply_of_ne hrt] at h2; exact (s.δ hrt).order_eq_two_iff.mp h2
theorem GenGGRShape.assocGraph_le (s : GenGGRShape M) : s.assocGraph ≤ M.graph := by
  intro r t hadj; obtain ⟨hrt, hnot⟩ := s.assocGraph_adj_iff.mp hadj
  rw [CoxeterMatrix.graph_adj]; refine ⟨hrt, fun hm2 ↦ hnot (Or.inl ?_)⟩
  have hne0 : M r t ≠ 0 := by omega
  cases hδ : s.δ hrt with
  | fin _ k hk hkm => exact ⟨hne0, k, hk, hkm, rfl, by omega⟩
  | infRT hm0 | infTR hm0 | infZ hm0 _ => exact absurd hm0 hne0
theorem GenGGRShape.dihedralCoeff_eq_zero_of_not_adj (s : GenGGRShape M) {r t : B}
    (hrt : r ≠ t) (hnadj : ¬ s.assocGraph.Adj r t) : dihedralCoeff (s.δ hrt) = 0 := by
  by_cases hcas : (∃ (hm : M r t ≠ 0) (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ M r t),
      s.δ hrt = .fin hm k hk hkm ∧ 2 * k = M r t) ∨ ∃ (hm : M r t = 0), s.δ hrt = .infZ hm 0
  · rcases hcas with ⟨hm, k, _, _, hδ, h2k⟩ | ⟨_, hδ⟩
    · rw [hδ, dihedralCoeff_fin]; have hm0 : (M r t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have h2r : 2 * (k : ℝ) = M r t := by exact_mod_cast h2k
      have hang : (k : ℝ) * Real.pi / M r t = Real.pi / 2 := by field_simp; linarith
      rw [hang, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero]
    · rw [hδ, dihedralCoeff_infZ, canonicalSqrt_zero]
  · exact absurd (s.assocGraph_adj_iff.mpr ⟨hrt, hcas⟩) hnadj
theorem GenGGRShape.dihedralCoeff_ne_zero_or_swap_ne_zero_of_adj (s : GenGGRShape M)
    {r t : B} (hadj : s.assocGraph.Adj r t) :
    dihedralCoeff (s.δ hadj.ne) ≠ 0 ∨ dihedralCoeff (s.δ hadj.ne.symm) ≠ 0 := by
  have hadj' := (s.assocGraph_adj_iff.mp hadj).2
  cases hδ : s.δ hadj.ne with
  | fin hm k hk hkm =>
    left; have h2k : 2 * k < M r t := by
      have hne : 2 * k ≠ M r t := fun heq ↦ hadj' (Or.inl ⟨hm, k, hk, hkm, hδ, heq⟩); omega
    rw [dihedralCoeff_fin]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (cos_pos_of_two_mul_lt h2k).ne')
  | infRT _ => left; rw [dihedralCoeff_infRT]; exact one_ne_zero
  | infTR _ =>
    right; rw [s.δ_symm hadj.ne, hδ, GenDihedralParam.swap_infTR, GenDihedralParam.cast_infRT,
      dihedralCoeff_infRT]; exact one_ne_zero
  | infZ hm z =>
    left; rw [dihedralCoeff_infZ]
    exact (canonicalSqrt_ne_zero_iff z).mpr fun h0 ↦ hadj' (Or.inr ⟨hm, h0 ▸ hδ⟩)

private lemma isOfRealType_repOfParam_infRT {m : ℕ} (hm : m = 0) :
    (repOfParam (.infRT hm)).IsOfRealType := by subst hm; simpa using isOfRealType_varrhoRT
private lemma isOfRealType_repOfParam_infTR {m : ℕ} (hm : m = 0) :
    (repOfParam (.infTR hm)).IsOfRealType := by subst hm; simpa using isOfRealType_varrhoTR
private lemma isOfRealType_repOfParam_infZ {m : ℕ} (hm : m = 0) {z : ℂ} (hz0 : z ≠ 0) :
    (repOfParam (.infZ hm z)).IsOfRealType := by subst hm; simpa using isOfRealType_varrhoZ hz0

/-- If `{r, t}` is an edge in `s.assocGraph`, then `repOfParam (s.δ hrt)` has only scalar
equivariant endomorphisms (`Representation.IsOfRealType`). -/
theorem isOfRealType_repOfParam_of_adj (s : GenGGRShape M) {r t : B}
    (hadj : s.assocGraph.Adj r t) (hrt : r ≠ t := hadj.ne) :
    (repOfParam (s.δ hrt)).IsOfRealType := by
  have hadj' := (s.assocGraph_adj_iff.mp hadj).2
  cases hδ : s.δ hrt with
  | fin hm k hk hkm =>
    have hlt : 2 * k < M r t := by
      have hne : 2 * k ≠ M r t := fun heq ↦ hadj' (Or.inl ⟨hm, k, hk, hkm, hδ, heq⟩); omega
    rw [repOfParam_fin, Representation.isOfRealType_iff]; refine ⟨inferInstance, fun f ↦ ?_⟩
    obtain ⟨c, hc⟩ := endSubalgebra_rhoK_eq_scalar hk hlt f
    refine ⟨c, Subtype.ext (LinearMap.ext fun v ↦ ?_)⟩
    simpa [Representation.coe_algebraMap_endSubalgebra_apply] using LinearMap.congr_fun hc.symm v
  | infRT hm => exact isOfRealType_repOfParam_infRT hm
  | infTR hm => exact isOfRealType_repOfParam_infTR hm
  | infZ hm z => exact isOfRealType_repOfParam_infZ hm fun h0 ↦ hadj' (Or.inr ⟨hm, h0 ▸ hδ⟩)

end ShapeAndCoeffAPI

/-! ### General GGR Construction, `repOfParamEquivGenGgrPair`, and Arbitrary-Carrier Extraction -/

section GenGGRConstruction

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
private noncomputable def genDual (c : GenGGRCoeff M) (r : B) : Module.Dual ℂ (B →₀ ℂ) := by
  classical exact Finsupp.linearCombination ℂ fun t : B ↦
    if h : r = t then (2 : ℂ) else -(((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff (c.δ h))
private lemma genDual_single_self (c : GenGGRCoeff M) (r : B) :
    genDual c r (Finsupp.single r (1 : ℂ)) = 2 := by classical simp [genDual]

/-- Simple-reflection endomorphism on `B →₀ ℂ` defined by `c : GenGGRCoeff M`. -/
noncomputable def genSimpleEnd (c : GenGGRCoeff M) (r : B) : Module.End ℂ (B →₀ ℂ) :=
  (Module.reflection (genDual_single_self c r)).toLinearMap
@[simp] theorem genSimpleEnd_single_self (c : GenGGRCoeff M) (r : B) :
    genSimpleEnd c r (Finsupp.single r 1) = -Finsupp.single r 1 := by
  simp [genSimpleEnd, Module.reflection_apply_self]
@[simp] theorem genSimpleEnd_single_of_ne (c : GenGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    genSimpleEnd c r (Finsupp.single t 1) = Finsupp.single t 1 +
      (((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff (c.δ hrt)) • Finsupp.single r 1 := by
  have hd : genDual c r (Finsupp.single t (1 : ℂ)) =
      -(((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff (c.δ hrt)) := by
    classical simp [genDual, hrt]
  rw [genSimpleEnd, LinearEquiv.coe_toLinearMap, Module.reflection_apply, hd, neg_smul,
    sub_neg_eq_add]
theorem genSimpleEnd_apply [DecidableEq B] (c : GenGGRCoeff M) (i : B) (v : B →₀ ℂ) :
    genSimpleEnd c i v = v - (v.sum fun j x ↦ x *
      if hij : i = j then (2 : ℂ)
      else -(((c.a i j : ℂ) / (c.a j i : ℂ)) * dihedralCoeff (c.δ hij))) •
        Finsupp.single i 1 := by
  rw [genSimpleEnd, LinearEquiv.coe_toLinearMap, Module.reflection_apply]; congr 2
  dsimp only [genDual]; rw [Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun j _ ↦ ?_
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
theorem genSimpleEnd_mul_self (c : GenGGRCoeff M) (r : B) :
    genSimpleEnd c r * genSimpleEnd c r = 1 :=
  (isReflectionAt_reflection (genDual_single_self c r)).mul_self_eq_one
theorem isReflectionAt_genSimpleEnd (c : GenGGRCoeff M) (r : B) :
    IsReflectionAt (genSimpleEnd c r) (Finsupp.single r 1) :=
  isReflectionAt_reflection (genDual_single_self c r)

private noncomputable def scaledPairSpanEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u v : V} (hli : LinearIndependent ℂ ![u, v]) (a_r a_t : ℂˣ) :
    (Fin 2 → ℂ) ≃ₗ[ℂ] Submodule.span ℂ ({u, v} : Set V) :=
  let bS : Module.Basis (Fin 2) ℂ (Submodule.span ℂ ({u, v} : Set V)) :=
    (Module.Basis.span hli).map
      (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℂ) (range_fin_two_pair_gen u v)))
  let d : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun w i ↦ if i = 0 then w 0 * (a_r : ℂ) else w 1 * (a_t : ℂ)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_mul]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc]
      invFun := fun w i ↦ if i = 0 then w 0 * (a_r : ℂ)⁻¹ else w 1 * (a_t : ℂ)⁻¹
      left_inv := fun w ↦ by ext i; fin_cases i <;> simp
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp }
  d.trans bS.equivFun.symm
private lemma coe_scaledPairSpanEquiv_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u v : V} (hli : LinearIndependent ℂ ![u, v]) (a_r a_t : ℂˣ) (w : Fin 2 → ℂ) :
    ((scaledPairSpanEquiv hli a_r a_t w : _) : V) =
      (w 0 * (a_r : ℂ)) • u + (w 1 * (a_t : ℂ)) • v := by
  dsimp [scaledPairSpanEquiv]; rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two,
    Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]; simp [Module.Basis.span_apply]
private lemma genPairLinearEquiv_intertwine_r (c : GenGGRCoeff M) {r t : B} (hrt : r ≠ t)
    (v : Fin 2 → ℂ) : genSimpleEnd c r
      (scaledPairSpanEquiv (linearIndependent_single_pair_gen hrt) (c.a r t) (c.a t r) v :
        B →₀ ℂ) =
    (scaledPairSpanEquiv (linearIndependent_single_pair_gen hrt) (c.a r t) (c.a t r)
      (repOfParam (c.δ hrt) (.sr 0) v) : B →₀ ℂ) := by
  rw [coe_scaledPairSpanEquiv_apply, coe_scaledPairSpanEquiv_apply, map_add, map_smul, map_smul,
    genSimpleEnd_single_self, genSimpleEnd_single_of_ne c hrt, repOfParam_sr_zero,
    Matrix.toLin'_apply, mulVec_varrhoXYMatR]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_neg, smul_smul]
  have ha0 : (c.a t r : ℂ) ≠ 0 := Units.ne_zero _
  have hc : v 1 * (c.a t r : ℂ) * (((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff (c.δ hrt)) -
      v 0 * (c.a r t : ℂ) = (-v 0 + dihedralCoeff (c.δ hrt) * v 1) * (c.a r t : ℂ) := by
    field_simp; ring
  rw [← hc]; module
private lemma genPairLinearEquiv_intertwine_t (c : GenGGRCoeff M) {r t : B} (hrt : r ≠ t)
    (v : Fin 2 → ℂ) : genSimpleEnd c t
      (scaledPairSpanEquiv (linearIndependent_single_pair_gen hrt) (c.a r t) (c.a t r) v :
        B →₀ ℂ) =
    (scaledPairSpanEquiv (linearIndependent_single_pair_gen hrt) (c.a r t) (c.a t r)
      (repOfParam (c.δ hrt) (.sr 1) v) : B →₀ ℂ) := by
  rw [coe_scaledPairSpanEquiv_apply, coe_scaledPairSpanEquiv_apply, map_add, map_smul, map_smul,
    genSimpleEnd_single_of_ne c hrt.symm, genSimpleEnd_single_self, repOfParam_sr_one,
    Matrix.toLin'_apply, mulVec_varrhoXYMatT, dihedralCoeff_δ_symm c.toGenGGRShape hrt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_neg, smul_smul]
  have ha0 : (c.a r t : ℂ) ≠ 0 := Units.ne_zero _
  have hc : v 0 * (c.a r t : ℂ) *
      (((c.a t r : ℂ) / (c.a r t : ℂ)) * dihedralCoeff (c.δ hrt).swap) - v 1 * (c.a t r : ℂ) =
      (dihedralCoeff (c.δ hrt).swap * v 0 - v 1) * (c.a t r : ℂ) := by field_simp
  rw [← hc]; module
private lemma genSimpleEnd_pair_pow (c : GenGGRCoeff M) {r t : B} (hrt : r ≠ t)
    (z : Submodule.span ℂ ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ))) :
    ((genSimpleEnd c r * genSimpleEnd c t) ^ M r t) (z : B →₀ ℂ) = z := by
  set e := scaledPairSpanEquiv (linearIndependent_single_pair_gen hrt) (c.a r t) (c.a t r)
  have hstep : ∀ (n : ℕ) (w : Fin 2 → ℂ),
      ((genSimpleEnd c r * genSimpleEnd c t) ^ n) (e w : B →₀ ℂ) =
        (e (repOfParam (c.δ hrt) (.r 1 ^ n) w) : B →₀ ℂ) := by
    intro n; induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w; rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp,
        genPairLinearEquiv_intertwine_t, genPairLinearEquiv_intertwine_r, map_mul,
        mul_apply_eq_comp, show (DihedralGroup.r 1 : DihedralGroup (M r t)) = .sr 0 * .sr 1 by
          rw [DihedralGroup.sr_mul_sr, sub_zero], map_mul, mul_apply_eq_comp]
  have hpow1 : (DihedralGroup.r (1 : ZMod (M r t)) ^ M r t : DihedralGroup (M r t)) = 1 := by
    rw [DihedralGroup.r_one_pow, ZMod.natCast_self, DihedralGroup.r_zero]
  simpa [hpow1] using hstep (M r t) (e.symm z)

private lemma genSimpleEnd_pair_pow_of_ne (c : GenGGRCoeff M) {r t s : B} (hrt : r ≠ t)
    (hsr : s ≠ r) (hst : s ≠ t) {hm : M r t ≠ 0} {k : ℕ} {hk : 1 ≤ k} {hkm : 2 * k ≤ M r t}
    (hδ : c.δ hrt = .fin hm k hk hkm) :
    ((genSimpleEnd c r * genSimpleEnd c t) ^ M r t) (Finsupp.single s 1) =
      Finsupp.single s 1 := by
  let β_rs : ℂ := ((c.a r s : ℂ) / (c.a s r : ℂ)) * dihedralCoeff (c.δ hsr.symm)
  let β_rt : ℂ := ((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff (c.δ hrt)
  let β_ts : ℂ := ((c.a t s : ℂ) / (c.a s t : ℂ)) * dihedralCoeff (c.δ hst.symm)
  let β_tr : ℂ := ((c.a t r : ℂ) / (c.a r t : ℂ)) * dihedralCoeff (c.δ hrt.symm)
  let d : ℂ := 4 - β_rt * β_tr
  have hd : d ≠ 0 := by
    have har : (c.a r t : ℂ) ≠ 0 := Units.ne_zero _
    have hat : (c.a t r : ℂ) ≠ 0 := Units.ne_zero _
    have hprod : β_rt * β_tr = 4 * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ) ^ 2 := by
      dsimp only [β_rt, β_tr]; rw [dihedralCoeff_δ_symm c.toGenGGRShape hrt, hδ,
        GenDihedralParam.swap_fin, dihedralCoeff_fin]; field_simp; ring
    have hm_pos : (0 : ℝ) < M r t := by exact_mod_cast (by omega : 0 < M r t)
    have hθ_pos : 0 < (k : ℝ) * Real.pi / M r t := by
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hθ_half : (k : ℝ) * Real.pi / M r t ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hm_pos zero_lt_two]
      have : (2 * k : ℝ) ≤ M r t := by exact_mod_cast hkm
      nlinarith [Real.pi_pos]
    have hcos_nonneg : 0 ≤ Real.cos ((k : ℝ) * Real.pi / M r t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_half⟩
    have hcos_lt : Real.cos ((k : ℝ) * Real.pi / M r t) < 1 := by
      rw [← Real.cos_zero]; exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hθ_pos.le, hθ_half.trans (by linarith [Real.pi_pos])⟩ hθ_pos
    intro hd0
    have := Complex.ofReal_injective (by simpa [d, hprod] using hd0 :
      ((4 - 4 * Real.cos ((k : ℝ) * Real.pi / M r t) ^ 2 : ℝ) : ℂ) = (0 : ℝ))
    nlinarith
  let x : ℂ := (2 * β_rs + β_rt * β_ts) / d; let y : ℂ := (2 * β_ts + β_tr * β_rs) / d
  let v : B →₀ ℂ := Finsupp.single s 1 + x • Finsupp.single r 1 + y • Finsupp.single t 1
  have hv_r : genSimpleEnd c r v = v := by
    simp only [v, map_add, map_smul, genSimpleEnd_single_of_ne c hsr.symm,
      genSimpleEnd_single_self, genSimpleEnd_single_of_ne c hrt, smul_add, smul_neg, smul_smul]
    have hx : β_rs - x + y * β_rt = x := by dsimp only [x, y]; field_simp; dsimp only [d]; ring
    rw [show (Finsupp.single s (1 : ℂ) + β_rs • Finsupp.single r 1) + -(x • Finsupp.single r 1) +
      (y • Finsupp.single t 1 + (y * β_rt) • Finsupp.single r 1) = Finsupp.single s 1 +
        (β_rs - x + y * β_rt) • Finsupp.single r 1 + y • Finsupp.single t 1 by module, hx]
  have hv_t : genSimpleEnd c t v = v := by
    simp only [v, map_add, map_smul, genSimpleEnd_single_of_ne c hst.symm,
      genSimpleEnd_single_of_ne c hrt.symm, genSimpleEnd_single_self, smul_add, smul_neg,
      smul_smul]
    have hy : β_ts + x * β_tr - y = y := by dsimp only [x, y]; field_simp; dsimp only [d]; ring
    rw [show (Finsupp.single s (1 : ℂ) + β_ts • Finsupp.single t 1) +
      (x • Finsupp.single r 1 + (x * β_tr) • Finsupp.single t 1) + -(y • Finsupp.single t 1) =
        Finsupp.single s 1 + x • Finsupp.single r 1 +
          (β_ts + x * β_tr - y) • Finsupp.single t 1 by module, hy]
  have hv_pow : ∀ n : ℕ, ((genSimpleEnd c r * genSimpleEnd c t) ^ n) v = v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, hv_t, hv_r]
  let w : B →₀ ℂ := x • Finsupp.single r 1 + y • Finsupp.single t 1
  have hw_mem : w ∈ Submodule.span ℂ
      ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ)) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rw [show Finsupp.single s (1 : ℂ) = v - w by dsimp only [v, w]; abel, map_sub,
    hv_pow (M r t), genSimpleEnd_pair_pow c hrt ⟨w, hw_mem⟩]
/-- Well-definedness of `genSimpleEnd c`: satisfies the Coxeter relations of `M` even when
entries `M r t = 0` (`m_{rt} = ∞`) are present. -/
theorem isLiftable_genSimpleEnd (c : GenGGRCoeff M) : M.IsLiftable (genSimpleEnd c) := by
  intro r t; by_cases hrt : r = t
  · subst hrt; simp [genSimpleEnd_mul_self]
  · by_cases hm0 : M r t = 0
    · rw [hm0, pow_zero]
    · cases hδ : c.δ hrt with
      | infRT hm | infTR hm | infZ hm _ => exact absurd hm hm0
      | fin _ k hk hkm =>
        refine Finsupp.basisSingleOne.ext fun s ↦ ?_
        rw [Finsupp.coe_basisSingleOne, one_apply_eq_self]
        by_cases hsr : s = r
        · subst hsr
          exact genSimpleEnd_pair_pow c hrt ⟨Finsupp.single s 1, Submodule.subset_span (by simp)⟩
        · by_cases hst : s = t
          · subst hst
            exact genSimpleEnd_pair_pow c hrt
              ⟨Finsupp.single s 1, Submodule.subset_span (by simp)⟩
          · exact genSimpleEnd_pair_pow_of_ne c hrt hsr hst hδ
/-- General generalized geometric representation of `(W, S)` on `B →₀ ℂ` associated to
`c : GenGGRCoeff M` (allowing `M r t = 0`). -/
noncomputable def genGGRRep (cs : CoxeterSystem M W) (c : GenGGRCoeff M) :
    Representation ℂ W (B →₀ ℂ) :=
  cs.lift ⟨genSimpleEnd c, isLiftable_genSimpleEnd c⟩
@[simp] theorem genGGRRep_simple (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (r : B) :
    genGGRRep cs c (cs.simple r) = genSimpleEnd c r :=
  cs.lift_apply_simple (isLiftable_genSimpleEnd c) r
theorem isReflectionAt_genGGRRep_simple (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (r : B) :
    IsReflectionAt (genGGRRep cs c (cs.simple r)) (Finsupp.single r 1) := by
  rw [genGGRRep_simple]; exact isReflectionAt_genSimpleEnd c r
/-- `genGGRRep cs c` is a generalized geometric representation of `(W, S)` on `B →₀ ℂ`. -/
theorem isGeneralizedGeometricRep_genGGRRep (cs : CoxeterSystem M W) (c : GenGGRCoeff M) :
    IsGeneralizedGeometricRep cs (genGGRRep cs c) :=
  isGeneralizedGeometricRep_iff.mpr ⟨Finsupp.basisSingleOne, fun r ↦ by
    simpa [Finsupp.coe_basisSingleOne] using isReflectionAt_genGGRRep_simple cs c r⟩
theorem isRRep_genGGRRep (cs : CoxeterSystem M W) (c : GenGGRCoeff M) :
    IsRRep cs (genGGRRep cs c) := (isGeneralizedGeometricRep_genGGRRep cs c).isRRep
theorem isReflectionRep_genGGRRep (cs : CoxeterSystem M W) (c : GenGGRCoeff M) :
    IsReflectionRep cs (genGGRRep cs c) :=
  (isGeneralizedGeometricRep_genGGRRep cs c).isReflectionRep
/-- Explicit equivariant equivalence from `repOfParam (c.δ hrt)` to the dihedral subrepresentation
of `genGGRRep cs c` on `Submodule.span ℂ {Finsupp.single r 1, Finsupp.single t 1}`. -/
noncomputable def repOfParamEquivGenGgrPair (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    {r t : B} (hrt : r ≠ t) : (repOfParam (c.δ hrt)).Equiv
      (pairSubrepresentation cs (genGGRRep cs c) (isReflectionAt_genGGRRep_simple cs c r)
        (isReflectionAt_genGGRRep_simple cs c t)).toRepresentation :=
  Representation.Equiv.mk
    (scaledPairSpanEquiv (linearIndependent_single_pair_gen hrt) (c.a r t) (c.a t r)) fun g ↦
    isIntertwiningMap_of_sr_zero_sr_one _
      (LinearMap.ext fun v ↦ Subtype.ext <| by
        simp only [LinearMap.comp_apply, Subrepresentation.toRepresentation_apply,
          LinearMap.restrict_apply, MonoidHom.comp_apply, dihedralPairHom_sr_zero,
          genGGRRep_simple]
        exact (genPairLinearEquiv_intertwine_r c hrt v).symm)
      (LinearMap.ext fun v ↦ Subtype.ext <| by
        simp only [LinearMap.comp_apply, Subrepresentation.toRepresentation_apply,
          LinearMap.restrict_apply, MonoidHom.comp_apply, dihedralPairHom_sr_one,
          genGGRRep_simple]
        exact (genPairLinearEquiv_intertwine_t c hrt v).symm) g
@[simp] theorem coe_repOfParamEquivGenGgrPair_single_zero (cs : CoxeterSystem M W)
    (c : GenGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    ((repOfParamEquivGenGgrPair cs c hrt (Pi.single 0 1) : _) : B →₀ ℂ) =
      (c.a r t : ℂ) • Finsupp.single r 1 := by
  change (scaledPairSpanEquiv (linearIndependent_single_pair_gen hrt) (c.a r t) (c.a t r)
    (Pi.single 0 1)).1 = _; rw [coe_scaledPairSpanEquiv_apply]; simp
@[simp] theorem coe_repOfParamEquivGenGgrPair_single_one (cs : CoxeterSystem M W)
    (c : GenGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    ((repOfParamEquivGenGgrPair cs c hrt (Pi.single 1 1) : _) : B →₀ ℂ) =
      (c.a t r : ℂ) • Finsupp.single t 1 := by
  change (scaledPairSpanEquiv (linearIndependent_single_pair_gen hrt) (c.a r t) (c.a t r)
    (Pi.single 1 1)).1 = _; rw [coe_scaledPairSpanEquiv_apply]; simp
@[simp] theorem repOfParamEquivGenGgrPair_symm_single_left (cs : CoxeterSystem M W)
    (c : GenGGRCoeff M) {r t : B} (hrt : r ≠ t)
    (hmem : Finsupp.single r (1 : ℂ) ∈ Submodule.span ℂ
      ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ))) :
    (repOfParamEquivGenGgrPair cs c hrt).symm ⟨Finsupp.single r 1, hmem⟩ =
      ((c.a r t)⁻¹ : ℂ) • Pi.single 0 1 := by
  apply (repOfParamEquivGenGgrPair cs c hrt).injective
  change (repOfParamEquivGenGgrPair cs c hrt)
      ((repOfParamEquivGenGgrPair cs c hrt).symm ⟨Finsupp.single r 1, hmem⟩) =
    repOfParamEquivGenGgrPair cs c hrt _
  rw [Representation.Equiv.apply_symm_apply, map_smul]; apply Subtype.ext
  rw [Submodule.coe_smul, coe_repOfParamEquivGenGgrPair_single_zero, smul_smul]; simp
@[simp] theorem repOfParamEquivGenGgrPair_symm_single_right (cs : CoxeterSystem M W)
    (c : GenGGRCoeff M) {r t : B} (hrt : r ≠ t)
    (hmem : Finsupp.single t (1 : ℂ) ∈ Submodule.span ℂ
      ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ))) :
    (repOfParamEquivGenGgrPair cs c hrt).symm ⟨Finsupp.single t 1, hmem⟩ =
      ((c.a t r)⁻¹ : ℂ) • Pi.single 1 1 := by
  apply (repOfParamEquivGenGgrPair cs c hrt).injective
  change (repOfParamEquivGenGgrPair cs c hrt)
      ((repOfParamEquivGenGgrPair cs c hrt).symm ⟨Finsupp.single t 1, hmem⟩) =
    repOfParamEquivGenGgrPair cs c hrt _
  rw [Representation.Equiv.apply_symm_apply, map_smul]; apply Subtype.ext
  rw [Submodule.coe_smul, coe_repOfParamEquivGenGgrPair_single_one, smul_smul]; simp

private noncomputable def mkPairEquivOfCoeff (cs : CoxeterSystem M W)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ W V} {r t : B} {u v : V}
    (hu : IsReflectionAt (ρ (cs.simple r)) u) (hv : IsReflectionAt (ρ (cs.simple t)) v)
    (hli : LinearIndependent ℂ ![u, v]) {x y : ℂ}
    (hrv : ρ (cs.simple r) v = v + x • u) (htu : ρ (cs.simple t) u = u + y • v)
    (p : GenDihedralParam (M r t)) (a_r a_t : ℂˣ)
    (hcx : (a_t : ℂ) * x = dihedralCoeff p * (a_r : ℂ))
    (hcy : (a_r : ℂ) * y = dihedralCoeff p.swap * (a_t : ℂ)) :
    (repOfParam p).Equiv (pairSubrepresentation cs ρ hu hv).toRepresentation :=
  let e := (scaledPairSpanEquiv hli a_r a_t).trans
    (LinearEquiv.ofEq _ _ (pairSubrepresentation_toSubmodule cs ρ hu hv).symm)
  have he_apply : ∀ w : Fin 2 → ℂ, (e w : V) = (w 0 * (a_r : ℂ)) • u + (w 1 * (a_t : ℂ)) • v :=
    coe_scaledPairSpanEquiv_apply hli a_r a_t
  Representation.Equiv.mk e fun g ↦ isIntertwiningMap_of_sr_zero_sr_one e.toLinearMap
    (LinearMap.ext fun w ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply, MonoidHom.comp_apply,
        dihedralPairHom_sr_zero]
      rw [repOfParam_sr_zero, Matrix.toLin'_apply, mulVec_varrhoXYMatR, he_apply, he_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, hu.apply_self, hrv]
      have hc : (w 1 * (a_t : ℂ)) * x - w 0 * (a_r : ℂ) =
          (-w 0 + dihedralCoeff p * w 1) * (a_r : ℂ) := by linear_combination w 1 * hcx
      rw [← hc]; module)
    (LinearMap.ext fun w ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply, MonoidHom.comp_apply,
        dihedralPairHom_sr_one]
      rw [repOfParam_sr_one, Matrix.toLin'_apply, mulVec_varrhoXYMatT, he_apply, he_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, htu, hv.apply_self]
      have hc : (w 0 * (a_r : ℂ)) * y - w 1 * (a_t : ℂ) =
          (dihedralCoeff p.swap * w 0 - w 1) * (a_t : ℂ) := by linear_combination w 0 * hcy
      rw [← hc]; module) g

/-- Classification of the two-dimensional dihedral reflection plane `pairSubrepresentation` for
arbitrary `M r t` (allowing `M r t = 0`). -/
theorem exists_repOfParam_equiv_pairSubrepresentation (cs : CoxeterSystem M W)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} {r t : B} (hrt : r ≠ t) {u v : V}
    (hu : IsReflectionAt (ρ (cs.simple r)) u) (hv : IsReflectionAt (ρ (cs.simple t)) v)
    (hli : LinearIndependent ℂ ![u, v]) : ∃ (p : GenDihedralParam (M r t)) (a_r a_t : ℂˣ)
      (ψ : (repOfParam p).Equiv (pairSubrepresentation cs ρ hu hv).toRepresentation),
      (ψ (Pi.single 0 1) : V) = (a_r : ℂ) • u ∧ (ψ (Pi.single 1 1) : V) = (a_t : ℂ) • v := by
  by_cases hm : M r t = 0
  · obtain ⟨x, hx⟩ := hu.exists_apply_sub_eq_smul v
    obtain ⟨y, hy⟩ := hv.exists_apply_sub_eq_smul u
    have hrv : ρ (cs.simple r) v = v + x • u := by rw [← hx]; abel
    have htu : ρ (cs.simple t) u = u + y • v := by rw [← hy]; abel
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
    · refine ⟨.infZ hm 0, 1, 1, mkPairEquivOfCoeff cs hu hv hli hrv htu (.infZ hm 0) 1 1
        (by simp [hx0]) (by simp [hy0]), ?_, ?_⟩ <;>
          simp [mkPairEquivOfCoeff, coe_scaledPairSpanEquiv_apply]
    · refine ⟨.infTR hm, 1, Units.mk0 y hy0, mkPairEquivOfCoeff cs hu hv hli hrv htu (.infTR hm)
        1 (Units.mk0 y hy0) (by simp [hx0]) (by simp), ?_, ?_⟩ <;>
          simp [mkPairEquivOfCoeff, coe_scaledPairSpanEquiv_apply]
    · refine ⟨.infRT hm, Units.mk0 x hx0, 1, mkPairEquivOfCoeff cs hu hv hli hrv htu (.infRT hm)
        (Units.mk0 x hx0) 1 (by simp) (by simp [hy0]), ?_, ?_⟩ <;>
          simp [mkPairEquivOfCoeff, coe_scaledPairSpanEquiv_apply]
    · set z := x * y
      have hsq : canonicalSqrt z ≠ 0 := (canonicalSqrt_ne_zero_iff z).mpr (mul_ne_zero hx0 hy0)
      refine ⟨.infZ hm z, Units.mk0 x hx0, Units.mk0 (canonicalSqrt z) hsq,
        mkPairEquivOfCoeff cs hu hv hli hrv htu (.infZ hm z) (Units.mk0 x hx0)
          (Units.mk0 (canonicalSqrt z) hsq) (by simp [mul_comm])
          (by simp only [Units.val_mk0, GenDihedralParam.swap_infZ, dihedralCoeff_infZ, ← sq,
            canonicalSqrt_sq, z]), ?_, ?_⟩ <;>
              simp [mkPairEquivOfCoeff, coe_scaledPairSpanEquiv_apply]
  · obtain ⟨k, hk, hkm, a_r, a_t, ψ, hψr, hψt⟩ :=
      exists_rhoK_equiv_pairSubrepresentation cs hrt hm hu hv hli
    exact ⟨.fin hm k hk hkm, a_r, a_t, ψ, hψr, hψt⟩

theorem pair_action_of_equiv_repOfParam (cs : CoxeterSystem M W)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ W V} {r t : B} {u v : V}
    {hu : IsReflectionAt (ρ (cs.simple r)) u} {hv : IsReflectionAt (ρ (cs.simple t)) v}
    {p : GenDihedralParam (M r t)} {a_r a_t : ℂˣ}
    (ψ : (repOfParam p).Equiv (pairSubrepresentation cs ρ hu hv).toRepresentation)
    (hψr : (ψ (Pi.single 0 1) : V) = (a_r : ℂ) • u)
    (hψt : (ψ (Pi.single 1 1) : V) = (a_t : ℂ) • v) :
    ρ (cs.simple r) v = v + (((a_r : ℂ) / (a_t : ℂ)) * dihedralCoeff p) • u ∧
      ρ (cs.simple t) u = u + (((a_t : ℂ) / (a_r : ℂ)) * dihedralCoeff p.swap) • v := by
  have step : ∀ (g : DihedralGroup (M r t)) (e_in e_out : Fin 2 → ℂ) (coeff : ℂ)
      (s : B) (x y : V) (c_in c_out : ℂˣ),
      dihedralPairHom cs r t g = cs.simple s → repOfParam p g e_in = e_in + coeff • e_out →
      (ψ e_in : V) = (c_in : ℂ) • x → (ψ e_out : V) = (c_out : ℂ) • y →
      ρ (cs.simple s) x = x + (((c_out : ℂ) / (c_in : ℂ)) * coeff) • y := by
    intro g e_in e_out coeff s x y c_in c_out hg hrep hin hout
    have hi := LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) e_in
    simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap,
      hrep, map_add, map_smul] at hi
    have hi' := congrArg (fun z ↦ ((c_in)⁻¹ : ℂ) • z.1) hi
    simp only [Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply,
      MonoidHom.comp_apply, hg, Submodule.coe_add, Submodule.coe_smul, hin, hout,
      map_smul, smul_add, smul_smul, inv_mul_cancel₀ (Units.ne_zero c_in), one_smul] at hi'
    rw [← hi']; congr 2; field_simp
  exact ⟨step (.sr 0) (Pi.single 1 1) (Pi.single 0 1) (dihedralCoeff p) r v u a_t a_r
      (dihedralPairHom_sr_zero cs r t) ((repOfParam_sr_zero_single_one p).trans (add_comm _ _))
      hψt hψr,
    step (.sr 1) (Pi.single 0 1) (Pi.single 1 1) (dihedralCoeff p.swap) t u v a_r a_t
      (dihedralPairHom_sr_one cs r t) (repOfParam_sr_one_single_zero p) hψr hψt⟩

private lemma ne_of_wellOrderingRel {B : Type*} {r t : B} (h : WellOrderingRel r t) : r ≠ t :=
  fun heq ↦ irrefl_of WellOrderingRel r (heq ▸ h)
private noncomputable def assembleGenGGRCoeff {B : Type*} (M : CoxeterMatrix B)
    (pair_data : ∀ {r t : B}, r ≠ t →
      Σ' (_ : GenDihedralParam (M r t)) (_ : ℂˣ), ℂˣ) : GenGGRCoeff M where
  δ {r t} hrt := by
    classical
    exact if h1 : WellOrderingRel r t then (pair_data (ne_of_wellOrderingRel h1)).1
      else if h2 : WellOrderingRel t r then
        ((pair_data (ne_of_wellOrderingRel h2)).1).swap.cast (M.symmetric t r)
      else False.elim ((trichotomous_of WellOrderingRel r t).elim h1 fun h ↦ h.elim hrt h2)
  δ_symm {r t} hrt := by
    classical rcases trichotomous_of WellOrderingRel r t with h | heq | h
    · have nh := asymm_of WellOrderingRel h; split_ifs; rfl
    · exact absurd heq hrt
    · have nh := asymm_of WellOrderingRel h; split_ifs
      simp [GenDihedralParam.swap_cast, GenDihedralParam.swap_swap, GenDihedralParam.cast_cast]
  a r t := by
    classical
    exact if h1 : WellOrderingRel r t then (pair_data (ne_of_wellOrderingRel h1)).2.1
      else if h2 : WellOrderingRel t r then (pair_data (ne_of_wellOrderingRel h2)).2.2
      else 1
  a_diag r := by
    classical have nh : ¬ WellOrderingRel r r := irrefl_of WellOrderingRel r; split_ifs; rfl
private lemma assembleGenGGRCoeff_pair_spec {B : Type*} (M : CoxeterMatrix B)
    (pair_data : ∀ {r t : B}, r ≠ t → Σ' (_ : GenDihedralParam (M r t)) (_ : ℂˣ), ℂˣ)
    {r t : B} (hrt : r ≠ t) : (∃ (_ : WellOrderingRel r t) (hne : r ≠ t),
      (assembleGenGGRCoeff M pair_data).δ hrt = (pair_data hne).1 ∧
      (assembleGenGGRCoeff M pair_data).a r t = (pair_data hne).2.1 ∧
      (assembleGenGGRCoeff M pair_data).a t r = (pair_data hne).2.2) ∨
    (∃ (_ : WellOrderingRel t r) (hne : t ≠ r),
      (assembleGenGGRCoeff M pair_data).δ hrt = ((pair_data hne).1).swap.cast (M.symmetric t r) ∧
      (assembleGenGGRCoeff M pair_data).a r t = (pair_data hne).2.2 ∧
      (assembleGenGGRCoeff M pair_data).a t r = (pair_data hne).2.1) := by
  classical rcases trichotomous_of WellOrderingRel r t with h | heq | h
  · have nh := asymm_of WellOrderingRel h
    refine Or.inl ⟨h, hrt, ?_, ?_, ?_⟩ <;> (dsimp only [assembleGenGGRCoeff]; split_ifs; rfl)
  · exact absurd heq hrt
  · have nh := asymm_of WellOrderingRel h
    refine Or.inr ⟨h, hrt.symm, ?_, ?_, ?_⟩ <;> (dsimp only [assembleGenGGRCoeff]; split_ifs; rfl)

theorem exists_genGgrCoeff_intertwine_linearCombination (cs : CoxeterSystem M W)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ W V}
    {α : B → V} (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s))
    (pair_data : ∀ {r t : B}, r ≠ t → ∃ (p : GenDihedralParam (M r t)) (a_r a_t : ℂˣ),
        ρ (cs.simple r) (α t) = α t + (((a_r : ℂ) / (a_t : ℂ)) * dihedralCoeff p) • α r ∧
        ρ (cs.simple t) (α r) = α r + (((a_t : ℂ) / (a_r : ℂ)) * dihedralCoeff p.swap) • α t) :
    ∃ c : GenGGRCoeff M, ∀ g : W,
      Finsupp.linearCombination ℂ α ∘ₗ genGGRRep cs c g =
        ρ g ∘ₗ Finsupp.linearCombination ℂ α := by
  classical
  let pd : ∀ {r t : B}, r ≠ t → Σ' (_ : GenDihedralParam (M r t)) (_ : ℂˣ), ℂˣ := fun hrt ↦
    ⟨(pair_data hrt).choose, (pair_data hrt).choose_spec.choose,
      (pair_data hrt).choose_spec.choose_spec.choose⟩
  let c := assembleGenGGRCoeff M pd; have hpair : ∀ {r t : B} (hrt : r ≠ t),
      ρ (cs.simple r) (α t) = α t +
        (((c.a r t : ℂ) / (c.a t r : ℂ)) * dihedralCoeff (c.δ hrt)) • α r := fun {r t} hrt ↦ by
    rcases assembleGenGGRCoeff_pair_spec M pd hrt with
      ⟨_, hne, hδ, ha1, ha2⟩ | ⟨_, hne, hδ, ha1, ha2⟩
    · rw [hδ, ha1, ha2]; exact (pair_data hne).choose_spec.choose_spec.choose_spec.1
    · rw [hδ, dihedralCoeff_cast, ha1, ha2]
      exact (pair_data hne).choose_spec.choose_spec.choose_spec.2
  refine ⟨c, fun g ↦ cs.simple_induction
    (p := fun y ↦
      Finsupp.linearCombination ℂ α ∘ₗ genGGRRep cs c y = ρ y ∘ₗ Finsupp.linearCombination ℂ α) g
    (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ by
      simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne,
        Finsupp.linearCombination_single, one_smul, genGGRRep_simple]
      by_cases hrt : r = t
      · subst hrt; simp [(hα r).apply_self]
      · simp [genSimpleEnd_single_of_ne c hrt, hpair hrt])
    (by simp [Module.End.one_eq_id])
    (fun w₁ w₂ h₁ h₂ ↦ by
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])⟩

/-- Every generalized geometric representation on a basis `b` is intertwined via `b.repr` with
`genGGRRep cs c` for some `c : GenGGRCoeff M` (without assuming `M r t ≠ 0`). -/
theorem exists_genGgrCoeff_of_basis (cs : CoxeterSystem M W) {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ W V} (b : Module.Basis B ℂ V)
    (hb : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (b s)) : ∃ c : GenGGRCoeff M,
      ∀ g, b.repr.toLinearMap ∘ₗ ρ g = genGGRRep cs c g ∘ₗ b.repr.toLinearMap := by
  obtain ⟨c, hint⟩ := exists_genGgrCoeff_intertwine_linearCombination cs hb fun {r t} hrt ↦ by
    obtain ⟨p, a_r, a_t, ψ, hψr, hψt⟩ := exists_repOfParam_equiv_pairSubrepresentation cs hrt
      (hb r) (hb t) (linearIndependent_pair_of_basis b hrt)
    exact ⟨p, a_r, a_t, pair_action_of_equiv_repOfParam cs ψ hψr hψt⟩
  refine ⟨c, fun g ↦ b.ext fun t ↦ b.repr.symm.injective ?_⟩
  have h1 := LinearMap.congr_fun (hint g) (Finsupp.single t 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.linearCombination_single,
    one_smul, Module.Basis.repr_symm_apply, Module.Basis.repr_self] at h1 ⊢
  rw [Module.Basis.linearCombination_repr]; exact h1.symm

/-- Any generalized geometric representation is equivalent to `genGGRRep cs c` for some
`c : GenGGRCoeff M` (without assuming `M r t ≠ 0`). -/
theorem exists_genGgrCoeff_equiv_of_isGeneralizedGeometricRep (cs : CoxeterSystem M W)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ W V}
    (hρ : IsGeneralizedGeometricRep cs ρ) :
    ∃ c : GenGGRCoeff M, Nonempty (ρ.Equiv (genGGRRep cs c)) := by
  obtain ⟨b, hb⟩ := isGeneralizedGeometricRep_iff.mp hρ
  obtain ⟨c, hc⟩ := exists_genGgrCoeff_of_basis cs b hb
  exact ⟨c, ⟨Representation.Equiv.mk b.repr hc⟩⟩

end GenGGRConstruction

end Papers.arxiv_2306_12846
