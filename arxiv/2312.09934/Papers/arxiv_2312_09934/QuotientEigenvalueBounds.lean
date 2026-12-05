module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnat Masalkar, Anil Khairnar, Anita
   Lande, Lata Kadam, "On spectrum of the zero-divisor graph of matrix ring", arXiv:2312.09934,
   https://arxiv.org/abs/2312.09934. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09934.Defs
public import Papers.arxiv_2312_09934.EigenvalueBounds
public import Papers.arxiv_2312_09934.ProjLineEigenvalues
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Section 3 Weyl Eigenvalue Bounds and Counterexamples (`arXiv:2312.09934` §3.2)

This module completes the formalization of the Section 3 Main Proposition of
Masalkar–Khairnar–Lande–Kadam, *"On spectrum of the zero-divisor graph of matrix ring"*
(`arXiv:2312.09934v1`, lines 600–647):

1. **Antisymmetric subspace multiplicity & `ℤ_2` exact spectrum**: identifies the bottom `n + 1`
   eigenvalues `-(n + 1)` of `T + A(H)` and `-n(n + 1)` of `(n - 1) • diagNilp F + n • A(H)` via
   explicit orthogonal `n + 1`-dimensional invariant subspaces, and computes the exact `9 × 9`
   characteristic polynomial and spectrum of `diagT (ZMod 2) + A(H)`.
2. **Section 3 Main Proposition (`T + A(H)`)**: proves all 7 valid bounds `(1), (3), (4), (5),
   (6), (9), (10)` for every finite field `F` (`1 ≤ n`), exhibits concrete counterexamples on
   `F = ZMod 2` (`n = 1`) refuting `(2), (7), (8)` (and on all `2 ≤ n` for `(8)`), and proves the
   repaired Weyl bounds across all 10 index ranges.
3. **True Cardoso quotient (`(n - 1) • diagNilp F + n • A(H)`)**: proves two-sided Weyl
   eigenvalue bounds across all index ranges for every finite field `F` with `2 ≤ n`.
-/

namespace Papers.arxiv_2312_09934

public section

open scoped Matrix Polynomial

/-! ### 3. Antisymmetric Eigenvalue Multiplicity and `ZMod 2` Exact Spectrum -/

section SubspaceMultiplicityAndZModTwo

private def zeroSumFun (P : Type*) [Fintype P] : Submodule ℝ (P → ℝ) where
  carrier := {z | ∑ p : P, z p = 0}
  add_mem' {a b} ha hb := by
    change ∑ p : P, (a p + b p) = 0; rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by change ∑ _p : P, (0 : ℝ) = 0; simp
  smul_mem' c {a} ha := by
    change ∑ p : P, c * a p = 0; rw [← Finset.mul_sum, ha, mul_zero]

private def altLiftLin (P : Type*) [Fintype P] : zeroSumFun P →ₗ[ℝ] (P × P → ℝ) where
  toFun z x := z.1 x.2 - z.1 x.1
  map_add' _ _ := by ext ⟨p, q⟩; simp [sub_eq_add_neg]; ring
  map_smul' _ _ := by ext ⟨p, q⟩; simp; ring

private lemma finrank_zeroSumFun (P : Type*) [Fintype P] [Nonempty P] :
    Module.finrank ℝ (zeroSumFun P) = Fintype.card P - 1 := by
  classical
  let sumMap : (P → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ∑ p : P, z p
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c z ↦ by simp [Finset.mul_sum] }
  have hrange : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.mpr fun c ↦
    ⟨fun p ↦ if p = Classical.arbitrary P then c else 0, by simp [sumMap]⟩
  have hker : LinearMap.ker sumMap = zeroSumFun P := rfl
  have hdim := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrange, hker, finrank_top, Module.finrank_self, Module.finrank_pi] at hdim
  exact Nat.eq_sub_of_add_eq' hdim

private lemma altLiftLin_injective (P : Type*) [Fintype P] [Nonempty P] :
    Function.Injective (altLiftLin P) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hconst : ∀ p q : P, z.1 q = z.1 p := fun p q ↦ sub_eq_zero.mp (congrFun hz (p, q))
  ext p
  have hsum : ∑ q : P, z.1 q = (Fintype.card P : ℝ) * z.1 p := by
    rw [Finset.sum_congr rfl (fun q _ ↦ hconst p q), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hcard : (Fintype.card P : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
  exact (mul_eq_zero.mp (by rw [← hsum, z.2])).resolve_left hcard

private lemma adjMatrix_projLineGraph_mulVec_altLift (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (z : zeroSumFun (Option F)) :
    ((projLineGraph F).adjMatrix ℝ) *ᵥ (altLiftLin (Option F) z) =
      (-((fieldOrderPred F + 1 : ℕ) : ℝ)) • (altLiftLin (Option F) z) := by
  let P := Option F
  have hm : (Fintype.card P : ℝ) = (fieldOrderPred F : ℝ) + 2 := by
    rw [Fintype.card_option, ← fieldOrderPred_add_one F]; push_cast; ring
  have hz : ∑ a : P, z.1 a = 0 := z.2
  ext ⟨p, q⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have h1 :
      ∑ a : P, ∑ b : P, (projLineGraph F).adjMatrix ℝ (p, q) (a, b) *
        (altLiftLin P z) (a, b) =
      ∑ a : P, ∑ b : P,
        ((if p = b then z.1 b - z.1 a else 0) +
         (if q = a then z.1 b - z.1 a else 0) -
         (if a = q ∧ b = p then z.1 b - z.1 a else 0)) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply, projLineGraph_adj, altLiftLin, LinearMap.coe_mk,
      AddHom.coe_mk, ne_eq, Prod.mk.injEq]
    by_cases hpb : p = b <;> by_cases hqa : q = a <;> by_cases hpq : p = q <;>
      simp_all [eq_comm]
  rw [h1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ha : ∑ a : P, ∑ b : P, (if p = b then z.1 b - z.1 a else 0) =
      (Fintype.card P : ℝ) * z.1 p := by simp [hz]
  have hb : ∑ a : P, ∑ b : P, (if q = a then z.1 b - z.1 a else 0) =
      -(Fintype.card P : ℝ) * z.1 q := by rw [Finset.sum_comm]; simp [hz]
  have hc : ∑ a : P, ∑ b : P, (if a = q ∧ b = p then z.1 b - z.1 a else 0) =
      z.1 p - z.1 q := by simp only [ite_and]; simp
  rw [ha, hb, hc, hm]
  simp only [altLiftLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

private lemma diagonal_mulVec_altLift {P : Type*} [Fintype P] [DecidableEq P]
    (d : P × P → ℝ) (hd : ∀ p q : P, p ≠ q → d (p, q) = 0) (z : zeroSumFun P) :
    Matrix.diagonal d *ᵥ (altLiftLin P z) = 0 := by
  ext ⟨p, q⟩
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : (p, q) = y
  · subst hy; by_cases hpq : p = q
    · subst hpq; simp [altLiftLin]
    · simp [hd p q hpq]
  · simp [hy]

private lemma hermEigOneBased_eq_of_altLift_eig (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {M : Matrix (Option F × Option F) (Option F × Option F) ℝ} (hM : M.IsHermitian) (c : ℝ)
    (hc_sub : ∀ z : zeroSumFun (Option F),
      M *ᵥ (altLiftLin (Option F) z) = c • (altLiftLin (Option F) z))
    (hc_low : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ Fintype.card (Option F × Option F)),
      c ≤ hermEigOneBased hM j hj1 hjN)
    {i : ℕ} (hi_lo : (fieldOrderPred F + 2) ^ 2 - fieldOrderPred F ≤ i)
    (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased hM i hi1 hiN = c := by
  set n := fieldOrderPred F
  let W : Submodule ℝ (Option F × Option F → ℝ) := LinearMap.range (altLiftLin (Option F))
  have hW_dim : Module.finrank ℝ W = n + 1 := by
    rw [LinearMap.finrank_range_of_inj (altLiftLin_injective (Option F)),
      finrank_zeroSumFun (Option F), Fintype.card_option, ← fieldOrderPred_add_one F]
    omega
  have hW_inv : ∀ x ∈ W, M.mulVecLin x ∈ W := by
    rintro _ ⟨z, rfl⟩; exact ⟨c • z, by rw [map_smul, Matrix.mulVecLin_apply, hc_sub z]⟩
  let Worth : Submodule ℝ (Option F × Option F → ℝ) :=
    { carrier := {y | ∀ x ∈ W, dotProduct x y = 0}
      add_mem' := fun ha hb x hx ↦ by rw [dotProduct_add, ha x hx, hb x hx, add_zero]
      zero_mem' := fun x _ ↦ dotProduct_zero x
      smul_mem' := fun r _ ha x hx ↦ by rw [dotProduct_smul, ha x hx, smul_eq_mul, mul_zero] }
  have hWorth_inv : ∀ y ∈ Worth, M.mulVecLin y ∈ Worth := by
    intro y hy x hx
    rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hM.isSymm.eq]
    rcases hx with ⟨z, rfl⟩
    rw [hc_sub z, smul_dotProduct, hy _ ⟨z, rfl⟩, smul_eq_mul, mul_zero]
  have hdisj : Disjoint W Worth := by
    rw [Submodule.disjoint_def]
    intro x hxW hxWorth
    have h0 : ∑ a : Option F × Option F, x a * x a = 0 := hxWorth x hxW
    ext a
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ mul_self_nonneg (x b))).mp h0 a (Finset.mem_univ a))
  let φ : (Option F × Option F → ℝ) →ₗ[ℝ] (W →ₗ[ℝ] ℝ) :=
    { toFun := fun y ↦
        { toFun := fun x ↦ dotProduct x.1 y
          map_add' := fun x₁ x₂ ↦ add_dotProduct x₁.1 x₂.1 y
          map_smul' := fun r x ↦ smul_dotProduct r x.1 y }
      map_add' := fun y₁ y₂ ↦ by ext x; exact dotProduct_add x.1 y₁ y₂
      map_smul' := fun r y ↦ by ext x; exact dotProduct_smul r x.1 y }
  have hdim_sum : Module.finrank ℝ (W ⊔ Worth : Submodule ℝ (Option F × Option F → ℝ)) =
      Module.finrank ℝ (Option F × Option F → ℝ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [(by ext y; simp [φ, Worth, LinearMap.ext_iff] : LinearMap.ker φ = Worth)] at h1
    have h2 : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ W :=
      (Submodule.finrank_le _).trans
        (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one])
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq W Worth
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h3
    have h4 : Module.finrank ℝ (W ⊔ Worth : Submodule ℝ (Option F × Option F → ℝ)) ≤
        Module.finrank ℝ (Option F × Option F → ℝ) := Submodule.finrank_le _
    omega
  have hcompl : IsCompl W Worth :=
    ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hdim_sum)⟩
  have hW_res : M.mulVecLin.restrict hW_inv = c • (1 : Module.End ℝ W) := by
    ext ⟨x, hx⟩ a; rcases hx with ⟨z, rfl⟩; exact congrFun (hc_sub z) a
  have hdvd : (Polynomial.X - Polynomial.C c) ^ (n + 1) ∣ M.charpoly := by
    refine ⟨(M.mulVecLin.restrict hWorth_inv).charpoly, ?_⟩
    rw [← Matrix.charpoly_mulVecLin M,
      LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin hcompl hW_inv hWorth_inv,
      hW_res, LinearMap.charpoly_smul_one, hW_dim]
  have hroots_le : Multiset.replicate (n + 1) c ≤
      Multiset.map hM.eigenvalues₀ Finset.univ.val := by
    have hle := Polynomial.roots.le_of_dvd (Matrix.charpoly_monic M).ne_zero hdvd
    rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      hM.roots_charpoly_eq_eigenvalues₀] at hle
    simpa using hle
  have hcount : n + 1 ≤ (Finset.univ.filter (fun k : Fin (Fintype.card (Option F × Option F)) ↦
      hM.eigenvalues₀ k = c)).card := by
    have hc := Multiset.le_iff_count.mp hroots_le c
    rw [Multiset.count_replicate_self, Multiset.count_map] at hc
    rw [(by ext k; simp [eq_comm] : Finset.univ.filter (fun k :
      Fin (Fintype.card (Option F × Option F)) ↦ hM.eigenvalues₀ k = c) =
      Finset.univ.filter (fun k ↦ c = hM.eigenvalues₀ k))]
    simpa [Finset.card_def] using hc
  apply le_antisymm _ (hc_low i hi1 hiN)
  by_contra! hgt
  have hsub : Finset.univ.filter (fun k : Fin (Fintype.card (Option F × Option F)) ↦
      hM.eigenvalues₀ k = c) ⊆
      Finset.univ.filter (fun k : Fin (Fintype.card (Option F × Option F)) ↦ i ≤ k.1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_contra! hlt
    have hk' : hermEigOneBased hM (k.1 + 1) (by omega) (by omega) = c := by
      simpa [hermEigOneBased_def] using hk
    have hanti := hermEigOneBased_antitone hM (by omega) (by omega) hi1 hiN (by omega : k.1 + 1 ≤ i)
    exact (lt_of_lt_of_le hgt hanti).ne hk'.symm
  have hcard_tail : (Finset.univ.filter (fun k : Fin (Fintype.card (Option F × Option F)) ↦
      i ≤ k.1)).card ≤ n := by
    have hlt_card : (Finset.univ.filter (fun k : Fin (Fintype.card (Option F × Option F)) ↦
        k.1 < i)).card = i := by
      let e : Fin i ≃ {k : Fin (Fintype.card (Option F × Option F)) // k.1 < i} :=
        { toFun := fun j ↦ ⟨⟨j.1, by omega⟩, j.2⟩, invFun := fun k ↦ ⟨k.1.1, k.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
    rw [show Finset.univ.filter (fun k : Fin (Fintype.card (Option F × Option F)) ↦ i ≤ k.1) =
      (Finset.univ.filter (fun k ↦ k.1 < i))ᶜ by ext k; simp,
      Finset.card_compl, Fintype.card_fin, hlt_card, card_projLineVerts F]
    change (n + 2) ^ 2 - i ≤ n
    omega
  have := le_trans hcount (le_trans (Finset.card_le_card hsub) hcard_tail)
  omega

/-- For every finite field `F` (`n = fieldOrderPred F ≥ 1`), the bottom `n + 1` eigenvalues of
`diagT F + (projLineGraph F).adjMatrix ℝ` all equal `-(n + 1)`. -/
theorem hermEigOneBased_diagT_add_adj_bottom_locus (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {i : ℕ}
    (hi_lo : (fieldOrderPred F + 2) ^ 2 - fieldOrderPred F ≤ i)
    (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F)) i hi1 hiN =
      -((fieldOrderPred F + 1 : ℕ) : ℝ) := by
  have hN := card_projLineVerts F
  have hdiag : diagT F = Matrix.diagonal
      (fun x : Option F × Option F ↦ if x.1 ≠ none ∧ x.1 ≠ some 0 ∧ x.1 = x.2 then 1 else 0) := by
    ext x y; by_cases hxy : x = y <;> simp [hxy]
  refine hermEigOneBased_eq_of_altLift_eig F
    ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
    (-((fieldOrderPred F + 1 : ℕ) : ℝ))
    (fun z ↦ by
      rw [Matrix.add_mulVec, hdiag,
        diagonal_mulVec_altLift _ (fun p q hpq ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hpq),
        adjMatrix_projLineGraph_mulVec_altLift, zero_add])
    (fun j hj1 hjN ↦ ?_) hi_lo hi1 hiN
  have hw := weyl_eigenvalue_inequality (isHermitian_diagT F) (isHermitian_projLineGraph F)
    (i := j) (j := 1) (k := j) (l := Fintype.card (Option F × Option F))
    (h := Fintype.card (Option F × Option F))
    hj1 hjN (by omega) (by omega) hj1 hjN (by omega) le_rfl (by omega) le_rfl
    (by omega) (by omega)
  have hT_low : hermEigOneBased (isHermitian_diagT F) (Fintype.card (Option F × Option F))
      (by omega) le_rfl = 0 :=
    hermEigOneBased_diagT_zero_locus F (by rw [hN]; nlinarith) le_rfl
  have hA_low : hermEigOneBased (isHermitian_projLineGraph F) (Fintype.card (Option F × Option F))
      (by omega) le_rfl = -((fieldOrderPred F + 1 : ℕ) : ℝ) :=
    hermEigOneBased_projLineGraph_neg_n_add_one_locus F (by rw [hN]; omega) (by omega) le_rfl
  linarith [hw.1]

/-- For every finite field `F` (`2 ≤ fieldOrderPred F`), the bottom `n + 1` eigenvalues of
the Cardoso quotient `(n - 1) • diagNilp F + n • (projLineGraph F).adjMatrix ℝ` all equal
`-n * (n + 1)`. -/
theorem hermEigOneBased_cardosoQuotient_bottom_locus (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hn2 : 2 ≤ fieldOrderPred F) {i : ℕ}
    (hi_lo : (fieldOrderPred F + 2) ^ 2 - fieldOrderPred F ≤ i)
    (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased
      ((isHermitian_nsmul_real (isHermitian_diagNilp F) (fieldOrderPred F - 1)).add
        (isHermitian_nsmul_real (isHermitian_projLineGraph F) (fieldOrderPred F))) i hi1 hiN =
      -((fieldOrderPred F * (fieldOrderPred F + 1) : ℕ) : ℝ) := by
  have hN := card_projLineVerts F
  have hdiag : diagNilp F = Matrix.diagonal
      (fun x : Option F × Option F ↦ if x.1 = x.2 then 1 else 0) := by
    ext x y; by_cases hxy : x = y <;> simp [hxy]
  let hB := isHermitian_nsmul_real (isHermitian_diagNilp F) (fieldOrderPred F - 1)
  let hA := isHermitian_nsmul_real (isHermitian_projLineGraph F) (fieldOrderPred F)
  refine hermEigOneBased_eq_of_altLift_eig F (hB.add hA)
    (-((fieldOrderPred F * (fieldOrderPred F + 1) : ℕ) : ℝ))
    (fun z ↦ by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hdiag,
        diagonal_mulVec_altLift _ (fun p q hpq ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hpq),
        adjMatrix_projLineGraph_mulVec_altLift, smul_zero, zero_add, smul_smul]
      congr 1; push_cast; ring)
    (fun j hj1 hjN ↦ ?_) hi_lo hi1 hiN
  have hw := weyl_eigenvalue_inequality hB hA
    (i := j) (j := 1) (k := j) (l := Fintype.card (Option F × Option F))
    (h := Fintype.card (Option F × Option F))
    hj1 hjN (by omega) (by omega) hj1 hjN (by omega) le_rfl (by omega) le_rfl
    (by omega) (by omega)
  have hB_min : hermEigOneBased hB (Fintype.card (Option F × Option F)) (by omega) le_rfl = 0 := by
    rw [hermEigOneBased_nsmul_of_pos (isHermitian_diagNilp F) (by omega),
      hermEigOneBased_diagNilp_zero_locus F (by rw [hN]; nlinarith) le_rfl, mul_zero]
  have hA_min : hermEigOneBased hA (Fintype.card (Option F × Option F)) (by omega) le_rfl =
      -((fieldOrderPred F * (fieldOrderPred F + 1) : ℕ) : ℝ) := by
    rw [hermEigOneBased_nsmul_of_pos (isHermitian_projLineGraph F) (by omega),
      hermEigOneBased_projLineGraph_neg_n_add_one_locus F (by rw [hN]; omega) (by omega) le_rfl]
    push_cast; ring
  linarith [hw.1]

private def optZMod2ToFin3 : Option (ZMod 2) ≃ Fin 3 where
  toFun | none => 0 | some 0 => 1 | some 1 => 2
  invFun | 0 => none | 1 => some 0 | 2 => some 1
  left_inv | none => rfl | some 0 => rfl | some 1 => rfl
  right_inv | 0 => rfl | 1 => rfl | 2 => rfl

private def fin3ProdFin3EquivFin9 : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun
    | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 2
    | (1, 0) => 3 | (1, 1) => 4 | (1, 2) => 5
    | (2, 0) => 6 | (2, 1) => 7 | (2, 2) => 8
  invFun
    | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2)
    | 3 => (1, 0) | 4 => (1, 1) | 5 => (1, 2)
    | 6 => (2, 0) | 7 => (2, 1) | 8 => (2, 2)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def fin9ToZMod2Vert : Fin 9 ≃ Option (ZMod 2) × Option (ZMod 2) :=
  fin3ProdFin3EquivFin9.symm.trans (Equiv.prodCongr optZMod2ToFin3.symm optZMod2ToFin3.symm)

private def zmod2MatInt : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 1, 1, 1, 0, 0, 1, 0, 0],
    ![1, 0, 0, 1, 1, 1, 1, 0, 0],
    ![1, 0, 0, 1, 0, 0, 1, 1, 1],
    ![1, 1, 1, 0, 1, 0, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0],
    ![0, 1, 0, 0, 1, 0, 1, 1, 1],
    ![1, 1, 1, 0, 0, 1, 0, 0, 1],
    ![0, 0, 1, 1, 1, 1, 0, 0, 1],
    ![0, 0, 1, 0, 0, 1, 1, 1, 1]]

private def zmod2BasisMatInt : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, 1, 0, 1, 0, 6],
    ![-1, 1, -1, 1, 0, 0, 0, 2, 4],
    ![1, -1, -1, 0, 0, 1, 0, 1, 4],
    ![1, 1, 1, -1, 0, 0, 0, 2, 4],
    ![0, 0, 0, 0, -1, 0, 1, 0, 6],
    ![-1, -1, 0, -1, 0, -1, 0, 1, 4],
    ![-1, -1, 1, 0, 0, 1, 0, 1, 4],
    ![1, -1, 0, 1, 0, -1, 0, 1, 4],
    ![0, 2, 0, 0, 0, 0, 0, 0, 4]]

private def zmod2BasisInv60Int : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, -10, 10, 10, 0, -10, -10, 10, 0],
    ![0, 6, -6, 6, 0, -6, -6, -6, 12],
    ![0, -10, -20, 10, 0, -10, 20, 10, 0],
    ![0, 10, -10, -10, 0, -20, 10, 20, 0],
    ![30, 0, 0, 0, -30, 0, 0, 0, 0],
    ![0, 0, 15, 0, 0, -15, 15, -15, 0],
    ![30, 18, -18, 18, 30, -18, -18, -18, -54],
    ![0, 18, -3, 18, 0, -3, -3, -3, -24],
    ![0, -3, 3, -3, 0, 3, 3, 3, 9]]

private def zmod2BlockMatInt : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -14], ![0, 0, 0, 0, 0, 0, 1, 0, 2],
    ![0, 0, 0, 0, 0, 0, 0, 1, 5]]

private lemma zmod2_mul_invBasis_basis_int :
    zmod2BasisInv60Int * zmod2BasisMatInt = (60 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by
  decide

private lemma zmod2_mul_basis_invBasis_int :
    zmod2BasisMatInt * zmod2BasisInv60Int = (60 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by
  decide

private lemma zmod2_conj_mat_int :
    zmod2BasisInv60Int * zmod2MatInt * zmod2BasisMatInt = (60 : ℤ) • zmod2BlockMatInt := by
  decide

private lemma zmod2_charpoly :
    (diagT (ZMod 2) + (projLineGraph (ZMod 2)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) * (Polynomial.X + 2) ^ 2 *
        (Polynomial.X ^ 2 - 2) *
        (Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 - 2 * Polynomial.X + 14) := by
  let P : Matrix (Fin 9) (Fin 9) ℝ := zmod2BasisMatInt.map (Int.castRingHom ℝ)
  let Q : Matrix (Fin 9) (Fin 9) ℝ := ((60 : ℝ)⁻¹) • zmod2BasisInv60Int.map (Int.castRingHom ℝ)
  have hmap60 : ∀ M : Matrix (Fin 9) (Fin 9) ℤ,
      ((60 : ℤ) • M).map (Int.castRingHom ℝ) = (60 : ℝ) • M.map (Int.castRingHom ℝ) :=
    fun M ↦ by
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
        map_zsmul, zsmul_eq_mul, smul_eq_mul, Int.cast_ofNat]
  have hQP : Q * P = 1 := by
    have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) zmod2_mul_invBasis_basis_int
    rw [Matrix.map_mul, hmap60] at h
    ext i j
    simp only [Q, P, Matrix.smul_mul, h, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hPQ : P * Q = 1 := by
    have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) zmod2_mul_basis_invBasis_int
    rw [Matrix.map_mul, hmap60] at h
    ext i j
    simp only [Q, P, Matrix.mul_smul, h, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hreidx_int : (diagT (ZMod 2) + (projLineGraph (ZMod 2)).adjMatrix ℝ).reindex
      fin9ToZMod2Vert.symm fin9ToZMod2Vert.symm = zmod2MatInt.map (Int.castRingHom ℝ) := by
    ext i j
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.map_apply]
    fin_cases i <;> fin_cases j <;>
      simp [fin9ToZMod2Vert, fin3ProdFin3EquivFin9, optZMod2ToFin3, zmod2MatInt]
  have hQAP : Q * (zmod2MatInt.map (Int.castRingHom ℝ)) * P =
      zmod2BlockMatInt.map (Int.castRingHom ℝ) := by
    have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) zmod2_conj_mat_int
    rw [Matrix.map_mul, Matrix.map_mul, hmap60] at h
    ext i j
    simp only [Q, P, Matrix.smul_mul, h, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    ring
  have hcp_block_int : zmod2BlockMatInt.charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) * (Polynomial.X + 2) ^ 2 *
        (Polynomial.X ^ 2 - 2) *
        (Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 - 2 * Polynomial.X + 14) := by
    let B₁Int : Matrix (Fin 4) (Fin 4) ℤ :=
      ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -2, 0], ![0, 0, 0, -2]]
    let B₂₃Int : Matrix (Fin 5) (Fin 5) ℤ :=
      ![![0, 2, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 0, -14], ![0, 0, 1, 0, 2],
        ![0, 0, 0, 1, 5]]
    let B₂Int : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 2], ![1, 0]]
    let B₃Int : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 0, -14], ![1, 0, 2], ![0, 1, 5]]
    have hsplit1Int : zmod2BlockMatInt.reindex
        (finSumFinEquiv (m := 4) (n := 5)).symm (finSumFinEquiv (m := 4) (n := 5)).symm =
        Matrix.fromBlocks B₁Int 0 0 B₂₃Int := by decide
    have hsplit2Int : B₂₃Int.reindex (finSumFinEquiv (m := 2) (n := 3)).symm
        (finSumFinEquiv (m := 2) (n := 3)).symm = Matrix.fromBlocks B₂Int 0 0 B₃Int := by decide
    have h1 :
        B₁Int.charpoly = (Polynomial.X - 1) * (Polynomial.X + 1) * (Polynomial.X + 2) ^ 2 := by
      have hd : B₁Int = Matrix.diagonal ![1, -1, -2, -2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B₁Int]
      rw [hd, Matrix.charpoly_diagonal, Fin.prod_univ_four]
      simp [sub_neg_eq_add]
      ring
    have h2 : B₂Int.charpoly = Polynomial.X ^ 2 - 2 := by
      rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp [B₂Int]
      ring
    have h3 : B₃Int.charpoly =
        Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 - 2 * Polynomial.X + 14 := by
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true]
      simp [B₃Int]
      ring
    rw [← Matrix.charpoly_reindex (finSumFinEquiv (m := 4) (n := 5)).symm, hsplit1Int,
      Matrix.charpoly_fromBlocks_zero₁₂,
      ← Matrix.charpoly_reindex (finSumFinEquiv (m := 2) (n := 3)).symm,
      hsplit2Int, Matrix.charpoly_fromBlocks_zero₁₂, h1, h2, h3]
    ring
  have hcp_block : (zmod2BlockMatInt.map (Int.castRingHom ℝ)).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) * (Polynomial.X + 2) ^ 2 *
        (Polynomial.X ^ 2 - 2) *
        (Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 - 2 * Polynomial.X + 14) := by
    rw [Matrix.charpoly_map, hcp_block_int]
    simp
  rw [← Matrix.charpoly_reindex fin9ToZMod2Vert.symm, hreidx_int]
  calc (zmod2MatInt.map (Int.castRingHom ℝ)).charpoly
      = ((zmod2MatInt.map (Int.castRingHom ℝ)) * 1).charpoly := by rw [mul_one]
    _ = ((zmod2MatInt.map (Int.castRingHom ℝ)) * (P * Q)).charpoly := by rw [hPQ]
    _ = (((zmod2MatInt.map (Int.castRingHom ℝ)) * P) * Q).charpoly := by rw [mul_assoc]
    _ = (Q * ((zmod2MatInt.map (Int.castRingHom ℝ)) * P)).charpoly :=
        Matrix.charpoly_mul_comm _ _
    _ = (Q * (zmod2MatInt.map (Int.castRingHom ℝ)) * P).charpoly := by rw [← mul_assoc]
    _ = (zmod2BlockMatInt.map (Int.castRingHom ℝ)).charpoly := by rw [hQAP]
    _ = _ := hcp_block

private lemma zmod2_exact_eigenvalues :
    ∃ r₁ r₂ r₇ : ℝ,
      4 < r₁ ∧ r₁ < 5 ∧
      (3 / 2 : ℝ) < r₂ ∧ r₂ < 2 ∧
      (-2 : ℝ) < r₇ ∧ r₇ < -3 / 2 ∧
      ∀ (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option (ZMod 2) × Option (ZMod 2))),
        hermEigOneBased ((isHermitian_diagT (ZMod 2)).add (isHermitian_projLineGraph (ZMod 2)))
          i hi1 hiN =
          ([r₁, r₂, Real.sqrt 2, 1, -1, -Real.sqrt 2, r₇, -2, -2])[i - 1]'(by
            have hcard9 : Fintype.card (Option (ZMod 2) × Option (ZMod 2)) = 9 := by
              simp [ZMod.card]
            simp only [List.length_cons, List.length_nil]; omega) := by
  let p₃ : Polynomial ℝ := Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 - 2 * Polynomial.X + 14
  have hp₃_cont : Continuous fun x : ℝ ↦ p₃.eval x := p₃.continuous
  have hp₃_eval (x : ℝ) : p₃.eval x = x ^ 3 - 5 * x ^ 2 - 2 * x + 14 := by simp [p₃]
  obtain ⟨r₇, hr₇_mem, hr₇_root⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -3 / 2)
    hp₃_cont.continuousOn (by rw [hp₃_eval, hp₃_eval]; norm_num : (0 : ℝ) ∈ Set.Ioo _ _)
  obtain ⟨r₂, hr₂_mem, hr₂_root⟩ := intermediate_value_Ioo' (by norm_num : (3 / 2 : ℝ) ≤ 2)
    hp₃_cont.continuousOn (by rw [hp₃_eval, hp₃_eval]; norm_num : (0 : ℝ) ∈ Set.Ioo _ _)
  obtain ⟨r₁, hr₁_mem, hr₁_root⟩ := intermediate_value_Ioo (by norm_num : (4 : ℝ) ≤ 5)
    hp₃_cont.continuousOn (by rw [hp₃_eval, hp₃_eval]; norm_num : (0 : ℝ) ∈ Set.Ioo _ _)
  have hp₃_ne : p₃ ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (4 : ℝ)) h0; rw [hp₃_eval] at this; norm_num at this
  have hp₃_deg : p₃.natDegree ≤ 3 := by dsimp [p₃]; compute_degree!
  have hp₃_roots : p₃.roots = {r₁, r₂, r₇} := by
    have hnd : ([r₁, r₂, r₇] : List ℝ).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨by linarith [hr₁_mem.1, hr₂_mem.2], by linarith [hr₁_mem.1, hr₇_mem.2]⟩,
        ⟨by linarith [hr₂_mem.1, hr₇_mem.2], not_false⟩⟩
    have hle : ({r₁, r₂, r₇} : Multiset ℝ) ≤ p₃.roots := by
      change Multiset.ofList [r₁, r₂, r₇] ≤ p₃.roots
      rw [Multiset.le_iff_count]
      intro x
      have hcount_le : Multiset.count x (Multiset.ofList [r₁, r₂, r₇]) ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr hnd) x
      by_cases hx : x ∈ [r₁, r₂, r₇]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have hroot_x : p₃.IsRoot x := by rcases hx with rfl | rfl | rfl <;> assumption
        have hpos : 1 ≤ p₃.roots.count x :=
          Nat.succ_le_of_lt (Polynomial.count_roots p₃ ▸
            (Polynomial.rootMultiplicity_pos hp₃_ne).mpr hroot_x)
        omega
      · have h0 : Multiset.count x (Multiset.ofList [r₁, r₂, r₇]) = 0 :=
          Multiset.count_eq_zero.mpr hx
        omega
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    calc p₃.roots.card ≤ p₃.natDegree := Polynomial.card_roots' p₃
      _ ≤ 3 := hp₃_deg
      _ = ({r₁, r₂, r₇} : Multiset ℝ).card := by simp
  have hsq2_lo : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsq2_hi : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  let L : List ℝ := [r₁, r₂, Real.sqrt 2, 1, -1, -Real.sqrt 2, r₇, -2, -2]
  have hroots_all :
      (diagT (ZMod 2) + (projLineGraph (ZMod 2)).adjMatrix ℝ).charpoly.roots =
        Multiset.ofList L := by
    rw [zmod2_charpoly]
    have hq_roots : (Polynomial.X ^ 2 - 2 : Polynomial ℝ).roots = {Real.sqrt 2, -Real.sqrt 2} := by
      have h2 : (Polynomial.X ^ 2 - 2 : Polynomial ℝ) =
          Polynomial.X ^ 2 - Polynomial.C 0 * Polynomial.X - Polynomial.C 2 := by
        simp [Polynomial.C_ofNat]
      rw [h2, roots_quad_of_pos_disc 0 2 (by norm_num)]
      have hsq8 : Real.sqrt (0 ^ 2 + 4 * 2) / 2 = Real.sqrt 2 := by
        have : (0 : ℝ) ^ 2 + 4 * 2 = 2 ^ 2 * 2 := by norm_num
        rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
      have hsq8n : (0 - Real.sqrt (0 ^ 2 + 4 * 2)) / 2 = -Real.sqrt 2 := by linarith
      rw [zero_add, hsq8, hsq8n]
    have hm1 : (Polynomial.X - 1 : Polynomial ℝ).Monic := Polynomial.monic_X_sub_C 1
    have hm2 : (Polynomial.X + 1 : Polynomial ℝ).Monic := by
      rw [show (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1 : ℝ) by
        simp [sub_eq_add_neg]]; exact Polynomial.monic_X_sub_C _
    have hm3 : ((Polynomial.X + 2 : Polynomial ℝ) ^ 2).Monic := by
      rw [show (Polynomial.X + 2 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-2 : ℝ) by
        simp [sub_eq_add_neg, Polynomial.C_ofNat]]; exact (Polynomial.monic_X_sub_C _).pow 2
    have hm4 : (Polynomial.X ^ 2 - 2 : Polynomial ℝ).Monic := by
      rw [sub_eq_add_neg]; exact Polynomial.monic_X_pow_add (by compute_degree!)
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm1.ne_zero
      hm2.ne_zero) hm3.ne_zero) hm4.ne_zero) hp₃_ne),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hm1.ne_zero hm2.ne_zero)
        hm3.ne_zero) hm4.ne_zero),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hm1.ne_zero hm2.ne_zero) hm3.ne_zero),
      Polynomial.roots_mul (mul_ne_zero hm1.ne_zero hm2.ne_zero),
      show (Polynomial.X - 1 : Polynomial ℝ).roots = {1} by
        simpa using Polynomial.roots_X_sub_C (1 : ℝ),
      show (Polynomial.X + 1 : Polynomial ℝ).roots = {-1} by
        rw [show (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1 : ℝ) by simp]
        exact Polynomial.roots_X_sub_C (-1 : ℝ),
      show ((Polynomial.X + 2 : Polynomial ℝ) ^ 2).roots = Multiset.replicate 2 (-2) by
        rw [show (Polynomial.X + 2 : Polynomial ℝ) =
            Polynomial.X - Polynomial.C (-2 : ℝ) by simp [Polynomial.C_ofNat],
          Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton],
      hq_roots, hp₃_roots]
    change ({1} : Multiset ℝ) + {-1} + Multiset.replicate 2 (-2) + {Real.sqrt 2, -Real.sqrt 2} +
      {r₁, r₂, r₇} =
      ({r₁, r₂, Real.sqrt 2, 1, -1, -Real.sqrt 2, r₇, -2, -2} : Multiset ℝ)
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.insert_eq_cons,
      ← Multiset.singleton_add, add_zero]
    ac_rfl
  have hsorted : L.Pairwise (· ≥ ·) := by
    simp only [L, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ h ↦ h.elim⟩
    all_goals linarith [hr₁_mem.1, hr₁_mem.2, hr₂_mem.1, hr₂_mem.2, hr₇_mem.1, hr₇_mem.2]
  have hlen : L.length = Fintype.card (Option (ZMod 2) × Option (ZMod 2)) := by
    have hcard9 : Fintype.card (Option (ZMod 2) × Option (ZMod 2)) = 9 := by simp [ZMod.card]
    simp only [L, List.length_cons, List.length_nil]; omega
  refine ⟨r₁, r₂, r₇, hr₁_mem.1, hr₁_mem.2, hr₂_mem.1, hr₂_mem.2, hr₇_mem.1, hr₇_mem.2,
    fun i hi1 hiN ↦ ?_⟩
  exact hermEigOneBased_eq_getElem_of_roots_eq _ L hlen hsorted hroots_all i hi1 hiN

private lemma hermEigOneBased_diagT_add_adj_of_order_one (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hn1 : fieldOrderPred F = 1) (m : ℕ) (hm1 : 1 ≤ m)
    (hmN : m ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F)) m hm1 hmN =
      hermEigOneBased ((isHermitian_diagT (ZMod 2)).add (isHermitian_projLineGraph (ZMod 2)))
        m hm1 (by rw [card_projLineVerts F, hn1] at hmN; exact hmN) := by
  have hcardF : Fintype.card F = 2 := by have := fieldOrderPred_add_one F; omega
  have huniv : (Finset.univ : Finset F) = {0, 1} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ ({0, 1} : Finset F))
      (by simp [Finset.card_pair (zero_ne_one' F), hcardF])).symm
  have hF01 : ∀ y : F, y = 0 ∨ y = 1 := fun y ↦ by
    simpa using (show y ∈ ({0, 1} : Finset F) from huniv ▸ Finset.mem_univ y)
  have huniv₂ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hZ01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
    simpa using (show a ∈ ({0, 1} : Finset (ZMod 2)) from huniv₂ ▸ Finset.mem_univ a)
  let f : ZMod 2 → F := fun a ↦ if a = 0 then 0 else 1
  have hf0 : f 0 = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hf1 : f 1 = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases hZ01 a with rfl | rfl <;> rcases hZ01 b with rfl | rfl
    · rfl
    · rw [hf0, hf1] at hab; exact absurd hab zero_ne_one
    · rw [hf0, hf1] at hab; exact absurd hab one_ne_zero
    · rfl
  have h11 : (1 : F) + 1 = 0 := by
    rcases hF01 ((1 : F) + 1) with h0 | h1
    · exact h0
    · exfalso; exact one_ne_zero (add_left_cancel (h1.trans (add_zero (1 : F)).symm))
  have hz11 : (1 : ZMod 2) + 1 = 0 := by decide
  let e : ZMod 2 ≃+* F :=
    { Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by simp [hcardF]⟩) with
      map_mul' := fun a b ↦ by
        rcases hZ01 a with rfl | rfl <;> rcases hZ01 b with rfl | rfl <;>
          simp [hf0, hf1]
      map_add' := fun a b ↦ by
        rcases hZ01 a with rfl | rfl <;> rcases hZ01 b with rfl | rfl <;>
          simp [hf0, hf1, hz11, h11] }
  let σ : Option (ZMod 2) × Option (ZMod 2) ≃ Option F × Option F :=
    Equiv.prodCongr (Equiv.optionCongr e.toEquiv) (Equiv.optionCongr e.toEquiv)
  have hreidx : (diagT F + (projLineGraph F).adjMatrix ℝ).reindex σ.symm σ.symm =
      diagT (ZMod 2) + (projLineGraph (ZMod 2)).adjMatrix ℝ := by
    ext x y
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.add_apply,
      SimpleGraph.adjMatrix_apply, projLineGraph_adj]
    by_cases hxy : x = y
    · subst hxy
      have h0 : (σ x).1 = some 0 ↔ x.1 = some 0 := by
        rcases x with ⟨_ | a, _⟩ <;> simp [σ, map_eq_zero_iff e e.injective]
      have hn0 : (σ x).1 = none ↔ x.1 = none := by rcases x with ⟨_ | a, _⟩ <;> simp [σ]
      have h12 : (σ x).1 = (σ x).2 ↔ x.1 = x.2 := by
        rcases x with ⟨_ | a, _ | b⟩ <;> simp [σ, e.injective.eq_iff]
      simp [h0, hn0, h12]
    · have hsxy : σ x ≠ σ y := σ.injective.ne hxy
      have h1 : (σ x).1 = (σ y).2 ↔ x.1 = y.2 := by
        rcases x with ⟨_ | a, _⟩ <;> rcases y with ⟨_, _ | b⟩ <;> simp [σ, e.injective.eq_iff]
      have h2 : (σ x).2 = (σ y).1 ↔ x.2 = y.1 := by
        rcases x with ⟨_, _ | a⟩ <;> rcases y with ⟨_ | b, _⟩ <;> simp [σ, e.injective.eq_iff]
      simp [hxy, hsxy, h1, h2]
  have hcp : (diagT F + (projLineGraph F).adjMatrix ℝ).charpoly =
      (diagT (ZMod 2) + (projLineGraph (ZMod 2)).adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_reindex σ.symm, hreidx]
  let hMF := (isHermitian_diagT F).add (isHermitian_projLineGraph F)
  let hM₂ := (isHermitian_diagT (ZMod 2)).add (isHermitian_projLineGraph (ZMod 2))
  have h1 := hMF.sort_roots_charpoly_eq_eigenvalues₀
  have h2 := hM₂.sort_roots_charpoly_eq_eigenvalues₀
  rw [hcp] at h1
  have hget := congrArg (fun l : List ℝ ↦ l[m - 1]?.getD 0) (h1.symm.trans h2)
  have hF : (List.ofFn hMF.eigenvalues₀)[m - 1]?.getD 0 = hermEigOneBased hMF m hm1 hmN := by
    rw [List.getElem?_ofFn]; split_ifs with hlt
    · exact (hermEigOneBased_def hMF m hm1 hmN).symm
    · exact absurd (by omega) hlt
  have hm9' : m ≤ Fintype.card (Option (ZMod 2) × Option (ZMod 2)) := by
    rw [card_projLineVerts F, hn1] at hmN; exact hmN
  have hZ : (List.ofFn hM₂.eigenvalues₀)[m - 1]?.getD 0 =
      hermEigOneBased hM₂ m hm1 hm9' := by
    rw [List.getElem?_ofFn]; split_ifs with hlt
    · exact (hermEigOneBased_def hM₂ m hm1 hm9').symm
    · exact absurd (by omega) hlt
  exact hF.symm.trans (hget.trans hZ)

end SubspaceMultiplicityAndZModTwo

/-! ### 4. Section 3 Main Proposition (`T + A(H)`) and Cardoso Quotient Bounds -/

section MainPropositionAndCardoso

private lemma le_diagT_add_adj (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_projLineGraph F) i hi1 hiN ≤
      hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F)) i hi1 hiN := by
  have hN : Fintype.card (Option F × Option F) = (fieldOrderPred F + 2) ^ 2 :=
    card_projLineVerts F
  have hw := weyl_eigenvalue_inequality (isHermitian_diagT F) (isHermitian_projLineGraph F)
    (i := i) (j := 1) (k := i) (l := Fintype.card (Option F × Option F)) (h := i)
    hi1 hiN (by omega) (by omega) hi1 hiN (by omega) le_rfl (by omega) hiN (by omega) (by omega)
  have hT_bot : hermEigOneBased (isHermitian_diagT F) (Fintype.card (Option F × Option F))
      (by omega) le_rfl = 0 :=
    hermEigOneBased_diagT_zero_locus F (by rw [hN]; nlinarith) le_rfl
  linarith [hw.1]

private lemma diagT_add_adj_le_of_one_T (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i k : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F))
    (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card (Option F × Option F)) (hki : k ≤ i) :
    hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F)) i hi1 hiN ≤
      1 + hermEigOneBased (isHermitian_projLineGraph F) k hk1 hkN := by
  have hw := weyl_eigenvalue_inequality (isHermitian_diagT F) (isHermitian_projLineGraph F)
    (i := i) (j := 1) (k := k) (l := Fintype.card (Option F × Option F)) (h := i)
    hi1 hiN le_rfl (by omega) hk1 hkN (by omega) le_rfl hi1 hiN (by omega) (by omega)
  have hT_top : hermEigOneBased (isHermitian_diagT F) 1 le_rfl (by omega) = 1 :=
    hermEigOneBased_diagT_one_locus F le_rfl (one_le_fieldOrderPred F) (by omega)
  linarith [hw.2]

private lemma diagT_add_adj_le_of_zero_T (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i k : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F))
    (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card (Option F × Option F))
    (hki : fieldOrderPred F + k ≤ i) :
    hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F)) i hi1 hiN ≤
      hermEigOneBased (isHermitian_projLineGraph F) k hk1 hkN := by
  have hjN : fieldOrderPred F + 1 ≤ Fintype.card (Option F × Option F) := by omega
  have hw := weyl_eigenvalue_inequality (isHermitian_diagT F) (isHermitian_projLineGraph F)
    (i := i) (j := fieldOrderPred F + 1) (k := k) (l := Fintype.card (Option F × Option F))
    (h := i) hi1 hiN (by omega) hjN hk1 hkN (by omega) le_rfl hi1 hiN (by omega) (by omega)
  have hT_j : hermEigOneBased (isHermitian_diagT F) (fieldOrderPred F + 1) (by omega) hjN = 0 :=
    hermEigOneBased_diagT_zero_locus F le_rfl hjN
  linarith [hw.2]

/-- **Section 3 Main Proposition, Bound (1)**: for every finite field `F` (`n = |F| - 1 ≥ 1`),
`n + 1 ≤ α_1 ≤ 2n + 4` where `α_1` is the largest eigenvalue of `T + A(H)`. -/
theorem section3_mainProp_bound1 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h1 : 1 ≤ Fintype.card (Option F × Option F)) :
    (fieldOrderPred F : ℝ) + 1 ≤
        hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F)) 1 le_rfl h1 ∧
      hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F)) 1 le_rfl h1 ≤
        2 * (fieldOrderPred F : ℝ) + 4 := by
  have hn : 1 ≤ fieldOrderPred F := one_le_fieldOrderPred F
  have hn' : (1 : ℝ) ≤ (fieldOrderPred F : ℝ) := Nat.one_le_cast.mpr hn
  obtain ⟨hr_lo, hr_hi⟩ := projLineRoot1Pos_bounds hn
  have hA := hermEigOneBased_projLineGraph_one F h1
  refine ⟨by linarith [le_diagT_add_adj F le_rfl h1],
    by linarith [diagT_add_adj_le_of_one_T F le_rfl h1 le_rfl h1 le_rfl]⟩

/-- **Section 3 Main Proposition, Bound (3)**: for every finite field `F` (`n = |F| - 1 ≥ 1`),
`1 ≤ α_{n + 2} ≤ n + 1`. -/
theorem section3_mainProp_bound3 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hiN : fieldOrderPred F + 2 ≤ Fintype.card (Option F × Option F)) :
    (1 : ℝ) ≤ hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        (fieldOrderPred F + 2) (by omega) hiN ∧
      hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        (fieldOrderPred F + 2) (by omega) hiN ≤ (fieldOrderPred F : ℝ) + 1 := by
  have hn : 1 ≤ fieldOrderPred F := one_le_fieldOrderPred F
  have hn' : (1 : ℝ) ≤ (fieldOrderPred F : ℝ) := Nat.one_le_cast.mpr hn
  have hN := card_projLineVerts F
  have h2N : 2 ≤ Fintype.card (Option F × Option F) := by rw [hN, sq]; nlinarith
  obtain ⟨hr_lo, hr_hi⟩ := projLineRoot2Pos_bounds hn
  have hA2 := hermEigOneBased_projLineGraph_two_to_add_two F le_rfl (by omega) h2N
  have hAh := hermEigOneBased_projLineGraph_two_to_add_two F (by omega) le_rfl hiN
  have hup := diagT_add_adj_le_of_zero_T F (k := 2) (by omega) hiN (by omega) h2N (by omega)
  refine ⟨by linarith [le_diagT_add_adj F (by omega) hiN], by linarith [hup]⟩

/-- **Section 3 Main Proposition, Bound (4)**: for every finite field `F` (`n = |F| - 1 ≥ 1`)
and `n + 3 ≤ i ≤ 2n + 2`, `1 ≤ α_i ≤ 2`. -/
theorem section3_mainProp_bound4 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ} (hi_lo : fieldOrderPred F + 3 ≤ i) (hi_hi : i ≤ 2 * fieldOrderPred F + 2)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    (1 : ℝ) ≤ hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        i (by omega) hiN ∧
      hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        i (by omega) hiN ≤ 2 := by
  have hn : 1 ≤ fieldOrderPred F := one_le_fieldOrderPred F
  have hN := card_projLineVerts F
  have hsq : fieldOrderPred F ≤ (fieldOrderPred F + 2) ^ 2 := by rw [sq]; nlinarith
  have ht : fieldOrderPred F ≤ fieldOrderPred F * (fieldOrderPred F + 1) / 2 := by
    have : 2 * fieldOrderPred F ≤ fieldOrderPred F * (fieldOrderPred F + 1) := by nlinarith
    omega
  have hAk := hermEigOneBased_projLineGraph_one_locus F le_rfl (by omega) (by omega)
  have hAh := hermEigOneBased_projLineGraph_one_locus F hi_lo (by omega) hiN
  have hup := diagT_add_adj_le_of_one_T F (k := fieldOrderPred F + 3)
    (by omega) hiN (by omega) (by omega) hi_lo
  refine ⟨by linarith [le_diagT_add_adj F (by omega) hiN], by linarith [hup]⟩

/-- **Section 3 Main Proposition, Bound (5)**: for every finite field `F` (`n = |F| - 1 ≥ 1`)
and `2n + 3 ≤ i ≤ n + 1 + n(n + 1)/2`, `α_i = 1`. -/
theorem section3_mainProp_bound5 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ} (hi_lo : 2 * fieldOrderPred F + 3 ≤ i)
    (hi_hi : i ≤ fieldOrderPred F + 1 + fieldOrderPred F * (fieldOrderPred F + 1) / 2)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
      i (by omega) hiN = 1 := by
  obtain ⟨hn, hdiv, _, _⟩ := projLine_index_facts F
  have hN := card_projLineVerts F
  have h3N : fieldOrderPred F + 3 ≤ Fintype.card (Option F × Option F) := by rw [hN, sq]; nlinarith
  have h2n : 2 * fieldOrderPred F ≤ fieldOrderPred F * (fieldOrderPred F + 1) := by nlinarith
  have hAk := hermEigOneBased_projLineGraph_one_locus F le_rfl (by omega) h3N
  have hAh := hermEigOneBased_projLineGraph_one_locus F (by omega) (by omega) hiN
  have hup := diagT_add_adj_le_of_zero_T F (k := fieldOrderPred F + 3)
    (by omega) hiN (by omega) h3N (by omega)
  linarith [le_diagT_add_adj F (by omega) hiN, hup]

/-- **Section 3 Main Proposition, Bound (6)**: for every finite field `F` (`n = |F| - 1 ≥ 1`),
`-1 ≤ α_{n + 2 + n(n + 1)/2} ≤ 1`. -/
theorem section3_mainProp_bound6 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hiN : fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1) / 2 ≤
      Fintype.card (Option F × Option F)) :
    (-1 : ℝ) ≤ hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        (fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1) / 2)
        (by omega) hiN ∧
      hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        (fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1) / 2)
        (by omega) hiN ≤ 1 := by
  obtain ⟨hn, hdiv, hpos, _⟩ := projLine_index_facts F
  have hN := card_projLineVerts F
  rcases Nat.eq_or_lt_of_le hn with hn1 | hn2
  · have hidx : fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1) / 2 = 4 := by
      rw [← hn1]
    have h4N : 4 ≤ Fintype.card (Option F × Option F) := by rw [hN, ← hn1]; decide
    have hcongr : hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        (fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1) / 2)
        (by omega) hiN =
        hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
          4 (by omega) h4N := by congr 1
    obtain ⟨_, _, _, _, _, _, _, _, _, hspec₂⟩ := zmod2_exact_eigenvalues
    rw [hcongr, hermEigOneBased_diagT_add_adj_of_order_one F hn1.symm 4 (by omega) h4N,
      hspec₂ 4 (by omega) (by decide)]
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; norm_num
  · have h3N : fieldOrderPred F + 3 ≤ Fintype.card (Option F × Option F) := by
      rw [hN, sq]; nlinarith
    have ht1 : fieldOrderPred F + 1 ≤ fieldOrderPred F * (fieldOrderPred F + 1) / 2 := by
      have : 2 * (fieldOrderPred F + 1) ≤ fieldOrderPred F * (fieldOrderPred F + 1) := by nlinarith
      omega
    have ht3 : 3 ≤ fieldOrderPred F * (fieldOrderPred F + 1) / 2 := by omega
    have hAk := hermEigOneBased_projLineGraph_one_locus F le_rfl (by omega) h3N
    have hup := diagT_add_adj_le_of_zero_T F (k := fieldOrderPred F + 3)
      (by omega) hiN (by omega) h3N (by omega)
    have hhN : fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1) / 2 ≤
        Fintype.card (Option F × Option F) := by rw [hN, sq]; nlinarith
    have hanti := hermEigOneBased_antitone
      ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
      (by omega) hiN (by omega) hhN (by omega)
    have hAh := hermEigOneBased_projLineGraph_neg_one_locus F le_rfl (by omega) hhN
    refine ⟨?_, by linarith [hup]⟩
    linarith [le_diagT_add_adj F (by omega) hhN]

/-- **Section 3 Main Proposition, Bound (9)**: for every finite field `F` (`n = |F| - 1 ≥ 1`)
and `(n + 2)² - n ≤ i ≤ (n + 2)² - 1`, `-(n + 1) ≤ α_i ≤ -n`. -/
theorem section3_mainProp_bound9 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ} (hi_lo : (fieldOrderPred F + 2) ^ 2 - fieldOrderPred F ≤ i)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    -((fieldOrderPred F + 1 : ℕ) : ℝ) ≤
        hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
          i (by
            have := one_le_fieldOrderPred F
            have : fieldOrderPred F + 1 ≤ (fieldOrderPred F + 2) ^ 2 := by rw [sq]; nlinarith
            omega) hiN ∧
      hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
          i (by
            have := one_le_fieldOrderPred F
            have : fieldOrderPred F + 1 ≤ (fieldOrderPred F + 2) ^ 2 := by rw [sq]; nlinarith
            omega) hiN ≤
        -(fieldOrderPred F : ℝ) := by
  have hn : 1 ≤ fieldOrderPred F := one_le_fieldOrderPred F
  have hsq : fieldOrderPred F + 1 ≤ (fieldOrderPred F + 2) ^ 2 := by rw [sq]; nlinarith
  have hpos : 1 ≤ (fieldOrderPred F + 2) ^ 2 - fieldOrderPred F := by omega
  rw [hermEigOneBased_diagT_add_adj_bottom_locus F (i := i) hi_lo (by omega) hiN]
  push_cast; constructor <;> linarith

/-- **Section 3 Main Proposition, Bound (10)**: for every finite field `F` (`n = |F| - 1 ≥ 1`),
`α_{(n + 2)²} = -(n + 1)`. -/
theorem section3_mainProp_bound10 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hiN : (fieldOrderPred F + 2) ^ 2 ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
      ((fieldOrderPred F + 2) ^ 2) (by rw [sq]; nlinarith) hiN =
      -((fieldOrderPred F + 1 : ℕ) : ℝ) := by
  have hpos : 1 ≤ (fieldOrderPred F + 2) ^ 2 := by rw [sq]; nlinarith
  exact hermEigOneBased_diagT_add_adj_bottom_locus F
    (i := (fieldOrderPred F + 2) ^ 2) (by omega) (by omega) hiN

/-- **Counterexample to Bound (2) on `F = ZMod 2` (`n = 1`)**: `α_2 < 2`, refuting `2 ≤ α_2 ≤ 3`. -/
theorem counterexample_bound2_zmod_two :
    ∃ (h2 : 2 ≤ Fintype.card (Option (ZMod 2) × Option (ZMod 2))),
      hermEigOneBased ((isHermitian_diagT (ZMod 2)).add (isHermitian_projLineGraph (ZMod 2)))
        2 (by omega) h2 < 2 := by
  obtain ⟨_, r₂, _, _, _, _, hr₂_hi, _, _, hspec⟩ := zmod2_exact_eigenvalues
  refine ⟨by decide, ?_⟩
  rw [hspec 2 (by omega) (by decide)]
  exact hr₂_hi

/-- **Counterexample to Bound (7) on `F = ZMod 2` (`n = 1`)**: `α_6 = -√2 < -1`, refuting
`-1 ≤ α_i ≤ 0` for `n + 3 + n(n + 1)/2 ≤ i ≤ 2n + 3 + n(n + 1)/2` (`5 ≤ i ≤ 6`). -/
theorem counterexample_bound7_zmod_two :
    ∃ (h6 : 6 ≤ Fintype.card (Option (ZMod 2) × Option (ZMod 2))),
      hermEigOneBased ((isHermitian_diagT (ZMod 2)).add (isHermitian_projLineGraph (ZMod 2)))
        6 (by omega) h6 < -1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hspec⟩ := zmod2_exact_eigenvalues
  refine ⟨by decide, ?_⟩
  rw [hspec 6 (by omega) (by decide)]
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- **Counterexample to Bound (8) on `F = ZMod 2` (`n = 1`)**: `α_7 < -3/2 < -1`, refuting
`α_7 = -1`. -/
theorem counterexample_bound8_zmod_two :
    ∃ (h7 : 7 ≤ Fintype.card (Option (ZMod 2) × Option (ZMod 2))),
      hermEigOneBased ((isHermitian_diagT (ZMod 2)).add (isHermitian_projLineGraph (ZMod 2)))
        7 (by omega) h7 < -1 := by
  obtain ⟨_, _, r₇, _, _, _, _, _, hr₇_hi, hspec⟩ := zmod2_exact_eigenvalues
  refine ⟨by decide, ?_⟩
  rw [hspec 7 (by omega) (by decide)]
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  linarith

/-- **Counterexample to Bound (8) for all `n ≥ 2` (in particular `F = ZMod 3`)**: for every
finite field `F` with `2 ≤ fieldOrderPred F` and `2n + 2 + n(n + 1) ≤ i ≤ (n + 2)² - n - 1`,
`α_i < -1`. -/
theorem counterexample_bound8_of_two_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hn2 : 2 ≤ fieldOrderPred F) {i : ℕ}
    (hi_lo : 2 * fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1) ≤ i)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
      i (by omega) hiN < -1 := by
  have hN := card_projLineVerts F
  let j0 := fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1)
  have hjN : j0 ≤ Fintype.card (Option F × Option F) := by rw [hN, sq]; dsimp [j0]; nlinarith
  have hAk := hermEigOneBased_projLineGraph_root2Neg_locus F le_rfl (by omega) hjN
  obtain ⟨_, hr_hi⟩ := projLineRoot2Neg_bounds (one_le_fieldOrderPred F)
  have hup := diagT_add_adj_le_of_zero_T F (k := j0) (by omega) hiN (by omega) hjN (by omega)
  linarith [hup]

/-- **Repaired Bound (2)'**: for every finite field `F` (`1 ≤ n`) and `2 ≤ i ≤ n + 1`,
`n ≤ α_i ≤ n + 2`. -/
theorem repaired_bound2_diagT_add_adj (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ} (hi2 : 2 ≤ i) (hi_hi : i ≤ fieldOrderPred F + 1)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    (fieldOrderPred F : ℝ) ≤
        hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
          i (by omega) hiN ∧
      hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
          i (by omega) hiN ≤ (fieldOrderPred F : ℝ) + 2 := by
  have hn : 1 ≤ fieldOrderPred F := one_le_fieldOrderPred F
  have hN := card_projLineVerts F
  have h2N : 2 ≤ Fintype.card (Option F × Option F) := by rw [hN, sq]; nlinarith
  obtain ⟨hr_lo, hr_hi⟩ := projLineRoot2Pos_bounds hn
  have hA2 := hermEigOneBased_projLineGraph_two_to_add_two F le_rfl (by omega) h2N
  have hAh := hermEigOneBased_projLineGraph_two_to_add_two F hi2 (by omega) hiN
  have hup := diagT_add_adj_le_of_one_T F (k := 2) (by omega) hiN (by omega) h2N (by omega)
  refine ⟨by linarith [le_diagT_add_adj F (by omega) hiN], by linarith [hup]⟩

/-- **Repaired Bound (7)'**: for every finite field `F` (`1 ≤ n`) and
`n + 3 + n(n + 1)/2 ≤ i ≤ 2n + 2 + n(n + 1)/2`, `-2 ≤ α_i ≤ 1`. -/
theorem repaired_bound7_diagT_add_adj (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ} (hi_lo : fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1) / 2 ≤ i)
    (hi_hi : i ≤ 2 * fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1) / 2)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    (-2 : ℝ) ≤ hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        i (by omega) hiN ∧
      hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        i (by omega) hiN ≤ 1 := by
  obtain ⟨hn, hdiv, hpos, _⟩ := projLine_index_facts F
  have hN := card_projLineVerts F
  have ht : fieldOrderPred F ≤ fieldOrderPred F * (fieldOrderPred F + 1) / 2 := by
    have : 2 * fieldOrderPred F ≤ fieldOrderPred F * (fieldOrderPred F + 1) := by nlinarith
    omega
  have h3N : fieldOrderPred F + 3 ≤ Fintype.card (Option F × Option F) := by rw [hN, sq]; nlinarith
  let r1 := 2 * fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1)
  have hr1N : r1 ≤ Fintype.card (Option F × Option F) := by rw [hN, sq]; dsimp [r1]; nlinarith
  have hAk := hermEigOneBased_projLineGraph_one_locus F le_rfl (by omega) h3N
  have hA_anti := hermEigOneBased_antitone (isHermitian_projLineGraph F)
    (by omega) hiN (by omega) hr1N (by omega)
  have hAr1 := hermEigOneBased_projLineGraph_root1Neg F hr1N
  obtain ⟨hr1n_lo, _⟩ := projLineRoot1Neg_bounds hn
  have hup := diagT_add_adj_le_of_zero_T F (k := fieldOrderPred F + 3)
    (by omega) hiN (by omega) h3N (by omega)
  refine ⟨by linarith [le_diagT_add_adj F (by omega) hiN], by linarith [hup]⟩

/-- **Repaired Bound (8)'**: for every finite field `F` (`1 ≤ n`) and
`2n + 3 + n(n + 1)/2 ≤ i ≤ (n + 2)² - n - 1`, `-2 ≤ α_i ≤ -1`. -/
theorem repaired_bound8_diagT_add_adj (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ}
    (hi_lo : 2 * fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1) / 2 ≤ i)
    (hi_hi : i ≤ (fieldOrderPred F + 2) ^ 2 - fieldOrderPred F - 1)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    (-2 : ℝ) ≤ hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        i (by omega) hiN ∧
      hermEigOneBased ((isHermitian_diagT F).add (isHermitian_projLineGraph F))
        i (by omega) hiN ≤ -1 := by
  obtain ⟨hn, hdiv, hpos, hsq⟩ := projLine_index_facts F
  have hN := card_projLineVerts F
  let r1 := 2 * fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1)
  have hr1N : r1 ≤ Fintype.card (Option F × Option F) := by rw [hN, sq]; dsimp [r1]; nlinarith
  have hA_anti := hermEigOneBased_antitone (isHermitian_projLineGraph F)
    (by omega) hiN (by omega) hr1N (by omega)
  have hAr1 := hermEigOneBased_projLineGraph_root1Neg F hr1N
  obtain ⟨hr1n_lo, _⟩ := projLineRoot1Neg_bounds hn
  refine ⟨by linarith [le_diagT_add_adj F (by omega) hiN], ?_⟩
  rcases Nat.eq_or_lt_of_le hn with hn1 | hn2
  · obtain ⟨_, _, r₇, _, _, _, _, _, hr₇_hi, hspec₂⟩ := zmod2_exact_eigenvalues
    rw [← hn1] at hi_lo hi_hi
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reducePow,
      Nat.reduceSub] at hi_lo hi_hi
    have hrange : i = 6 ∨ i = 7 := by omega
    rcases hrange with rfl | rfl
    · rw [hermEigOneBased_diagT_add_adj_of_order_one F hn1.symm 6 (by omega) hiN,
        hspec₂ 6 (by omega) (by decide)]
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    · rw [hermEigOneBased_diagT_add_adj_of_order_one F hn1.symm 7 (by omega) hiN,
        hspec₂ 7 (by omega) (by decide)]
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      linarith
  · have ht3 : 3 ≤ fieldOrderPred F * (fieldOrderPred F + 1) / 2 := by
      have : 6 ≤ fieldOrderPred F * (fieldOrderPred F + 1) := by nlinarith
      omega
    have hkN : fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1) / 2 ≤
        Fintype.card (Option F × Option F) := by rw [hN, sq]; nlinarith
    have hAk := hermEigOneBased_projLineGraph_neg_one_locus F le_rfl (by omega) hkN
    have hup := diagT_add_adj_le_of_zero_T F
      (k := fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1) / 2)
      (by omega) hiN (by omega) hkN (by omega)
    linarith [hup]

/-- **Weyl Eigenvalue Bounds for the True Cardoso Quotient**
`C(F) = (n - 1) • diagNilp F + n • (projLineGraph F).adjMatrix ℝ` over every finite field `F`
with `2 ≤ n = fieldOrderPred F`. -/
theorem cardosoQuotient_weyl_bounds (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hn2 : 2 ≤ fieldOrderPred F) :
    let n := fieldOrderPred F
    let hC := (isHermitian_nsmul_real (isHermitian_diagNilp F) (n - 1)).add
      (isHermitian_nsmul_real (isHermitian_projLineGraph F) n)
    (∀ (h1 : 1 ≤ Fintype.card (Option F × Option F)),
      (n : ℝ) * (2 * (n : ℝ) + 2) ≤ hermEigOneBased hC 1 le_rfl h1 ∧
        hermEigOneBased hC 1 le_rfl h1 ≤ 2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) - 1) ∧
    (∀ {i : ℕ} (hi2 : 2 ≤ i) (hi_hi : i ≤ n + 2)
      (hiN : i ≤ Fintype.card (Option F × Option F)),
      (n : ℝ) ^ 2 ≤ hermEigOneBased hC i (by omega) hiN ∧
        hermEigOneBased hC i (by omega) hiN ≤ (n : ℝ) ^ 2 + 2 * (n : ℝ) - 1) ∧
    (∀ {i : ℕ} (hi_lo : n + 3 ≤ i) (_hi_hi : i ≤ n + 2 + n * (n + 1) / 2)
      (hiN : i ≤ Fintype.card (Option F × Option F)),
      (n : ℝ) ≤ hermEigOneBased hC i (by omega) hiN ∧
        hermEigOneBased hC i (by omega) hiN ≤ 2 * (n : ℝ) - 1) ∧
    (∀ {i : ℕ} (hi_lo : n + 3 + n * (n + 1) / 2 ≤ i) (hi_hi : i ≤ n + 1 + n * (n + 1))
      (hiN : i ≤ Fintype.card (Option F × Option F)),
      -(n : ℝ) ≤ hermEigOneBased hC i (by omega) hiN ∧
        hermEigOneBased hC i (by omega) hiN ≤ 2 * (n : ℝ) - 1) ∧
    (∀ {i : ℕ} (hi_lo : n + 2 + n * (n + 1) ≤ i) (_hi_hi : i ≤ (n + 2) ^ 2 - n - 1)
      (hiN : i ≤ Fintype.card (Option F × Option F)),
      -2 * (n : ℝ) ≤ hermEigOneBased hC i (by omega) hiN ∧
        hermEigOneBased hC i (by omega) hiN ≤ -1) ∧
    (∀ {i : ℕ} (hi_lo : (n + 2) ^ 2 - n ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F)),
      hermEigOneBased hC i (by
        have : n + 1 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
        omega) hiN = -((n * (n + 1) : ℕ) : ℝ)) := by
  dsimp only at *
  obtain ⟨hn, hdiv, _, hsq⟩ := projLine_index_facts F
  have hn' : (2 : ℝ) ≤ (fieldOrderPred F : ℝ) := Nat.ofNat_le_cast.mpr hn2
  have hN := card_projLineVerts F
  have hposN : 1 ≤ (fieldOrderPred F + 2) ^ 2 := by rw [sq]; nlinarith
  have hbot_le : fieldOrderPred F + 1 ≤ (fieldOrderPred F + 2) ^ 2 := by rw [sq]; nlinarith
  have hbot1 : 1 ≤ (fieldOrderPred F + 2) ^ 2 - fieldOrderPred F := by omega
  have ht3 : 3 ≤ fieldOrderPred F * (fieldOrderPred F + 1) / 2 := by
    have : 6 ≤ fieldOrderPred F * (fieldOrderPred F + 1) := by nlinarith
    omega
  have h3N : fieldOrderPred F + 3 ≤ Fintype.card (Option F × Option F) := by rw [hN]; nlinarith
  let hB := isHermitian_nsmul_real (isHermitian_diagNilp F) (fieldOrderPred F - 1)
  let hA := isHermitian_nsmul_real (isHermitian_projLineGraph F) (fieldOrderPred F)
  let hC := hB.add hA
  have hB1 (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ fieldOrderPred F + 2)
      (hkN : k ≤ Fintype.card (Option F × Option F)) :
      hermEigOneBased hB k hk1 hkN = (fieldOrderPred F : ℝ) - 1 := by
    rw [hermEigOneBased_nsmul_of_pos (isHermitian_diagNilp F) (by omega),
      hermEigOneBased_diagNilp_one_locus F hk1 hk2 hkN, mul_one, Nat.cast_sub hn]
    push_cast; ring
  have hB0 (k : ℕ) (hk3 : fieldOrderPred F + 3 ≤ k)
      (hkN : k ≤ Fintype.card (Option F × Option F)) :
      hermEigOneBased hB k (by omega) hkN = 0 := by
    rw [hermEigOneBased_nsmul_of_pos (isHermitian_diagNilp F) (by omega),
      hermEigOneBased_diagNilp_zero_locus F hk3 hkN, mul_zero]
  have hC_lo {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F)) :
      hermEigOneBased hA i hi1 hiN ≤ hermEigOneBased hC i hi1 hiN := by
    have hw := weyl_eigenvalue_inequality hB hA
      (i := i) (j := 1) (k := i) (l := Fintype.card (Option F × Option F)) (h := i)
      hi1 hiN (by omega) (by omega) hi1 hiN (by omega) le_rfl (by omega) hiN (by omega) (by omega)
    rw [hB0 _ (by rw [hN]; nlinarith) le_rfl] at hw
    linarith [hw.1]
  have hC_up1 {i k : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F))
      (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card (Option F × Option F)) (hki : k ≤ i) :
      hermEigOneBased hC i hi1 hiN ≤
        (fieldOrderPred F : ℝ) - 1 + hermEigOneBased hA k hk1 hkN := by
    have hw := weyl_eigenvalue_inequality hB hA
      (i := i) (j := 1) (k := k) (l := Fintype.card (Option F × Option F)) (h := i)
      hi1 hiN le_rfl (by omega) hk1 hkN (by omega) le_rfl hi1 hiN (by omega) (by omega)
    rw [hB1 1 le_rfl (by omega) (by omega)] at hw
    linarith [hw.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1
    have hA1 : hermEigOneBased hA 1 le_rfl h1 =
        (fieldOrderPred F : ℝ) * projLineRoot1Pos (fieldOrderPred F) := by
      rw [hermEigOneBased_nsmul_of_pos (isHermitian_projLineGraph F) (by omega),
        hermEigOneBased_projLineGraph_one F h1]
    obtain ⟨hr_lo, hr_hi⟩ := projLineRoot1Pos_bounds hn
    refine ⟨by nlinarith [hC_lo le_rfl h1], by nlinarith [hC_up1 le_rfl h1 le_rfl h1 le_rfl]⟩
  · intro i hi2 hi_hi hiN
    have hA2 : hermEigOneBased hA 2 (by omega) (by omega) =
        (fieldOrderPred F : ℝ) * projLineRoot2Pos (fieldOrderPred F) := by
      rw [hermEigOneBased_nsmul_of_pos (isHermitian_projLineGraph F) (by omega),
        hermEigOneBased_projLineGraph_two_to_add_two F le_rfl (by omega) (by omega)]
    have hAi : hermEigOneBased hA i (by omega) hiN =
        (fieldOrderPred F : ℝ) * projLineRoot2Pos (fieldOrderPred F) := by
      rw [hermEigOneBased_nsmul_of_pos (isHermitian_projLineGraph F) (by omega),
        hermEigOneBased_projLineGraph_two_to_add_two F hi2 hi_hi hiN]
    obtain ⟨hr_lo, hr_hi⟩ := projLineRoot2Pos_bounds hn
    refine ⟨by nlinarith [hC_lo (by omega) hiN],
      by nlinarith [hC_up1 (by omega) hiN (by omega) (by omega) hi2]⟩
  · intro i hi_lo hi_hi hiN
    have hAk : hermEigOneBased hA (fieldOrderPred F + 3) (by omega) (by omega) =
        (fieldOrderPred F : ℝ) := by
      rw [hermEigOneBased_nsmul_of_pos (isHermitian_projLineGraph F) (by omega),
        hermEigOneBased_projLineGraph_one_locus F le_rfl (by omega) (by omega), mul_one]
    have hAi : hermEigOneBased hA i (by omega) hiN = (fieldOrderPred F : ℝ) := by
      rw [hermEigOneBased_nsmul_of_pos (isHermitian_projLineGraph F) (by omega),
        hermEigOneBased_projLineGraph_one_locus F hi_lo hi_hi hiN, mul_one]
    refine ⟨by linarith [hC_lo (by omega) hiN],
      by linarith [hC_up1 (by omega) hiN (by omega) (by omega) hi_lo]⟩
  · intro i hi_lo hi_hi hiN
    have hAk : hermEigOneBased hA (fieldOrderPred F + 3) (by omega) (by omega) =
        (fieldOrderPred F : ℝ) := by
      rw [hermEigOneBased_nsmul_of_pos (isHermitian_projLineGraph F) (by omega),
        hermEigOneBased_projLineGraph_one_locus F le_rfl (by omega) (by omega), mul_one]
    have hAi : hermEigOneBased hA i (by omega) hiN = -(fieldOrderPred F : ℝ) := by
      rw [hermEigOneBased_nsmul_of_pos (isHermitian_projLineGraph F) (by omega),
        hermEigOneBased_projLineGraph_neg_one_locus F hi_lo hi_hi hiN, mul_neg_one]
    refine ⟨by linarith [hC_lo (by omega) hiN], ?_⟩
    exact (hC_up1 (k := fieldOrderPred F + 3) (by omega) hiN (by omega)
      (by omega) (by omega)).trans (by linarith [hAk])
  · intro i hi_lo hi_hi hiN
    let j0 := fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1)
    let r1 := 2 * fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1)
    have hj0N : j0 ≤ Fintype.card (Option F × Option F) := by rw [hN]; dsimp [j0]; nlinarith
    have hr1N : r1 ≤ Fintype.card (Option F × Option F) := by rw [hN]; dsimp [r1]; nlinarith
    have hA_anti1 := hermEigOneBased_antitone hA (by omega) hiN (by omega) hr1N (by omega)
    have hA_anti0 := hermEigOneBased_antitone hA (by omega) hj0N (by omega) hiN (by omega)
    have hAr1 : hermEigOneBased hA r1 (by omega) hr1N =
        (fieldOrderPred F : ℝ) * projLineRoot1Neg (fieldOrderPred F) := by
      rw [hermEigOneBased_nsmul_of_pos (isHermitian_projLineGraph F) (by omega),
        hermEigOneBased_projLineGraph_root1Neg F hr1N]
    have hAj0 : hermEigOneBased hA j0 (by omega) hj0N =
        (fieldOrderPred F : ℝ) * projLineRoot2Neg (fieldOrderPred F) := by
      rw [hermEigOneBased_nsmul_of_pos (isHermitian_projLineGraph F) (by omega),
        hermEigOneBased_projLineGraph_root2Neg_locus F le_rfl (by omega) hj0N]
    obtain ⟨hr1n_lo, _⟩ := projLineRoot1Neg_bounds hn
    obtain ⟨_, hr2n_hi⟩ := projLineRoot2Neg_bounds hn
    refine ⟨by nlinarith [hC_lo (by omega) hiN, hA_anti1, hAr1],
      by nlinarith [hC_up1 (k := i) (by omega) hiN (by omega) hiN le_rfl, hA_anti0, hAj0]⟩
  · intro i hi_lo hiN
    have hiN' : i ≤ (fieldOrderPred F + 2) ^ 2 := by rw [← hN]; exact hiN
    exact hermEigOneBased_cardosoQuotient_bottom_locus F hn2 hi_lo (by omega) hiN

end MainPropositionAndCardoso

end

end Papers.arxiv_2312_09934
