module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.Layer1Ops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Layer 1 Exact Quantum Edge-Walk Search (`layer1Prog`)

This module builds the Layer-1 edge-walk step (`l1WalkStepProg`), `r₁ * r₂`-query setup
(`l1SetupProg`), core walk (`l1CoreProg`), and exact Long-boosted Layer-1 search (`layer1Prog`)
for Guanzhong Li and Lvzhou Li, *Derandomization of quantum algorithm for triangle finding*
(`arXiv:2309.13268`, `main.tex:747-869`) on top of `Layer1Ops.lean`.
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum
open scoped InnerProductSpace BigOperators

/-! ### 4. Layer-1 Walk Step `l1WalkStepProg` and Setup `l1SetupProg` -/

/-- 0-query diffusion unitary `2 A A† - I` lifted to `L1FullWork` acting purely on `L1EdgePos`. -/
noncomputable def l1DiffUnitary (n M r₁ r₂ m : ℕ) :
    ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let U_A := (phaseShift (l1FullSubA n r₁) Real.pi).trans (negEquiv _)
  let iso : ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1EdgePos n r₁ × L1EdgeRest n M r₁ r₂ m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (L1FullWork.equivEdge n M r₁ r₂ m)))
  iso.trans ((liftWalkUnitary U_A).trans iso.symm)

/-- Concrete `2 * (r₁ + r₂)`-query Layer-1 edge-walk step `W₁ = SwapR ∘ Data ∘ (2 A A† - I)` on
`L1FullWork`. -/
noncomputable def l1WalkStepProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  ((QProg.ofUnitary (l1SwapRUnitary n M r₁ r₂ m)).comp
    (l1DataUpdateFull (M := M) (m := m) hn hr₁ hr₂)).comp
      (QProg.ofUnitary (l1DiffUnitary n M r₁ r₂ m))

@[simp] theorem queries_l1WalkStepProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) : (l1WalkStepProg (M := M) (m := m) hn hr₁ hr₂).queries = 2 * (r₁ + r₂) := by
  simp [l1WalkStepProg]

private theorem l1FullSubA_preserves_fiber {n r₁ : ℕ} (R₁ : SubsetCard n r₁)
    (ψ : EuclideanSpace ℂ (L1EdgePos n r₁)) (hψ : ∀ p : L1EdgePos n r₁, p.R₁ ≠ R₁ → ψ p = 0) :
    ∀ p : L1EdgePos n r₁, p.R₁ ≠ R₁ →
      (((phaseShift (l1FullSubA n r₁) Real.pi).trans (negEquiv _)) ψ) p = 0 := by
  have hproj : ∀ p : L1EdgePos n r₁, p.R₁ ≠ R₁ →
      ((l1FullSubA n r₁).starProjection ψ : EuclideanSpace ℂ (L1EdgePos n r₁)) p = 0 := by
    by_cases hg0 : l1FullPhiA n r₁ R₁ = 0
    · have horth : ψ ∈ (l1FullSubA n r₁)ᗮ := by
        rw [mem_orthogonal_l1FullSubA_iff]; intro R
        by_cases hR : R = R₁
        · subst hR; rw [hg0, inner_zero_left]
        · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hy : y.R₁ = R₁
          · have hnot : ¬ (y.R₁ = R ∧ JohnsonAdj R y.R₁') := fun h ↦ hR (h.1.symm.trans hy)
            rw [l1FullPhiA_eq_zero_of_not hnot]; simp
          · rw [hψ y hy]; simp
      have hker : (l1FullSubA n r₁).starProjection ψ = 0 :=
        LinearMap.mem_ker.mp ((Submodule.ker_starProjection (l1FullSubA n r₁)).symm ▸ horth)
      intro p _; rw [hker]; rfl
    · set u := ((‖l1FullPhiA n r₁ R₁‖ : ℂ)⁻¹) • l1FullPhiA n r₁ R₁
      have hgn : 0 < ‖l1FullPhiA n r₁ R₁‖ := norm_pos_iff.mpr hg0
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hgn.le,
          inv_mul_cancel₀ hgn.ne']
      have hu_mem : u ∈ l1FullSubA n r₁ :=
        Submodule.smul_mem _ _ (l1FullPhiA_mem_l1FullSubA n r₁ R₁)
      have hdiff_orth : ψ - ⟪u, ψ⟫_ℂ • u ∈ (l1FullSubA n r₁)ᗮ := by
        rw [mem_orthogonal_l1FullSubA_iff]; intro R
        by_cases hR : R = R₁
        · subst hR
          have hgf : l1FullPhiA n r₁ R = (‖l1FullPhiA n r₁ R‖ : ℂ) • u := by
            simp only [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hgn.ne'), one_smul]
          rw [hgf, inner_smul_left, inner_sub_right, inner_smul_right,
            inner_self_eq_norm_sq_to_K, hu_norm]
          simp [Complex.coe_algebraMap]
        · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hy : y.R₁ = R₁
          · have hnot : ¬ (y.R₁ = R ∧ JohnsonAdj R y.R₁') := fun h ↦ hR (h.1.symm.trans hy)
            rw [l1FullPhiA_eq_zero_of_not hnot]; simp
          · have hu0 : u y = 0 := by
              simp [u, l1FullPhiA_eq_zero_of_not (fun h : y.R₁ = R₁ ∧ _ ↦ hy h.1)]
            simp [hψ y hy, hu0]
      have hstar : ((l1FullSubA n r₁).starProjection ψ : EuclideanSpace ℂ (L1EdgePos n r₁)) =
          ⟪u, ψ⟫_ℂ • u := by
        have hker : (l1FullSubA n r₁).starProjection (ψ - ⟪u, ψ⟫_ℂ • u) = 0 :=
          LinearMap.mem_ker.mp ((Submodule.ker_starProjection (l1FullSubA n r₁)).symm ▸ hdiff_orth)
        conv_lhs => rw [show ψ = ⟪u, ψ⟫_ℂ • u + (ψ - ⟪u, ψ⟫_ℂ • u) by abel]
        rw [map_add, Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ hu_mem),
          hker, add_zero]
      intro p hp; rw [hstar]
      simp [u, l1FullPhiA_eq_zero_of_not (fun h : p.R₁ = R₁ ∧ _ ↦ hp h.1)]
  intro p hp
  simp only [LinearIsometryEquiv.trans_apply, negEquiv_apply, PiLp.neg_apply, phaseShift_apply,
    PiLp.add_apply, PiLp.smul_apply, hψ p hp, hproj p hp, smul_zero, add_zero, neg_zero]

/-- `l1FullWalk n r₁` preserves the directed-edge subspace `l1EdgePosSubspace n r₁`. -/
theorem l1FullWalk_mem_edgeSubspace {n r₁ : ℕ} {φ : EuclideanSpace ℂ (L1EdgePos n r₁)}
    (hφ : φ ∈ l1EdgePosSubspace n r₁) : l1FullWalk n r₁ φ ∈ l1EdgePosSubspace n r₁ := by
  have hsubA_le : l1FullSubA n r₁ ≤ l1EdgePosSubspace n r₁ := by
    rw [l1FullSubA_le_iff]; intro R₁
    rw [mem_l1EdgePosSubspace_iff]; intro p hp
    have hnot : ¬ (p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁') := by
      rintro ⟨rfl, hadj⟩; exact hp (mem_l1EdgeFinset_iff.mpr hadj)
    exact l1FullPhiA_eq_zero_of_not hnot
  rw [mem_l1EdgePosSubspace_iff]; intro p hp
  rw [l1FullWalk_apply]
  have hsw_not : l1FullSwapPerm n r₁ p ∉ l1EdgeFinset n r₁ := by
    intro h; apply hp
    have hadj : JohnsonAdj p.R₁' p.R₁ := mem_l1EdgeFinset_iff.mp h
    exact mem_l1EdgeFinset_iff.mpr (johnsonAdj_symm hadj)
  have hproj_mem : ((l1FullSubA n r₁).starProjection φ : EuclideanSpace ℂ (L1EdgePos n r₁)) ∈
      l1EdgePosSubspace n r₁ := hsubA_le (Submodule.starProjection_apply_mem _ _)
  simp only [LinearIsometryEquiv.trans_apply, negEquiv_apply, PiLp.neg_apply, phaseShift_apply,
    PiLp.add_apply, PiLp.smul_apply, mem_l1EdgePosSubspace_iff.mp hφ _ hsw_not,
    mem_l1EdgePosSubspace_iff.mp hproj_mem _ hsw_not, smul_zero, add_zero, neg_zero]

/-- Intertwining of `l1WalkStepProg` with `l1FullWalk n r₁` on the valid-edge subspace. -/
theorem eval_l1WalkStepProg_embed {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M)
    {φ : EuclideanSpace ℂ (L1EdgePos n r₁)} (hφ : φ ∈ l1EdgePosSubspace n r₁) :
    (l1WalkStepProg (M := M) (m := m) hn (by omega) (by omega)).eval (weightOracleStep M) G.weight
        (l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G φ) =
      l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G (l1FullWalk n r₁ φ) := by
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  set U_A := (phaseShift (l1FullSubA n r₁) Real.pi).trans (negEquiv _)
  have hdiff : l1DiffUnitary n M r₁ r₂ m (l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G φ) =
      l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G (U_A φ) := by
    let iso : ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) ≃ₗᵢ[ℂ]
        ValueState (Fin n × Fin n) (WeightBits M) (L1EdgePos n r₁ × L1EdgeRest n M r₁ r₂ m) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (L1FullWork.equivEdge n M r₁ r₂ m)))
    have hiso_ket : ∀ (p : L1EdgePos n r₁) (rest : L1EdgeRest n M r₁ r₂ m),
        iso (ket (zeroIdx, (0 : WeightBits M),
            (⟨p.R₁', p.R₁, rest.R₂, rest.G₁₂, rest.yIdx, rest.yCol, rest.l3, rest.b₁, rest.b₁'⟩ :
              L1FullWork n M r₁ r₂ m))) =
          ket (zeroIdx, (0 : WeightBits M), (p, rest)) := by
      intro p rest; ext ⟨i, v, p', rest'⟩
      change (ket (zeroIdx, (0 : WeightBits M), _)).ofLp
        (i, v, (L1FullWork.equivEdge n M r₁ r₂ m).symm (p', rest')) = _
      rcases p with ⟨a1, a2⟩; rcases p' with ⟨c1, c2⟩
      rcases rest with ⟨r1, r2, r3, r4, r5, r6, r7⟩
      rcases rest' with ⟨s1, s2, s3, s4, s5, s6, s7⟩
      have hsymm : (L1FullWork.equivEdge n M r₁ r₂ m).symm
          (⟨c1, c2⟩, ⟨s1, s2, s3, s4, s5, s6, s7⟩) =
          ⟨c1, c2, s1, s2, s3, s4, s5, s6, s7⟩ := rfl
      rw [hsymm]
      simp only [ket_apply, Prod.mk.injEq, L1FullWork.mk.injEq, L1EdgePos.mk.injEq,
        L1EdgeRest.mk.injEq]
      refine if_congr ?_ rfl rfl; tauto
    have hsplit_fiber : ∀ (ψ : EuclideanSpace ℂ (L1EdgePos n r₁)),
        iso (l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G ψ) =
          ∑ R₁ : SubsetCard n r₁,
            let valid : Finset (SubsetCard n r₂) :=
              Finset.univ.filter fun R₂ ↦ Disjoint R₂.val R₁.val
            ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
              ∑ R₂ ∈ valid,
                ∑ p : L1EdgePos n r₁,
                  (WithLp.toLp 2 (fun q : L1EdgePos n r₁ ↦ if q.R₁ = R₁ then ψ q else 0)) p •
                    ket (zeroIdx, (0 : WeightBits M),
                      (p, (⟨R₂, dataMatrix G R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                        L1EdgeRest n M r₁ r₂ m))) := by
      intro ψ
      rw [l1FullEdgeEmbed_apply, map_sum]
      have hcomm : (∑ R₁ : SubsetCard n r₁,
          let valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val R₁.val
          ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
            ∑ R₂ ∈ valid,
              ∑ p : L1EdgePos n r₁,
                (WithLp.toLp 2 (fun q : L1EdgePos n r₁ ↦ if q.R₁ = R₁ then ψ q else 0)) p •
                  ket (zeroIdx, (0 : WeightBits M),
                    (p, (⟨R₂, dataMatrix G R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                      L1EdgeRest n M r₁ r₂ m)))) =
          ∑ p : L1EdgePos n r₁,
            ∑ R₁ : SubsetCard n r₁,
              let valid : Finset (SubsetCard n r₂) :=
                Finset.univ.filter fun R₂ ↦ Disjoint R₂.val R₁.val
              ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
                ∑ R₂ ∈ valid,
                  (if p.R₁ = R₁ then ψ p else 0) •
                    ket (zeroIdx, (0 : WeightBits M),
                      (p, (⟨R₂, dataMatrix G R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                        L1EdgeRest n M r₁ r₂ m))) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R₁ _ ↦ ?_
        dsimp only; rw [← Finset.smul_sum, Finset.sum_comm]
      rw [hcomm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single p.R₁]
      · simp only [↓reduceIte]
        rw [← Finset.smul_sum, smul_comm, map_smul]; congr 1
        rw [l1EdgeState_eq_smul_sum]
        rw [map_smul, map_sum]; congr 1
        exact Finset.sum_congr rfl fun R₂ _ ↦
          hiso_ket p ⟨R₂, dataMatrix G p.R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩
      · intro R₁ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold l1DiffUnitary; dsimp only [LinearIsometryEquiv.trans_apply]
    change iso.symm (liftWalkUnitary U_A (iso (l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G φ))) = _
    rw [LinearIsometryEquiv.symm_apply_eq, hsplit_fiber φ, hsplit_fiber (U_A φ), map_sum]
    refine Finset.sum_congr rfl fun R₁ _ ↦ ?_
    dsimp only; rw [map_smul, map_sum]; congr 1
    refine Finset.sum_congr rfl fun R₂ _ ↦ ?_
    set φ_R := WithLp.toLp 2 (fun q : L1EdgePos n r₁ ↦ if q.R₁ = R₁ then φ q else 0)
    have hL_eq : (∑ p : L1EdgePos n r₁,
        (WithLp.toLp 2 (fun q : L1EdgePos n r₁ ↦ if q.R₁ = R₁ then φ q else 0)) p •
          ket (zeroIdx, (0 : WeightBits M),
            (p, (⟨R₂, dataMatrix G R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
              L1EdgeRest n M r₁ r₂ m)))) =
        ∑ p : L1EdgePos n r₁, φ_R p •
          ket (zeroIdx, (0 : WeightBits M),
            (p, (⟨R₂, dataMatrix G R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
              L1EdgeRest n M r₁ r₂ m))) := rfl
    rw [hL_eq, liftWalkUnitary_ket_sum]
    have hEq_fib : U_A φ_R =
        WithLp.toLp 2 (fun q : L1EdgePos n r₁ ↦ if q.R₁ = R₁ then U_A φ q else 0) := by
      have hdecomp : φ = ∑ R : SubsetCard n r₁,
          WithLp.toLp 2 (fun q : L1EdgePos n r₁ ↦ if q.R₁ = R then φ q else 0) := by
        ext q; rw [eucl_sum_apply, Finset.sum_eq_single q.R₁]
        · simp
        · intro R _ hR; simp [hR.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      ext q
      by_cases hq : q.R₁ = R₁
      · simp only [hq, ↓reduceIte]
        conv_rhs => rw [hdecomp, map_sum]
        rw [eucl_sum_apply, Finset.sum_eq_single R₁]
        · intro R _ hR
          exact l1FullSubA_preserves_fiber R _ (fun y hy ↦ by simp [hy]) q
            (by rw [hq]; exact Ne.symm hR)
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hq, ↓reduceIte]
        exact l1FullSubA_preserves_fiber R₁ φ_R (fun y hy ↦ by simp [φ_R, hy]) q hq
    rw [hEq_fib]
  have hsupp_UA : ∀ p : L1EdgePos n r₁, p ∉ l1EdgeFinset n r₁ → (U_A φ) p = 0 := by
    have hmem_walk := l1FullWalk_mem_edgeSubspace hφ
    intro p hp
    have hsw : l1FullSwapPerm n r₁ p ∉ l1EdgeFinset n r₁ := by
      intro h; apply hp
      have hadj : JohnsonAdj p.R₁' p.R₁ := mem_l1EdgeFinset_iff.mp h
      exact mem_l1EdgeFinset_iff.mpr (johnsonAdj_symm hadj)
    have hzero : (l1FullWalk n r₁ φ) (l1FullSwapPerm n r₁ p) = 0 :=
      mem_l1EdgePosSubspace_iff.mp hmem_walk _ hsw
    rw [l1FullWalk_apply, l1FullSwapPerm_involutive] at hzero
    exact hzero
  rw [l1WalkStepProg, QProg.eval_comp, QProg.eval_comp, QProg.eval_ofUnitary, QProg.eval_ofUnitary,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hdiff,
    l1FullEdgeEmbed_apply, l1FullEdgeEmbed_apply, map_sum, map_sum]
  refine (Equiv.sum_comp (l1FullSwapPerm n r₁) _).symm.trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul]
  have hval_sw : (l1FullWalk n r₁ φ) p = (U_A φ) (l1FullSwapPerm n r₁ p) := rfl
  rw [hval_sw]
  by_cases hp : l1FullSwapPerm n r₁ p ∈ l1EdgeFinset n r₁
  · have hadj : JohnsonAdj p.R₁' p.R₁ := mem_l1EdgeFinset_iff.mp hp
    congr 1
    rw [l1EdgeState_eq_l1EdgeStateB, eval_l1DataUpdateFull_edge hn hr₁ hr₂ hN₂ hN₃ G
      (p := l1FullSwapPerm n r₁ p) hadj false false]
    rw [map_smul, map_sum]
    rw [l1EdgeState_eq_smul_sum]; congr 1
    exact Finset.sum_congr rfl fun R₂' _ ↦ l1SwapRUnitary_ket _ _ _
  · rw [hsupp_UA _ hp, zero_smul, zero_smul]

/-- Canonical default `L1FullWork` basis state for starting `layer1Prog`. -/
@[expose] def l1DefaultWork {n M r₁ r₂ m : ℕ} (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) : L1FullWork n M r₁ r₂ m :=
  let R₁₀ : SubsetCard n r₁ := ⟨Finset.univ.filter fun i : Fin n ↦ i.val < r₁, by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < r₁).card =
        (Finset.univ : Finset (Fin r₁)).card :=
      Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simp [hbij]⟩
  let R₂₀ : SubsetCard n r₂ := ⟨Finset.univ.filter fun i : Fin n ↦ i.val < r₂, by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < r₂).card =
        (Finset.univ : Finset (Fin r₂)).card :=
      Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simp [hbij]⟩
  ⟨R₁₀, R₁₀, R₂₀, 0, ⟨0, hN₂⟩, 0, l3DefaultWorkBox hr₁ hr₂ hN₃, false, false⟩

/-- Fixed input-independent initial computational basis ket `|φ₀₁⟩` for Layer 1. -/
@[expose] noncomputable def l1InitKet {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) :
    ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), l1DefaultWork hr₁ hr₂ hN₂ hN₃)

theorem norm_l1InitKet {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) :
    ‖l1InitKet (M := M) (m := m) hn hr₁ hr₂ hN₂ hN₃‖ = 1 :=
  norm_ket _

/-- Uniform superposition over valid `(R₁', R₁, R₂)` triples with empty table `G₁₂ = 0`. -/
noncomputable def l1SetupUnifState {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) :
    ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  let triples : Finset (L1EdgePos n r₁ × SubsetCard n r₂) :=
    (l1EdgeFinset n r₁ ×ˢ Finset.univ).filter fun pr ↦ Disjoint pr.2.val pr.1.R₁.val
  ((Real.sqrt (triples.card : ℝ) : ℂ)⁻¹) •
    ∑ pr ∈ triples, ket (zeroIdx, (0 : WeightBits M),
      (⟨pr.1.R₁', pr.1.R₁, pr.2, 0, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ : L1FullWork n M r₁ r₂ m))

/-- Concrete `r₁ * r₂`-query Layer-1 setup program `l1SetupProg` (`s₁ = r₁ r₂`, `main.tex:437, 749`)
preparing `l1FullEdgeEmbed (l1FullInit n r₁)` from `l1InitKet`. -/
noncomputable def l1SetupProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let U_prep := unitaryMapUnit (l1InitKet (M := M) hn hr₁ hr₂ hN₂ hN₃)
    (l1SetupUnifState hn hr₁ hr₂ hN₂ hN₃)
  let slot : Fin (r₁ * r₂) → L1SetupCtrl n M r₁ r₂ m → Fin (r₁ * r₂) := fun q _ ↦ q
  let addr : Fin (r₁ * r₂) → L1SetupCtrl n M r₁ r₂ m → Fin n × Fin n := fun q c ↦
    let ij := finProdFinEquiv.symm q
    (c.R₁.val.orderEmbOfFin c.R₁.prop ij.1, c.R₂.val.orderEmbOfFin c.R₂.prop ij.2)
  let Q_load := (queryTableSeq (M := M) (r₁ * r₂) slot addr).reindexWork
    (L1FullWork.equivSetup n M r₁ r₂ m).symm
  Q_load.comp (QProg.ofUnitary U_prep)

@[simp] theorem queries_l1SetupProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) :
    (l1SetupProg (M := M) (m := m) hn hr₁ hr₂ hN₂ hN₃).queries = r₁ * r₂ := by
  simp [l1SetupProg]

/-- `l1SetupProg` maps `l1InitKet` identically onto `l1FullEdgeEmbed (l1FullInit n r₁)`. -/
theorem eval_l1SetupProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (hr₁_pos : 0 < r₁)
    (G : WeightedGraph n M) :
    (l1SetupProg (M := M) (m := m) hn hr₁ hr₂ hN₂ hN₃).eval (weightOracleStep M) G.weight
        (l1InitKet hn hr₁ hr₂ hN₂ hN₃) =
      l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G (l1FullInit n r₁) := by
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  set triples : Finset (L1EdgePos n r₁ × SubsetCard n r₂) :=
    (l1EdgeFinset n r₁ ×ˢ Finset.univ).filter fun pr ↦ Disjoint pr.2.val pr.1.R₁.val
  have htriples_card : triples.card = (l1EdgeFinset n r₁).card * (n - r₁).choose r₂ := by
    have hEq : triples = (l1EdgeFinset n r₁).biUnion fun p ↦
        (Finset.univ.filter fun R₂ : SubsetCard n r₂ ↦ Disjoint R₂.val p.R₁.val).image
          (fun R₂ ↦ (p, R₂)) := by
      ext ⟨p, R₂⟩
      simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        and_true, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨hp, hd⟩; exact ⟨p, hp, R₂, hd, rfl, rfl⟩
      · rintro ⟨p', hp', R₂', hd', rfl, rfl⟩; exact ⟨hp', hd'⟩
    rw [hEq, Finset.card_biUnion]
    · have hterm : ∀ p ∈ l1EdgeFinset n r₁,
          ((Finset.univ.filter fun R₂ : SubsetCard n r₂ ↦ Disjoint R₂.val p.R₁.val).image
            (fun R₂ ↦ (p, R₂))).card = (n - r₁).choose r₂ := fun p _ ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_disjoint_subsets]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨p, R₂⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  have htriples_pos : (0 : ℝ) < (triples.card : ℝ) := by
    rw [htriples_card, card_l1EdgeFinset]
    have h1 : 0 < n.choose r₁ := Nat.choose_pos (by omega)
    have h2 : 0 < n - r₁ := by omega
    have h3 : 0 < (n - r₁).choose r₂ := Nat.choose_pos (by omega)
    exact_mod_cast mul_pos (mul_pos h1 (mul_pos hr₁_pos h2)) h3
  have hnorm_unif : ‖l1SetupUnifState (M := M) hn hr₁ hr₂ hN₂ hN₃‖ = 1 := by
    have hsq : ‖l1SetupUnifState (M := M) hn hr₁ hr₂ hN₂ hN₃‖ ^ 2 = 1 := by
      have hC : ⟪l1SetupUnifState (M := M) hn hr₁ hr₂ hN₂ hN₃,
          l1SetupUnifState (M := M) hn hr₁ hr₂ hN₂ hN₃⟫_ℂ = 1 := by
        unfold l1SetupUnifState
        rw [inner_smul_left, inner_smul_right, sum_inner]
        have hsum : (∑ pr ∈ triples,
            ⟪ket (zeroIdx, (0 : WeightBits M),
                (⟨pr.1.R₁', pr.1.R₁, pr.2, 0, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                  L1FullWork n M r₁ r₂ m)),
              ∑ pr' ∈ triples, ket (zeroIdx, (0 : WeightBits M),
                (⟨pr'.1.R₁', pr'.1.R₁, pr'.2, 0, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                  L1FullWork n M r₁ r₂ m))⟫_ℂ) = (triples.card : ℂ) := by
          have hterm : ∀ pr ∈ triples,
              ⟪ket (zeroIdx, (0 : WeightBits M),
                  (⟨pr.1.R₁', pr.1.R₁, pr.2, 0, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                    L1FullWork n M r₁ r₂ m)),
                ∑ pr' ∈ triples, ket (zeroIdx, (0 : WeightBits M),
                  (⟨pr'.1.R₁', pr'.1.R₁, pr'.2, 0, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                    L1FullWork n M r₁ r₂ m))⟫_ℂ = 1 := fun pr hpr ↦ by
            rw [inner_sum, Finset.sum_eq_single pr]
            · exact inner_ket_self _
            · intro pr' _ hne
              refine inner_ket_ne fun hEq ↦ hne ?_
              have hw := (Prod.mk.inj (Prod.mk.inj hEq).2).2
              exact (Prod.ext (L1EdgePos.ext (congrArg L1FullWork.R₁' hw)
                (congrArg L1FullWork.R₁ hw)) (congrArg L1FullWork.R₂ hw)).symm
            · intro h; exact absurd hpr h
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum, map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt htriples_pos.le, ← Complex.ofReal_natCast,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr htriples_pos.ne')]
      rw [inner_self_eq_norm_sq_to_K] at hC
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_one,
        Complex.ofReal_inj] at hC
      exact hC
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
  let e := (L1FullWork.equivSetup n M r₁ r₂ m).symm
  let iso : ValueState (Fin n × Fin n) (WeightBits M)
        (L1SetupCtrl n M r₁ r₂ m × L1DataMat M r₁ r₂) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) e))
  have hiso_ket : ∀ (p : L1EdgePos n r₁) (R₂ : SubsetCard n r₂) (mat : L1DataMat M r₁ r₂),
      iso (ket (zeroIdx, (0 : WeightBits M),
          ((⟨p.R₁', p.R₁, R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ : L1SetupCtrl n M r₁ r₂ m), mat))) =
        ket (zeroIdx, (0 : WeightBits M),
          (⟨p.R₁', p.R₁, R₂, mat, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ : L1FullWork n M r₁ r₂ m)) := by
    intro p R₂ mat; ext ⟨i, v, w⟩
    change (ket (zeroIdx, (0 : WeightBits M), _)).ofLp (i, v, e.symm w) = _
    rcases w with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    simp only [e, Equiv.symm_symm, L1FullWork.equivSetup_apply, ket_apply, Prod.mk.injEq,
      L1SetupCtrl.mk.injEq, L1FullWork.mk.injEq]
    refine if_congr ?_ rfl rfl; tauto
  rw [l1SetupProg, QProg.eval_comp, QProg.eval_ofUnitary, LinearIsometryEquiv.trans_apply,
    unitaryMapUnit_apply (by unfold l1InitKet; exact norm_ket _) hnorm_unif, QProg.eval_reindexWork]
  unfold l1SetupUnifState; dsimp only
  change iso ((queryTableSeq (M := M) (r₁ * r₂) _ _).eval (weightOracleStep M) G.weight
    (iso.symm (((Real.sqrt (triples.card : ℝ) : ℂ)⁻¹) • ∑ pr ∈ triples, _))) = _
  rw [map_smul, map_smul, map_sum, map_sum, map_smul, map_sum]
  have hload : ∀ pr ∈ triples,
      iso ((queryTableSeq (M := M) (r₁ * r₂)
            (fun (q : Fin (r₁ * r₂)) (_ : L1SetupCtrl n M r₁ r₂ m) ↦ q)
            (fun (q : Fin (r₁ * r₂)) (c : L1SetupCtrl n M r₁ r₂ m) ↦
              let ij := finProdFinEquiv.symm q
              (c.R₁.val.orderEmbOfFin c.R₁.prop ij.1, c.R₂.val.orderEmbOfFin c.R₂.prop ij.2))).eval
          (weightOracleStep M) G.weight
          (iso.symm (ket (zeroIdx, (0 : WeightBits M),
            (⟨pr.1.R₁', pr.1.R₁, pr.2, 0, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
              L1FullWork n M r₁ r₂ m))))) =
        ket (zeroIdx, (0 : WeightBits M),
          (⟨pr.1.R₁', pr.1.R₁, pr.2, dataMatrix G pr.1.R₁ pr.2, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
            L1FullWork n M r₁ r₂ m)) := fun pr _ ↦ by
    rw [← hiso_ket pr.1 pr.2 0, LinearIsometryEquiv.symm_apply_apply,
      eval_queryTableSeq_ket_zero hn]
    have htbl : tableSeqUpdate G.weight
        (⟨pr.1.R₁', pr.1.R₁, pr.2, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ : L1SetupCtrl n M r₁ r₂ m)
        (r₁ * r₂) (fun q _ ↦ q)
        (fun q c ↦ let ij := finProdFinEquiv.symm q
          (c.R₁.val.orderEmbOfFin c.R₁.prop ij.1, c.R₂.val.orderEmbOfFin c.R₂.prop ij.2)) 0 =
        dataMatrix G pr.1.R₁ pr.2 := by
      funext q
      rw [tableSeqUpdate_apply_of_injective G.weight _ (r₁ * r₂) _ _ Function.injective_id]
      have hex : ∃ k : Fin (r₁ * r₂), k = q := ⟨q, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex), hex.choose_spec, dataMatrix_apply]
      simp
    rw [htbl, hiso_ket]
  rw [Finset.sum_congr rfl hload]
  rw [l1FullEdgeEmbed_apply]
  have hR : (∑ p : L1EdgePos n r₁, (l1FullInit n r₁) p • l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p) =
      ((Real.sqrt (triples.card : ℝ) : ℂ)⁻¹) •
        ∑ p ∈ l1EdgeFinset n r₁,
          ∑ R₂ ∈ Finset.univ.filter (fun R₂ : SubsetCard n r₂ ↦ Disjoint R₂.val p.R₁.val),
            ket (zeroIdx, (0 : WeightBits M),
              (⟨p.R₁', p.R₁, R₂, dataMatrix G p.R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                L1FullWork n M r₁ r₂ m)) := by
    rw [Finset.smul_sum, ← Finset.sum_subset (Finset.subset_univ (l1EdgeFinset n r₁))]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [l1FullInit_apply]; simp only [hp, ↓reduceIte]
      rw [l1EdgeState_eq_smul_sum]
      rw [smul_smul, ← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _),
        ← Nat.cast_mul, card_disjoint_subsets, ← htriples_card]
    · intro p _ hp
      rw [l1FullInit_apply]; simp [hp]
  rw [hR]; congr 1
  have hsum_triples : (∑ pr ∈ triples,
      ket (zeroIdx, (0 : WeightBits M),
        (⟨pr.1.R₁', pr.1.R₁, pr.2, dataMatrix G pr.1.R₁ pr.2, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
          L1FullWork n M r₁ r₂ m))) =
      ∑ p ∈ l1EdgeFinset n r₁,
        ∑ R₂ ∈ Finset.univ.filter (fun R₂ : SubsetCard n r₂ ↦ Disjoint R₂.val p.R₁.val),
          ket (zeroIdx, (0 : WeightBits M),
            (⟨p.R₁', p.R₁, R₂, dataMatrix G p.R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
              L1FullWork n M r₁ r₂ m)) := by
    have hEq : triples = (l1EdgeFinset n r₁).biUnion fun p ↦
        (Finset.univ.filter fun R₂ : SubsetCard n r₂ ↦ Disjoint R₂.val p.R₁.val).image
          (fun R₂ ↦ (p, R₂)) := by
      ext ⟨p, R₂⟩
      simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        and_true, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨hp, hd⟩; exact ⟨p, hp, R₂, hd, rfl, rfl⟩
      · rintro ⟨p', hp', R₂', hd', rfl, rfl⟩; exact ⟨hp', hd'⟩
    rw [hEq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨p, R₂⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  exact hsum_triples

/-! ### 5. Exact Layer-1 Search Program (`layer1Prog`) and Exactness Theorems -/

/-- Graph-independent Layer-1 amplitude `p₁ = |⟨t | (W^{t₁} C₁)^{t₂} | ψ₀⟩|` (Repaired Lemma 6,
odd `t₁ = l1T1Odd r₁`, `t₂ = l1T2 n r₁`). -/
@[expose] noncomputable def l1ExactAmp (n r₁ : ℕ) : ℝ :=
  let W := l1Walk n r₁
  let R := iterLinearIsometryEquiv W (l1T1Odd r₁)
  ‖⟪l1Target, (l1Check.trans R)^[l1T2 n r₁] (l1Init n r₁)⟫_ℂ‖

/-- Core Layer-1 quantum walk search `(W₁^{t₁} ∘ C₁(π))^{t₂} ∘ S₁` before Long exact boosting. -/
noncomputable def l1CoreProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let Wpow := (l1WalkStepProg (M := M) (m := m) hn (by omega) (by omega)).pow (l1T1Odd r₁)
  let Cpi := layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d Real.pi
  ((Wpow.comp Cpi).pow (l1T2 n r₁)).comp (l1SetupProg (M := M) (m := m) hn hr₁ hr₂ hN₂ hN₃)

@[simp] theorem queries_l1CoreProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    (l1CoreProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d).queries =
      l1T2 n r₁ * (l1T1Odd r₁ * (2 * (r₁ + r₂)) +
        (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d Real.pi).queries) + r₁ * r₂ := by
  simp only [l1CoreProg, QProg.queries_comp, QProg.queries_pow, queries_l1WalkStepProg,
    queries_l1SetupProg]
  ring

/-- **Concrete Layer-1 Exact Search Program (`layer1Prog`, `main.tex:747-869`)**:
applies `k₁ = 2` Long iterations (`longAlpha (l1ExactAmp n r₁) 2`) around `l1CoreProg` and
`layer1CheckProg`, boosting the Repaired Lemma 6 amplitude `≥ 1/2` to exact amplitude `1` with only
a constant factor overhead (`5 * q(l1CoreProg) + 2 * q(C₁)` queries = `O(n^(9/7))`). -/
noncomputable def layer1Prog {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let α₁ := longAlpha (l1ExactAmp n r₁) 2
  let φ₀ := l1InitKet (M := M) hn hr₁ hr₂ hN₂ hN₃
  QProg.longBoost (l1CoreProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d)
    (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d α₁)
    (initPhaseShift φ₀ (-α₁)) 2

@[simp] theorem queries_layer1Prog {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    (layer1Prog (m := m) hn hr₁ hr₂ hN₂ hN₃ d).queries =
      5 * (l1CoreProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d).queries +
        2 * (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d
          (longAlpha (l1ExactAmp n r₁) 2)).queries := by
  simp only [layer1Prog, QProg.queries_longBoost]

private theorem eval_layer1CheckProg_embed_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hscale : 32 * r₂ ≤ n - r₁)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) (huniq : HasAtMostOneTargetTriangle G d)
    {Δ : Finset (Fin n)} (hΔ : IsTargetTriangle G d Δ) (α : ℝ)
    {φ : EuclideanSpace ℂ (L1EdgePos n r₁)} (hφ : φ ∈ l1EdgePosSubspace n r₁) :
    let hN₂ : 0 < n - r₁ - r₂ := by omega
    let hN₃ : 0 < n - r₁ - r₂ - 1 := by omega
    (layer1CheckProg (m := m) hn (by omega) (by omega) hN₂ hN₃ d α).eval (weightOracleStep M)
        G.weight (l1FullEdgeEmbed hn (by omega) (by omega) hN₂ hN₃ G φ) =
      l1FullEdgeEmbed hn (by omega) (by omega) hN₂ hN₃ G
        (markedPhaseShift (l1FullMarkedSubspace n r₁ Δ) α φ) := by
  intro hN₂ hN₃
  have hr₁' : m < r₁ := by omega
  have hr₂' : m < r₂ := by omega
  have hbasis : ∀ p ∈ l1EdgeFinset n r₁,
      (layer1CheckProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d α).eval (weightOracleStep M) G.weight
          (l1FullEdgeEmbed hn hr₁' hr₂' hN₂ hN₃ G (ket p)) =
        l1FullEdgeEmbed hn hr₁' hr₂' hN₂ hN₃ G
          (markedPhaseShift (l1FullMarkedSubspace n r₁ Δ) α (ket p)) := by
    intro p hp
    have hadj : JohnsonAdj p.R₁ p.R₁' := (Finset.mem_filter.mp hp).2
    have hE : l1FullEdgeEmbed hn hr₁' hr₂' hN₂ hN₃ G (ket p) =
        l1EdgeState hn hr₁' hr₂' hN₂ hN₃ G p := by
      rw [l1FullEdgeEmbed_apply, Finset.sum_eq_single p]
      · simp [ket_apply]
      · intro q _ hqp; simp [ket_apply, hqp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hE, eval_layer1CheckProg_edge_marked hn hm hr₁ hr₂ hscale hsmall G d huniq hΔ hadj α]
    by_cases hcls : p ∈ l1Class n r₁ Δ 3
    · simp only [hcls, ↓reduceIte]
      rw [markedPhaseShift_of_mem _ (ket_mem_l1FullMarkedSubspace hcls), map_smul, hE]
    · simp only [hcls, ↓reduceIte, one_smul]
      rw [markedPhaseShift_of_mem_orthogonal _ (ket_mem_orthogonal_l1FullMarkedSubspace hcls), hE]
  exact l1EdgePosSubspace_induction
    (P := fun φ ↦
      (layer1CheckProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d α).eval (weightOracleStep M) G.weight
          (l1FullEdgeEmbed hn hr₁' hr₂' hN₂ hN₃ G φ) =
        l1FullEdgeEmbed hn hr₁' hr₂' hN₂ hN₃ G
          (markedPhaseShift (l1FullMarkedSubspace n r₁ Δ) α φ))
    hbasis (by simp)
    (fun a b ha hb ↦ by simp only [map_add, ha, hb])
    (fun c a ha ↦ by simp only [map_smul, ha]) hφ

/-- **Layer-1 Exactness on Unique-Triangle Graphs**: Under the large-`n` parameter regime,
`layer1Prog` maps `l1InitKet` with norm `1` onto the ray
`ℂ ∙ l1FullEdgeEmbed (uniformState (l1Class n r₁ Δ 3))`, supported strictly on Johnson edges
`(R₁', R₁)` with `|R₁ ∩ Δ| = 1 ∧ |R₁' ∩ Δ| = 1`. -/
theorem eval_layer1Prog_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁_4 : 4 ≤ r₁) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hscale : 32 * r₂ ≤ n - r₁)
    (hsmall4 : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (hsmall1 : 20000 * (1 / (r₁ : ℝ) + (r₁ : ℝ) / (n : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) (huniq : HasAtMostOneTargetTriangle G d)
    {Δ : Finset (Fin n)} (hΔ : IsTargetTriangle G d Δ) :
    let hN₂ : 0 < n - r₁ - r₂ := by omega
    let hN₃ : 0 < n - r₁ - r₂ - 1 := by omega
    let res := (layer1Prog (m := m) hn (by omega) (by omega) hN₂ hN₃ d).eval
      (weightOracleStep M) G.weight (l1InitKet hn (by omega) (by omega) hN₂ hN₃)
    res ∈ (ℂ ∙ l1FullEdgeEmbed hn (by omega) (by omega) hN₂ hN₃ G
      (uniformState (l1Class n r₁ Δ 3))) ∧ ‖res‖ = 1 := by
  intro hN₂ hN₃ res
  have hr₁' : m < r₁ := by omega
  have hr₂' : m < r₂ := by omega
  have hn_ge : r₁ + 4 ≤ n := by omega
  let E10 := l1Sub10Embed Δ hΔ.1 hr₁_4 hn_ge
  let Efull := l1FullEdgeEmbed (M := M) (m := m) hn hr₁' hr₂' hN₂ hN₃ G
  let E := Efull.comp E10
  have hE10_mem : ∀ v : EuclideanSpace ℂ (Fin 10), E10 v ∈ l1EdgePosSubspace n r₁ := fun v ↦ by
    rw [show E10 v = ∑ i : Fin 10, v i • uniformState (l1Class n r₁ Δ i) from
      l1Sub10Embed_apply Δ hΔ.1 hr₁_4 hn_ge v]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact uniformState_mem_of_single_mem fun p hp ↦
      ket_mem_l1EdgePosSubspace (mem_l1EdgeFinset_iff.mpr (mem_l1Class_iff.mp hp).1)
  have hcheck_10 : ∀ (α : ℝ) (v : EuclideanSpace ℂ (Fin 10)),
      (layer1CheckProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d α).eval (weightOracleStep M) G.weight (E v) =
        E (markedPhaseShift (ℂ ∙ l1Target) α v) := fun α v ↦ by
    change (layer1CheckProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d α).eval (weightOracleStep M) G.weight
      (Efull (E10 v)) = Efull (E10 (markedPhaseShift (ℂ ∙ l1Target) α v))
    rw [eval_layer1CheckProg_embed_marked hn hm hr₁ hr₂ hscale hsmall4 G d huniq hΔ α (hE10_mem v),
      l1FullMarkedPhaseShift_embed Δ hΔ.1 hr₁_4 hn_ge α v]
  have hwalk_10 : ∀ (t : ℕ) (v : EuclideanSpace ℂ (Fin 10)),
      ((l1WalkStepProg (M := M) (m := m) hn (by omega) (by omega)).pow t).eval
          (weightOracleStep M) G.weight (E v) =
        E ((l1Walk n r₁)^[t] v) := fun t v ↦ by
    rw [QProg.eval_pow_apply]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change (l1WalkStepProg (M := M) (m := m) hn (by omega) (by omega)).eval (weightOracleStep M)
        G.weight (Efull (E10 ((l1Walk n r₁)^[t] v))) = _
      rw [eval_l1WalkStepProg_embed hn hr₁' hr₂' hN₂ hN₃ G (hE10_mem _),
        l1FullWalk_embed Δ hΔ.1 hr₁_4 hn_ge]; rfl
  have hcheck_pi : ∀ v : EuclideanSpace ℂ (Fin 10),
      markedPhaseShift (ℂ ∙ l1Target) Real.pi v = -(l1Check v) := fun v ↦ by
    rw [l1Check_apply, map_neg, neg_neg]
  set R10 := iterLinearIsometryEquiv (l1Walk n r₁) (l1T1Odd r₁)
  have hcore_eval : (l1CoreProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d).eval (weightOracleStep M) G.weight
      (l1InitKet hn hr₁' hr₂' hN₂ hN₃) =
      E (((-1 : ℂ) ^ l1T2 n r₁) • ((l1Check.trans R10)^[l1T2 n r₁] (l1Init n r₁))) := by
    rw [l1CoreProg, QProg.eval_comp, LinearIsometryEquiv.trans_apply,
      eval_l1SetupProg hn hr₁' hr₂' hN₂ hN₃ (by omega) G, ← l1Sub10Embed_init Δ hΔ.1 hr₁_4 hn_ge,
      QProg.eval_pow_apply]
    have hiter : ∀ k : ℕ,
        ((((l1WalkStepProg (M := M) (m := m) hn (by omega) (by omega)).pow (l1T1Odd r₁)).comp
            (layer1CheckProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d Real.pi)).eval
          (weightOracleStep M) G.weight)^[k] (E (l1Init n r₁)) =
        E (((-1 : ℂ) ^ k) • ((l1Check.trans R10)^[k] (l1Init n r₁))) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, QProg.eval_comp,
          LinearIsometryEquiv.trans_apply, hcheck_10 Real.pi, hwalk_10 (l1T1Odd r₁),
          map_smul, hcheck_pi, ← iterLinearIsometryEquiv_apply (l1Walk n r₁) (l1T1Odd r₁),
          show iterLinearIsometryEquiv (l1Walk n r₁) (l1T1Odd r₁) _ =
            R10 (((-1 : ℂ) ^ k) • (-l1Check ((l1Check.trans R10)^[k] (l1Init n r₁)))) from rfl,
          map_smul, map_neg, smul_neg, ← neg_smul, neg_eq_neg_one_mul, ← pow_succ']
        rfl
    exact hiter (l1T2 n r₁)
  -- Apply Repaired Lemma 6 (`layer1_success_amplitude_odd_t1`) for `p₁ = l1ExactAmp n r₁ ≥ 1/2`.
  have hp1_ge : (1 : ℝ) / 2 ≤ l1ExactAmp n r₁ := by
    have hlem6 := layer1_success_amplitude_odd_t1 hr₁_4 hn_ge
    unfold l1ExactAmp; linarith only [hlem6, hsmall1]
  have hp1_pos : 0 < l1ExactAmp n r₁ := by linarith only [hp1_ge]
  have hsin_le : Real.sin (Real.pi / (4 * (2 : ℕ) + 2)) ≤ l1ExactAmp n r₁ := by
    have h1 : Real.pi / (4 * ((2 : ℕ) : ℝ) + 2) ≤ Real.pi / 6 := by
      have := Real.pi_pos; norm_num; linarith only [this]
    have h2 : Real.sin (Real.pi / (4 * ((2 : ℕ) : ℝ) + 2)) ≤ Real.sin (Real.pi / 6) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos]) h1
    rw [Real.sin_pi_div_six] at h2
    linarith only [h2, hp1_ge]
  set MSub : Submodule ℂ (ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m)) :=
    ℂ ∙ E l1Target
  set V_post : Submodule ℂ (ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m)) :=
    E.toLinearMap.range
  have hM_le : MSub ≤ V_post := by
    rw [Submodule.span_singleton_le_iff_mem]; exact ⟨l1Target, rfl⟩
  have hψ₀_mem : (l1CoreProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d).eval (weightOracleStep M) G.weight
      (l1InitKet hn hr₁' hr₂' hN₂ hN₃) ∈ V_post := by
    rw [hcore_eval]; exact ⟨_, rfl⟩
  have hproj_norm : ‖(MSub.starProjection ((l1CoreProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d).eval
      (weightOracleStep M) G.weight (l1InitKet hn hr₁' hr₂' hN₂ hN₃)) :
      ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m))‖ = l1ExactAmp n r₁ := by
    set u := E l1Target
    have hu_norm : ‖u‖ = 1 := by
      rw [LinearIsometry.norm_map, norm_l1Target]
    set ψ₀ := (l1CoreProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d).eval (weightOracleStep M) G.weight
      (l1InitKet hn hr₁' hr₂' hN₂ hN₃)
    have hproj : (MSub.starProjection ψ₀ :
        ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m)) =
        ⟪u, ψ₀⟫_ℂ • u := by
      have hker : MSub.starProjection (ψ₀ - ⟪u, ψ₀⟫_ℂ • u) = 0 := by
        refine LinearMap.mem_ker.mp ((Submodule.ker_starProjection MSub).symm ▸ ?_)
        rw [Submodule.mem_orthogonal]; intro w hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hu_norm]; simp [u]
      conv_lhs => rw [show ψ₀ = ⟪u, ψ₀⟫_ℂ • u + (ψ₀ - ⟪u, ψ₀⟫_ℂ • u) by abel]
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr
        (Submodule.smul_mem MSub _ (Submodule.mem_span_singleton_self _)), hker, add_zero]
    rw [hproj, norm_smul, hu_norm, mul_one, show ψ₀ = E (((-1 : ℂ) ^ l1T2 n r₁) •
        ((l1Check.trans R10)^[l1T2 n r₁] (l1Init n r₁))) from hcore_eval,
      LinearIsometry.inner_map_map, inner_smul_right, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    rfl
  have hO_eq : ∀ x ∈ V_post,
      (layer1CheckProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d (longAlpha (l1ExactAmp n r₁) 2)).eval
        (weightOracleStep M) G.weight x =
        markedPhaseShift MSub (longAlpha (l1ExactAmp n r₁) 2) x := by
    rintro _ ⟨v, rfl⟩
    change (layer1CheckProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d _).eval (weightOracleStep M) G.weight
      (E v) = markedPhaseShift MSub _ (E v)
    rw [hcheck_10]
    have hM_eq : MSub = (ℂ ∙ l1Target).map E.toLinearMap := by
      rw [Submodule.map_span, Set.image_singleton]; rfl
    rw [hM_eq]
    set x_proj := (ℂ ∙ l1Target).starProjection v
    set x_perp := v - x_proj
    have hx_mem : x_proj ∈ ℂ ∙ l1Target := Submodule.starProjection_apply_mem _ _
    have hx_orth : x_perp ∈ (ℂ ∙ l1Target)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hEx_orth : E x_perp ∈ ((ℂ ∙ l1Target).map E.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨w, hw, rfl⟩
      change ⟪E w, E x_perp⟫_ℂ = 0
      rw [E.inner_map_map]; exact (Submodule.mem_orthogonal _ _).mp hx_orth w hw
    have hEx_mem : E x_proj ∈ (ℂ ∙ l1Target).map E.toLinearMap := ⟨x_proj, hx_mem, rfl⟩
    have hv_eq : v = x_proj + x_perp := by simp [x_perp]
    rw [hv_eq, map_add, map_add, map_add, map_add,
      markedPhaseShift_of_mem _ hx_mem, markedPhaseShift_of_mem _ hEx_mem,
      markedPhaseShift_of_mem_orthogonal _ hx_orth,
      markedPhaseShift_of_mem_orthogonal _ hEx_orth, map_smul]
  have hboost := QProg.eval_longBoost_exact (l1CoreProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d)
    (layer1CheckProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d (longAlpha (l1ExactAmp n r₁) 2))
    G.weight V_post MSub (l1InitKet hn hr₁' hr₂' hN₂ hN₃)
    (by unfold l1InitKet; exact norm_ket _) hψ₀_mem hM_le hO_eq
    (by rw [hproj_norm]; exact hp1_pos)
    (by rw [hproj_norm]; exact sin_eq_mul_sin_longAlpha hp1_pos hsin_le)
  have hEt : E l1Target = Efull (uniformState (l1Class n r₁ Δ 3)) := by
    change Efull (E10 l1Target) = _; rw [l1Sub10Embed_target]
  rw [← hEt]
  exact hboost

/-- **Layer-1 Preservation on No-Triangle Graphs**: When `G` contains no target triangle,
`layer1Prog` keeps `l1InitKet` inside the clean edge-data subspace `l1ValidEdgeSubspace` (with
norm `1`). -/
theorem eval_layer1Prog_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (hr₁_pos : 0 < r₁)
    (G : WeightedGraph n M) (d : Fin M)
    (hno : ∀ Δ : Finset (Fin n), ¬ IsTargetTriangle G d Δ) :
    let res := (layer1Prog (m := m) hn hr₁ hr₂ hN₂ hN₃ d).eval (weightOracleStep M) G.weight
      (l1InitKet hn hr₁ hr₂ hN₂ hN₃)
    res ∈ l1ValidEdgeSubspace hn hr₁ hr₂ hN₂ hN₃ G ∧ ‖res‖ = 1 := by
  intro res
  set V_post := l1ValidEdgeSubspace (M := M) (m := m) hn hr₁ hr₂ hN₂ hN₃ G
  have hO_id : ∀ (α : ℝ) (x : ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m)),
      x ∈ V_post →
      (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d α).eval (weightOracleStep M)
        G.weight x = x := by
    intro α x hx
    obtain ⟨φ, hφ, rfl⟩ := hx
    change (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d α).eval (weightOracleStep M) G.weight
      (l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G φ) = l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G φ
    refine l1EdgePosSubspace_induction
      (P := fun φ ↦
        (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d α).eval (weightOracleStep M) G.weight
          (l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G φ) = l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G φ)
      (fun p hp ↦ ?_) (by simp)
      (fun a b ha hb ↦ by simp only [map_add, ha, hb])
      (fun c a ha ↦ by simp only [map_smul, ha]) hφ
    have hadj : JohnsonAdj p.R₁ p.R₁' := mem_l1EdgeFinset_iff.mp hp
    have hE : l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G (ket p) =
        l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p := by
      rw [l1FullEdgeEmbed_apply, Finset.sum_eq_single p]
      · simp [ket_apply]
      · intro q _ hqp; simp [ket_apply, hqp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hE]
    exact eval_layer1CheckProg_edge_unmarked hn hr₁ hr₂ hN₂ hN₃ G d hno hadj α
  have hwalk_mem : ∀ (t : ℕ) (x : ValueState (Fin n × Fin n) (WeightBits M)
      (L1FullWork n M r₁ r₂ m)), x ∈ V_post →
      ((l1WalkStepProg (M := M) (m := m) hn hr₁_pos (by omega)).pow t).eval
        (weightOracleStep M) G.weight x ∈ V_post := by
    intro t x hx; rw [QProg.eval_pow_apply]
    induction t with
    | zero => exact hx
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨φ, hφ, hEq⟩ := ih
      rw [← hEq]
      change (l1WalkStepProg (M := M) (m := m) hn hr₁_pos (by omega)).eval (weightOracleStep M)
        G.weight (l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G φ) ∈ V_post
      rw [eval_l1WalkStepProg_embed hn hr₁ hr₂ hN₂ hN₃ G hφ]
      exact ⟨l1FullWalk n r₁ φ, l1FullWalk_mem_edgeSubspace hφ, rfl⟩
  have hinit_mem : l1FullInit n r₁ ∈ l1EdgePosSubspace n r₁ :=
    l1FullInit_mem_of_ket_mem fun _ hp ↦ ket_mem_l1EdgePosSubspace hp
  have hcore_mem : (l1CoreProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d).eval (weightOracleStep M) G.weight
      (l1InitKet hn hr₁ hr₂ hN₂ hN₃) ∈ V_post := by
    rw [l1CoreProg, QProg.eval_comp, LinearIsometryEquiv.trans_apply,
      eval_l1SetupProg hn hr₁ hr₂ hN₂ hN₃ hr₁_pos G, QProg.eval_pow_apply]
    have hstep : ∀ x ∈ V_post,
        (((l1WalkStepProg (M := M) (m := m) hn hr₁_pos (by omega)).pow (l1T1Odd r₁)).comp
          (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d Real.pi)).eval
          (weightOracleStep M) G.weight x ∈ V_post := by
      intro x hx
      rw [QProg.eval_comp, LinearIsometryEquiv.trans_apply, hO_id Real.pi x hx]
      exact hwalk_mem (l1T1Odd r₁) x hx
    have hiter : ∀ k : ℕ,
        ((((l1WalkStepProg (M := M) (m := m) hn hr₁_pos (by omega)).pow (l1T1Odd r₁)).comp
            (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d Real.pi)).eval
          (weightOracleStep M) G.weight)^[k]
          (l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G (l1FullInit n r₁)) ∈ V_post := fun k ↦ by
      induction k with
      | zero => exact ⟨l1FullInit n r₁, hinit_mem, rfl⟩
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    exact hiter (l1T2 n r₁)
  refine ⟨QProg.eval_longBoost_unmarked (l1CoreProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d)
    (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d (longAlpha (l1ExactAmp n r₁) 2))
    G.weight V_post (l1InitKet hn hr₁ hr₂ hN₂ hN₃) (by unfold l1InitKet; exact norm_ket _)
    hcore_mem 2 _ (hO_id _), ?_⟩
  dsimp only [res]; rw [LinearIsometryEquiv.norm_map, l1InitKet, norm_ket]

end Papers.arxiv_2309_13268
