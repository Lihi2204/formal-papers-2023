module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chengkai Zhu, Keming He,
   Mingrui Jing, Xin Wang, "Virtual Quantum Markov Chains", arXiv:2312.02031,
   https://arxiv.org/abs/2312.02031, DOI: https://doi.org/10.1109/tit.2025.3568128. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02031.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Algebraic Characterization of Virtual Quantum Markov Chains

Formalization of the core structural results for Virtual Quantum Markov Chains (VQMCs) under
standard Lean axioms:

1. **Theorem 1** (`isVQMC_iff_ker_thetaB_le_ker_thetaBC`): a tripartite density matrix `ρ_{ABC}` is
   a VQMC in order `A ↔ B ↔ C` if and only if `ker Θ_{B|A} ≤ ker Θ_{BC|A}`, proved via the
   Hilbert–Schmidt orthogonal projection onto `range Θ_{B|A}` and the HPTP-to-CPTP difference
   decomposition.
2. **Sufficient condition** (`isVQMC_of_ker_thetaB_eq_bot`,
   `isVQMC_of_linearIndependent_condBlockB`): linear independence of `{Q_B^{(ij)}}` implies VQMC.
3. **Remark 1** (`isVQMC_tfae`): five-way equivalence between VQMC, kernel inclusion, kernel
   equality, existence of a linear recovery map on blocks, and existence of an HPTP recovery map.
4. **Proposition S1** (`isVQMC_of_isQMC`, `isVQMC_of_hasHJPWDecomp`): every QMC and every state
   with an HJPW direct-sum tensor decomposition is a VQMC.
5. **Proposition S2** (`classicalTripartiteState`, `IsClassicalMarkovChain`,
   `isVQMC_of_isClassicalMarkovChain`): every classical Markov chain is a VQMC.
6. **Proposition 3 (disproof, non-vacuity, and sharp repair)**: refutation of the claim that every
   state classical on `C` is a VQMC (`prop3_disproof_classicalOnC_not_all_vqmc`), non-vacuity
   witness (`prop3_nonvacuous_classicalOnC`), and the sharp necessary-and-sufficient condition
   (`isVQMC_iff_of_classicalOnC`).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_02031

/-! ### 1. Hilbert–Schmidt Projection and Theorem 1 -/

section TheoremOne

/-- Linear equivalence identifying `CStarMatrix B B ℂ` with `EuclideanSpace ℂ (B × B)` under the
Hilbert–Schmidt inner product. -/
private def toEuclideanHS (B : Type*) :
    CStarMatrix B B ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (B × B) where
  toFun X := WithLp.toLp 2 (fun p : B × B ↦ X p.1 p.2)
  invFun v := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ v.ofLp (i, j))
  map_add' X Y := by ext p; rfl
  map_smul' c X := by ext p; rfl
  left_inv X := by ext i j; rfl
  right_inv v := by ext p; rfl

private lemma inner_toEuclideanHS {B : Type*} [Fintype B] (X Y : CStarMatrix B B ℂ) :
    @inner ℂ _ _ (toEuclideanHS B X) (toEuclideanHS B Y) =
      ∑ p : B × B, star (X p.1 p.2) * Y p.1 p.2 := by
  simp [toEuclideanHS, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma inner_toEuclideanHS_star {B : Type*} [Fintype B] (X Y : CStarMatrix B B ℂ) :
    @inner ℂ _ _ (toEuclideanHS B (star X)) (toEuclideanHS B (star Y)) =
      star (@inner ℂ _ _ (toEuclideanHS B X) (toEuclideanHS B Y)) := by
  rw [inner_toEuclideanHS, inner_toEuclideanHS, star_sum]
  calc ∑ p : B × B, star ((star X) p.1 p.2) * (star Y) p.1 p.2
      = ∑ p : B × B, X p.2 p.1 * star (Y p.2 p.1) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [CStarMatrix.star_apply]
    _ = ∑ p : B × B, X p.1 p.2 * star (Y p.1 p.2) :=
        Equiv.sum_comp (Equiv.prodComm B B) fun p : B × B ↦ X p.1 p.2 * star (Y p.1 p.2)
    _ = ∑ p : B × B, star (star (X p.1 p.2) * Y p.1 p.2) := by
        refine Finset.sum_congr rfl fun p _ ↦ by simp [mul_comm]

private lemma star_thetaB_eq {A B C : Type*} [Fintype A] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsSelfAdjoint ρ) (c : A × A → ℂ) :
    star (thetaB ρ c) = thetaB ρ (fun p ↦ star (c (p.2, p.1))) := by
  rw [thetaB_apply, thetaB_apply, star_sum]
  calc ∑ ij : A × A, star (c ij • condBlockB ρ ij.1 ij.2)
      = ∑ ij : A × A, star (c ij) • condBlockB ρ ij.2 ij.1 := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [star_smul, condBlockB_adjoint hρ]
    _ = ∑ ij : A × A, star (c (ij.2, ij.1)) • condBlockB ρ ij.1 ij.2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]

private lemma star_thetaBC_eq {A B C : Type*} [Fintype A]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsSelfAdjoint ρ) (c : A × A → ℂ) :
    star (thetaBC ρ c) = thetaBC ρ (fun p ↦ star (c (p.2, p.1))) := by
  rw [thetaBC_apply, thetaBC_apply, star_sum]
  calc ∑ ij : A × A, star (c ij • condBlockBC ρ ij.1 ij.2)
      = ∑ ij : A × A, star (c ij) • condBlockBC ρ ij.2 ij.1 := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [star_smul, condBlockBC_adjoint hρ]
    _ = ∑ ij : A × A, star (c (ij.2, ij.1)) • condBlockBC ρ ij.1 ij.2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]

private lemma mem_range_thetaB_condBlockB {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) :
    condBlockB ρ i j ∈ LinearMap.range (thetaB ρ) := by
  classical
  refine ⟨fun p ↦ if p = (i, j) then 1 else 0, ?_⟩
  rw [thetaB_apply, Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ (i, j)) h

private lemma exists_hptp_recovery_of_ker_le {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (hker : LinearMap.ker (thetaB ρ) ≤ LinearMap.ker (thetaBC ρ)) :
    ∃ R : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ,
      QuantumInformation.IsHPTP R ∧ ∀ i j : A, R (condBlockB ρ i j) = condBlockBC ρ i j := by
  classical
  have hρ_sa : IsSelfAdjoint ρ :=
    (CStarMatrix.isSelfAdjoint_iff_isHermitian ρ).mpr
      (CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg).isHermitian
  obtain ⟨_, b₀, c₀⟩ := hρ.nonempty
  have hB_pos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨b₀⟩
  have hC_pos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩
  have hd_ne : (Fintype.card (B × C) : ℂ) ≠ 0 := by
    rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hB_pos.ne') (Nat.cast_ne_zero.mpr hC_pos.ne')
  -- Define `M : range (thetaB ρ) →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ` sending
  -- `thetaB ρ c ↦ thetaBC ρ c`.
  let W : Submodule ℂ (CStarMatrix B B ℂ) := LinearMap.range (thetaB ρ)
  let M : W →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ :=
    ((LinearMap.ker (thetaB ρ)).liftQ (thetaBC ρ) hker).comp
      (thetaB ρ).quotKerEquivRange.symm.toLinearMap
  have hM_theta (c : A × A → ℂ) :
      M ⟨thetaB ρ c, LinearMap.mem_range_self (thetaB ρ) c⟩ = thetaBC ρ c := by
    change (LinearMap.ker (thetaB ρ)).liftQ (thetaBC ρ) hker
      ((thetaB ρ).quotKerEquivRange.symm ⟨thetaB ρ c, LinearMap.mem_range_self (thetaB ρ) c⟩) =
      thetaBC ρ c
    have hq : (thetaB ρ).quotKerEquivRange.symm
        ⟨thetaB ρ c, LinearMap.mem_range_self (thetaB ρ) c⟩ =
        Submodule.Quotient.mk c := by
      apply (thetaB ρ).quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hq, Submodule.liftQ_apply]
  have hM_trace (w : W) :
      CStarMatrix.trace (M w) = CStarMatrix.trace (w : CStarMatrix B B ℂ) := by
    obtain ⟨c, hc⟩ := w.2
    have hw : w = ⟨thetaB ρ c, LinearMap.mem_range_self (thetaB ρ) c⟩ := Subtype.ext hc.symm
    rw [hw, hM_theta c]
    have hpt : CStarMatrix.partialTraceRightLinearMap B C (thetaBC ρ c) = thetaB ρ c :=
      DFunLike.congr_fun (partialTraceRightLinearMap_comp_thetaBC ρ) c
    calc CStarMatrix.trace (thetaBC ρ c)
        = CStarMatrix.trace (CStarMatrix.partialTraceRightCP B C (thetaBC ρ c)) :=
          (CStarMatrix.trace_partialTraceRightCP B C (thetaBC ρ c)).symm
      _ = CStarMatrix.trace (CStarMatrix.partialTraceRightLinearMap B C (thetaBC ρ c)) := by
          rw [← CStarMatrix.toLinearMap_partialTraceRightCP B C]; rfl
      _ = CStarMatrix.trace ((⟨thetaB ρ c, LinearMap.mem_range_self (thetaB ρ) c⟩ : W) :
            CStarMatrix B B ℂ) := by
          rw [hpt]
  -- Orthogonal projection onto `W` via Hilbert–Schmidt identification with `EuclideanSpace`.
  let e := toEuclideanHS B
  let U : Submodule ℂ (EuclideanSpace ℂ (B × B)) := W.map e.toLinearMap
  have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace U
  let P_op : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix B B ℂ :=
    (e.symm.toLinearMap.comp U.starProjection.toLinearMap).comp e.toLinearMap
  have hP_mem (X : CStarMatrix B B ℂ) : P_op X ∈ W := by
    have hu : U.starProjection (e X) ∈ U := U.starProjection_apply_mem (e X)
    obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp hu
    have hEq : P_op X = w := by
      change e.symm (U.starProjection (e X)) = w
      rw [← hwe]
      exact e.symm_apply_apply w
    exact hEq ▸ hw
  let PW : CStarMatrix B B ℂ →ₗ[ℂ] W := P_op.codRestrict W hP_mem
  have hP_eq_self {X : CStarMatrix B B ℂ} (hX : X ∈ W) : P_op X = X := by
    have heX : e X ∈ U := Submodule.mem_map_of_mem hX
    change e.symm (U.starProjection (e X)) = X
    rw [U.starProjection_eq_self_iff.mpr heX]
    exact e.symm_apply_apply X
  let P_perp : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix B B ℂ := LinearMap.id - P_op
  have hP_add (X : CStarMatrix B B ℂ) : P_op X + P_perp X = X := by
    simp [P_perp]
  have hP_perp_mem_ortho (X : CStarMatrix B B ℂ) : e (P_perp X) ∈ Uᗮ := by
    have hsub : e (P_perp X) = e X - U.starProjection (e X) := by
      change e (X - e.symm (U.starProjection (e X))) = _
      rw [map_sub, e.apply_symm_apply]
    rw [hsub]
    exact U.sub_starProjection_mem_orthogonal (e X)
  -- `W` and `Uᗮ` are closed under `star`, hence `P_op` commutes with `star`.
  have hW_star {X : CStarMatrix B B ℂ} (hX : X ∈ W) : star X ∈ W := by
    obtain ⟨c, rfl⟩ := hX
    exact ⟨fun p ↦ star (c (p.2, p.1)), (star_thetaB_eq hρ_sa c).symm⟩
  have hP_star (X : CStarMatrix B B ℂ) : P_op (star X) = star (P_op X) := by
    have hmemU : e (star (P_op X)) ∈ U := Submodule.mem_map_of_mem (hW_star (hP_mem X))
    have horth : e (star (P_perp X)) ∈ Uᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
      have hwstar : e (star w) ∈ U := Submodule.mem_map_of_mem (hW_star hw)
      have h0 : @inner ℂ _ _ (e (star w)) (e (P_perp X)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hwstar (hP_perp_mem_ortho X)
      have h1 : @inner ℂ _ _ (e (star (star w))) (e (star (P_perp X))) =
          star (@inner ℂ _ _ (e (star w)) (e (P_perp X))) :=
        inner_toEuclideanHS_star (star w) (P_perp X)
      rw [star_star, h0, star_zero] at h1
      exact h1
    have hdecomp : e (star X) = e (star (P_op X)) + e (star (P_perp X)) := by
      rw [← map_add, ← star_add, hP_add]
    have hproj : U.starProjection (e (star X)) = e (star (P_op X)) := by
      exact U.eq_starProjection_of_mem_orthogonal' hmemU horth hdecomp
    change e.symm (U.starProjection (e (star X))) = star (P_op X)
    rw [hproj, e.symm_apply_apply]
  -- Define `N(X) = (trace X / (|B| * |C|)) • 1` and `R = M ∘ P_op + N ∘ P_perp`.
  let N : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ :=
    { toFun X := (CStarMatrix.trace X / (Fintype.card (B × C) : ℂ)) •
        (1 : CStarMatrix (B × C) (B × C) ℂ)
      map_add' X Y := by simp [add_div, add_smul]
      map_smul' c X := by simp [mul_div_assoc, smul_smul] }
  let R : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ :=
    M.comp PW + N.comp P_perp
  refine ⟨R, (QuantumInformation.isHPTP_iff R).mpr ⟨?_, ?_⟩, ?_⟩
  · -- Hermitian-preserving: show `R (star X) = star (R X)` for all `X`.
    rw [QuantumInformation.isHermitianPreserving_iff_map_star]
    intro X
    have hM_star : M (PW (star X)) = star (M (PW X)) := by
      obtain ⟨a, ha⟩ := (PW X).2
      have hPX : PW X = ⟨thetaB ρ a, LinearMap.mem_range_self (thetaB ρ) a⟩ :=
        Subtype.ext ha.symm
      have hPsX : PW (star X) =
          ⟨thetaB ρ (fun p ↦ star (a (p.2, p.1))),
            LinearMap.mem_range_self (thetaB ρ) _⟩ := by
        apply Subtype.ext
        change P_op (star X) = thetaB ρ (fun p ↦ star (a (p.2, p.1)))
        rw [hP_star X, ← star_thetaB_eq hρ_sa a]
        exact congrArg star ha.symm
      rw [hPX, hPsX, hM_theta, hM_theta, star_thetaBC_eq hρ_sa a]
    have hN_star : N (P_perp (star X)) = star (N (P_perp X)) := by
      have hperp_star : P_perp (star X) = star (P_perp X) := by
        simp [P_perp, hP_star X, star_sub]
      rw [hperp_star]
      change (CStarMatrix.trace (star (P_perp X)) / (Fintype.card (B × C) : ℂ)) •
          (1 : CStarMatrix (B × C) (B × C) ℂ) =
        star ((CStarMatrix.trace (P_perp X) / (Fintype.card (B × C) : ℂ)) •
          (1 : CStarMatrix (B × C) (B × C) ℂ))
      rw [star_smul, star_one, star_div₀, CStarMatrix.star_eq_conjTranspose,
        CStarMatrix.trace_conjTranspose]
      congr 2
      exact (Complex.conj_natCast (Fintype.card (B × C))).symm
    change M (PW (star X)) + N (P_perp (star X)) = star (M (PW X) + N (P_perp X))
    rw [star_add, hM_star, hN_star]
  · -- Trace-preserving: `trace (R X) = trace (P_op X) + trace (P_perp X) = trace X`.
    intro X
    change CStarMatrix.trace (M (PW X) + N (P_perp X)) = CStarMatrix.trace X
    rw [CStarMatrix.trace_add, hM_trace (PW X)]
    have hN_tr : CStarMatrix.trace (N (P_perp X)) = CStarMatrix.trace (P_perp X) := by
      change CStarMatrix.trace ((CStarMatrix.trace (P_perp X) / (Fintype.card (B × C) : ℂ)) •
          (1 : CStarMatrix (B × C) (B × C) ℂ)) = CStarMatrix.trace (P_perp X)
      rw [CStarMatrix.trace_smul, CStarMatrix.trace_one, smul_eq_mul, div_mul_cancel₀ _ hd_ne]
    rw [hN_tr, ← CStarMatrix.trace_add]
    exact congrArg CStarMatrix.trace (hP_add X)
  · -- Recovery on conditional blocks `Q_B^{(ij)}`.
    intro i j
    have hmem : condBlockB ρ i j ∈ W := mem_range_thetaB_condBlockB ρ i j
    have hPij : P_op (condBlockB ρ i j) = condBlockB ρ i j := hP_eq_self hmem
    have hperp0 : P_perp (condBlockB ρ i j) = 0 := by simp [P_perp, hPij]
    change M (PW (condBlockB ρ i j)) + N (P_perp (condBlockB ρ i j)) = condBlockBC ρ i j
    rw [hperp0, map_zero, add_zero]
    let eij : A × A → ℂ := fun p ↦ if p = (i, j) then 1 else 0
    have heij_B : thetaB ρ eij = condBlockB ρ i j := by
      rw [thetaB_apply, Finset.sum_eq_single (i, j)]
      · simp [eij]
      · intro p _ hp; simp [eij, hp]
      · intro h; exact absurd (Finset.mem_univ (i, j)) h
    have heij_BC : thetaBC ρ eij = condBlockBC ρ i j := by
      rw [thetaBC_apply, Finset.sum_eq_single (i, j)]
      · simp [eij]
      · intro p _ hp; simp [eij, hp]
      · intro h; exact absurd (Finset.mem_univ (i, j)) h
    have hPW_eq : PW (condBlockB ρ i j) =
        ⟨thetaB ρ eij, LinearMap.mem_range_self (thetaB ρ) eij⟩ :=
      Subtype.ext (hPij.trans heij_B.symm)
    rw [hPW_eq, hM_theta eij, heij_BC]

/-- **Theorem 1** (main necessary and sufficient characterization of VQMCs): a tripartite density
matrix `ρ_{ABC}` is a virtual quantum Markov chain in order `A ↔ B ↔ C` if and only if
`ker Θ_{B|A} ≤ ker Θ_{BC|A}`. -/
theorem isVQMC_iff_ker_thetaB_le_ker_thetaBC {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    IsVQMC ρ ↔ LinearMap.ker (thetaB ρ) ≤ LinearMap.ker (thetaBC ρ) := by
  constructor
  · intro hvqmc c hc
    rw [isVQMC_def] at hvqmc
    obtain ⟨_, k, η, N, hrec⟩ := hvqmc
    let R : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ :=
      ∑ t : Fin k, (η t : ℂ) • (N t).toCP.toLinearMap
    have hblocks : ∀ i j : A, R (condBlockB ρ i j) = condBlockBC ρ i j :=
      (idTensorLinearMap_partialTraceC_eq_iff R ρ).mp hrec
    rw [LinearMap.mem_ker] at hc ⊢
    calc thetaBC ρ c = ∑ ij : A × A, c ij • R (condBlockB ρ ij.1 ij.2) := by
          rw [thetaBC_apply]
          exact Finset.sum_congr rfl fun ij _ ↦ by rw [hblocks ij.1 ij.2]
      _ = R (thetaB ρ c) := by
          rw [thetaB_apply, map_sum]
          exact Finset.sum_congr rfl fun ij _ ↦ (map_smul R (c ij) _).symm
      _ = 0 := by rw [hc, map_zero]
  · intro hker
    obtain ⟨R, hR_hptp, hR_blocks⟩ := exists_hptp_recovery_of_ker_le hρ hker
    obtain ⟨c₁, c₂, N₁, N₂, _, _, _, hR_eq⟩ :=
      QuantumInformation.exists_quantumChannel_sub_decomposition hR_hptp
    have hR_lin : R = (c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap := by
      ext X p q
      have hX := congrArg (fun Z : CStarMatrix (B × C) (B × C) ℂ ↦ Z p q) (hR_eq X)
      have h1 : N₁ X p q = N₁.toCP.toLinearMap X p q := rfl
      have h2 : N₂ X p q = N₂.toCP.toLinearMap X p q := rfl
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, CStarMatrix.sub_apply,
        CStarMatrix.smul_apply, CStarMatrix.smul_apply, ← h1, ← h2]
      exact hX
    refine isVQMC_of_two_channels hρ (c₁ := c₁) (c₂ := c₂) N₁ N₂ ?_
    rw [← hR_lin, idTensorLinearMap_partialTraceC_eq_iff]
    exact hR_blocks

/-- Sufficient condition: if `ker Θ_{B|A} = ⊥`, then `ρ_{ABC}` is a VQMC. -/
theorem isVQMC_of_ker_thetaB_eq_bot {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (hker : LinearMap.ker (thetaB ρ) = ⊥) : IsVQMC ρ :=
  (isVQMC_iff_ker_thetaB_le_ker_thetaBC hρ).mpr (by rw [hker]; exact bot_le)

/-- Sufficient condition: if the family `{Q_B^{(ij)}}_{i,j ∈ A}` is `ℂ`-linearly independent, then
`ρ_{ABC}` is a VQMC. -/
theorem isVQMC_of_linearIndependent_condBlockB {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (hind : LinearIndependent ℂ (fun ij : A × A ↦ condBlockB ρ ij.1 ij.2)) : IsVQMC ρ := by
  refine isVQMC_of_ker_thetaB_eq_bot hρ ?_
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, thetaB_apply] at hc
  exact funext (Fintype.linearIndependent_iff.mp hind c hc)

/-- **Remark 1**: five-way characterization of VQMCs via kernel inclusion, kernel equality,
arbitrary linear block recovery, and HPTP block recovery. -/
theorem isVQMC_tfae {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    List.TFAE [
      IsVQMC ρ,
      LinearMap.ker (thetaB ρ) ≤ LinearMap.ker (thetaBC ρ),
      LinearMap.ker (thetaB ρ) = LinearMap.ker (thetaBC ρ),
      ∃ M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ,
        ∀ i j, M (condBlockB ρ i j) = condBlockBC ρ i j,
      ∃ M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ,
        QuantumInformation.IsHPTP M ∧ ∀ i j, M (condBlockB ρ i j) = condBlockBC ρ i j
    ] := by
  have hBC_le_B : LinearMap.ker (thetaBC ρ) ≤ LinearMap.ker (thetaB ρ) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← DFunLike.congr_fun (partialTraceRightLinearMap_comp_thetaBC ρ) c,
      LinearMap.comp_apply, hc, map_zero]
  tfae_have 1 ↔ 2 := isVQMC_iff_ker_thetaB_le_ker_thetaBC hρ
  tfae_have 2 → 3 := fun h ↦ le_antisymm h hBC_le_B
  tfae_have 3 → 2 := fun h ↦ le_of_eq h
  tfae_have 2 → 5 := exists_hptp_recovery_of_ker_le hρ
  tfae_have 5 → 4 := fun ⟨M, _, hM⟩ ↦ ⟨M, hM⟩
  tfae_have 4 → 2 := by
    rintro ⟨M, hM⟩ c hc
    rw [LinearMap.mem_ker] at hc ⊢
    calc thetaBC ρ c = ∑ ij : A × A, c ij • M (condBlockB ρ ij.1 ij.2) := by
          rw [thetaBC_apply]
          exact Finset.sum_congr rfl fun ij _ ↦ by rw [hM ij.1 ij.2]
      _ = M (thetaB ρ c) := by
          rw [thetaB_apply, map_sum]
          exact Finset.sum_congr rfl fun ij _ ↦ (map_smul M (c ij) _).symm
      _ = 0 := by rw [hc, map_zero]
  tfae_finish

end TheoremOne

/-! ### 2. Quantum Markov Chains and HJPW Direct-Sum Decompositions (Proposition S1) -/

section QuantumMarkovChains

/-- Every quantum Markov chain is a virtual quantum Markov chain. -/
theorem isVQMC_of_isQMC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsQMC ρ) : IsVQMC ρ :=
  hρ.isVQMC

private lemma hjpwTerm_condBlockB_conj {A B C : Type*} [Fintype B] [Fintype C]
    {k : ℕ} {bL bR : Fin k → ℕ}
    (V : ∀ t : Fin k, Matrix B (Fin (bL t) × Fin (bR t)) ℂ)
    (hV : ∀ t, (V t)ᴴ * V t = 1)
    (hVorth : ∀ t s, t ≠ s → (V t)ᴴ * V s = 0)
    (ρAL : ∀ t : Fin k, CStarMatrix (A × Fin (bL t)) (A × Fin (bL t)) ℂ)
    (ρRC : ∀ t : Fin k, CStarMatrix (Fin (bR t) × C) (Fin (bR t) × C) ℂ)
    (t s : Fin k) (i j : A) :
    (V t)ᴴ * CStarMatrix.ofMatrix.symm
      (condBlockB (hjpwTerm (V s) (ρAL s) (ρRC s)) i j) * V t =
      if s = t then
        Matrix.of fun u v : Fin (bL t) × Fin (bR t) ↦
          ρAL t (i, u.1) (j, v.1) * ∑ r : C, ρRC t (u.2, r) (v.2, r)
      else 0 := by
  classical
  let M : Matrix (Fin (bL s) × Fin (bR s)) (Fin (bL s) × Fin (bR s)) ℂ :=
    Matrix.of fun u v ↦ ρAL s (i, u.1) (j, v.1) * ∑ r : C, ρRC s (u.2, r) (v.2, r)
  have hQ : CStarMatrix.ofMatrix.symm (condBlockB (hjpwTerm (V s) (ρAL s) (ρRC s)) i j) =
      V s * M * (V s)ᴴ := by
    ext b b'
    simp only [M, CStarMatrix.ofMatrix_symm_apply, condBlockB_apply, hjpwTerm_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    calc ∑ r : C, ∑ x₁ : Fin (bL s), ∑ y₁ : Fin (bR s),
            ∑ x₂ : Fin (bL s), ∑ y₂ : Fin (bR s),
              V s b (x₁, y₁) * star (V s b' (x₂, y₂)) *
                ρAL s (i, x₁) (j, x₂) * ρRC s (y₁, r) (y₂, r)
        = ∑ x₁ : Fin (bL s), ∑ y₁ : Fin (bR s), ∑ x₂ : Fin (bL s), ∑ y₂ : Fin (bR s),
            V s b (x₁, y₁) * (ρAL s (i, x₁) (j, x₂) * ∑ r : C, ρRC s (y₁, r) (y₂, r)) *
              star (V s b' (x₂, y₂)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ x₁ : Fin (bL s), ∑ x₂ : Fin (bL s), ∑ y₁ : Fin (bR s), ∑ y₂ : Fin (bR s),
            V s b (x₁, y₁) * (ρAL s (i, x₁) (j, x₂) * ∑ r : C, ρRC s (y₁, r) (y₂, r)) *
              star (V s b' (x₂, y₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x₂ : Fin (bL s), ∑ x₁ : Fin (bL s), ∑ y₁ : Fin (bR s), ∑ y₂ : Fin (bR s),
            V s b (x₁, y₁) * (ρAL s (i, x₁) (j, x₂) * ∑ r : C, ρRC s (y₁, r) (y₂, r)) *
              star (V s b' (x₂, y₂)) :=
          Finset.sum_comm
      _ = ∑ x₂ : Fin (bL s), ∑ x₁ : Fin (bL s), ∑ y₂ : Fin (bR s), ∑ y₁ : Fin (bR s),
            V s b (x₁, y₁) * (ρAL s (i, x₁) (j, x₂) * ∑ r : C, ρRC s (y₁, r) (y₂, r)) *
              star (V s b' (x₂, y₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x₂ : Fin (bL s), ∑ y₂ : Fin (bR s),
            (∑ x₁ : Fin (bL s), ∑ y₁ : Fin (bR s),
              V s b (x₁, y₁) * (ρAL s (i, x₁) (j, x₂) * ∑ r : C, ρRC s (y₁, r) (y₂, r))) *
              star (V s b' (x₂, y₂)) := by
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
          simp_rw [Finset.sum_mul]
  rw [hQ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V t)ᴴ (V s)]
  split_ifs with hst
  · subst hst
    rw [hV s, Matrix.one_mul, Matrix.mul_one]
  · rw [hVorth t s (Ne.symm hst), Matrix.zero_mul]

/-- **Proposition S1** (HJPW proof via Theorem 1): any tripartite state admitting a
Hayden–Jozsa–Petz–Winter direct-sum tensor decomposition
`ρ_{ABC} = ⊕_t q_t ρ_{A b^L_t} ⊗ ρ_{b^R_t C}` satisfies `ker Θ_{B|A} ≤ ker Θ_{BC|A}` and is
therefore a VQMC. -/
theorem isVQMC_of_hasHJPWDecomp {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : HasHJPWDecomp ρ) : IsVQMC ρ := by
  classical
  have hden : CStarMatrix.IsDensityMatrix ρ := hρ.isDensityMatrix
  rw [isVQMC_iff_ker_thetaB_le_ker_thetaBC hden]
  obtain ⟨k, bL, bR, V, q, ρAL, ρRC, hV, hVorth, _, _, _, _, hRC, hρ_eq⟩ :=
    (hasHJPWDecomp_iff ρ).mp hρ
  rw [hρ_eq]
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  let ρ' : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ :=
    ∑ s : Fin k, (q s : ℂ) • hjpwTerm (V s) (ρAL s) (ρRC s)
  let S (t : Fin k) (x x' : Fin (bL t)) : ℂ :=
    (q t : ℂ) * ∑ ij : A × A, c ij * ρAL t (ij.1, x) (ij.2, x')
  have hS_zero (t : Fin k) (x x' : Fin (bL t)) : S t x x' = 0 := by
    have hconj : (V t)ᴴ * CStarMatrix.ofMatrix.symm (thetaB ρ' c) * V t =
        ∑ ij : A × A, c ij • ((q t : ℂ) •
          Matrix.of fun u v : Fin (bL t) × Fin (bR t) ↦
            ρAL t (ij.1, u.1) (ij.2, v.1) * ∑ r : C, ρRC t (u.2, r) (v.2, r)) := by
      have hB : CStarMatrix.ofMatrix.symm (thetaB ρ' c) =
          ∑ ij : A × A, c ij • ∑ s : Fin k, (q s : ℂ) •
            CStarMatrix.ofMatrix.symm (condBlockB (hjpwTerm (V s) (ρAL s) (ρRC s)) ij.1 ij.2) := by
        ext b b'
        simp only [ρ', thetaB_apply, condBlockB_apply, CStarMatrix.ofMatrix_symm_apply,
          CStarMatrix.sum_apply, CStarMatrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        exact Finset.sum_comm
      rw [hB, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have hterm (s : Fin k) :
          (V t)ᴴ * ((q s : ℂ) • CStarMatrix.ofMatrix.symm
            (condBlockB (hjpwTerm (V s) (ρAL s) (ρRC s)) ij.1 ij.2)) * V t =
            if s = t then (q t : ℂ) • Matrix.of fun u v : Fin (bL t) × Fin (bR t) ↦
              ρAL t (ij.1, u.1) (ij.2, v.1) * ∑ r : C, ρRC t (u.2, r) (v.2, r) else 0 := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hjpwTerm_condBlockB_conj V hV hVorth ρAL ρRC]
        split_ifs with hst
        · subst hst; rfl
        · simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h0 : (V t)ᴴ * CStarMatrix.ofMatrix.symm (thetaB ρ' c) * V t = 0 := by
      have htc : thetaB ρ' c = 0 := hc
      have hzero : CStarMatrix.ofMatrix.symm (0 : CStarMatrix B B ℂ) = 0 := rfl
      rw [htc, hzero, Matrix.mul_zero, Matrix.zero_mul]
    have htr_entry (y : Fin (bR t)) :
        S t x x' * ∑ r : C, ρRC t (y, r) (y, r) = 0 := by
      have hE := congrArg (fun M : Matrix (Fin (bL t) × Fin (bR t))
          (Fin (bL t) × Fin (bR t)) ℂ ↦ M (x, y) (x', y)) (h0.symm.trans hconj)
      simp only [Matrix.zero_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply] at hE
      rw [show S t x x' * ∑ r : C, ρRC t (y, r) (y, r) =
          ∑ ij : A × A, c ij * ((q t : ℂ) *
            (ρAL t (ij.1, x) (ij.2, x') * ∑ r : C, ρRC t (y, r) (y, r))) by
        simp only [S, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring]
      exact hE.symm
    have htr_one : ∑ y : Fin (bR t), ∑ r : C, ρRC t (y, r) (y, r) = 1 := by
      have h1 := (hRC t).trace_eq_one
      simpa [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
        CStarMatrix.ofMatrix_symm_apply, Fintype.sum_prod_type] using h1
    calc S t x x' = S t x x' * ∑ y : Fin (bR t), ∑ r : C, ρRC t (y, r) (y, r) := by
          rw [htr_one, mul_one]
      _ = ∑ y : Fin (bR t), S t x x' * ∑ r : C, ρRC t (y, r) (y, r) := Finset.mul_sum ..
      _ = 0 := Finset.sum_eq_zero fun y _ ↦ htr_entry y
  ext ⟨b, r⟩ ⟨b', r'⟩
  simp only [thetaBC_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    condBlockBC_apply, hjpwTerm_apply, CStarMatrix.zero_apply]
  have hswap :
      (∑ ij : A × A, c ij * ∑ t : Fin k, (q t : ℂ) *
        ∑ x : Fin (bL t), ∑ y : Fin (bR t), ∑ x' : Fin (bL t), ∑ y' : Fin (bR t),
          V t b (x, y) * star (V t b' (x', y')) *
            ρAL t (ij.1, x) (ij.2, x') * ρRC t (y, r) (y', r')) =
      ∑ t : Fin k, ∑ x : Fin (bL t), ∑ y : Fin (bR t), ∑ x' : Fin (bL t), ∑ y' : Fin (bR t),
        V t b (x, y) * star (V t b' (x', y')) * S t x x' * ρRC t (y, r) (y', r') := by
    simp only [S, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun ij _ ↦ by ring
  rw [hswap]
  exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun x _ ↦
    Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun x' _ ↦
      Finset.sum_eq_zero fun y' _ ↦ by rw [hS_zero t x x', mul_zero, zero_mul]

end QuantumMarkovChains

/-! ### 3. Classical Markov Chains (Proposition S2) -/

section ClassicalMarkovChains

/-- Diagonal tripartite quantum state embedded from a joint probability distribution
`p : A → B → C → ℝ`: `ρ_{ABC} = ∑_{a,b,c} p(a, b, c) |a, b, c⟩⟨a, b, c|`. -/
def classicalTripartiteState {A B C : Type*} (p : A → B → C → ℝ) :
    CStarMatrix (A × (B × C)) (A × (B × C)) ℂ :=
  let := Classical.decEq A
  let := Classical.decEq B
  let := Classical.decEq C
  CStarMatrix.ofMatrix (Matrix.diagonal fun x : A × (B × C) ↦ (p x.1 x.2.1 x.2.2 : ℂ))

theorem classicalTripartiteState_def {A B C : Type*} (p : A → B → C → ℝ) :
    classicalTripartiteState p =
      let := Classical.decEq A
      let := Classical.decEq B
      let := Classical.decEq C
      CStarMatrix.ofMatrix (Matrix.diagonal fun x : A × (B × C) ↦ (p x.1 x.2.1 x.2.2 : ℂ)) := by
  rfl

@[simp] theorem classicalTripartiteState_apply {A B C : Type*} [DecidableEq A] [DecidableEq B]
    [DecidableEq C] (p : A → B → C → ℝ) (x y : A × (B × C)) :
    classicalTripartiteState p x y = if x = y then (p x.1 x.2.1 x.2.2 : ℂ) else 0 := by
  rw [classicalTripartiteState_def]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
  by_cases h : x = y <;> simp [h]

/-- A joint distribution `p : A → B → C → ℝ` is a *classical Markov chain* in order
`A ↔ B ↔ C` if `p ≥ 0`, `∑ p = 1`, and `p(a, b, c) p_B(b) = p_{AB}(a, b) p_{BC}(b, c)` for all
`a, b, c`. -/
def IsClassicalMarkovChain {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : A → B → C → ℝ) : Prop :=
  (∀ a b c, 0 ≤ p a b c) ∧
    (∑ a : A, ∑ b : B, ∑ c : C, p a b c = 1) ∧
    ∀ a b c,
      p a b c * (∑ a' : A, ∑ c' : C, p a' b c') =
        (∑ c' : C, p a b c') * (∑ a' : A, p a' b c)

theorem isClassicalMarkovChain_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : A → B → C → ℝ) :
    IsClassicalMarkovChain p =
      ((∀ a b c, 0 ≤ p a b c) ∧
        (∑ a : A, ∑ b : B, ∑ c : C, p a b c = 1) ∧
        ∀ a b c,
          p a b c * (∑ a' : A, ∑ c' : C, p a' b c') =
            (∑ c' : C, p a b c') * (∑ a' : A, p a' b c)) := by rfl

@[simp] theorem isClassicalMarkovChain_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : A → B → C → ℝ) :
    IsClassicalMarkovChain p ↔
      (∀ a b c, 0 ≤ p a b c) ∧
        (∑ a : A, ∑ b : B, ∑ c : C, p a b c = 1) ∧
        ∀ a b c,
          p a b c * (∑ a' : A, ∑ c' : C, p a' b c') =
            (∑ c' : C, p a b c') * (∑ a' : A, p a' b c) := Iff.rfl

/-- Any probability distribution `p : A → B → C → ℝ` defines a diagonal density matrix
`classicalTripartiteState p`. -/
theorem classicalTripartiteState_isDensityMatrix {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {p : A → B → C → ℝ}
    (hnonneg : ∀ a b c, 0 ≤ p a b c) (hsum : ∑ a : A, ∑ b : B, ∑ c : C, p a b c = 1) :
    CStarMatrix.IsDensityMatrix (classicalTripartiteState p) := by
  classical
  rw [CStarMatrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef,
    classicalTripartiteState_def, Equiv.symm_apply_apply, CStarMatrix.trace_ofMatrix]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_diagonal_iff]
    intro x
    exact_mod_cast hnonneg x.1 x.2.1 x.2.2
  · rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Complex.ofReal_sum]
    exact_mod_cast hsum

/-- **Proposition S2**: every classical Markov chain `p` on `A × B × C` yields a VQMC
`classicalTripartiteState p`. -/
theorem isVQMC_of_isClassicalMarkovChain {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {p : A → B → C → ℝ}
    (hp : IsClassicalMarkovChain p) : IsVQMC (classicalTripartiteState p) := by
  classical
  obtain ⟨hnn, hsum, hmarkov⟩ := hp
  have hden := classicalTripartiteState_isDensityMatrix hnn hsum
  rw [isVQMC_iff_ker_thetaB_le_ker_thetaBC hden]
  intro w hw
  rw [LinearMap.mem_ker] at hw ⊢
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp only [thetaBC_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    condBlockBC_apply, classicalTripartiteState_apply, CStarMatrix.zero_apply]
  by_cases hbc : (b, c) = (b', c')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
    have hdiag : ∑ a : A, w (a, a) * (∑ c' : C, (p a b c' : ℂ)) = 0 := by
      have h0 := congrArg (fun M : CStarMatrix B B ℂ ↦ M b b) hw
      simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
        condBlockB_apply, classicalTripartiteState_apply, CStarMatrix.zero_apply,
        Fintype.sum_prod_type] at h0
      have hsimpl :
          (∑ a : A, ∑ a' : A, w (a, a') * ∑ c' : C,
              if (a, (b, c')) = (a', (b, c')) then (p a b c' : ℂ) else 0) =
            ∑ a : A, w (a, a) * ∑ c' : C, (p a b c' : ℂ) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'
          have hne : ∀ c' : C, (a, (b, c')) ≠ (a', (b, c')) :=
            fun c' h ↦ ha' (congrArg Prod.fst h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ a) h
      exact hsimpl.symm.trans h0
    have hsum_eq :
        (∑ ij : A × A, w ij *
            if (ij.1, (b, c)) = (ij.2, (b, c)) then (p ij.1 b c : ℂ) else 0) =
          ∑ a : A, w (a, a) * (p a b c : ℂ) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        have hne : (a, (b, c)) ≠ (a', (b, c)) := fun h ↦ ha' (congrArg Prod.fst h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsum_eq]
    let pB : ℝ := ∑ a' : A, ∑ c' : C, p a' b c'
    by_cases hpB : pB = 0
    · have hp_zero (a : A) : p a b c = 0 := by
        have h1 : ∑ c' : C, p a b c' = 0 := by
          have hle : ∑ c' : C, p a b c' ≤ pB :=
            Finset.single_le_sum (f := fun a' ↦ ∑ c' : C, p a' b c')
              (fun a' _ ↦ Finset.sum_nonneg fun c' _ ↦ hnn a' b c') (Finset.mem_univ a)
          exact le_antisymm (hpB ▸ hle) (Finset.sum_nonneg fun c' _ ↦ hnn a b c')
        have hle2 : p a b c ≤ ∑ c' : C, p a b c' :=
          Finset.single_le_sum (fun c' _ ↦ hnn a b c') (Finset.mem_univ c)
        exact le_antisymm (h1 ▸ hle2) (hnn a b c)
      exact Finset.sum_eq_zero fun a _ ↦ by simp [hp_zero a]
    · have hpBC : (pB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpB
      apply mul_right_cancel₀ hpBC
      rw [zero_mul, Finset.sum_mul]
      have hterm (a : A) :
          w (a, a) * (p a b c : ℂ) * (pB : ℂ) =
            (w (a, a) * ∑ c' : C, (p a b c' : ℂ)) * (∑ a' : A, (p a' b c : ℂ)) := by
        have hm : (p a b c : ℂ) * (pB : ℂ) =
            (∑ c' : C, (p a b c' : ℂ)) * (∑ a' : A, (p a' b c : ℂ)) := by
          have hR := congrArg (fun r : ℝ ↦ (r : ℂ)) (hmarkov a b c)
          simpa [pB, Complex.ofReal_sum, Complex.ofReal_mul] using hR
        rw [mul_assoc, hm, ← mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul, hdiag, zero_mul]
  · refine Finset.sum_eq_zero fun ij _ ↦ ?_
    have hne : (ij.1, (b, c)) ≠ (ij.2, (b', c')) := fun h ↦ hbc (congrArg Prod.snd h)
    simp [hne]

end ClassicalMarkovChains

/-! ### 4. Proposition 3: Classical-on-`C` States — Disproof, Non-Vacuity, and Sharp Repair -/

section PropositionThree

/-- A tripartite state `ρ_{ABC}` is *classical on subsystem `C`* if
`ρ_{ABC} = ∑_k p_k (ρ_{AB}^{(k)} ⊗ |k⟩⟨k|_C)` for a probability distribution `p` on `C` and
density matrices `ρ_{AB}^{(k)}` on `A × B`. -/
def IsClassicalOnC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : Prop :=
  let := Classical.decEq C
  ∃ (p : C → ℝ) (ρAB : C → CStarMatrix (A × B) (A × B) ℂ),
    (∀ k, 0 ≤ p k) ∧ (∑ k : C, p k = 1) ∧ (∀ k, CStarMatrix.IsDensityMatrix (ρAB k)) ∧
      ρ = ∑ k : C, (p k : ℂ) • reindexAssoc A B C
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (ρAB k) ⊗ₖ
            CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis k k)))

theorem isClassicalOnC_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    IsClassicalOnC ρ =
      (let := Classical.decEq C
      ∃ (p : C → ℝ) (ρAB : C → CStarMatrix (A × B) (A × B) ℂ),
        (∀ k, 0 ≤ p k) ∧ (∑ k : C, p k = 1) ∧ (∀ k, CStarMatrix.IsDensityMatrix (ρAB k)) ∧
          ρ = ∑ k : C, (p k : ℂ) • reindexAssoc A B C
            (CStarMatrix.ofMatrix
              (CStarMatrix.ofMatrix.symm (ρAB k) ⊗ₖ
                CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis k k)))) := by rfl

theorem isClassicalOnC_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    IsClassicalOnC ρ ↔
      ∃ (p : C → ℝ) (ρAB : C → CStarMatrix (A × B) (A × B) ℂ),
        (∀ k, 0 ≤ p k) ∧ (∑ k : C, p k = 1) ∧ (∀ k, CStarMatrix.IsDensityMatrix (ρAB k)) ∧
          ρ = ∑ k : C, (p k : ℂ) • reindexAssoc A B C
            (CStarMatrix.ofMatrix
              (CStarMatrix.ofMatrix.symm (ρAB k) ⊗ₖ
                CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis k k))) := by
  rw [isClassicalOnC_def, Subsingleton.elim (Classical.decEq C) ‹DecidableEq C›]

theorem classicalOnC_sum_apply {A B C : Type*} [Fintype C] [DecidableEq C]
    (p : C → ℝ) (ρAB : C → CStarMatrix (A × B) (A × B) ℂ)
    (a a' : A) (b b' : B) (c c' : C) :
    (∑ k : C, (p k : ℂ) • reindexAssoc A B C
      (CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (ρAB k) ⊗ₖ
          CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis k k))))
      (a, (b, c)) (a', (b', c')) =
      if c = c' then (p c : ℂ) * ρAB c (a, b) (a', b') else 0 := by
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, reindexAssoc_apply,
    CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.stdBasis_apply]
  by_cases hcc' : c = c'
  · subst hcc'
    rw [Finset.sum_eq_single c]
    · simp
    · intro k _ hkc; simp [hkc]
    · intro h; exact absurd (Finset.mem_univ c) h
  · simp only [hcc', ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hck : k = c
    · subst hck; simp [hcc']
    · simp [hck]

/-- Every state classical on subsystem `C` is a density matrix. -/
theorem IsClassicalOnC.isDensityMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsClassicalOnC ρ) :
    CStarMatrix.IsDensityMatrix ρ := by
  classical
  obtain ⟨p, ρAB, hp0, hpsum, hAB, rfl⟩ := (isClassicalOnC_iff ρ).mp hρ
  rw [CStarMatrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [← reindexAssoc_symm_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef]
    have hsum : CStarMatrix.ofMatrix.symm ((reindexAssoc A B C).symm
        (∑ k : C, (p k : ℂ) • reindexAssoc A B C
          (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (ρAB k) ⊗ₖ
              CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis k k))))) =
        ∑ k : C, p k • (CStarMatrix.ofMatrix.symm (ρAB k) ⊗ₖ
          CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis k k)) := by
      ext x y
      rw [CStarMatrix.ofMatrix_symm_apply, reindexAssoc_symm_apply, CStarMatrix.sum_apply,
        Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [CStarMatrix.smul_apply, Matrix.smul_apply, reindexAssoc_apply,
        CStarMatrix.ofMatrix_apply, Matrix.kroneckerMap_apply, CStarMatrix.ofMatrix_symm_apply,
        CStarMatrix.ofMatrix_symm_apply, Complex.real_smul, smul_eq_mul]
    rw [hsum]
    refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
    have h1 : (CStarMatrix.ofMatrix.symm (ρAB k)).PosSemidef :=
      CStarMatrix.nonneg_iff_posSemidef.mp (hAB k).nonneg
    have h2 : (CStarMatrix.ofMatrix.symm
        (CStarMatrix.stdBasis k k : CStarMatrix C C ℂ)).PosSemidef :=
      CStarMatrix.nonneg_iff_posSemidef.mp (CStarMatrix.stdBasis_diag_nonneg k)
    exact (h1.kronecker h2).smul (hp0 k)
  · rw [CStarMatrix.trace_sum]
    have hterm (k : C) :
        CStarMatrix.trace ((p k : ℂ) • reindexAssoc A B C
          (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (ρAB k) ⊗ₖ
              CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis k k)))) = (p k : ℂ) := by
      rw [CStarMatrix.trace_smul, smul_eq_mul, ← trace_reindexAssoc_symm,
        LinearEquiv.symm_apply_apply, CStarMatrix.trace_ofMatrix, Matrix.trace_kronecker]
      have htrAB : (CStarMatrix.ofMatrix.symm (ρAB k)).trace = 1 := (hAB k).trace_eq_one
      have htrC : (CStarMatrix.ofMatrix.symm
          (CStarMatrix.stdBasis k k : CStarMatrix C C ℂ)).trace = 1 := by
        simpa [CStarMatrix.trace_def] using CStarMatrix.trace_stdBasis k k
      rw [htrAB, htrC, mul_one, mul_one]
    simp_rw [hterm, ← Complex.ofReal_sum, hpsum, Complex.ofReal_one]

/-- **Sharp repair of Proposition 3**: a classical-on-`C` state
`ρ = ∑_k p_k (ρ_{AB}^{(k)} ⊗ |k⟩⟨k|_C)` is a VQMC if and only if every `c ∈ ker Θ_{B|A}`
annihilates each conditional-block combination `∑_{i,j} c_{ij} ⟨i|_A ρ_{AB}^{(k)} |j⟩_A` for all
`k` with `p_k ≠ 0`. -/
theorem isVQMC_iff_of_classicalOnC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq C] {p : C → ℝ} {ρAB : C → CStarMatrix (A × B) (A × B) ℂ}
    (hp0 : ∀ k, 0 ≤ p k) (hpsum : ∑ k : C, p k = 1)
    (hAB : ∀ k, CStarMatrix.IsDensityMatrix (ρAB k)) :
    let ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ :=
      ∑ k : C, (p k : ℂ) • reindexAssoc A B C
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (ρAB k) ⊗ₖ
            CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis k k)))
    IsVQMC ρ ↔
      ∀ c : A × A → ℂ, thetaB ρ c = 0 → ∀ k : C, p k ≠ 0 →
        ∑ ij : A × A, c ij •
          CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (ρAB k)).submatrix
            (ij.1, ·) (ij.2, ·)) = 0 := by
  intro ρ
  have hcl : IsClassicalOnC ρ := (isClassicalOnC_iff ρ).mpr ⟨p, ρAB, hp0, hpsum, hAB, rfl⟩
  rw [isVQMC_iff_ker_thetaB_le_ker_thetaBC hcl.isDensityMatrix]
  constructor
  · intro hker c hc k hpk
    have hBC : thetaBC ρ c = 0 := hker (LinearMap.mem_ker.mpr hc)
    ext b b'
    have h0 := congrArg (fun M : CStarMatrix (B × C) (B × C) ℂ ↦ M (b, k) (b', k)) hBC
    simp only [thetaBC_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      condBlockBC_apply, CStarMatrix.zero_apply] at h0
    have h0' : ∑ ij : A × A, c ij * ((p k : ℂ) * ρAB k (ij.1, b) (ij.2, b')) = 0 := by
      have hterm (ij : A × A) :
          ρ (ij.1, (b, k)) (ij.2, (b', k)) = (p k : ℂ) * ρAB k (ij.1, b) (ij.2, b') := by
        dsimp only [ρ]
        simpa using classicalOnC_sum_apply p ρAB ij.1 ij.2 b b' k k
      simpa [hterm] using h0
    have hfac :
        (p k : ℂ) * ∑ ij : A × A, c ij * ρAB k (ij.1, b) (ij.2, b') = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun ij _ ↦ by ring).trans h0'
    have hsum0 := (mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr hpk)
    simpa [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul] using hsum0
  · intro hcond c hc
    rw [LinearMap.mem_ker] at hc ⊢
    ext ⟨b, k⟩ ⟨b', k'⟩
    simp only [thetaBC_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      condBlockBC_apply, CStarMatrix.zero_apply]
    have hentry (ij : A × A) :
        ρ (ij.1, (b, k)) (ij.2, (b', k')) =
          if k = k' then (p k : ℂ) * ρAB k (ij.1, b) (ij.2, b') else 0 := by
      exact classicalOnC_sum_apply p ρAB ij.1 ij.2 b b' k k'
    simp_rw [hentry]
    by_cases hkk' : k = k'
    · subst hkk'
      simp only [↓reduceIte]
      by_cases hpk : p k = 0
      · simp [hpk]
      · have h0 := congrArg (fun M : CStarMatrix B B ℂ ↦ M b b') (hcond c hc k hpk)
        simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
          CStarMatrix.ofMatrix_apply, Matrix.submatrix_apply, CStarMatrix.ofMatrix_symm_apply,
          CStarMatrix.zero_apply] at h0
        calc ∑ ij : A × A, c ij * ((p k : ℂ) * ρAB k (ij.1, b) (ij.2, b'))
            = (p k : ℂ) * ∑ ij : A × A, c ij * ρAB k (ij.1, b) (ij.2, b') := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [h0, mul_zero]
    · simp [hkk']

/-- **Disproof of Proposition 3**: not every tripartite state classical on `C` is a VQMC.
Counterexample on `Fin 2 × (Fin 2 × Fin 2)`: `ρ = (1/2)|000⟩⟨000| + (1/2)|101⟩⟨101|`, which is
classical on `C`, has `Q_B^{(00)} = Q_B^{(11)} = (1/2)|0⟩⟨0|`, so
`e_{(0,0)} - e_{(1,1)} ∈ ker Θ_{B|A} \ ker Θ_{BC|A}`. -/
theorem prop3_disproof_classicalOnC_not_all_vqmc :
    ¬ ∀ ρ : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ,
      IsClassicalOnC ρ → IsVQMC ρ := by
  intro hall
  let p : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let ρAB : Fin 2 → CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun k ↦ CStarMatrix.stdBasis (k, 0) (k, 0)
  have hp0 : ∀ k, 0 ≤ p k := fun _ ↦ by norm_num [p]
  have hpsum : ∑ k : Fin 2, p k = 1 := by simp [p]
  have hAB : ∀ k, CStarMatrix.IsDensityMatrix (ρAB k) :=
    fun k ↦ CStarMatrix.isDensityMatrix_pure_stdBasis (k, 0)
  let ρ : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
    ∑ k : Fin 2, (p k : ℂ) • reindexAssoc (Fin 2) (Fin 2) (Fin 2)
      (CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (ρAB k) ⊗ₖ
          CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis k k)))
  have hcl : IsClassicalOnC ρ := (isClassicalOnC_iff ρ).mpr ⟨p, ρAB, hp0, hpsum, hAB, rfl⟩
  have hvqmc : IsVQMC ρ := hall ρ hcl
  have hcond := (isVQMC_iff_of_classicalOnC hp0 hpsum hAB).mp hvqmc
  let c : Fin 2 × Fin 2 → ℂ := fun ij ↦
    if ij = (0, 0) then 1 else if ij = (1, 1) then -1 else 0
  have hc_ker : thetaB ρ c = 0 := by
    ext b b'
    simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      condBlockB_apply, CStarMatrix.zero_apply]
    have hentry (ij : Fin 2 × Fin 2) (k : Fin 2) :
        ρ (ij.1, (b, k)) (ij.2, (b', k)) = (p k : ℂ) * ρAB k (ij.1, b) (ij.2, b') := by
      dsimp only [ρ]
      simpa using classicalOnC_sum_apply p ρAB ij.1 ij.2 b b' k k
    simp_rw [hentry]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, c, p, ρAB, CStarMatrix.stdBasis_apply]
    fin_cases b <;> fin_cases b' <;> norm_num
  have h0 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
    (hcond c hc_ker 0 (by norm_num [p]))
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    CStarMatrix.ofMatrix_apply, Matrix.submatrix_apply, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.zero_apply, Fintype.sum_prod_type, Fin.sum_univ_two, c, ρAB,
    CStarMatrix.stdBasis_apply] at h0
  norm_num at h0

/-- **Non-vacuity for Proposition 3**: there exists a tripartite density matrix on
`Fin 2 × (Fin 2 × Fin 2)` that is both classical on `C` and a VQMC (namely `|000⟩⟨000|`). -/
theorem prop3_nonvacuous_classicalOnC :
    ∃ ρ : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ,
      IsClassicalOnC ρ ∧ IsVQMC ρ := by
  let p : Fin 2 → ℝ := ![1, 0]
  let ρAB : Fin 2 → CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun _ ↦ CStarMatrix.stdBasis (0, 0) (0, 0)
  have hp0 : ∀ k, 0 ≤ p k := fun k ↦ by fin_cases k <;> norm_num [p]
  have hpsum : ∑ k : Fin 2, p k = 1 := by simp [p, Fin.sum_univ_two]
  have hAB : ∀ k, CStarMatrix.IsDensityMatrix (ρAB k) :=
    fun _ ↦ CStarMatrix.isDensityMatrix_pure_stdBasis (0, 0)
  let ρ : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
    ∑ k : Fin 2, (p k : ℂ) • reindexAssoc (Fin 2) (Fin 2) (Fin 2)
      (CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (ρAB k) ⊗ₖ
          CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis k k)))
  refine ⟨ρ, (isClassicalOnC_iff ρ).mpr ⟨p, ρAB, hp0, hpsum, hAB, rfl⟩, ?_⟩
  refine (isVQMC_iff_of_classicalOnC hp0 hpsum hAB).mpr ?_
  intro c hc k hpk
  change thetaB ρ c = 0 at hc
  have hk0 : k = 0 := by
    fin_cases k
    · rfl
    · exact absurd rfl hpk
  subst hk0
  ext b b'
  have h0 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M b b') hc
  simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    condBlockB_apply, CStarMatrix.zero_apply] at h0
  have hentry (ij : Fin 2 × Fin 2) (k' : Fin 2) :
      ρ (ij.1, (b, k')) (ij.2, (b', k')) = (p k' : ℂ) * ρAB k' (ij.1, b) (ij.2, b') := by
    dsimp only [ρ]
    simpa using classicalOnC_sum_apply p ρAB ij.1 ij.2 b b' k' k'
  simp only [hentry, Fin.sum_univ_two, p, Matrix.cons_val_zero, Complex.ofReal_one, one_mul,
    Matrix.cons_val_one, Complex.ofReal_zero, zero_mul, add_zero] at h0
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    CStarMatrix.ofMatrix_apply, Matrix.submatrix_apply, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.zero_apply]
  exact h0

end PropositionThree

end Papers.arxiv_2312_02031

end
