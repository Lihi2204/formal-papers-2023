module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Wong, "Edge modes, extended TQFT,
   and measurement based quantum computation", arXiv:2312.00605 (v4),
   https://arxiv.org/abs/2312.00605v4, DOI: https://doi.org/10.1007/JHEP06(2025)205. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian
public import Papers.arxiv_2312_00605.CoproductEncoding
public import Papers.arxiv_2312_00605.LocalClusterGates
public import Papers.arxiv_2312_00605.OpenClosedMPS
public import Papers.arxiv_2312_00605.QubitClusterCircuit
public import Papers.arxiv_2312_00605.TuraevAlgebra

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup

/-!
# Section 6: Gauge Symmetry from Entanglement and Deterministic MBQC Holonomy

Formalization of Section 6 (`sec:gaugesym`, "Gauge symmetry from entanglement") of Gabriel Wong's
*"Edge modes, extended TQFT, and measurement based quantum computation"* (`arXiv:2312.00605v4`)
under standard Lean axioms:
1. Qubit-lattice states `qubitAState`, `qubitFluxState`, and equivalence `kleinChainToQubit`.
2. Bulk bond-gauge invariance (`qubitAState_bulkGauge`, `qubitFluxState_bulkGauge`), twist law
   (`qubitFluxState_twistGauge`), and stabilizer eigenvalues (`clusterStabilizer_qubitFluxState`).
3. Entanglement holonomy (`entanglementHolonomy_of_latticeFlux`), Born amplitudes, global charges,
   and stabilizer orbit transitivity (`fluxSector_stabilizer_transitive`).
-/

public section

namespace Papers.arxiv_2312_00605

open scoped InnerProductSpace Matrix
open QuantumInformation TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra

/-! ### 1. Qubit-Lattice Flux and Chain States on `QubitSpace (2 * N)` -/

section QubitLatticeStates

/-- Open-boundary $N$-block cluster state $|A_{ij}\rangle_{\mathrm{lat}}$ in
`QubitSpace (2 * N)` indexed by virtual edge states `i j : Fin 2` ($N \ge 1$ physically). -/
noncomputable def qubitAState (N : ℕ) (i j : Fin 2) : QubitSpace (2 * N) :=
  ∑ hs : Fin N → KleinFour,
    (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod i j • latticeBasisKet hs

theorem qubitAState_def (N : ℕ) (i j : Fin 2) : qubitAState N i j =
    ∑ hs : Fin N → KleinFour,
      (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod i j • latticeBasisKet hs := by rfl

@[simp] theorem inner_latticeBasisKet_qubitAState (N : ℕ) (i j : Fin 2) (hs : Fin N → KleinFour) :
    ⟪latticeBasisKet hs, qubitAState N i j⟫_ℂ =
      (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod i j := by
  rw [qubitAState_def, inner_sum]
  simp [inner_smul_right, latticeBasisKet_orthonormal, Finset.sum_ite_eq]

theorem qubitAState_apply (N : ℕ) (i j : Fin 2) (x : Fin (2 * N) → Bool) :
    (qubitAState N i j).ofLp x = ∑ hs : Fin N → KleinFour,
      (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod i j *
        (latticeBasisKet hs).ofLp x := by
  simp [qubitAState_def, WithLp.ofLp_sum, Finset.sum_apply]

/-- Periodic $N$-block twisted flux state $|V_g\rangle_{\mathrm{lat}} \in \mathrm{QubitSpace}(2N)$
carrying holonomy `g : KleinFour` ($N \ge 1$ physically). -/
noncomputable def qubitFluxState (N : ℕ) (g : KleinFour) : QubitSpace (2 * N) :=
  ∑ hs : Fin N → KleinFour, (pauliBasisMat g *
    (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod).trace • latticeBasisKet hs

theorem qubitFluxState_def (N : ℕ) (g : KleinFour) : qubitFluxState N g =
    ∑ hs : Fin N → KleinFour, (pauliBasisMat g *
      (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod).trace • latticeBasisKet hs := by
  rfl

@[simp] theorem inner_latticeBasisKet_qubitFluxState (N : ℕ) (g : KleinFour)
    (hs : Fin N → KleinFour) :
    ⟪latticeBasisKet hs, qubitFluxState N g⟫_ℂ =
      (pauliBasisMat g * (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod).trace := by
  rw [qubitFluxState_def, inner_sum]
  simp [inner_smul_right, latticeBasisKet_orthonormal, Finset.sum_ite_eq]

theorem qubitFluxState_one (N : ℕ) [NeZero N] : qubitFluxState N 1 = clusterRingState N := by
  rw [qubitFluxState_def, clusterRingState_eq_sum_mpsTrace]
  exact Finset.sum_congr rfl fun hs _ ↦ by simp [pauliBasisMat_one, mpsMat_def]

theorem qubitFluxState_eq_sum_qubitAState (N : ℕ) (g : KleinFour) :
    qubitFluxState N g = ∑ i : Fin 2, ∑ j : Fin 2, pauliBasisMat g j i • qubitAState N i j := by
  rw [qubitFluxState_def]; simp_rw [qubitAState_def, Finset.smul_sum]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun hs _ ↦ ?_
  rw [Finset.sum_comm]; simp_rw [smul_smul, ← Finset.sum_smul]; congr 1

private def revFinEquiv (N : ℕ) [NeZero N] :
    (Fin N → KleinFour) ≃ (Fin ((N - 1) + 1) → KleinFour) where
  toFun hs k := hs (Fin.rev (k.cast (Nat.sub_add_cancel (NeZero.pos N))))
  invFun gs j := gs ((Fin.rev j).cast (Nat.sub_add_cancel (NeZero.pos N)).symm)
  left_inv _ := funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ by simp

/-- Canonical unitary identification between `tensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1)`
and `QubitSpace (2 * N)`. -/
noncomputable def kleinChainToQubit (N : ℕ) [NeZero N] :
    tensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1) ≃ₗ[ℂ] QubitSpace (2 * N) :=
  (tensorChainBasisEquiv (kleinFourCocycle ℂ) (N - 1)).trans
    { toFun := fun ψ ↦ ∑ hs : Fin N → KleinFour, ψ.ofLp (revFinEquiv N hs) • latticeBasisKet hs
      map_add' := fun _ _ ↦ by simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [PiLp.smul_apply, smul_smul, Finset.smul_sum]
      invFun := fun ϕ ↦ WithLp.toLp 2 (fun gs ↦ ⟪latticeBasisKet ((revFinEquiv N).symm gs), ϕ⟫_ℂ)
      left_inv := fun ψ ↦ by
        ext gs; simp [inner_sum, inner_smul_right, latticeBasisKet_orthonormal, Finset.sum_ite_eq]
      right_inv := fun ϕ ↦ by
        dsimp only; simp_rw [Equiv.symm_apply_apply]; exact (eq_sum_inner_latticeBasisKet ϕ).symm }

theorem kleinChainToQubit_pureTensorChain_of (N : ℕ) [NeZero N]
    (gs : Fin ((N - 1) + 1) → KleinFour) :
    kleinChainToQubit N
        (pureTensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1) (fun k ↦ of (gs k))) =
      latticeBasisKet
        (fun j ↦ gs ((Fin.rev j).cast (Nat.sub_add_cancel (NeZero.pos N)).symm)) := by
  dsimp only [kleinChainToQubit, LinearEquiv.trans_apply]
  rw [tensorChainBasisEquiv_pureTensorChain]
  change ∑ hs, (EuclideanSpace.single gs (1 : ℂ)).ofLp (revFinEquiv N hs) •
      latticeBasisKet hs = latticeBasisKet ((revFinEquiv N).symm gs)
  simp [EuclideanSpace.single, (revFinEquiv N).eq_symm_apply.symm]

@[simp] theorem kleinChainToQubit_pureTensorChain (N : ℕ) [NeZero N] (hs : Fin N → KleinFour) :
    kleinChainToQubit N (pureTensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1)
        (fun k ↦ of (hs (Fin.rev (k.cast (Nat.sub_add_cancel (NeZero.pos N))))))) =
      latticeBasisKet hs := by
  rw [kleinChainToQubit_pureTensorChain_of]; congr 1; funext _; simp

@[simp] theorem kleinChainToQubit_symm_latticeBasisKet (N : ℕ) [NeZero N]
    (hs : Fin N → KleinFour) :
    (kleinChainToQubit N).symm (latticeBasisKet hs) =
      pureTensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1)
        (fun k ↦ of (hs (Fin.rev (k.cast (Nat.sub_add_cancel (NeZero.pos N)))))) :=
  (kleinChainToQubit N).symm_apply_eq.mpr (kleinChainToQubit_pureTensorChain N hs).symm

theorem kleinChainToQubit_kleinChainAState (N : ℕ) [NeZero N] (i j : Fin 2) :
    kleinChainToQubit N (kleinChainAState N i j) = qubitAState N i j := by
  rw [kleinChainAState_eq_sum_prod, qubitAState_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, kleinChainToQubit_pureTensorChain]

theorem kleinChainToQubit_kleinChainFluxState (N : ℕ) [NeZero N] (g : KleinFour) :
    kleinChainToQubit N (kleinChainFluxState N g) = qubitFluxState N g := by
  rw [kleinChainFluxState_def, qubitFluxState_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, kleinChainToQubit_pureTensorChain]

theorem inner_kleinChainToQubit (N : ℕ) [NeZero N]
    (x y : tensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1)) :
    ⟪kleinChainToQubit N x, kleinChainToQubit N y⟫_ℂ =
      tensorChainInner (kleinFourCocycle ℂ) (N - 1) x y := by
  rw [tensorChainInner_def, PiLp.inner_apply]
  let cx := tensorChainBasisEquiv (kleinFourCocycle ℂ) (N - 1) x
  let cy := tensorChainBasisEquiv (kleinFourCocycle ℂ) (N - 1) y
  change ⟪∑ hs : Fin N → KleinFour, cx.ofLp (revFinEquiv N hs) • latticeBasisKet hs,
      ∑ hs : Fin N → KleinFour, cy.ofLp (revFinEquiv N hs) • latticeBasisKet hs⟫_ℂ = _
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    latticeBasisKet_orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact Fintype.sum_equiv (revFinEquiv N) _ _ fun _ ↦ by rw [RCLike.inner_apply, mul_comm]

@[simp] theorem qubitFluxState_orthonormal (N : ℕ) [NeZero N] (g₁ g₂ : KleinFour) :
    ⟪qubitFluxState N g₁, qubitFluxState N g₂⟫_ℂ = if g₁ = g₂ then 1 else 0 := by
  rw [← kleinChainToQubit_kleinChainFluxState, ← kleinChainToQubit_kleinChainFluxState,
    inner_kleinChainToQubit, kleinChainFluxState_inner]

theorem isNormalizedState_qubitFluxState (N : ℕ) [NeZero N] (g : KleinFour) :
    IsNormalizedState (qubitFluxState N g) :=
  (isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ) (qubitFluxState N g)).mpr
    (by simp only [qubitFluxState_orthonormal, ↓reduceIte])

end QubitLatticeStates

/-! ### 2. Bulk Bond-Gauge Symmetry, Twist Law, and Cluster Stabilizers (Sec. 6.1) -/

section BulkGaugeAndStabilizers

private lemma discreteTorsion_kleinFour_comm (g h : KleinFour) :
    discreteTorsion (kleinFourCocycle ℂ) g h = discreteTorsion (kleinFourCocycle ℂ) h g := by
  have hinv (u v : KleinFour) : (((kleinFourCocycle ℂ u v)⁻¹ : ℂˣ) : ℂ) = kleinFourCocycle ℂ u v :=
    congrArg Units.val (inv_eq_of_mul_eq_one_left (by rw [← sq, kleinFourCocycle_sq]))
  simp only [discreteTorsion_def, Units.val_mul, hinv, mul_comm]

private lemma kleinFour_sameSite_phase (u h : KleinFour) :
    (((kleinFourCocycle ℂ h h⁻¹)⁻¹ * kleinFourCocycle ℂ u h⁻¹ *
        kleinFourCocycle ℂ h (u * h⁻¹) : ℂˣ) : ℂ) = discreteTorsion (kleinFourCocycle ℂ) u h := by
  induction u using kleinFour_cases <;> induction h using kleinFour_cases <;>
    simp [discreteTorsion_def, kleinFourCocycle_def]

/-- Repaired two-site projective gauge action of `l(h)_{k₁} ∘ r(h)_{k₂}` on `latticeBasisKet hs`
for distinct blocks `k₁ ≠ k₂` (Eq. 1206). -/
theorem siteBlockLeftRep_comp_siteBlockRightRep_latticeBasisKet {N : ℕ} {k₁ k₂ : Fin N}
    (hk : k₁ ≠ k₂) (h : KleinFour) (hs : Fin N → KleinFour) :
    siteBlockLeftRep k₁ h (siteBlockRightRep k₂ h (latticeBasisKet hs)) =
      (((kleinFourCocycle ℂ h h⁻¹)⁻¹ * kleinFourCocycle ℂ (hs k₂) h⁻¹ *
          kleinFourCocycle ℂ h (hs k₁) : ℂˣ) : ℂ) •
        latticeBasisKet
          (Function.update (Function.update hs k₂ (hs k₂ * h⁻¹)) k₁ (h * hs k₁)) := by
  rw [siteBlockRightRep_latticeBasisKet, map_smul, siteBlockLeftRep_latticeBasisKet,
    Function.update_of_ne hk, smul_smul, ← Units.val_mul]

theorem siteBlockLeftRep_comp_siteBlockRightRep_same_latticeBasisKet {N : ℕ} (k : Fin N)
    (h : KleinFour) (hs : Fin N → KleinFour) :
    siteBlockLeftRep k h (siteBlockRightRep k h (latticeBasisKet hs)) =
      discreteTorsion (kleinFourCocycle ℂ) (hs k) h • latticeBasisKet hs := by
  rw [siteBlockRightRep_latticeBasisKet, map_smul, siteBlockLeftRep_latticeBasisKet,
    Function.update_self, Function.update_idem, smul_smul, ← Units.val_mul, ← mul_assoc,
    kleinFour_sameSite_phase]
  exact congrArg (fun f ↦ discreteTorsion (kleinFourCocycle ℂ) (hs k) h • latticeBasisKet f)
    (funext fun j ↦ by by_cases hj : j = k <;> simp [hj, mul_comm h])

private lemma site0LeftMul_pureTensorChain {K G : Type*} [CommSemiring K] [Group G]
    (b : G → G → Kˣ) [IsFactorSet b] :
    ∀ (n : ℕ) (h : G) (gs : Fin (n + 1) → G),
      site0LeftMul K G b h n (pureTensorChain K G b n (fun i ↦ of (gs i))) =
        (b h (gs 0) : K) •
          pureTensorChain K G b n (fun i ↦ of (Function.update gs 0 (h * gs 0) i))
  | 0, h, gs => by
    rw [site0LeftMul_zero, pureTensorChain_zero, leftMul_of, pureTensorChain_zero]; rfl
  | n + 1, h, gs => by
    rw [site0LeftMul_succ, pureTensorChain_succ, LinearMap.rTensor_tmul, leftMul_of,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, pureTensorChain_succ, Function.update_self]
    congr 3

private lemma bondGaugeOp_pureTensorChain {K G : Type*} [CommSemiring K] [Group G]
    (b : G → G → Kˣ) [IsFactorSet b] :
    ∀ (n : ℕ) (k : Fin n) (h : G) (gs : Fin (n + 1) → G),
      bondGaugeOp K G b n k h (pureTensorChain K G b n (fun i ↦ of (gs i))) =
        (((b h h⁻¹)⁻¹ * b (gs k.castSucc) h⁻¹ * b h (gs k.succ) : Kˣ) : K) •
          pureTensorChain K G b n (fun i ↦ of (Function.update
            (Function.update gs k.castSucc (gs k.castSucc * h⁻¹)) k.succ (h * gs k.succ) i))
  | 0, k, _, _ => k.elim0
  | n + 1, k, h, gs => by cases k using Fin.cases with
    | zero =>
      rw [bondGaugeOp_succ_zero, pureTensorChain_succ, TensorProduct.map_tmul, rightInvMul_of_eq,
        site0LeftMul_pureTensorChain, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul, smul_smul, pureTensorChain_succ, Fin.castSucc_zero,
        Function.update_of_ne (Fin.succ_ne_zero _).symm, Function.update_self]
      congr 1; congr 3; funext i; cases i using Fin.cases with
      | zero => simp
      | succ j =>
        have hne : j.succ.succ ≠ (1 : Fin (n + 2)) := by
          rw [← Fin.succ_zero_eq_one, ne_eq, Fin.succ_inj]; exact Fin.succ_ne_zero j
        simp [Fin.succ_ne_zero, hne]
    | succ j =>
      rw [bondGaugeOp_succ_succ, pureTensorChain_succ, LinearMap.lTensor_tmul,
        bondGaugeOp_pureTensorChain b n j h, TensorProduct.tmul_smul, pureTensorChain_succ]
      congr 3; funext i; simp [Function.update_apply]

theorem kleinChainToQubit_bondGaugeOp (N : ℕ) [NeZero N] (k : Fin (N - 1)) (h : KleinFour)
    (x : tensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1)) :
    kleinChainToQubit N (bondGaugeOp ℂ KleinFour (kleinFourCocycle ℂ) (N - 1) k h x) =
      siteBlockLeftRep ((Fin.rev k).castSucc.cast (Nat.sub_add_cancel (NeZero.pos N))) h
        (siteBlockRightRep ((Fin.rev k).succ.cast (Nat.sub_add_cancel (NeZero.pos N))) h
          (kleinChainToQubit N x)) := by
  have hN := Nat.sub_add_cancel (NeZero.pos N); have hk_lt := k.isLt
  refine LinearMap.congr_fun (f := (kleinChainToQubit N).toLinearMap ∘ₗ _)
    (g := siteBlockLeftRep _ h ∘ₗ siteBlockRightRep _ h ∘ₗ (kleinChainToQubit N).toLinearMap)
    ((tensorChainBasis (kleinFourCocycle ℂ) (N - 1)).ext fun gs ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorChainBasis_apply]
  let hs : Fin N → KleinFour := fun j ↦ gs ((Fin.rev j).cast hN.symm)
  have hkc : gs k.castSucc = hs ((Fin.rev k).succ.cast hN) := congrArg gs (Fin.ext (by simp; omega))
  have hks : gs k.succ = hs ((Fin.rev k).castSucc.cast hN) := congrArg gs (Fin.ext (by simp; omega))
  have hne : ((Fin.rev k).castSucc.cast hN : Fin N) ≠ (Fin.rev k).succ.cast hN :=
    Fin.ne_of_val_ne (by simp)
  rw [bondGaugeOp_pureTensorChain, map_smul, kleinChainToQubit_pureTensorChain_of,
    kleinChainToQubit_pureTensorChain_of,
    siteBlockLeftRep_comp_siteBlockRightRep_latticeBasisKet hne, hkc, hks]
  congr 2; funext j
  have hc : ((Fin.rev j).cast hN.symm = k.castSucc) ↔ j = (Fin.rev k).succ.cast hN := by
    simp [Fin.ext_iff]; omega
  have hs' : ((Fin.rev j).cast hN.symm = k.succ) ↔ j = (Fin.rev k).castSucc.cast hN := by
    simp [Fin.ext_iff]; omega
  simp only [Function.update_apply, hs', hc]; rfl

theorem qubitAState_bulkGauge (N : ℕ) [NeZero N] (k : Fin (N - 1)) (h : KleinFour) (i j : Fin 2) :
    siteBlockLeftRep (k.castSucc.cast (Nat.sub_add_cancel (NeZero.pos N))) h
        (siteBlockRightRep (k.succ.cast (Nat.sub_add_cancel (NeZero.pos N))) h
          (qubitAState N i j)) = qubitAState N i j := by
  have h1 := kleinChainToQubit_bondGaugeOp N (Fin.rev k) h (kleinChainAState N i j)
  rwa [Fin.rev_rev, kleinChainAState_bondGaugeOp, kleinChainToQubit_kleinChainAState, eq_comm] at h1

theorem qubitFluxState_bulkGauge (N : ℕ) [NeZero N] (k : Fin (N - 1)) (h g : KleinFour) :
    siteBlockLeftRep (k.castSucc.cast (Nat.sub_add_cancel (NeZero.pos N))) h
        (siteBlockRightRep (k.succ.cast (Nat.sub_add_cancel (NeZero.pos N))) h
          (qubitFluxState N g)) = qubitFluxState N g := by
  have h1 := kleinChainToQubit_bondGaugeOp N (Fin.rev k) h (kleinChainFluxState N g)
  rwa [Fin.rev_rev, kleinChainFluxState_bondGaugeOp,
    kleinChainToQubit_kleinChainFluxState, eq_comm] at h1

private lemma pauliBasisMat_eq_conjTranspose (g : KleinFour) :
    pauliBasisMat g = (kleinFourCocycle ℂ g g : ℂ) • (pauliBasisMat g)ᴴ := by
  rw [pauliBasisMat_conjTranspose, smul_smul, ← Units.val_mul, ← sq, kleinFourCocycle_sq,
    Units.val_one, one_smul]

private lemma kleinFour_left_mpsMat (h u : KleinFour) :
    (kleinFourCocycle ℂ h u : ℂ) • mpsMat u = (pauliBasisMat h)ᴴ * mpsMat (h * u) := by
  have h1 : (pauliBasisMat h)ᴴ * (pauliBasisMat h * mpsMat u) = mpsMat u := by
    rw [← Matrix.mul_assoc, pauliBasisMat_conjTranspose_mul_self, one_mul]
  nth_rw 1 [← h1]
  simp only [mpsMat_def, Matrix.mul_smul, pauliBasisMat_mul, smul_smul]
  congr 1; rw [mul_left_comm, ← Units.val_mul, ← sq, kleinFourCocycle_sq, Units.val_one, mul_one]

private lemma kleinFour_right_mpsMat (u h : KleinFour) :
    (((kleinFourCocycle ℂ h h⁻¹)⁻¹ * kleinFourCocycle ℂ u h⁻¹ : ℂˣ) : ℂ) • mpsMat u =
      mpsMat (u * h⁻¹) * pauliBasisMat h := by
  have hc : (((kleinFourCocycle ℂ h h⁻¹)⁻¹ * kleinFourCocycle ℂ u h⁻¹ : ℂˣ) : ℂ) =
      (kleinFourCocycle ℂ (u * h⁻¹) h : ℂ) := by
    induction u using kleinFour_cases <;> induction h using kleinFour_cases <;>
      simp [kleinFourCocycle_def]
  rw [hc, mpsMat_def, mpsMat_def, Matrix.smul_mul, pauliBasisMat_mul, inv_mul_cancel_right,
    smul_comm]

private lemma list_ofFn_rev_mpsMat_split {N : ℕ} [NeZero N] {m : ℕ} (hN2 : N = m + 2)
    (last : Fin N) (hlast : last = (Fin.last (m + 1)).cast hN2.symm) (fs : Fin N → KleinFour) :
    (List.ofFn fun k : Fin N ↦ mpsMat (fs (Fin.rev k))).prod =
      mpsMat (fs last) * (List.ofFn fun r : Fin m ↦
        mpsMat (fs (((Fin.rev r).succ.castSucc).cast hN2.symm))).prod * mpsMat (fs 0) := by
  subst hN2; subst hlast
  have h1 : (fun k : Fin (m + 2) ↦ mpsMat (fs (Fin.rev k))) =
      Fin.cons (mpsMat (fs (Fin.last (m + 1))))
        (fun k : Fin (m + 1) ↦ mpsMat (fs (Fin.rev k).castSucc)) := by
    ext k; cases k using Fin.cases with | zero => simp | succ k => simp [Fin.rev_succ]
  rw [h1, List.ofFn_cons, List.prod_cons, List.ofFn_succ', List.prod_concat, mul_assoc]
  simp [Fin.rev_castSucc]

private def flipEndsEquiv {N : ℕ} [NeZero N] (last : Fin N) (hne : last ≠ 0) (h : KleinFour) :
    (Fin N → KleinFour) ≃ (Fin N → KleinFour) where
  toFun hs := Function.update (Function.update hs 0 (hs 0 * h⁻¹)) last (h * hs last)
  invFun hs := Function.update (Function.update hs 0 (hs 0 * h)) last (h⁻¹ * hs last)
  left_inv hs := funext fun j ↦ by
    by_cases hl : j = last
    · subst hl; simp
    · by_cases h0 : j = 0 <;> simp [hl, h0, Function.update_of_ne hne.symm]
  right_inv hs := funext fun j ↦ by
    by_cases hl : j = last
    · subst hl; simp
    · by_cases h0 : j = 0 <;> simp [hl, h0, Function.update_of_ne hne.symm]

theorem qubitFluxState_twistGauge (N : ℕ) [NeZero N] (h g : KleinFour) :
    siteBlockLeftRep ((Fin.last (N - 1)).cast (Nat.sub_add_cancel (NeZero.pos N))) h
        (siteBlockRightRep 0 h (qubitFluxState N g)) =
      discreteTorsion (kleinFourCocycle ℂ) g h • qubitFluxState N g := by
  have hN := Nat.sub_add_cancel (NeZero.pos N)
  rw [qubitFluxState_def, map_sum, map_sum, Finset.smul_sum]
  rcases eq_or_ne N 1 with rfl | hN1
  · refine Finset.sum_congr rfl fun hs _ ↦ ?_
    rw [map_smul, map_smul, smul_smul, show (Fin.last (1 - 1)).cast hN = (0 : Fin 1) from rfl,
      siteBlockLeftRep_comp_siteBlockRightRep_same_latticeBasisKet,
      show (List.ofFn fun k : Fin 1 ↦ mpsMat (hs (Fin.rev k))).prod = mpsMat (hs 0) by
        simp [List.ofFn_succ], mpsMat_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      pauliBasisMat_eq_conjTranspose g, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      pauliBasisMat_trace_conjTranspose_mul]
    by_cases hgs : hs 0 = g
    · subst hgs; simp only [↓reduceIte, smul_smul]; congr 1; ring
    · simp [Ne.symm hgs]
  · have hN2 : N = (N - 2) + 2 := by have := NeZero.pos N; omega
    let last : Fin N := (Fin.last (N - 1)).cast hN
    have hlast : last = (Fin.last ((N - 2) + 1)).cast hN2.symm := Fin.ext (by simp [last]; omega)
    have hne : last ≠ (0 : Fin N) := Fin.ne_of_val_ne (by simp [last]; omega)
    refine Fintype.sum_equiv (flipEndsEquiv last hne h) _ _ fun hs ↦ ?_
    simp only [flipEndsEquiv, Equiv.coe_fn_mk]
    rw [map_smul, map_smul, siteBlockLeftRep_comp_siteBlockRightRep_latticeBasisKet hne, smul_smul,
      smul_smul]; congr 1
    rw [list_ofFn_rev_mpsMat_split hN2 last hlast hs, list_ofFn_rev_mpsMat_split hN2 last hlast]
    let mid := (List.ofFn fun r : Fin (N - 2) ↦
      mpsMat (hs (((Fin.rev r).succ.castSucc).cast hN2.symm))).prod
    have hmid : (List.ofFn fun r : Fin (N - 2) ↦ mpsMat ((Function.update
          (Function.update hs 0 (hs 0 * h⁻¹)) last (h * hs last))
          (((Fin.rev r).succ.castSucc).cast hN2.symm))).prod = mid :=
      congrArg (List.prod ∘ List.ofFn) (funext fun r ↦ by
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [last]; omega)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp))])
    rw [hmid, Function.update_of_ne hne.symm, Function.update_self, Function.update_self]
    change (pauliBasisMat g * (mpsMat (hs last) * mid * mpsMat (hs 0))).trace * _ = _
    have htr : (pauliBasisMat g * (mpsMat (hs last) * mid * mpsMat (hs 0))).trace *
          (((kleinFourCocycle ℂ h h⁻¹)⁻¹ * kleinFourCocycle ℂ (hs 0) h⁻¹ *
            kleinFourCocycle ℂ h (hs last) : ℂˣ) : ℂ) =
        (pauliBasisMat g * ((((kleinFourCocycle ℂ h (hs last) : ℂ) • mpsMat (hs last)) * mid) *
          ((((kleinFourCocycle ℂ h h⁻¹)⁻¹ * kleinFourCocycle ℂ (hs 0) h⁻¹ : ℂˣ) : ℂ) •
            mpsMat (hs 0)))).trace := by simp [Units.val_mul, Matrix.trace_smul]; ring
    have hassoc : (pauliBasisMat g * ((((pauliBasisMat h)ᴴ * mpsMat (h * hs last)) * mid) *
          (mpsMat (hs 0 * h⁻¹) * pauliBasisMat h))).trace =
        ((pauliBasisMat g * (pauliBasisMat h)ᴴ) *
          (mpsMat (h * hs last) * mid * mpsMat (hs 0 * h⁻¹)) * pauliBasisMat h).trace := by
      simp only [Matrix.mul_assoc]
    rw [htr, kleinFour_left_mpsMat, kleinFour_right_mpsMat, hassoc, Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc (pauliBasisMat h), pauliBasisMat_mul_comm h g, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_assoc (pauliBasisMat g), pauliBasisMat_mul_conjTranspose_self,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, discreteTorsion_kleinFour_comm]

private lemma castSucc_cast_add_one {N : ℕ} [NeZero N] (hN : (N - 1) + 1 = N) (k : Fin (N - 1)) :
    k.castSucc.cast hN + 1 = k.succ.cast hN := Fin.ext (by
  have hN1 : 1 < N := by have := k.isLt; omega
  simp [Fin.val_add, Nat.mod_eq_of_lt hN1, Nat.mod_eq_of_lt (by omega : k.val + 1 < N)])

theorem clusterStabilizer_oddSite_castSucc_qubitFluxState (N : ℕ) [NeZero N]
    (k : Fin (N - 1)) (g : KleinFour) :
    clusterStabilizer N (oddSite (k.castSucc.cast (Nat.sub_add_cancel (NeZero.pos N))))
        (qubitFluxState N g) = qubitFluxState N g := by
  have hN := Nat.sub_add_cancel (NeZero.pos N)
  have h := LinearMap.congr_fun (siteBlockLeftRep_comp_siteBlockRightRep_succ_01 (N := N)
    (k.castSucc.cast hN)) (qubitFluxState N g)
  rw [castSucc_cast_add_one hN k] at h; rw [← h, LinearMap.comp_apply, qubitFluxState_bulkGauge]

theorem clusterStabilizer_evenSite_succ_qubitFluxState (N : ℕ) [NeZero N]
    (k : Fin (N - 1)) (g : KleinFour) :
    clusterStabilizer N (evenSite (k.succ.cast (Nat.sub_add_cancel (NeZero.pos N))))
        (qubitFluxState N g) = qubitFluxState N g := by
  have hN := Nat.sub_add_cancel (NeZero.pos N)
  have h := LinearMap.congr_fun (siteBlockLeftRep_comp_siteBlockRightRep_succ_10 (N := N)
    (k.castSucc.cast hN)) (qubitFluxState N g)
  rw [castSucc_cast_add_one hN k] at h; rw [← h, LinearMap.comp_apply, qubitFluxState_bulkGauge]

private lemma fin_last_add_one (N : ℕ) [NeZero N] :
    ((Fin.last (N - 1)).cast (Nat.sub_add_cancel (NeZero.pos N)) : Fin N) + 1 = 0 := by
  ext; have hN := NeZero.pos N; rcases eq_or_ne N 1 with rfl | hN1
  · simp
  · simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.sub_add_cancel hN]

theorem clusterStabilizer_evenSite_zero_qubitFluxState (N : ℕ) [NeZero N] (g : KleinFour) :
    clusterStabilizer N (evenSite 0) (qubitFluxState N g) =
      (bitSpin (zmod2ToBool g.toAdd.2) : ℂ) • qubitFluxState N g := by
  have h := LinearMap.congr_fun (siteBlockLeftRep_comp_siteBlockRightRep_succ_10 (N := N)
      ((Fin.last (N - 1)).cast (Nat.sub_add_cancel (NeZero.pos N)))) (qubitFluxState N g)
  rw [fin_last_add_one] at h; rw [← h, LinearMap.comp_apply, qubitFluxState_twistGauge]
  induction g using kleinFour_cases <;> simp [discreteTorsion_def, kleinFourCocycle_def]

theorem clusterStabilizer_oddSite_last_qubitFluxState (N : ℕ) [NeZero N] (g : KleinFour) :
    clusterStabilizer N (oddSite ((Fin.last (N - 1)).cast (Nat.sub_add_cancel (NeZero.pos N))))
        (qubitFluxState N g) =
      (bitSpin (zmod2ToBool g.toAdd.1) : ℂ) • qubitFluxState N g := by
  have h := LinearMap.congr_fun (siteBlockLeftRep_comp_siteBlockRightRep_succ_01 (N := N)
      ((Fin.last (N - 1)).cast (Nat.sub_add_cancel (NeZero.pos N)))) (qubitFluxState N g)
  rw [fin_last_add_one] at h; rw [← h, LinearMap.comp_apply, qubitFluxState_twistGauge]
  induction g using kleinFour_cases <;> simp [discreteTorsion_def, kleinFourCocycle_def]

theorem clusterStabilizer_qubitFluxState (N : ℕ) [NeZero N] (a : Fin (2 * N)) (g : KleinFour) :
    clusterStabilizer N a (qubitFluxState N g) =
      (if a = evenSite 0 then (bitSpin (zmod2ToBool g.toAdd.2) : ℂ)
        else if a = oddSite ((Fin.last (N - 1)).cast (Nat.sub_add_cancel (NeZero.pos N)))
          then (bitSpin (zmod2ToBool g.toAdd.1) : ℂ) else 1) • qubitFluxState N g := by
  have hN := Nat.sub_add_cancel (NeZero.pos N)
  by_cases ha0 : a = evenSite 0; · subst ha0; simp [clusterStabilizer_evenSite_zero_qubitFluxState]
  by_cases hal : a = oddSite ((Fin.last (N - 1)).cast hN)
  · subst hal; simp [ha0, clusterStabilizer_oddSite_last_qubitFluxState]
  simp only [ha0, hal, ↓reduceIte, one_smul]
  rcases Nat.mod_two_eq_zero_or_one a.val with hm | hm
  · have : a.val / 2 ≠ 0 :=
      fun h0 ↦ ha0 (Fin.ext (by rw [evenSite_val, Fin.val_zero, mul_zero]; omega))
    rw [show a = evenSite ((⟨a.val / 2 - 1, by omega⟩ : Fin (N - 1)).succ.cast hN) from
      Fin.ext (by simp [evenSite_val]; omega), clusterStabilizer_evenSite_succ_qubitFluxState]
  · have : a.val / 2 ≠ N - 1 :=
      fun hl ↦ hal (Fin.ext (by rw [oddSite_val, Fin.val_cast, Fin.val_last]; omega))
    rw [show a = oddSite ((⟨a.val / 2, by omega⟩ : Fin (N - 1)).castSucc.cast hN) from
      Fin.ext (by simp [oddSite_val]; omega), clusterStabilizer_oddSite_castSucc_qubitFluxState]

end BulkGaugeAndStabilizers

/-! ### 3. Entanglement Holonomy, Deterministic MBQC, and Orbit Transitivity (Sec. 6.2) -/

section EntanglementHolonomyAndOrbits

private def kleinSignUnit (u v : KleinFour) : ℤˣ :=
  if u.toAdd.2 = 1 ∧ v.toAdd.1 = 1 then -1 else 1

private lemma kleinFourCocycle_eq_kleinSignUnit (u v : KleinFour) :
    (kleinFourCocycle ℂ u v : ℂ) = ((kleinSignUnit u v : ℤˣ) : ℂ) := by
  rw [kleinFourCocycle_def, kleinSignUnit]; split_ifs <;> simp

private lemma list_ofFn_prod_pauliBasisMat : ∀ (n : ℕ) (gs : Fin n → KleinFour),
    ∃ s : ℤˣ, (List.ofFn fun k : Fin n ↦ pauliBasisMat (gs k)).prod =
      (s : ℂ) • pauliBasisMat (∏ k : Fin n, gs k)
  | 0, _ => ⟨1, by simp⟩
  | n + 1, gs => by
    obtain ⟨s, hs⟩ := list_ofFn_prod_pauliBasisMat n (fun k ↦ gs k.succ)
    rw [List.ofFn_succ, List.prod_cons, hs, Matrix.mul_smul, pauliBasisMat_mul, smul_smul,
      kleinFourCocycle_eq_kleinSignUnit, Fin.prod_univ_succ]
    exact ⟨s * kleinSignUnit (gs 0) (∏ k : Fin n, gs k.succ), by congr 1; push_cast; ring⟩

/-- Entanglement holonomy (Eq. 1241): on any configuration `hs` of total flux `g`, the ordered
product of local teleportation operators equals `±V_g`. -/
theorem entanglementHolonomy_of_latticeFlux {N : ℕ} {hs : Fin N → KleinFour} {g : KleinFour}
    (hflux : latticeFlux hs = g) :
    ∃ s : ℤˣ, (List.ofFn fun k : Fin N ↦ pauliBasisMat (hs (Fin.rev k))).prod =
      (s : ℂ) • pauliBasisMat g := by
  obtain ⟨s, hsprod⟩ := list_ofFn_prod_pauliBasisMat N (fun k ↦ hs (Fin.rev k))
  have hrev : (∏ k : Fin N, hs (Fin.rev k)) = latticeFlux hs := by
    rw [latticeFlux_def]; exact Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
  exact ⟨s, by rwa [hrev, hflux] at hsprod⟩

private lemma list_ofFn_prod_half_smul : ∀ (n : ℕ) (fs : Fin n → KleinFour),
    (List.ofFn fun k : Fin n ↦ (1 / 2 : ℂ) • pauliBasisMat (fs k)).prod =
      (1 / 2 : ℂ) ^ n • (List.ofFn fun k : Fin n ↦ pauliBasisMat (fs k)).prod
  | 0, _ => by simp
  | n + 1, fs => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      list_ofFn_prod_half_smul n (fun k ↦ fs k.succ), smul_mul_smul_comm, ← pow_succ']

private lemma list_ofFn_prod_mpsMat_eq (N : ℕ) (hs : Fin N → KleinFour) :
    ∃ s : ℤˣ, (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod =
      ((1 / 2 : ℂ) ^ N * (s : ℂ)) • pauliBasisMat (latticeFlux hs) := by
  obtain ⟨s, hsprod⟩ := entanglementHolonomy_of_latticeFlux (hs := hs) rfl
  exact ⟨s, by simp_rw [mpsMat_def]; rw [list_ofFn_prod_half_smul, hsprod, smul_smul]⟩

theorem inner_latticeBasisKet_qubitFluxState_eq (N : ℕ) [NeZero N] (hs : Fin N → KleinFour)
    (g : KleinFour) :
    ∃ s : ℤˣ, ⟪latticeBasisKet hs, qubitFluxState N g⟫_ℂ =
      if latticeFlux hs = g then (s : ℂ) * (1 / 2 : ℂ) ^ (N - 1) else 0 := by
  obtain ⟨s, hsprod⟩ := list_ofFn_prod_mpsMat_eq N hs
  have hpow : (1 / 2 : ℂ) ^ N = (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (NeZero.pos N), pow_succ']
  refine ⟨s * kleinSignUnit g g, ?_⟩
  rw [inner_latticeBasisKet_qubitFluxState, hsprod, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  nth_rw 1 [pauliBasisMat_eq_conjTranspose g]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauliBasisMat_trace_conjTranspose_mul,
    kleinFourCocycle_eq_kleinSignUnit]
  by_cases hflux : latticeFlux hs = g
  · simp only [hflux, ↓reduceIte, Units.val_mul, Int.cast_mul]; rw [hpow]; ring
  · simp [hflux, Ne.symm hflux]

theorem inner_latticeBasisKet_qubitFluxState_eq_zero_of_ne {N : ℕ} [NeZero N]
    {hs : Fin N → KleinFour} {g : KleinFour} (hne : latticeFlux hs ≠ g) :
    ⟪latticeBasisKet hs, qubitFluxState N g⟫_ℂ = 0 := by
  obtain ⟨_, heq⟩ := inner_latticeBasisKet_qubitFluxState_eq N hs g; simpa [hne] using heq

theorem normSq_inner_latticeBasisKet_qubitFluxState (N : ℕ) [NeZero N]
    (hs : Fin N → KleinFour) (g : KleinFour) :
    ‖⟪latticeBasisKet hs, qubitFluxState N g⟫_ℂ‖ ^ 2 =
      if latticeFlux hs = g then (1 / 4 : ℝ) ^ (N - 1) else 0 := by
  obtain ⟨s, heq⟩ := inner_latticeBasisKet_qubitFluxState_eq N hs g; rw [heq]
  by_cases hflux : latticeFlux hs = g
  · have hs1 : ‖(s : ℂ)‖ = 1 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    simp only [hflux, ↓reduceIte, norm_mul, norm_pow, hs1, one_mul, norm_div, norm_one,
      Complex.norm_ofNat]
    rw [← pow_mul, mul_comm (N - 1) 2, pow_mul]; norm_num
  · simp [hflux]

theorem qubitFluxState_mem_fluxSectorSubmodule (N : ℕ) [NeZero N] (g : KleinFour) :
    qubitFluxState N g ∈ fluxSectorSubmodule N g := by
  rw [eq_sum_inner_latticeBasisKet (qubitFluxState N g)]
  refine Submodule.sum_mem _ fun hs _ ↦ ?_
  by_cases hflux : latticeFlux hs = g
  · exact Submodule.smul_mem _ _ (latticeBasisKet_mem_fluxSectorSubmodule hflux)
  · rw [inner_latticeBasisKet_qubitFluxState_eq_zero_of_ne hflux, zero_smul]; exact zero_mem _

theorem entanglementHolonomy_of_inner_ne_zero {N : ℕ} [NeZero N] {hs : Fin N → KleinFour}
    {g : KleinFour} (hinner : ⟪latticeBasisKet hs, qubitFluxState N g⟫_ℂ ≠ 0) :
    ∃ s : ℤˣ, (List.ofFn fun k : Fin N ↦ pauliBasisMat (hs (Fin.rev k))).prod =
      (s : ℂ) • pauliBasisMat g :=
  entanglementHolonomy_of_latticeFlux (by_contra fun h ↦
    hinner (inner_latticeBasisKet_qubitFluxState_eq_zero_of_ne h))

theorem chargeQ1_qubitFluxState (N : ℕ) [NeZero N] (g : KleinFour) :
    chargeQ1 N (qubitFluxState N g) = (bitSpin (zmod2ToBool g.toAdd.2) : ℂ) • qubitFluxState N g :=
  chargeQ1_fluxSector (qubitFluxState_mem_fluxSectorSubmodule N g)

theorem chargeQ2_qubitFluxState (N : ℕ) [NeZero N] (g : KleinFour) :
    chargeQ2 N (qubitFluxState N g) = (bitSpin (zmod2ToBool g.toAdd.1) : ℂ) • qubitFluxState N g :=
  chargeQ2_fluxSector (qubitFluxState_mem_fluxSectorSubmodule N g)

private lemma fin_add_one_ne {n : ℕ} [NeZero n] (hn : 1 < n) (a : Fin n) : a + 1 ≠ a := by
  intro h; have hv := congrArg Fin.val (add_left_cancel (h.trans (add_zero a).symm))
  simp [Nat.mod_eq_of_lt hn] at hv

private lemma bitFlip_eval_eq {n : ℕ} (a b : Fin n) (f : Fin n → Bool) :
    bitFlip a f b = if b = a then !(f b) else f b := by
  rw [bitFlip_eval]; split_ifs with h <;> simp [h]

private lemma bitFlip_twice_zmod2 (x : ZMod 2) (p q : Prop) [Decidable p] [Decidable q] :
    (if p then !(if q then !zmod2ToBool x else zmod2ToBool x)
      else (if q then !zmod2ToBool x else zmod2ToBool x)) =
    zmod2ToBool (x + (if q then 1 else 0) + if p then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> induction x using zmod2_cases <;>
    simp [hp, hq, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Action of a single cluster stabilizer $K_a = Z_{a-1} X_a Z_{a+1}$ on a lattice $X$-basis
state $|h_0,\dots,h_{N-1}\rangle_{\mathrm{lat}}$ (Eq. 1256–1259). -/
theorem clusterStabilizer_latticeBasisKet {N : ℕ} [NeZero N] (a : Fin (2 * N))
    (hs : Fin N → KleinFour) :
    clusterStabilizer N a (latticeBasisKet hs) =
      (bitSpin (latticeKleinEquiv N hs a) : ℂ) •
        latticeBasisKet ((latticeKleinEquiv N).symm
          (bitFlip (a - 1) (bitFlip (a + 1) (latticeKleinEquiv N hs)))) := by
  rw [clusterStabilizer_def, LinearMap.comp_apply, LinearMap.comp_apply, latticeBasisKet_def,
    pauliZOp_xBasisKet, pauliXOp_xBasisKet,
    bitFlip_ne _ (fin_add_one_ne (by have := NeZero.pos N; omega) a).symm,
    map_smul, pauliZOp_xBasisKet]
  congr 1; nth_rw 1 [← (latticeKleinEquiv N).apply_symm_apply (bitFlip _ _)]
  rw [← latticeBasisKet_def]

private lemma latticeKleinEquiv_symm_evenSite {N : ℕ} [NeZero N] (k : Fin N)
    (hs : Fin N → KleinFour) :
    (latticeKleinEquiv N).symm (bitFlip (evenSite k - 1)
        (bitFlip (evenSite k + 1) (latticeKleinEquiv N hs))) =
      fun j ↦ hs j * (if j = k then Multiplicative.ofAdd (1, 0) else 1) *
        (if j = k - 1 then Multiplicative.ofAdd (1, 0) else 1) := by
  refine (latticeKleinEquiv N).injective ?_; rw [Equiv.apply_symm_apply]
  rw [(eq_sub_of_add_eq (by rw [oddSite_add_one, sub_add_cancel])).symm, evenSite_add_one]; ext a
  let j : Fin N := ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩
  rcases Nat.mod_two_eq_zero_or_one a.val with hm | hm
  · rw [show a = evenSite j from Fin.ext (by simp [evenSite_val, j]; omega),
      bitFlip_ne _ (evenSite_ne_oddSite j (k - 1)), bitFlip_ne _ (evenSite_ne_oddSite j k),
      latticeKleinEquiv_evenSite, latticeKleinEquiv_evenSite]
    congr 1; simp only [toAdd_mul, Prod.snd_add]; split_ifs <;> simp
  · rw [show a = oddSite j from Fin.ext (by simp [oddSite_val, j]; omega),
      bitFlip_eval_eq, bitFlip_eval_eq]
    simp only [oddSite_injective.eq_iff, latticeKleinEquiv_oddSite, bitFlip_twice_zmod2]
    congr 1; simp only [toAdd_mul, Prod.fst_add]; split_ifs <;> simp

theorem clusterStabilizer_evenSite_latticeBasisKet {N : ℕ} [NeZero N] (k : Fin N)
    (hs : Fin N → KleinFour) :
    clusterStabilizer N (evenSite k) (latticeBasisKet hs) =
      (bitSpin (zmod2ToBool (hs k).toAdd.2) : ℂ) • latticeBasisKet (fun j ↦
        hs j * (if j = k then Multiplicative.ofAdd (1, 0) else 1) *
          (if j = k - 1 then Multiplicative.ofAdd (1, 0) else 1)) := by
  rw [clusterStabilizer_latticeBasisKet, latticeKleinEquiv_evenSite,
    latticeKleinEquiv_symm_evenSite]

private lemma latticeKleinEquiv_symm_oddSite {N : ℕ} [NeZero N] (k : Fin N)
    (hs : Fin N → KleinFour) :
    (latticeKleinEquiv N).symm (bitFlip (oddSite k - 1)
        (bitFlip (oddSite k + 1) (latticeKleinEquiv N hs))) =
      fun j ↦ hs j * (if j = k then Multiplicative.ofAdd (0, 1) else 1) *
        (if j = k + 1 then Multiplicative.ofAdd (0, 1) else 1) := by
  refine (latticeKleinEquiv N).injective ?_; rw [Equiv.apply_symm_apply]
  rw [(eq_sub_of_add_eq (evenSite_add_one k)).symm, oddSite_add_one]; ext a
  let j : Fin N := ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩
  rcases Nat.mod_two_eq_zero_or_one a.val with hm | hm
  · rw [show a = evenSite j from Fin.ext (by simp [evenSite_val, j]; omega),
      bitFlip_eval_eq, bitFlip_eval_eq]
    simp only [evenSite_injective.eq_iff, latticeKleinEquiv_evenSite, bitFlip_twice_zmod2]
    congr 1; simp only [toAdd_mul, Prod.snd_add]; split_ifs <;> simp
  · rw [show a = oddSite j from Fin.ext (by simp [oddSite_val, j]; omega),
      bitFlip_ne _ (evenSite_ne_oddSite k j).symm,
      bitFlip_ne _ (evenSite_ne_oddSite (k + 1) j).symm,
      latticeKleinEquiv_oddSite, latticeKleinEquiv_oddSite]
    congr 1; simp only [toAdd_mul, Prod.fst_add]; split_ifs <;> simp

theorem clusterStabilizer_oddSite_latticeBasisKet {N : ℕ} [NeZero N] (k : Fin N)
    (hs : Fin N → KleinFour) :
    clusterStabilizer N (oddSite k) (latticeBasisKet hs) =
      (bitSpin (zmod2ToBool (hs k).toAdd.1) : ℂ) • latticeBasisKet (fun j ↦
        hs j * (if j = k then Multiplicative.ofAdd (0, 1) else 1) *
          (if j = k + 1 then Multiplicative.ofAdd (0, 1) else 1)) := by
  rw [clusterStabilizer_latticeBasisKet, latticeKleinEquiv_oddSite, latticeKleinEquiv_symm_oddSite]

private lemma latticeFlux_mul_pair {N : ℕ} (hs : Fin N → KleinFour) (i₁ i₂ : Fin N)
    (e : KleinFour) (he : e * e = 1) :
    latticeFlux (fun j ↦ hs j * (if j = i₁ then e else 1) * (if j = i₂ then e else 1)) =
      latticeFlux hs := by
  simp only [latticeFlux_def, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ↓reduceIte, mul_assoc, he, mul_one]

theorem latticeFlux_clusterStabilizer_update {N : ℕ} [NeZero N] (a : Fin (2 * N))
    (hs : Fin N → KleinFour) :
    latticeFlux ((latticeKleinEquiv N).symm
        (bitFlip (a - 1) (bitFlip (a + 1) (latticeKleinEquiv N hs)))) = latticeFlux hs := by
  have hsq : ∀ e : KleinFour, e * e = 1 := fun e ↦ by induction e using kleinFour_cases <;> decide
  let k : Fin N := ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩
  rcases Nat.mod_two_eq_zero_or_one a.val with hm | hm
  · rw [show a = evenSite k from Fin.ext (by simp [evenSite_val, k]; omega),
      latticeKleinEquiv_symm_evenSite]; exact latticeFlux_mul_pair hs k (k - 1) _ (hsq _)
  · rw [show a = oddSite k from Fin.ext (by simp [oddSite_val, k]; omega),
      latticeKleinEquiv_symm_oddSite]; exact latticeFlux_mul_pair hs k (k + 1) _ (hsq _)

private lemma bitSpin_eq_unit (b : Bool) :
    (bitSpin b : ℂ) = ((if b then (-1 : ℤˣ) else 1 : ℤˣ) : ℂ) := by cases b <;> simp

private lemma stabilizer_list_action_latticeBasisKet {N : ℕ} [NeZero N] :
    ∀ (as : List (Fin (2 * N))) (hs : Fin N → KleinFour),
      ∃ (s : ℤˣ) (hs' : Fin N → KleinFour),
        (as.map (clusterStabilizer N)).foldr LinearMap.comp LinearMap.id (latticeBasisKet hs) =
          (s : ℂ) • latticeBasisKet hs' ∧ latticeFlux hs' = latticeFlux hs
  | [], hs => ⟨1, hs, by simp, rfl⟩
  | a :: as, hs => by
    obtain ⟨s, hs', hact, hflux⟩ := stabilizer_list_action_latticeBasisKet as hs
    refine ⟨(if latticeKleinEquiv N hs' a then -1 else 1) * s, _, ?_,
      (latticeFlux_clusterStabilizer_update a hs').trans hflux⟩
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, hact, map_smul,
      clusterStabilizer_latticeBasisKet, bitSpin_eq_unit, smul_smul, Units.val_mul, Int.cast_mul,
      mul_comm]

private lemma foldr_comp_apply {V : Type*} [AddCommMonoid V] [Module ℂ V] :
    ∀ (l : List (V →ₗ[ℂ] V)) (f : V →ₗ[ℂ] V) (ψ : V),
      (l.foldr LinearMap.comp f) ψ = (l.foldr LinearMap.comp LinearMap.id) (f ψ)
  | [], _, _ => rfl
  | _ :: l, f, ψ => by simp [LinearMap.comp_apply, foldr_comp_apply l f ψ]

private lemma zmod2_add_one_of_ne {a b : ZMod 2} (hne : a ≠ b) : a + 1 = b := by
  revert a b hne; decide

private lemma stabilizer_prefix_match {N : ℕ} [NeZero N] (hs₁ hs₂ : Fin N → KleinFour) :
    ∀ (m : ℕ), m ≤ N - 1 →
      ∃ (as : List (Fin (2 * N))) (s : ℤˣ) (hs' : Fin N → KleinFour),
        (as.map (clusterStabilizer N)).foldr LinearMap.comp LinearMap.id (latticeBasisKet hs₁) =
          (s : ℂ) • latticeBasisKet hs' ∧
          latticeFlux hs' = latticeFlux hs₁ ∧ ∀ j : Fin N, j.val < m → hs' j = hs₂ j
  | 0, _ => ⟨[], 1, hs₁, by simp, rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | m + 1, hm => by
    obtain ⟨as₀, s₀, hs₀, hact₀, hflux₀, hmatch₀⟩ := stabilizer_prefix_match hs₁ hs₂ m (by omega)
    let k : Fin N := ⟨m, by omega⟩
    have hN1 : 1 < N := by omega
    have hkne : k ≠ k + 1 := (fin_add_one_ne hN1 k).symm
    have hk1v : (k + 1).val = m + 1 := by
      simp [k, Fin.val_add, Nat.mod_eq_of_lt hN1, Nat.mod_eq_of_lt (by omega : m + 1 < N)]
    have hpres {j : Fin N} (hj : j.val < m) : j ≠ k ∧ j ≠ k + 1 :=
      ⟨fun h ↦ by subst h; exact Nat.lt_irrefl m hj, fun h ↦ by rw [h, hk1v] at hj; omega⟩
    obtain ⟨asX, sX, hsX, hactX, hflX, hmX1, hmatchX⟩ :
        ∃ (asX : List (Fin (2 * N))) (sX : ℤˣ) (hsX : Fin N → KleinFour),
          (asX.map (clusterStabilizer N)).foldr LinearMap.comp LinearMap.id (latticeBasisKet hs₀) =
            (sX : ℂ) • latticeBasisKet hsX ∧ latticeFlux hsX = latticeFlux hs₁ ∧
          (hsX k).toAdd.1 = (hs₂ k).toAdd.1 ∧ ∀ j : Fin N, j.val < m → hsX j = hs₂ j := by
      by_cases h1 : (hs₀ k).toAdd.1 = (hs₂ k).toAdd.1
      · exact ⟨[], 1, hs₀, by simp, hflux₀, h1, hmatch₀⟩
      · let hsX := fun j ↦ hs₀ j * (if j = k + 1 then Multiplicative.ofAdd (1, 0) else 1) *
          (if j = (k + 1) - 1 then Multiplicative.ofAdd (1, 0) else 1)
        exact ⟨[evenSite (k + 1)], if zmod2ToBool (hs₀ (k + 1)).toAdd.2 then -1 else 1, hsX,
          by simp [clusterStabilizer_evenSite_latticeBasisKet, bitSpin_eq_unit, hsX],
          (latticeFlux_mul_pair hs₀ _ _ (Multiplicative.ofAdd (1, 0)) (by decide)).trans hflux₀,
          by simp [hsX, hkne, zmod2_add_one_of_ne h1],
          fun j hj ↦ by simp [hsX, (hpres hj).1, (hpres hj).2, hmatch₀ j hj]⟩
    obtain ⟨asZ, sZ, hs', hactZ, hfl', hk', hmatch'⟩ :
        ∃ (asZ : List (Fin (2 * N))) (sZ : ℤˣ) (hs' : Fin N → KleinFour),
          (asZ.map (clusterStabilizer N)).foldr LinearMap.comp LinearMap.id (latticeBasisKet hsX) =
            (sZ : ℂ) • latticeBasisKet hs' ∧ latticeFlux hs' = latticeFlux hs₁ ∧
          hs' k = hs₂ k ∧ ∀ j : Fin N, j.val < m → hs' j = hs₂ j := by
      by_cases h2 : (hsX k).toAdd.2 = (hs₂ k).toAdd.2
      · exact ⟨[], 1, hsX, by simp, hflX, Multiplicative.toAdd.injective (Prod.ext hmX1 h2),
          hmatchX⟩
      · let hs' := fun j ↦ hsX j * (if j = k then Multiplicative.ofAdd (0, 1) else 1) *
          (if j = k + 1 then Multiplicative.ofAdd (0, 1) else 1)
        exact ⟨[oddSite k], if zmod2ToBool (hsX k).toAdd.1 then -1 else 1, hs',
          by simp [clusterStabilizer_oddSite_latticeBasisKet, bitSpin_eq_unit, hs'],
          (latticeFlux_mul_pair hsX _ _ (Multiplicative.ofAdd (0, 1)) (by decide)).trans hflX,
          Multiplicative.toAdd.injective
            (by ext <;> simp [hs', hkne, hmX1, zmod2_add_one_of_ne h2]),
          fun j hj ↦ by simp [hs', (hpres hj).1, (hpres hj).2, hmatchX j hj]⟩
    refine ⟨asZ ++ asX ++ as₀, sZ * sX * s₀, hs', ?_, hfl', fun j hj ↦ ?_⟩
    · simp only [List.append_assoc, List.map_append, List.foldr_append, foldr_comp_apply,
        hact₀, map_smul, hactX, hactZ, smul_smul]; congr 1; push_cast; ring
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl <;> [exact hmatch' j hlt; exact hk']

/-- Within any flux sector, every computational $X$-basis configuration `hs₁` is carried to any
other configuration `hs₂` of the same flux `latticeFlux hs₁ = latticeFlux hs₂` by a finite product
of cluster stabilizers `clusterStabilizer N a` (Eq. 1256–1259). -/
theorem exists_stabilizer_orbit_of_latticeFlux_eq {N : ℕ} [NeZero N]
    {hs₁ hs₂ : Fin N → KleinFour} (hflux : latticeFlux hs₁ = latticeFlux hs₂) :
    ∃ (as : List (Fin (2 * N))) (s : ℤˣ),
      (as.map (clusterStabilizer N)).foldr LinearMap.comp LinearMap.id (latticeBasisKet hs₁) =
        (s : ℂ) • latticeBasisKet hs₂ := by
  obtain ⟨as, s, hs', hact, hfl', hmatch⟩ := stabilizer_prefix_match hs₁ hs₂ (N - 1) le_rfl
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have heq : hs' = hs₂ := funext fun j ↦ by
    by_cases hj : j.val < N - 1
    · exact hmatch j hj
    · have : j = last := Fin.ext (by have := j.isLt; simp [last]; omega)
      subst this; have hfl := hfl'.trans hflux
      rw [latticeFlux_def, latticeFlux_def,
        ← Finset.mul_prod_erase Finset.univ hs' (Finset.mem_univ _),
        ← Finset.mul_prod_erase Finset.univ hs₂ (Finset.mem_univ _),
        Finset.prod_congr rfl fun i hi ↦ hmatch i (by
          have hv : i.val ≠ last.val := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have := i.isLt; simp [last] at hv; omega)] at hfl
      exact mul_right_cancel hfl
  exact ⟨as, s, heq ▸ hact⟩

/-- Stabilizer transitivity characterization of each flux sector (Sec. 6.2): two lattice $X$-basis
states lie in the same flux sector if and only if they are connected by a finite product of cluster
stabilizers up to a sign `±1`. -/
theorem fluxSector_stabilizer_transitive {N : ℕ} [NeZero N] (hs₁ hs₂ : Fin N → KleinFour) :
    latticeFlux hs₁ = latticeFlux hs₂ ↔
      ∃ (as : List (Fin (2 * N))) (s : ℤˣ),
        (as.map (clusterStabilizer N)).foldr LinearMap.comp LinearMap.id (latticeBasisKet hs₁) =
          (s : ℂ) • latticeBasisKet hs₂ := by
  refine ⟨exists_stabilizer_orbit_of_latticeFlux_eq, ?_⟩
  rintro ⟨as, s, hact⟩
  obtain ⟨s', hs', hact', hflux'⟩ := stabilizer_list_action_latticeBasisKet as hs₁
  have hin := congrArg (fun ψ ↦ ⟪latticeBasisKet hs₂, ψ⟫_ℂ) (hact.symm.trans hact')
  simp only [inner_smul_right, latticeBasisKet_orthonormal, ↓reduceIte, mul_one] at hin
  have hhs : hs' = hs₂ := by_contra fun hne ↦ by simp [Ne.symm hne] at hin
  rw [← hhs, hflux']

end EntanglementHolonomyAndOrbits

end Papers.arxiv_2312_00605
