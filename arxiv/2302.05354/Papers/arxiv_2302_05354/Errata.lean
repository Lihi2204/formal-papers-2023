module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Głowacki, Leon Loveridge, James
   Waldron, "Quantum Reference Frames on Finite Homogeneous Spaces", arXiv:2302.05354 (v1),
   https://arxiv.org/abs/2302.05354. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05354.Permutations
public import Papers.arxiv_2302_05354.CovariantRelativisation

/-!
# Intended-Domain Non-Vacuity Witnesses, Sharpness, and Compiled-Source Discrepancy Counterexamples

This module formalizes concrete intended-domain instantiations, boundary sharpness witnesses, and
counterexamples for the two compiled-source discrepancies in *Quantum Reference Frames on Finite
Homogeneous Spaces* (`arXiv:2302.05354v1`) by Jan Głowacki, Leon Loveridge, and James Waldron,
under standard Lean axioms.

## Main declarations

* `intendedDomain_S3_threeQubits`: joint non-vacuity check instantiating the paper's full
  non-principal homogeneous space framework on the symmetric group $G = S_3$ acting transitively on
  $X = \mathrm{Fin}\;3$ with nontrivial stabiliser $G_2 \cong S_2$ and composite three-qubit system
  Hilbert space $\mathcal{H}_{\mathcal{S}} = (\mathbb{C}^2)^{\otimes 3}$, exhibiting a non-scalar
  $G_2$-invariant product observable $A = P_0 \otimes P_0 \otimes P_1$ that is **not**
  $S_3$-invariant, verifying exact recovery $(\Gamma_{P_2} \circ \yen_2)(A) = A$ versus nontrivial
  averaging $(\Gamma_{\frac{1}{3}\mathbb{I}} \circ \yen_2)(A) = \mathrm{av}_{S_3}(A) \ne A$, and
  confirming non-sharpness of the pullback POVM $E$ and incompleteness of the coherent state
  system $\tilde{E}$.
* `exists_other_invariant_pureProj_perm_two`: sharpness of the hypothesis $n > 2$ in
  `unique_invariant_pureProj_perm`, showing that for $n = 2$ the antisymmetric vector
  $\delta_0 - \delta_1 \in L^2(\mathrm{Fin}\;2)$ defines an $S_2$-invariant pure state projection
  distinct from $P_{\mathbf{1}}$ via the sign character.
* `erratum_sec34_pullbackPOVM_ne_pureProj_coherentVec`: counterexample to the unnormalised RHS in
  `file.tex` line 713 ($E_g = \frac{1}{|H|} |\tilde{E}_g\rangle\langle\tilde{E}_g| =
  |gH\rangle\langle gH|$) on $G = S_3$, $X = \mathrm{Fin}\;3$ ($|H| = 2$).
* `erratum_sec35_yen_sum_over_stabilizer_ne`,
  `erratum_sec35_yen_noninvolutive_coset_rep_ne`: counterexamples on $G = S_3$,
  $X = \mathrm{Fin}\;3$, $\mathcal{H} = \mathbb{C}^2$ to the literal displayed indexings in
  Section 3.5 (`file.tex`, lines 760–762 & 769–771), showing both that summing over
  $\sigma \in S_{n-1}$ disagrees with $\yen_n(A)$ and that for a non-involutive coset
  representative $\tau$ sending $n$ to $i$ (such as the $3$-cycle $(0\;1\;2)$), unitary
  conjugation permutes tensor factors by $\tau^{-1}$ rather than $\tau$.

## Source correspondence

* `file.tex` (`arXiv:2302.05354v1`), Sections 3.1–3.5; companion
  documentation in `README.md#formalization-notes`.
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace Papers.arxiv_2302_05354

local instance instIsPretransitivePermFinErrata (n : ℕ) :
    MulAction.IsPretransitive (Equiv.Perm (Fin n)) (Fin n) :=
  isPretransitive_perm_fin n

/-! ### Intended-Domain Witness (`G = S_3`, `X = Fin 3`, `H_S = (ℂ²)^{\otimes 3}`) -/

section IntendedDomainWitness

private noncomputable def threeQubitFactors :
    Fin 3 → (l2Space (Fin 2) →L[ℂ] l2Space (Fin 2)) :=
  Fin.lastCases (canonicalProj 1) (fun _ => canonicalProj 0)

private theorem threeQubitFactors_mem_stabilizer :
    HilbertTensorPower.opProd threeQubitFactors ∈
      invariantSubalgebra (HilbertTensorPower.permRep (l2Space (Fin 2)) 3)
        (MulAction.stabilizer (Equiv.Perm (Fin 3)) (Fin.last 2)) :=
  opProd_mem_invariantSubalgebra_perm_last_of_const_init (l2Space (Fin 2)) 2
    threeQubitFactors (fun k₁ k₂ => by simp [threeQubitFactors])

/-- Concrete non-principal quantum reference frame witness on `G = Equiv.Perm (Fin 3)`,
`X = Fin 3`, and 3-qubit system `H_S = HilbertTensorPower (l2Space (Fin 2)) 3`:
1. `X` is transitive under `S_3` and **not** a principal homogeneous space (`|G_{last 2}| = 2`);
2. The product observable `A = P_0 ⊗ P_0 ⊗ P_1` belongs to `B(H_S)^{G_{last 2}}` (`S_2`-invariant
   on the first two qubits) yet does **not** belong to `B(H_S)^{S_3}`;
3. Relativisation `yen` is injective, localized restriction `Γ_{P_2} ∘ yen_2` recovers `A`
   unchanged, shifted restriction `Γ_{P_0} ∘ yen_2` maps `A` to `P_1 ⊗ P_0 ⊗ P_0 ≠ A`, and
   invariant restriction `Γ_{(1/3)𝕀} ∘ yen_2` produces the `S_3`-twirl `groupTwirl A ≠ A`;
4. The pullback POVM `E` on `S_3` is a covariant POVM that is **not** a PVM, and the coherent
   state system `Ẽ` is *incomplete* (`IsIncompleteCoherentStates`). -/
theorem intendedDomain_S3_threeQubits :
    let G := Equiv.Perm (Fin 3)
    let U_S := HilbertTensorPower.permRep (l2Space (Fin 2)) 3
    let x₂ : Fin 3 := Fin.last 2
    let A_factors : Fin 3 → (l2Space (Fin 2) →L[ℂ] l2Space (Fin 2)) :=
      Fin.lastCases (canonicalProj 1) (fun _ => canonicalProj 0)
    ¬ IsRegular G (Fin 3) ∧
    (∃ hA : HilbertTensorPower.opProd A_factors ∈
        invariantSubalgebra U_S (MulAction.stabilizer G x₂),
      HilbertTensorPower.opProd A_factors ∉ invariantSubalgebra U_S ⊤ ∧
      restrictionMap (canonicalProj x₂) (yenOp U_S x₂ ⟨HilbertTensorPower.opProd A_factors, hA⟩) =
        HilbertTensorPower.opProd A_factors ∧
      restrictionMap (canonicalProj (0 : Fin 3))
          (yenOp U_S x₂ ⟨HilbertTensorPower.opProd A_factors, hA⟩) ≠
        HilbertTensorPower.opProd A_factors ∧
      restrictionMap (maxMixedState (Fin 3))
          (yenOp U_S x₂ ⟨HilbertTensorPower.opProd A_factors, hA⟩) ≠
        HilbertTensorPower.opProd A_factors) ∧
    IsCovariantPOVM (frameRep (G := G) (X := Fin 3)) (pullbackPOVM G x₂) ∧
    ¬ IsPVM (pullbackPOVM G x₂) ∧
    IsIncompleteCoherentStates G x₂ := by
  let q0 : Fin 2 := 0
  let q1 : Fin 2 := 1
  let x₂ : Fin 3 := Fin.last 2
  let x₀ : Fin 3 := 0
  let A_factors := threeQubitFactors
  let U_S := HilbertTensorPower.permRep (l2Space (Fin 2)) 3
  let G := Equiv.Perm (Fin 3)
  have hnot_prin : ¬ IsRegular G (Fin 3) :=
    not_isRegular_perm_fin (by decide : 2 < 3)
  have hA_mem : HilbertTensorPower.opProd A_factors ∈
      invariantSubalgebra U_S (MulAction.stabilizer G x₂) :=
    threeQubitFactors_mem_stabilizer
  let v_test : Fin 3 → l2Space (Fin 2) := Fin.lastCases (basisVec q1) (fun _ => basisVec q0)
  have hv_apply_self : HilbertTensorPower.opProd A_factors (HilbertTensorPower.tprod v_test) =
      HilbertTensorPower.tprod v_test := by
    rw [HilbertTensorPower.opProd_tprod]
    congr 1
    ext i
    refine Fin.lastCases ?_ ?_ i
    · dsimp only [A_factors, threeQubitFactors, v_test]
      rw [Fin.lastCases_last, Fin.lastCases_last, canonicalProj_def, pureProj_apply_self]
    · intro k
      dsimp only [A_factors, threeQubitFactors, v_test]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, canonicalProj_def, pureProj_apply_self]
  have hv_ne_zero : HilbertTensorPower.tprod v_test ≠ 0 := by
    intro h0
    have hn : ‖HilbertTensorPower.tprod v_test‖ = 0 := by rw [h0, norm_zero]
    rw [HilbertTensorPower.norm_tprod] at hn
    have h1 : (∏ i : Fin 3, ‖v_test i‖) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.lastCases ?_ ?_ i
      · dsimp only [v_test]
        rw [Fin.lastCases_last]
        exact norm_basisVec q1
      · intro k
        dsimp only [v_test]
        rw [Fin.lastCases_castSucc]
        exact norm_basisVec q0
    rw [h1] at hn
    exact one_ne_zero hn
  have hswap_zero_apply :
      HilbertTensorPower.opProd (fun k => A_factors (Equiv.swap x₀ x₂ k))
        (HilbertTensorPower.tprod v_test) = 0 := by
    rw [HilbertTensorPower.opProd_tprod]
    have h0 : A_factors (Equiv.swap x₀ x₂ x₀) (v_test x₀) = 0 := by
      have hsw : Equiv.swap x₀ x₂ x₀ = x₂ := Equiv.swap_apply_left x₀ x₂
      have hx0 : x₀ = Fin.castSucc 0 := rfl
      have hv0 : v_test x₀ = basisVec q0 := by
        dsimp only [v_test]
        rw [hx0, Fin.lastCases_castSucc]
      have hA2 : A_factors x₂ = canonicalProj q1 := by
        dsimp only [A_factors, threeQubitFactors, x₂]
        rw [Fin.lastCases_last]
      rw [hsw, hv0, hA2, canonicalProj_apply, basisVec_apply]
      have hq : q1 ≠ q0 := by decide
      simp [hq]
    exact HilbertTensorPower.tprod_eq_zero_of_exists _ x₀ h0
  have hA_not_G : HilbertTensorPower.opProd A_factors ∉ invariantSubalgebra U_S ⊤ := by
    intro hG
    have hinv := hG (Equiv.swap x₀ x₂) trivial
    rw [conjAction_apply_comp, HilbertTensorPower.conj_permRep_opProd] at hinv
    have hswap_symm : (Equiv.swap x₀ x₂).symm = Equiv.swap x₀ x₂ := by decide
    rw [hswap_symm] at hinv
    have heval := DFunLike.congr_fun hinv (HilbertTensorPower.tprod v_test)
    rw [hswap_zero_apply, hv_apply_self] at heval
    exact hv_ne_zero heval.symm
  have hrec2 : restrictionMap (canonicalProj x₂)
      (yenOp U_S x₂ ⟨HilbertTensorPower.opProd A_factors, hA_mem⟩) =
      HilbertTensorPower.opProd A_factors :=
    restrictionMap_canonicalProj_yenOp U_S x₂ ⟨HilbertTensorPower.opProd A_factors, hA_mem⟩
  have hrec0_ne : restrictionMap (canonicalProj x₀)
      (yenOp U_S x₂ ⟨HilbertTensorPower.opProd A_factors, hA_mem⟩) ≠
      HilbertTensorPower.opProd A_factors := by
    rw [restrictionMap_canonicalProj_yenOp_perm_last_opProd (l2Space (Fin 2)) 2 A_factors hA_mem x₀]
    intro heq
    have heval := DFunLike.congr_fun heq (HilbertTensorPower.tprod v_test)
    rw [hswap_zero_apply, hv_apply_self] at heval
    exact hv_ne_zero heval.symm
  have htwirl_ne : restrictionMap (maxMixedState (Fin 3))
      (yenOp U_S x₂ ⟨HilbertTensorPower.opProd A_factors, hA_mem⟩) ≠
      HilbertTensorPower.opProd A_factors := by
    rw [restrictionMap_maxMixedState_yenOp U_S x₂ ⟨HilbertTensorPower.opProd A_factors, hA_mem⟩]
    intro heq
    exact hA_not_G (heq ▸ groupTwirl_mem_invariantSubalgebra U_S _)
  have hcov : IsCovariantPOVM (frameRep (G := G) (X := Fin 3)) (pullbackPOVM G x₂) :=
    isCovariantPOVM_pullbackPOVM G x₂
  have hnot_pvm : ¬ IsPVM (pullbackPOVM G x₂) :=
    ((coherentStates_incomplete_tfae G x₂).out 1 3).mp hnot_prin
  have hincomp : IsIncompleteCoherentStates G x₂ :=
    ((coherentStates_incomplete_tfae G x₂).out 1 4).mp hnot_prin
  exact ⟨hnot_prin, ⟨hA_mem, hA_not_G, hrec2, hrec0_ne, htwirl_ne⟩, hcov, hnot_pvm, hincomp⟩

end IntendedDomainWitness

/-! ### Sharpness of `n > 2` in `unique_invariant_pureProj_perm` -/

section SharpnessPermTwo

/-- **Sharpness of `2 < n` in `unique_invariant_pureProj_perm`**:
For `n = 2`, the antisymmetric state vector `φ = δ_0 - δ_1 ∈ L²(Fin 2)` satisfies `φ ≠ 0`,
its pure state projection `pureProj φ` is `S_2`-invariant (transforming under the sign character),
and `pureProj φ ≠ pureProj (constVec (Fin 2))`. -/
theorem exists_other_invariant_pureProj_perm_two :
    ∃ φ : l2Space (Fin 2),
      φ ≠ 0 ∧
      pureProj φ ∈ invariantSubalgebra
        (frameRep (G := Equiv.Perm (Fin 2)) (X := Fin 2)) ⊤ ∧
      pureProj φ ≠ pureProj (constVec (Fin 2)) := by
  let i₀ : Fin 2 := 0
  let i₁ : Fin 2 := 1
  let φ : l2Space (Fin 2) := basisVec i₀ - basisVec i₁
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have heval := congr_fun (congr_arg (⇑) h0) i₀
    have h01 : i₀ ≠ i₁ := by decide
    simp [φ, basisVec_apply, h01] at heval
  have hφ_orth : ⟪φ, constVec (Fin 2)⟫_ℂ = 0 := by
    have hmem : φ ∈ standardSubrep 2 := by
      rw [mem_standardSubrep_iff]
      simp [φ, basisVec_apply, i₀, i₁]
    rw [standardSubrep_eq_orthogonal_constVec,
      Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    exact hmem
  have hinv : pureProj φ ∈ invariantSubalgebra
      (frameRep (G := Equiv.Perm (Fin 2)) (X := Fin 2)) ⊤ := by
    rw [mem_invariantSubalgebra_iff]
    intro σ _
    rw [conjAction_apply_comp, conj_pureProj]
    have hφ_map : (frameRep σ).1 φ = basisVec (σ i₀) - basisVec (σ i₁) := by
      simp only [φ, map_sub, frameRep_basisVec, Equiv.Perm.smul_def]
    rw [hφ_map]
    have h0_cases : σ i₀ = i₀ ∨ σ i₀ = i₁ := by
      change σ i₀ = 0 ∨ σ i₀ = 1
      omega
    rcases h0_cases with h0 | h0
    · have h1 : σ i₁ = i₁ := by
        have hne : σ i₁ ≠ i₀ := fun h => by
          have := σ.injective (h.trans h0.symm)
          exact absurd this (by decide)
        change σ i₁ = 1
        change σ i₁ ≠ 0 at hne
        omega
      rw [h0, h1]
    · have h1 : σ i₁ = i₀ := by
        have hne : σ i₁ ≠ i₁ := fun h => by
          have := σ.injective (h.trans h0.symm)
          exact absurd this (by decide)
        change σ i₁ = 0
        change σ i₁ ≠ 1 at hne
        omega
      rw [h0, h1]
      have hneg : basisVec i₁ - basisVec i₀ = (-1 : ℂ) • φ := by
        simp only [φ, neg_smul, one_smul, neg_sub]
      rw [hneg]
      exact pureProj_smul (by norm_num : (-1 : ℂ) ≠ 0)
  have hne_proj : pureProj φ ≠ pureProj (constVec (Fin 2)) := by
    intro heq
    have heval := DFunLike.congr_fun heq (constVec (Fin 2))
    rw [pureProj_apply, hφ_orth, zero_div, zero_smul, pureProj_apply_self] at heval
    exact constVec_ne_zero (Fin 2) heval.symm
  exact ⟨φ, hφ_ne, hinv, hne_proj⟩

end SharpnessPermTwo

/-! ### Counterexamples to the Two Compiled-Source Discrepancies
(`README.md#formalization-notes`) -/

section CompiledSourceErrata

/-- On the non-principal homogeneous space `G = S_3` acting on `X = Fin 3` with base point
`x = Fin.last 2` (`|H| = 2`), the unnormalised coherent state projection `|gH⟩⟨gH|` does **not**
equal the pullback POVM effect `E_g` (`pullbackPOVM G x g ≠ pureProj (coherentVec G x g)` for all
`g ∈ S_3`). -/
theorem erratum_sec34_pullbackPOVM_ne_pureProj_coherentVec (g : Equiv.Perm (Fin 3)) :
    let G := Equiv.Perm (Fin 3)
    let x : Fin 3 := Fin.last 2
    pullbackPOVM G x g ≠ pureProj (coherentVec G x g) := by
  intro G x heq
  have hn := congrArg Norm.norm heq
  rw [norm_pullbackPOVM G x g] at hn
  have hnorm_pure : ‖pureProj (coherentVec G x g)‖ = 1 := by
    have hpvm := isPVM_canonicalProj (X := Fin 3)
    exact hpvm.hasNormOneProperty (g • x) (fun h0 => by
      have heval := DFunLike.congr_fun h0 (basisVec (g • x))
      rw [canonicalProj_def, pureProj_apply_self, zero_apply] at heval
      exact basisVec_ne_zero (g • x) heval)
  rw [hnorm_pure] at hn
  have hcard : Fintype.card (MulAction.stabilizer G x) = 2 := by
    have hmul := card_mul_stabilizer G x
    have hG : Fintype.card G = 6 := by decide
    rw [Fintype.card_fin, hG] at hmul
    omega
  rw [hcard] at hn
  norm_num at hn

/-- For `n = 3` (`G = S_3`, `X = Fin 3`, `H = ℂ²`) and the `S_2`-invariant operator
`A = 1 ⊗ 1 ⊗ 1` on `H^{\otimes 3}`, summing `A_{σ(1)} ⊗ A_{σ(2)} ⊗ A_{σ(3)} ⊗ P_{σ(0)}` over
`σ ∈ S_2 = G_{last 2}` does **not** equal `yen_{last 2}(A)` (in particular, the `P_{last 2}` frame
component vanishes in the `S_2`-sum whereas `yen_{last 2}(1) = 1`). -/
theorem erratum_sec35_yen_sum_over_stabilizer_ne :
    let U_S := HilbertTensorPower.permRep (l2Space (Fin 2)) 3
    let x₂ : Fin 3 := Fin.last 2
    let A : Fin 3 → (l2Space (Fin 2) →L[ℂ] l2Space (Fin 2)) := fun _ => 1
    let hA : HilbertTensorPower.opProd A ∈
        invariantSubalgebra U_S (MulAction.stabilizer (Equiv.Perm (Fin 3)) x₂) :=
      opProd_mem_invariantSubalgebra_perm_last_of_const_init (l2Space (Fin 2)) 2 A (fun _ _ => rfl)
    yenOp U_S x₂ ⟨HilbertTensorPower.opProd A, hA⟩ ≠
      ∑ σ : MulAction.stabilizer (Equiv.Perm (Fin 3)) x₂,
        HilbertTensor.mapL
          (HilbertTensorPower.opProd (fun k => A (σ.1 k)))
          (canonicalProj (σ.1 0)) := by
  intro U_S x₂ A hA heq
  have hone : (⟨HilbertTensorPower.opProd A, hA⟩ :
      invariantSubalgebra U_S (MulAction.stabilizer (Equiv.Perm (Fin 3)) x₂)) = 1 :=
    Subtype.ext HilbertTensorPower.opProd_one
  have hyen_one : yenOp U_S x₂ ⟨HilbertTensorPower.opProd A, hA⟩ = 1 := by
    rw [hone]
    exact congrArg Subtype.val (map_one (yen U_S x₂))
  have hrest_lhs : restrictionMap (canonicalProj x₂)
      (yenOp U_S x₂ ⟨HilbertTensorPower.opProd A, hA⟩) = 1 := by
    rw [hyen_one, restrictionMap_one (trace_canonicalProj x₂)]
  have hrest_rhs : restrictionMap (canonicalProj x₂)
      (∑ σ : MulAction.stabilizer (Equiv.Perm (Fin 3)) x₂,
        HilbertTensor.mapL
          (HilbertTensorPower.opProd (fun k => A (σ.1 k)))
          (canonicalProj (σ.1 0))) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [restrictionMap_mapL]
    have hne : σ.1 0 ≠ x₂ := by
      intro h02
      have h22 : σ.1 x₂ = x₂ := σ.2
      have h0eq2 : (0 : Fin 3) = x₂ := σ.1.injective (h02.trans h22.symm)
      exact absurd h0eq2 (by decide)
    rw [← ContinuousLinearMap.mul_def, canonicalProj_mul_of_ne hne.symm,
      ContinuousLinearMap.toLinearMap_zero, map_zero, zero_smul]
  rw [heq, hrest_rhs] at hrest_lhs
  have heval := DFunLike.congr_fun hrest_lhs
    (HilbertTensorPower.tprod (fun _ => basisVec (0 : Fin 2)))
  simp only [zero_apply, one_apply_eq_self] at heval
  have hnz : HilbertTensorPower.tprod (fun _ : Fin 3 => basisVec (0 : Fin 2)) ≠ 0 := by
    intro h0
    have hn : ‖HilbertTensorPower.tprod (fun _ : Fin 3 => basisVec (0 : Fin 2))‖ = 0 := by
      rw [h0, norm_zero]
    rw [HilbertTensorPower.norm_tprod] at hn
    simp [norm_basisVec] at hn
  exact hnz heval.symm

/-- For `n = 3` (`G = S_3`, `X = Fin 3`, `H = ℂ²`), `A = P_0 ⊗ P_0 ⊗ P_1 ∈ B(H^{\otimes 3})^{S_2}`,
`i = 0`, and the non-involutive coset representative `τ = swap 0 2 * swap 0 1` (`0 ↦ 1 ↦ 2 ↦ 0`,
which satisfies `τ (Fin.last 2) = 0`), `(Γ_{P_0} ∘ yen_2)(A)` equals `opProd (A ∘ τ⁻¹)` (`P_1 ⊗
P_0 ⊗ P_0`) and does **not** equal `opProd (A ∘ τ)` (`P_0 ⊗ P_1 ⊗ P_0`). -/
theorem erratum_sec35_yen_noninvolutive_coset_rep_ne :
    let U_S := HilbertTensorPower.permRep (l2Space (Fin 2)) 3
    let x₂ : Fin 3 := Fin.last 2
    let A : Fin 3 → (l2Space (Fin 2) →L[ℂ] l2Space (Fin 2)) :=
      Fin.lastCases (canonicalProj 1) (fun _ => canonicalProj 0)
    let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1
    τ • x₂ = (0 : Fin 3) ∧
    ∃ hA : HilbertTensorPower.opProd A ∈
        invariantSubalgebra U_S (MulAction.stabilizer (Equiv.Perm (Fin 3)) x₂),
      restrictionMap (canonicalProj (0 : Fin 3)) (yenOp U_S x₂ ⟨HilbertTensorPower.opProd A, hA⟩) ≠
        HilbertTensorPower.opProd (fun k => A (τ k)) := by
  let H := l2Space (Fin 2)
  let q0 : Fin 2 := 0
  let q1 : Fin 2 := 1
  let x₂ : Fin 3 := Fin.last 2
  let x₀ : Fin 3 := 0
  let A := threeQubitFactors
  have hA := threeQubitFactors_mem_stabilizer
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1
  have hτ : τ • x₂ = x₀ := by decide
  refine ⟨hτ, hA, fun heq => ?_⟩
  change restrictionMap (canonicalProj x₀)
    (yenOp (HilbertTensorPower.permRep H 3) x₂ ⟨HilbertTensorPower.opProd A, hA⟩) =
    HilbertTensorPower.opProd (fun k => A (τ k)) at heq
  rw [restrictionMap_canonicalProj_yenOp_perm_last_opProd_of_smul H 2 A hA x₀ τ hτ] at heq
  let w : Fin 3 → H := fun k =>
    if k = 0 then basisVec q1 else basisVec q0
  have heval := DFunLike.congr_fun heq (HilbertTensorPower.tprod w)
  rw [HilbertTensorPower.opProd_tprod, HilbertTensorPower.opProd_tprod] at heval
  have hlhs : HilbertTensorPower.tprod (fun k => A (τ⁻¹ k) (w k)) = HilbertTensorPower.tprod w := by
    congr 1
    ext k
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have hk : τ⁻¹ 0 = x₂ := by decide
      have hw0 : w 0 = basisVec q1 := by simp only [w, ↓reduceIte]
      have hAx₂ : A x₂ = canonicalProj q1 := by
        dsimp only [A, threeQubitFactors, x₂]
        rw [Fin.lastCases_last]
      rw [hk, hw0, hAx₂, canonicalProj_def, pureProj_apply_self]
    · have hk : τ⁻¹ 1 = Fin.castSucc 0 := by decide
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have hw1 : w 1 = basisVec q0 := by simp only [w, h10, ↓reduceIte]
      have hA0 : A (Fin.castSucc 0) = canonicalProj q0 := by
        dsimp only [A, threeQubitFactors]
        rw [Fin.lastCases_castSucc]
      rw [hk, hw1, hA0, canonicalProj_def, pureProj_apply_self]
    · have hk : τ⁻¹ 2 = Fin.castSucc 1 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have hw2 : w 2 = basisVec q0 := by simp only [w, h20, ↓reduceIte]
      have hA1 : A (Fin.castSucc 1) = canonicalProj q0 := by
        dsimp only [A, threeQubitFactors]
        rw [Fin.lastCases_castSucc]
      rw [hk, hw2, hA1, canonicalProj_def, pureProj_apply_self]
  have hrhs : HilbertTensorPower.tprod (fun k => A (τ k) (w k)) = 0 := by
    have h0 : A (τ 0) (w 0) = 0 := by
      have hk : τ 0 = Fin.castSucc 1 := by decide
      have hA1 : A (Fin.castSucc 1) = canonicalProj q0 := by
        dsimp only [A, threeQubitFactors]
        rw [Fin.lastCases_castSucc]
      have hw0 : w 0 = basisVec q1 := by simp only [w, ↓reduceIte]
      rw [hk, hA1, hw0, canonicalProj_apply, basisVec_apply]
      have hq : q0 ≠ q1 := by decide
      simp [hq]
    exact HilbertTensorPower.tprod_eq_zero_of_exists _ 0 h0
  rw [hlhs, hrhs] at heval
  have hwnz : HilbertTensorPower.tprod w ≠ 0 := by
    intro h0
    have hn : ‖HilbertTensorPower.tprod w‖ = 0 := by rw [h0, norm_zero]
    rw [HilbertTensorPower.norm_tprod] at hn
    have h1 : (∏ k : Fin 3, ‖w k‖) = 1 := by
      refine Finset.prod_eq_one fun k _ => ?_
      by_cases hk0 : k = 0
      · simp only [w, hk0, ↓reduceIte]
        exact norm_basisVec q1
      · simp only [w, hk0, ↓reduceIte]
        exact norm_basisVec q0
    rw [h1] at hn
    exact one_ne_zero hn
  exact hwnz heval

end CompiledSourceErrata

end Papers.arxiv_2302_05354
