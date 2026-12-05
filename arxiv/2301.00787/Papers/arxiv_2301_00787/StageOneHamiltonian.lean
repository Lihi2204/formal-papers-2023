module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, J. Aldair
   Pantoja-Gonzalez, "The Hamilton-Jacobi analysis for higher-order modified gravity",
   arXiv:2301.00787 (v1), https://arxiv.org/abs/2301.00787. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00787/README.md.
-/

public import Papers.arxiv_2301_00787.PhaseSpace

/-!
# Stage-I Hamiltonians, Generalized Brackets, and Ostrogradsky Ghost Removal

Formalizes the primary and secondary Hamilton-Jacobi constraints `H₁..H₈`, Stage-I matrix
inversion eliminating `(ψ_{ij}, Λ^{kl})` into `{·, ·}^*`, the canonical Hamiltonian `H₀` with its
Gateaux variational derivative, and Ostrogradsky healing `H₀ = H₀'` on the 3+1 constraint surface
`H₆ = H₇ = H₈ = 0`.

## Main declarations

- `ham1`..`ham8`, `gradHam1`..`gradHam8`, `hasVarDerivAt_ham1`..`hasVarDerivAt_ham8`,
  `ham8_tensor_eq_paper`: primary/secondary Hamiltonians and exact variational gradients.
- `pb_ham3_ham5`, `pb_ham1_ham1`..`pb_ham5_ham5`, `stage1MatrixOp`, `stage1InvOp`,
  `stage1BracketGrad`, `stage1_pb_*`: non-involutive `(H₃, H₅)` matrix inversion and Stage-I
  generalized brackets.
- `canonicalHam`, `canonicalHamGrad`, `isSymmPhase_canonicalHamGrad`, `hasVarDerivAt_canonicalHam`,
  `canonicalHamHealed`, `canonicalHam_eq_canonicalHamHealed`: canonical Hamiltonian `H₀`, its
  Gateaux derivative, and Ostrogradsky ghost removal `H₀ = H₀'`.

## Source correspondence

`arXiv:2301.00787v1`, Section II, lines 120-235 (`\eqref{H_{0}}`-`\eqref{H_{8}}`, `\eqref{DB}`,
`\eqref{PB1}`-`\eqref{PB4}`, `\eqref{CanonicalHamiltonian}`, `\mathcal{H}_0'`).
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff Laplacian LineDeriv Matrix RealInnerProductSpace SchwartzMap

section StageOneHamiltonians

/-- Primary constraint Hamiltonian `H₁[φ] = ∫ φ π^{00}`. -/
def ham1 (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ z.pi00
/-- Primary constraint Hamiltonian `H₂[θ] = ∑ i, ∫ θ_i π^{0i}`. -/
def ham2 (θ : Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ∑ i, ip3 (θ i) (z.pi0 i)
/-- Primary constraint Hamiltonian `H₃[M] = ∑ i j, ∫ M_{ij} (π^{ij} - ψ^{ij})`. -/
def ham3 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ :=
  ∑ i, ∑ j, ip3 (M i j) (z.pi i j - z.psi i j)
/-- Primary constraint Hamiltonian `H₄[M] = ∑ i j, ∫ M_{ij} P^{ij}`. -/
def ham4 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ :=
  ∑ i, ∑ j, ip3 (M i j) (z.P i j)
/-- Primary constraint Hamiltonian `H₅[M] = ∑ i j, ∫ M_{ij} Λ^{ij}`. -/
def ham5 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ :=
  ∑ i, ∑ j, ip3 (M i j) (z.Lambda i j)
/-- Secondary constraint Hamiltonian `H₆[φ] = ∫ φ (-R_{ij}{}^{ij})`. -/
def ham6 (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ (-ricciScalar3 z.h)
/-- Secondary constraint Hamiltonian `H₇[θ] = ∑ i, ∫ θ_i (∑ j, ∂_j π^{ij})`. -/
def ham7 (θ : Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ :=
  ∑ i, ip3 (θ i) (∑ j, sd3 j (z.pi i j))
/-- Secondary constraint Hamiltonian `H₈[M] = ∑ i j, ∫ M_{ij} (π^{ij} - M_op(-μ) K)`. -/
def ham8 (μ : ℝ) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ :=
  ∑ i, ∑ j, ip3 (M i j) (z.pi i j - stage2BracketOp (-μ) z.K i j)

/-- Definitional equation for `ham1`. -/
theorem ham1_def (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ham1 φ z = ip3 φ z.pi00 := by rw [ham1]
/-- Definitional equation for `ham2`. -/
theorem ham2_def (θ : Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    ham2 θ z = ∑ i, ip3 (θ i) (z.pi0 i) := by rw [ham2]
/-- Definitional equation for `ham3`. -/
theorem ham3_def (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    ham3 M z = ∑ i, ∑ j, ip3 (M i j) (z.pi i j - z.psi i j) := by rw [ham3]
/-- Definitional equation for `ham4`. -/
theorem ham4_def (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    ham4 M z = ∑ i, ∑ j, ip3 (M i j) (z.P i j) := by rw [ham4]
/-- Definitional equation for `ham5`. -/
theorem ham5_def (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    ham5 M z = ∑ i, ∑ j, ip3 (M i j) (z.Lambda i j) := by rw [ham5]
/-- Definitional equation for `ham6`. -/
theorem ham6_def (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    ham6 φ z = ip3 φ (-ricciScalar3 z.h) := by rw [ham6]
/-- Definitional equation for `ham7`. -/
theorem ham7_def (θ : Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    ham7 θ z = ∑ i, ip3 (θ i) (∑ j, sd3 j (z.pi i j)) := by rw [ham7]
/-- Definitional equation for `ham8`. -/
theorem ham8_def (μ : ℝ) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    ham8 μ M z = ∑ i, ∑ j, ip3 (M i j) (z.pi i j - stage2BracketOp (-μ) z.K i j) := by
  rw [ham8]

/-- Variational gradient of `ham1 φ`. -/
def gradHam1 (φ : 𝓢(Space3, ℝ)) : PhasePoint := ⟨0, 0, 0, 0, 0, φ, 0, 0, 0, 0⟩
/-- Variational gradient of `ham2 θ`. -/
def gradHam2 (θ : Fin 3 → 𝓢(Space3, ℝ)) : PhasePoint := ⟨0, 0, 0, 0, 0, 0, θ, 0, 0, 0⟩
/-- Variational gradient of `ham3 M`. -/
def gradHam3 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, 0, fun i j ↦ -sym3 M i j, 0, 0, sym3 M, 0, 0⟩
/-- Variational gradient of `ham4 M`. -/
def gradHam4 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, sym3 M, 0⟩
/-- Variational gradient of `ham5 M`. -/
def gradHam5 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, sym3 M⟩
/-- Variational gradient of `ham6 φ`. -/
def gradHam6 (φ : 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, fun i j ↦ eta3 i j • slap3 φ - sd3 i (sd3 j φ), 0, 0, 0, 0, 0, 0, 0⟩
/-- Variational gradient of `ham7 θ`. -/
def gradHam7 (θ : Fin 3 → 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, 0, 0, 0, 0, fun i j ↦ -sym3 (fun a b ↦ sd3 b (θ a)) i j, 0, 0⟩
/-- Variational gradient of `ham8 μ M`. -/
def gradHam8 (μ : ℝ) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, fun i j ↦ -stage2BracketOp (-μ) (sym3 M) i j, 0, 0, 0, sym3 M, 0, 0⟩

/-- Definitional equation for `gradHam1`. -/
theorem gradHam1_def (φ : 𝓢(Space3, ℝ)) :
    gradHam1 φ = ⟨0, 0, 0, 0, 0, φ, 0, 0, 0, 0⟩ := by rw [gradHam1]
/-- Definitional equation for `gradHam2`. -/
theorem gradHam2_def (θ : Fin 3 → 𝓢(Space3, ℝ)) :
    gradHam2 θ = ⟨0, 0, 0, 0, 0, 0, θ, 0, 0, 0⟩ := by rw [gradHam2]
/-- Definitional equation for `gradHam3`. -/
theorem gradHam3_def (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    gradHam3 M = ⟨0, 0, 0, 0, fun i j ↦ -sym3 M i j, 0, 0, sym3 M, 0, 0⟩ := by rw [gradHam3]
/-- Definitional equation for `gradHam4`. -/
theorem gradHam4_def (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    gradHam4 M = ⟨0, 0, 0, 0, 0, 0, 0, 0, sym3 M, 0⟩ := by rw [gradHam4]
/-- Definitional equation for `gradHam5`. -/
theorem gradHam5_def (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    gradHam5 M = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, sym3 M⟩ := by rw [gradHam5]
/-- Definitional equation for `gradHam6`. -/
theorem gradHam6_def (φ : 𝓢(Space3, ℝ)) :
    gradHam6 φ = ⟨0, 0, fun i j ↦ eta3 i j • slap3 φ - sd3 i (sd3 j φ), 0, 0, 0, 0, 0, 0, 0⟩ :=
  by rw [gradHam6]
/-- Definitional equation for `gradHam7`. -/
theorem gradHam7_def (θ : Fin 3 → 𝓢(Space3, ℝ)) :
    gradHam7 θ = ⟨0, 0, 0, 0, 0, 0, 0, fun i j ↦ -sym3 (fun a b ↦ sd3 b (θ a)) i j, 0, 0⟩ :=
  by rw [gradHam7]
/-- Definitional equation for `gradHam8`. -/
theorem gradHam8_def (μ : ℝ) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    gradHam8 μ M =
      ⟨0, 0, 0, fun i j ↦ -stage2BracketOp (-μ) (sym3 M) i j, 0, 0, 0, sym3 M, 0, 0⟩ := by
  rw [gradHam8]

private lemma hasVarDerivAt_sum2_ip3 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ))
    {sel : PhasePoint → Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hlin : ∀ z δz (ε : ℝ) i j, sel (z + ε • δz) i j = sel z i j + ε • sel δz i j)
    (g : PhasePoint)
    (hp : ∀ δz, IsSymmPhase δz → (∑ i, ∑ j, ip3 (M i j) (sel δz i j)) = phasePairing g δz)
    (z : PhasePoint) :
    HasVarDerivAt (fun w ↦ ∑ i, ∑ j, ip3 (M i j) (sel w i j)) (fun _ ↦ g) z :=
  hasVarDerivAt_of_linear _ g z fun δz hδz ↦
    ⟨fun _ ↦ by simp only [hlin, ip3_add_right, ip3_smul_right, Finset.sum_add_distrib,
      ← Finset.mul_sum], hp δz hδz⟩

/-- Gateaux variational derivative of `ham1 φ`. -/
theorem hasVarDerivAt_ham1 (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (ham1 φ) (fun _ ↦ gradHam1 φ) z :=
  hasVarDerivAt_of_linear _ _ z fun _ _ ↦
    ⟨fun _ ↦ by simp [ham1_def, ip3_add_right, ip3_smul_right],
      by simp [ham1_def, phasePairing_def, gradHam1_def]⟩
/-- Gateaux variational derivative of `ham2 θ`. -/
theorem hasVarDerivAt_ham2 (θ : Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (ham2 θ) (fun _ ↦ gradHam2 θ) z :=
  hasVarDerivAt_of_linear _ _ z fun _ _ ↦
    ⟨fun _ ↦ by simp [ham2_def, ip3_add_right, ip3_smul_right, Finset.sum_add_distrib,
      ← Finset.mul_sum], by simp [ham2_def, phasePairing_def, gradHam2_def]⟩
/-- Gateaux variational derivative of `ham3 M`. -/
theorem hasVarDerivAt_ham3 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (ham3 M) (fun _ ↦ gradHam3 M) z :=
  hasVarDerivAt_sum2_ip3 M (fun _ _ _ _ _ ↦ by
      ext x; simp only [PhasePoint.add_pi, PhasePoint.add_psi, PhasePoint.smul_pi,
        PhasePoint.smul_psi, Pi.add_apply, Pi.smul_apply, sub_apply, add_apply, smul_apply,
        smul_eq_mul]; ring) _
    (fun _ hδz ↦ by
      rw [isSymmPhase_iff] at hδz
      simp [phasePairing_def, gradHam3_def, ip3_neg_left, Finset.sum_neg_distrib,
        sum_ip3_sym3_left hδz.2.2.2.1, sum_ip3_sym3_left hδz.2.2.1, ip3_sub_right,
        Finset.sum_sub_distrib]; ring) z
/-- Gateaux variational derivative of `ham4 M`. -/
theorem hasVarDerivAt_ham4 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (ham4 M) (fun _ ↦ gradHam4 M) z :=
  hasVarDerivAt_sum2_ip3 M (fun _ _ _ _ _ ↦ rfl) _
    (fun _ hδz ↦ by
      rw [isSymmPhase_iff] at hδz
      simp [phasePairing_def, gradHam4_def, sum_ip3_sym3_left hδz.2.2.2.2.1]) z
/-- Gateaux variational derivative of `ham5 M`. -/
theorem hasVarDerivAt_ham5 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (ham5 M) (fun _ ↦ gradHam5 M) z :=
  hasVarDerivAt_sum2_ip3 M (fun _ _ _ _ _ ↦ rfl) _
    (fun _ hδz ↦ by
      rw [isSymmPhase_iff] at hδz
      simp [phasePairing_def, gradHam5_def, sum_ip3_sym3_left hδz.2.2.2.2.2]) z

private lemma ricciScalar3_add (a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    ricciScalar3 (a + b) = ricciScalar3 a + ricciScalar3 b := by
  simp only [ricciScalar3_def, Pi.add_apply, map_add, Finset.sum_add_distrib]; abel

private lemma ricciScalar3_smul (c : ℝ) (a : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    ricciScalar3 (c • a) = c • ricciScalar3 a := by
  simp only [ricciScalar3_def, Pi.smul_apply, map_smul, ← Finset.smul_sum, ← smul_sub]

/-- Gateaux variational derivative of `ham6 φ`. -/
theorem hasVarDerivAt_ham6 (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (ham6 φ) (fun _ ↦ gradHam6 φ) z :=
  hasVarDerivAt_of_linear _ _ z fun _ _ ↦
    ⟨fun _ ↦ by simp only [ham6_def, PhasePoint.add_h, PhasePoint.smul_h, ricciScalar3_add,
      ricciScalar3_smul, neg_add, ip3_add_right, ip3_neg_right, ip3_smul_right]; ring, by
      simp [ham6_def, phasePairing_def, gradHam6_def, ip3_neg_right, ip3_ricciScalar3_eq,
        ip3_sub_left, Finset.sum_sub_distrib, neg_sub]⟩
/-- Gateaux variational derivative of `ham7 θ`. -/
theorem hasVarDerivAt_ham7 (θ : Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (ham7 θ) (fun _ ↦ gradHam7 θ) z :=
  hasVarDerivAt_of_linear _ _ z fun _ hδz ↦ by
    rw [isSymmPhase_iff] at hδz
    exact ⟨fun _ ↦ by simp [ham7_def, map_add, map_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, ip3_add_right, ip3_smul_right, ← Finset.mul_sum],
      by simp [ham7_def, phasePairing_def, gradHam7_def, ip3_neg_left, Finset.sum_neg_distrib,
        sum_ip3_sym3_left hδz.2.2.2.1, ip3_sum_right, ip3_sd3_right]⟩

private lemma stage2BracketOp_add (μ : ℝ) (a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (a + b) i j = stage2BracketOp μ a i j + stage2BracketOp μ b i j := by
  simp only [stage2BracketOp_def, tensorTracePart_def, symTensorTrace3_def, tensorCurlSym_def,
    Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]; abel

private lemma stage2BracketOp_smul (μ c : ℝ) (a : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (c • a) i j = c • stage2BracketOp μ a i j := by
  ext x; have hc : ∀ u v : ℝ, u * (c * v) = c * (u * v) := fun u v ↦ by ring
  simp only [stage2BracketOp_apply, tensorTracePart_apply, symTensorTrace3_apply,
    tensorCurlSym_apply, Pi.smul_apply, smul_apply, smul_eq_mul, map_smul, Finset.mul_sum,
    mul_sub, mul_add, hc]

/-- Gateaux variational derivative of `ham8 μ M`. -/
theorem hasVarDerivAt_ham8 (μ : ℝ) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (ham8 μ M) (fun _ ↦ gradHam8 μ M) z :=
  hasVarDerivAt_sum2_ip3 M (fun _ _ _ i j ↦ by
      rw [PhasePoint.add_pi, PhasePoint.smul_pi, PhasePoint.add_K, PhasePoint.smul_K,
        stage2BracketOp_add, stage2BracketOp_smul]; ext x
      simp only [Pi.add_apply, Pi.smul_apply, sub_apply, add_apply, smul_apply, smul_eq_mul]
      ring)
    _ (fun δz hδz ↦ by
      rw [isSymmPhase_iff] at hδz
      have hint : ∀ A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ),
          (∑ i, ∑ j, ip3 (A i j) (B i j)) = ∫ x, ∑ i, ∑ j, A i j x * B i j x := fun A B ↦ by
        simp_rw [ip3_def]
        rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
          MeasureTheory.integrable_finsetSum _ fun j _ ↦ integrable_schwartz3_mul _ _]
        exact Finset.sum_congr rfl fun i _ ↦ (MeasureTheory.integral_finsetSum _ fun j _ ↦
          integrable_schwartz3_mul _ _).symm ▸ rfl
      have hsa : (∑ i, ∑ j, ip3 (stage2BracketOp (-μ) (sym3 M) i j) (δz.K i j)) =
          ∑ i, ∑ j, ip3 (sym3 M i j) (stage2BracketOp (-μ) δz.K i j) := by
        rw [hint, hint, stage2BracketOp_selfAdjoint (-μ) (sym3_symm M) hδz.2.1]
      simp [phasePairing_def, gradHam8_def, ip3_neg_left, Finset.sum_neg_distrib, hsa,
        sum_ip3_sym3_left hδz.2.2.2.1,
        sum_ip3_sym3_left (fun i j ↦ stage2BracketOp_symm (-μ) hδz.2.1 i j),
        ip3_sub_right, Finset.sum_sub_distrib]; ring) z

/-- Equivalence of `z.pi i j - stage2BracketOp (-μ) z.K i j` with the explicit `H₈^{ij}`
tensor. -/
theorem ham8_tensor_eq_paper (μ : ℝ) (z : PhasePoint) (i j : Fin 3) :
    z.pi i j - stage2BracketOp (-μ) z.K i j =
      z.pi i j - (2 : ℝ) • z.K i j + (2 : ℝ) • eta3 i j • symTensorTrace3 z.K -
        (2 / μ) • ∑ k, ∑ l, (eps3 i k l • sd3 k (z.K l j) + eps3 j k l • sd3 k (z.K l i)) := by
  have hcurl : tensorCurlSym z.K i j =
      -∑ k, ∑ l, (eps3 i k l • sd3 k (z.K l j) + eps3 j k l • sd3 k (z.K l i)) := by
    rw [tensorCurlSym_def, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eps3_swap_snd_trd i l k, eps3_swap_snd_trd j l k, neg_smul, neg_smul, ← neg_add]
  rw [stage2BracketOp_def, tensorTracePart_def, hcurl]
  ext x; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, neg_apply, sum_apply, div_neg]
  ring

private lemma sym3_neg_sym3 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    sym3 (fun a b ↦ -sym3 M a b) i j = -sym3 M i j := by
  change sym3 (-sym3 M) i j = _; rw [sym3_neg, sym3_sym3]

/-- Non-involutive Stage-I bracket `{H₃[M], H₅[N]} = -∑ i j, ip3 (sym3 M i j) (sym3 N i j)`. -/
theorem pb_ham3_ham5 (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam3 M) (gradHam5 N) = -∑ i, ∑ j, ip3 (sym3 M i j) (sym3 N i j) := by
  simp [poissonBracketGrad_def, gradHam3_def, gradHam5_def, sym3_neg_sym3, ip3_neg_left,
    Finset.sum_neg_distrib]
/-- Vanishing Poisson bracket `{H₁, H₁} = 0`. -/
theorem pb_ham1_ham1 (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam1 φ) (gradHam1 ψ) = 0 := by
  simp [poissonBracketGrad_def, gradHam1_def]
/-- Vanishing Poisson bracket `{H₁, H₂} = 0`. -/
theorem pb_ham1_ham2 (φ : 𝓢(Space3, ℝ)) (θ : Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam1 φ) (gradHam2 θ) = 0 := by
  simp [poissonBracketGrad_def, gradHam1_def, gradHam2_def]
/-- Vanishing Poisson bracket `{H₁, H₃} = 0`. -/
theorem pb_ham1_ham3 (φ : 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam1 φ) (gradHam3 M) = 0 := by
  simp [poissonBracketGrad_def, gradHam1_def, gradHam3_def]
/-- Vanishing Poisson bracket `{H₁, H₄} = 0`. -/
theorem pb_ham1_ham4 (φ : 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam1 φ) (gradHam4 M) = 0 := by
  simp [poissonBracketGrad_def, gradHam1_def, gradHam4_def]
/-- Vanishing Poisson bracket `{H₁, H₅} = 0`. -/
theorem pb_ham1_ham5 (φ : 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam1 φ) (gradHam5 M) = 0 := by
  simp [poissonBracketGrad_def, gradHam1_def, gradHam5_def]
/-- Vanishing Poisson bracket `{H₂, H₂} = 0`. -/
theorem pb_ham2_ham2 (θ₁ θ₂ : Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam2 θ₁) (gradHam2 θ₂) = 0 := by
  simp [poissonBracketGrad_def, gradHam2_def]
/-- Vanishing Poisson bracket `{H₂, H₃} = 0`. -/
theorem pb_ham2_ham3 (θ : Fin 3 → 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam2 θ) (gradHam3 M) = 0 := by
  simp [poissonBracketGrad_def, gradHam2_def, gradHam3_def]
/-- Vanishing Poisson bracket `{H₂, H₄} = 0`. -/
theorem pb_ham2_ham4 (θ : Fin 3 → 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam2 θ) (gradHam4 M) = 0 := by
  simp [poissonBracketGrad_def, gradHam2_def, gradHam4_def]
/-- Vanishing Poisson bracket `{H₂, H₅} = 0`. -/
theorem pb_ham2_ham5 (θ : Fin 3 → 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam2 θ) (gradHam5 M) = 0 := by
  simp [poissonBracketGrad_def, gradHam2_def, gradHam5_def]
/-- Vanishing Poisson bracket `{H₃, H₃} = 0`. -/
theorem pb_ham3_ham3 (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam3 M) (gradHam3 N) = 0 := by
  simp [poissonBracketGrad_def, gradHam3_def]
/-- Vanishing Poisson bracket `{H₃, H₄} = 0`. -/
theorem pb_ham3_ham4 (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam3 M) (gradHam4 N) = 0 := by
  simp [poissonBracketGrad_def, gradHam3_def, gradHam4_def]
/-- Vanishing Poisson bracket `{H₄, H₄} = 0`. -/
theorem pb_ham4_ham4 (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam4 M) (gradHam4 N) = 0 := by
  simp [poissonBracketGrad_def, gradHam4_def]
/-- Vanishing Poisson bracket `{H₄, H₅} = 0`. -/
theorem pb_ham4_ham5 (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam4 M) (gradHam5 N) = 0 := by
  simp [poissonBracketGrad_def, gradHam4_def, gradHam5_def]
/-- Vanishing Poisson bracket `{H₅, H₅} = 0`. -/
theorem pb_ham5_ham5 (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradHam5 M) (gradHam5 N) = 0 := by
  simp [poissonBracketGrad_def, gradHam5_def]

/-- Stage-I non-involutive bracket operator `C^{a'b'}` acting on `(H₃, H₅)` tensor pairs. -/
def stage1MatrixOp (p : (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) × (Fin 3 → Fin 3 → 𝓢(Space3, ℝ))) :
    (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) × (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :=
  (fun i j ↦ -sym3 p.2 i j, sym3 p.1)
/-- Inverse Stage-I bracket operator `C_{a'b'}^{-1}` acting on `(H₃, H₅)` tensor pairs. -/
def stage1InvOp (p : (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) × (Fin 3 → Fin 3 → 𝓢(Space3, ℝ))) :
    (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) × (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :=
  (sym3 p.2, fun i j ↦ -sym3 p.1 i j)
/-- Definitional equation for `stage1MatrixOp`. -/
theorem stage1MatrixOp_def (p : (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) × (Fin 3 → Fin 3 → 𝓢(Space3, ℝ))) :
    stage1MatrixOp p = (fun i j ↦ -sym3 p.2 i j, sym3 p.1) := by rw [stage1MatrixOp]
/-- Definitional equation for `stage1InvOp`. -/
theorem stage1InvOp_def (p : (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) × (Fin 3 → Fin 3 → 𝓢(Space3, ℝ))) :
    stage1InvOp p = (sym3 p.2, fun i j ↦ -sym3 p.1 i j) := by rw [stage1InvOp]
/-- Exact right inverse `C (C⁻¹ p) = p` on pairs of symmetric spatial tensors. -/
theorem stage1MatrixOp_stage1InvOp
    {p : (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) × (Fin 3 → Fin 3 → 𝓢(Space3, ℝ))}
    (hp1 : ∀ i j, p.1 i j = p.1 j i) (hp2 : ∀ i j, p.2 i j = p.2 j i) :
    stage1MatrixOp (stage1InvOp p) = p := by
  rcases p with ⟨p1, p2⟩; simp only [stage1MatrixOp_def, stage1InvOp_def, Prod.mk.injEq]
  constructor <;> ext i j x
  · rw [sym3_neg_sym3, sym3_eq_self hp1]; simp
  · rw [sym3_sym3, sym3_eq_self hp2]
/-- Exact left inverse `C⁻¹ (C p) = p` on pairs of symmetric spatial tensors. -/
theorem stage1InvOp_stage1MatrixOp
    {p : (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) × (Fin 3 → Fin 3 → 𝓢(Space3, ℝ))}
    (hp1 : ∀ i j, p.1 i j = p.1 j i) (hp2 : ∀ i j, p.2 i j = p.2 j i) :
    stage1InvOp (stage1MatrixOp p) = p := by
  rcases p with ⟨p1, p2⟩; simp only [stage1MatrixOp_def, stage1InvOp_def, Prod.mk.injEq]
  constructor <;> ext i j x
  · rw [sym3_sym3, sym3_eq_self hp1]
  · rw [sym3_neg_sym3, sym3_eq_self hp2]; simp
/-- Equivalence between `stage1MatrixOp` pairing and `{H₃[M₁] + H₅[M₂], H₃[N₁] + H₅[N₂]}`. -/
theorem stage1MatrixOp_pairing (M₁ M₂ N₁ N₂ : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    (∑ i, ∑ j, ip3 (M₁ i j) ((stage1MatrixOp (N₁, N₂)).1 i j) +
      ∑ i, ∑ j, ip3 (M₂ i j) ((stage1MatrixOp (N₁, N₂)).2 i j)) =
      poissonBracketGrad (gradHam3 M₁ + gradHam5 M₂) (gradHam3 N₁ + gradHam5 N₂) := by
  rw [poissonBracketGrad_add_left, poissonBracketGrad_add_right, poissonBracketGrad_add_right,
    pb_ham3_ham3, pb_ham3_ham5, pb_ham5_ham5,
    poissonBracketGrad_antisymm (gradHam5 M₂) (gradHam3 N₁), pb_ham3_ham5]
  simp only [stage1MatrixOp_def, ip3_neg_right, Finset.sum_neg_distrib]
  rw [← sum_ip3_sym3_left (sym3_symm N₂), ← sum_ip3_sym3_left (sym3_symm N₁)]
  simp_rw [ip3_comm (sym3 N₁ _ _) (sym3 M₂ _ _)]; ring

/-- Stage-I Hamilton-Jacobi generalized bracket `{f, g}^*` eliminating `(H₃, H₅)` via
`stage1InvOp`. -/
def stage1BracketGrad (gf gg : PhasePoint) : ℝ :=
  let fVec := (fun i j ↦ sym3 gf.h i j + sym3 gf.Lambda i j, sym3 gf.psi)
  let gVecNeg := (fun i j ↦ -(sym3 gg.h i j + sym3 gg.Lambda i j), fun i j ↦ -sym3 gg.psi i j)
  let invG := stage1InvOp gVecNeg
  poissonBracketGrad gf gg -
    ((∑ i, ∑ j, ip3 (fVec.1 i j) (invG.1 i j)) + (∑ i, ∑ j, ip3 (fVec.2 i j) (invG.2 i j)))
/-- Definitional expansion of `stage1BracketGrad`. -/
theorem stage1BracketGrad_def (gf gg : PhasePoint) :
    stage1BracketGrad gf gg =
      let fVec := (fun i j ↦ sym3 gf.h i j + sym3 gf.Lambda i j, sym3 gf.psi)
      let gVecNeg := (fun i j ↦ -(sym3 gg.h i j + sym3 gg.Lambda i j), fun i j ↦ -sym3 gg.psi i j)
      let invG := stage1InvOp gVecNeg
      poissonBracketGrad gf gg -
        ((∑ i, ∑ j, ip3 (fVec.1 i j) (invG.1 i j)) +
          (∑ i, ∑ j, ip3 (fVec.2 i j) (invG.2 i j))) := by rw [stage1BracketGrad]
/-- Explicit canonical expansion of `stage1BracketGrad` showing cancellation of `(ψ, Λ)` into
`{h, ψ}^*`. -/
theorem stage1BracketGrad_eq (gf gg : PhasePoint) :
    stage1BracketGrad gf gg =
      ip3 gf.h00 gg.pi00 - ip3 gf.pi00 gg.h00 +
        (1 / 2 : ℝ) * ∑ i, (ip3 (gf.h0 i) (gg.pi0 i) - ip3 (gf.pi0 i) (gg.h0 i)) +
        ∑ i, ∑ j, (ip3 (sym3 gf.h i j) (sym3 gg.pi i j) - ip3 (sym3 gf.pi i j) (sym3 gg.h i j)) +
        ∑ i, ∑ j, (ip3 (sym3 gf.K i j) (sym3 gg.P i j) - ip3 (sym3 gf.P i j) (sym3 gg.K i j)) +
        ∑ i, ∑ j,
          (ip3 (sym3 gf.h i j) (sym3 gg.psi i j) - ip3 (sym3 gf.psi i j) (sym3 gg.h i j)) := by
  rw [stage1BracketGrad_def]; dsimp only; rw [poissonBracketGrad_def, stage1InvOp_def]
  have h2 : ∀ i j, -sym3 (fun a b ↦ -(sym3 gg.h a b + sym3 gg.Lambda a b)) i j =
      sym3 gg.h i j + sym3 gg.Lambda i j := fun i j ↦ by
    change -sym3 (-(sym3 gg.h + sym3 gg.Lambda)) i j = _
    rw [sym3_neg, sym3_add, sym3_sym3, sym3_sym3, neg_neg]
  simp_rw [sym3_neg_sym3, h2, ip3_add_left, ip3_add_right, ip3_neg_right, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
/-- Antisymmetry of `stage1BracketGrad`. -/
theorem stage1BracketGrad_antisymm (gf gg : PhasePoint) :
    stage1BracketGrad gf gg = -stage1BracketGrad gg gf := by
  simp only [stage1BracketGrad_eq, ip3_comm gf.h00, ip3_comm gf.pi00, ip3_comm (gf.h0 _),
    ip3_comm (gf.pi0 _), ip3_comm (sym3 gf.h _ _), ip3_comm (sym3 gf.pi _ _),
    ip3_comm (sym3 gf.K _ _), ip3_comm (sym3 gf.P _ _), ip3_comm (sym3 gf.psi _ _),
    Finset.sum_sub_distrib]; ring
/-- Left zero annihilation for `stage1BracketGrad`. -/
@[simp] theorem stage1BracketGrad_zero_left (gg : PhasePoint) : stage1BracketGrad 0 gg = 0 := by
  simp [stage1BracketGrad_eq]
/-- Right zero annihilation for `stage1BracketGrad`. -/
@[simp] theorem stage1BracketGrad_zero_right (gf : PhasePoint) : stage1BracketGrad gf 0 = 0 := by
  rw [stage1BracketGrad_antisymm, stage1BracketGrad_zero_left, neg_zero]
/-- Left additivity of `stage1BracketGrad`. -/
theorem stage1BracketGrad_add_left (gf₁ gf₂ gg : PhasePoint) :
    stage1BracketGrad (gf₁ + gf₂) gg = stage1BracketGrad gf₁ gg + stage1BracketGrad gf₂ gg := by
  simp [stage1BracketGrad_eq, sym3_add, ip3_add_left, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]; ring
/-- Right additivity of `stage1BracketGrad`. -/
theorem stage1BracketGrad_add_right (gf gg₁ gg₂ : PhasePoint) :
    stage1BracketGrad gf (gg₁ + gg₂) = stage1BracketGrad gf gg₁ + stage1BracketGrad gf gg₂ := by
  rw [stage1BracketGrad_antisymm, stage1BracketGrad_add_left,
    stage1BracketGrad_antisymm gg₁ gf, stage1BracketGrad_antisymm gg₂ gf]; ring
/-- Left scalar homogeneity of `stage1BracketGrad`. -/
theorem stage1BracketGrad_smul_left (c : ℝ) (gf gg : PhasePoint) :
    stage1BracketGrad (c • gf) gg = c * stage1BracketGrad gf gg := by
  simp [stage1BracketGrad_eq, sym3_smul, ip3_smul_left, Finset.sum_sub_distrib,
    ← Finset.mul_sum]; ring
/-- Right scalar homogeneity of `stage1BracketGrad`. -/
theorem stage1BracketGrad_smul_right (c : ℝ) (gf gg : PhasePoint) :
    stage1BracketGrad gf (c • gg) = c * stage1BracketGrad gf gg := by
  rw [stage1BracketGrad_antisymm, stage1BracketGrad_smul_left,
    stage1BracketGrad_antisymm gg gf]; ring
/-- Left negation of `stage1BracketGrad`. -/
theorem stage1BracketGrad_neg_left (gf gg : PhasePoint) :
    stage1BracketGrad (-gf) gg = -stage1BracketGrad gf gg := by
  rw [← neg_one_smul ℝ gf, stage1BracketGrad_smul_left]; ring
/-- Right negation of `stage1BracketGrad`. -/
theorem stage1BracketGrad_neg_right (gf gg : PhasePoint) :
    stage1BracketGrad gf (-gg) = -stage1BracketGrad gf gg := by
  rw [← neg_one_smul ℝ gg, stage1BracketGrad_smul_right]; ring
/-- Left subtraction of `stage1BracketGrad`. -/
theorem stage1BracketGrad_sub_left (gf₁ gf₂ gg : PhasePoint) :
    stage1BracketGrad (gf₁ - gf₂) gg = stage1BracketGrad gf₁ gg - stage1BracketGrad gf₂ gg := by
  rw [sub_eq_add_neg gf₁ gf₂, stage1BracketGrad_add_left, stage1BracketGrad_neg_left,
    sub_eq_add_neg]
/-- Right subtraction of `stage1BracketGrad`. -/
theorem stage1BracketGrad_sub_right (gf gg₁ gg₂ : PhasePoint) :
    stage1BracketGrad gf (gg₁ - gg₂) = stage1BracketGrad gf gg₁ - stage1BracketGrad gf gg₂ := by
  rw [sub_eq_add_neg gg₁ gg₂, stage1BracketGrad_add_right, stage1BracketGrad_neg_right,
    sub_eq_add_neg]

/-- Stage-I generalized bracket `{h_{00}, π^{00}}^* = δ³(x - y)`. -/
theorem stage1_pb_h00_pi00 (φ ψ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradSmearH00 φ) (gradSmearPi00 ψ) = ip3 φ ψ := by
  simp [stage1BracketGrad_eq, gradSmearH00_def, gradSmearPi00_def]
/-- Stage-I generalized bracket `{h_{0a}, π^{0b}}^* = (1/2) δ_a^b δ³(x - y)`. -/
theorem stage1_pb_h0_pi0 (a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradSmearH0 a φ) (gradSmearPi0 b ψ) = (1 / 2 : ℝ) * eta3 a b * ip3 φ ψ := by
  have hsum : stage1BracketGrad (gradSmearH0 a φ) (gradSmearPi0 b ψ) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, eta3 i b * (eta3 i a * ip3 φ ψ) := by
    simp [stage1BracketGrad_eq, gradSmearH0_def, gradSmearPi0_def, ip3_smul_left, ip3_smul_right]
  rw [hsum, sum_eta3_mul_right b fun i ↦ eta3 i a * ip3 φ ψ, eta3_symm b a, mul_assoc]
/-- Stage-I generalized bracket
`{h_{ab}, π^{cd}}^* = (1/2)(δ_a^c δ_b^d + δ_b^c δ_a^d) δ³(x - y)`. -/
theorem stage1_pb_h_pi (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradSmearH a b φ) (gradSmearPi c d ψ) =
      (1 / 2 : ℝ) * (eta3 a c * eta3 b d + eta3 a d * eta3 b c) * ip3 φ ψ := by
  simp [stage1BracketGrad_eq, gradSmearH_def, gradSmearPi_def, sum_ip3_symKron3_symKron3]
/-- Stage-I generalized bracket
`{K_{ab}, P^{cd}}^* = (1/2)(δ_a^c δ_b^d + δ_b^c δ_a^d) δ³(x - y)`. -/
theorem stage1_pb_K_P (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradSmearK a b φ) (gradSmearP c d ψ) =
      (1 / 2 : ℝ) * (eta3 a c * eta3 b d + eta3 a d * eta3 b c) * ip3 φ ψ := by
  simp [stage1BracketGrad_eq, gradSmearK_def, gradSmearP_def, sum_ip3_symKron3_symKron3]
/-- Stage-I generalized bracket
`{h_{ab}, ψ^{cd}}^* = (1/2)(δ_a^c δ_b^d + δ_b^c δ_a^d) δ³(x - y)`. -/
theorem stage1_pb_h_psi (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradSmearH a b φ) (gradSmearPsi c d ψ) =
      (1 / 2 : ℝ) * (eta3 a c * eta3 b d + eta3 a d * eta3 b c) * ip3 φ ψ := by
  simp [stage1BracketGrad_eq, gradSmearH_def, gradSmearPsi_def, sum_ip3_symKron3_symKron3]
/-- Vanishing Stage-I generalized bracket `{ψ_{ab}, Λ^{cd}}^* = 0` allowing `(ψ, Λ)` removal. -/
theorem stage1_pb_psi_Lambda_eq_zero (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradSmearPsi a b φ) (gradSmearLambda c d ψ) = 0 := by
  simp [stage1BracketGrad_eq, gradSmearPsi_def, gradSmearLambda_def]
/-- Casimir property `{f, H₃}^* = 0` under Stage-I generalized brackets. -/
theorem stage1_pb_ham3_eq_zero (gf : PhasePoint) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad gf (gradHam3 M) = 0 := by
  simp [stage1BracketGrad_eq, gradHam3_def, sym3_neg_sym3, ip3_neg_right, Finset.sum_neg_distrib]
/-- Casimir property `{f, H₅}^* = 0` under Stage-I generalized brackets. -/
theorem stage1_pb_ham5_eq_zero (gf : PhasePoint) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad gf (gradHam5 M) = 0 := by
  simp [stage1BracketGrad_eq, gradHam5_def]

end StageOneHamiltonians

section CanonicalHamiltonianAndHealing

/-- Canonical Hamiltonian `H₀` after Stage-I substitution `ψ^{ij} = π^{ij}` and `Λ^{ij} = 0`. -/
def canonicalHam (μ : ℝ) (z : PhasePoint) : ℝ :=
  2 * ip3 (symTensorTrace3 z.K) (symTensorTrace3 z.K) - 2 * (∑ i, ∑ j, ip3 (z.K i j) (z.K i j)) +
    ip3 z.h00 (ricciScalar3 z.h) + (∑ i, ∑ j, ip3 (z.h i j) (ricci3 z.h i j)) -
    (1 / 2 : ℝ) * ip3 (symTensorTrace3 z.h) (ricciScalar3 z.h) -
    (1 / μ) * ∑ i, ∑ j, ∑ k, eps3 i j k * (4 * (∑ l, ip3 (z.K i l) (sd3 j (z.K k l))) +
      (∑ m, ∑ l, ip3 (sd3 m (z.h i m)) (sd3 j (sd3 l (z.h k l)))) +
      (∑ m, ip3 (slap3 (z.h i m)) (sd3 j (z.h k m)))) -
    2 * (∑ i, ∑ j, ip3 (z.h0 j) (sd3 i (z.pi i j))) + 2 * (∑ i, ∑ j, ip3 (z.K i j) (z.pi i j))
/-- Definitional expansion of `canonicalHam`. -/
theorem canonicalHam_def (μ : ℝ) (z : PhasePoint) :
    canonicalHam μ z =
      2 * ip3 (symTensorTrace3 z.K) (symTensorTrace3 z.K) -
        2 * (∑ i, ∑ j, ip3 (z.K i j) (z.K i j)) + ip3 z.h00 (ricciScalar3 z.h) +
        (∑ i, ∑ j, ip3 (z.h i j) (ricci3 z.h i j)) -
        (1 / 2 : ℝ) * ip3 (symTensorTrace3 z.h) (ricciScalar3 z.h) -
        (1 / μ) * ∑ i, ∑ j, ∑ k, eps3 i j k * (4 * (∑ l, ip3 (z.K i l) (sd3 j (z.K k l))) +
          (∑ m, ∑ l, ip3 (sd3 m (z.h i m)) (sd3 j (sd3 l (z.h k l)))) +
          (∑ m, ip3 (slap3 (z.h i m)) (sd3 j (z.h k m)))) -
        2 * (∑ i, ∑ j, ip3 (z.h0 j) (sd3 i (z.pi i j))) +
        2 * (∑ i, ∑ j, ip3 (z.K i j) (z.pi i j)) := by rw [canonicalHam]

/-- Exact variational gradient of the canonical Hamiltonian `H₀` at symmetric phase points. -/
def canonicalHamGrad (μ : ℝ) (z : PhasePoint) : PhasePoint :=
  ⟨ricciScalar3 z.h, fun j ↦ (-2 : ℝ) • ∑ i, sd3 i (z.pi i j),
    fun i j ↦ (sd3 i (sd3 j z.h00) - eta3 i j • slap3 z.h00) +
      ((2 : ℝ) • ricci3 z.h i j - eta3 i j • ricciScalar3 z.h) +
      (1 / μ) • ∑ k, ∑ l, ∑ m, (eps3 i k l • sd3 j (sd3 k (sd3 m (z.h l m))) +
        eps3 j k l • sd3 i (sd3 k (sd3 m (z.h l m)))) -
      (1 / μ) • ∑ k, ∑ l,
        (eps3 i k l • sd3 k (slap3 (z.h l j)) + eps3 j k l • sd3 k (slap3 (z.h l i))),
    fun i j ↦ (2 : ℝ) • (z.pi i j - stage2BracketOp (-μ) z.K i j),
    0, 0, 0, fun i j ↦ (2 : ℝ) • z.K i j + sd3 i (z.h0 j) + sd3 j (z.h0 i), 0, 0⟩
/-- Definitional expansion of `canonicalHamGrad`. -/
theorem canonicalHamGrad_def (μ : ℝ) (z : PhasePoint) :
    canonicalHamGrad μ z =
      ⟨ricciScalar3 z.h, fun j ↦ (-2 : ℝ) • ∑ i, sd3 i (z.pi i j),
        fun i j ↦ (sd3 i (sd3 j z.h00) - eta3 i j • slap3 z.h00) +
          ((2 : ℝ) • ricci3 z.h i j - eta3 i j • ricciScalar3 z.h) +
          (1 / μ) • ∑ k, ∑ l, ∑ m, (eps3 i k l • sd3 j (sd3 k (sd3 m (z.h l m))) +
            eps3 j k l • sd3 i (sd3 k (sd3 m (z.h l m)))) -
          (1 / μ) • ∑ k, ∑ l,
            (eps3 i k l • sd3 k (slap3 (z.h l j)) + eps3 j k l • sd3 k (slap3 (z.h l i))),
        fun i j ↦ (2 : ℝ) • (z.pi i j - stage2BracketOp (-μ) z.K i j),
        0, 0, 0, fun i j ↦ (2 : ℝ) • z.K i j + sd3 i (z.h0 j) + sd3 j (z.h0 i), 0, 0⟩ := by
  rw [canonicalHamGrad]

/-- Symmetry preservation of `canonicalHamGrad μ z` when `z` is symmetric. -/
theorem isSymmPhase_canonicalHamGrad (μ : ℝ) {z : PhasePoint} (hz : IsSymmPhase z) :
    IsSymmPhase (canonicalHamGrad μ z) := by
  rw [isSymmPhase_iff] at hz
  rw [canonicalHamGrad_def, isSymmPhase_iff]; dsimp only
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun _ _ ↦ rfl, fun i j ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · simp only [sd3_comm i j, eta3_symm i j, ricci3_symm hz.1 i j, Finset.sum_add_distrib, smul_add]
    abel
  · rw [hz.2.2.2.1 i j, stage2BracketOp_symm (-μ) hz.2.1 i j]
  · rw [hz.2.1 i j]; abel

private lemma mul_add_const (u c a b : ℝ) : u * (a + c * b) = u * a + c * (u * b) := by ring

private lemma bilin_add_smul {α β : Type*} [Add α] [SMul ℝ α] [Add β] [SMul ℝ β] (B : α → β → ℝ)
    (hL : ∀ a₁ a₂ b (ε : ℝ), B (a₁ + ε • a₂) b = B a₁ b + ε * B a₂ b)
    (hR : ∀ a b₁ b₂ (ε : ℝ), B a (b₁ + ε • b₂) = B a b₁ + ε * B a b₂)
    (a₁ a₂ : α) (b₁ b₂ : β) (ε : ℝ) :
    B (a₁ + ε • a₂) (b₁ + ε • b₂) = B a₁ b₁ + ε * (B a₂ b₁ + B a₁ b₂) + ε ^ 2 * B a₂ b₂ := by
  rw [hL, hR, hR]; ring

private lemma bilin_quad {α : Type*} [Add α] [SMul ℝ α] (B : α → α → ℝ)
    (hL : ∀ a₁ a₂ b (ε : ℝ), B (a₁ + ε • a₂) b = B a₁ b + ε * B a₂ b)
    (hR : ∀ a b₁ b₂ (ε : ℝ), B a (b₁ + ε • b₂) = B a b₁ + ε * B a b₂)
    (a b : α) (hS : B a b = B b a) (ε : ℝ) :
    B (a + ε • b) (a + ε • b) = B a a + ε * (2 * B b a) + ε ^ 2 * B b b := by
  rw [bilin_add_smul B hL hR, hS, ← two_mul]

private def ehBilin (a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) : ℝ :=
  ∑ i, ∑ j, ip3 (a i j) (ricci3 b i j) - (1 / 2 : ℝ) * ip3 (symTensorTrace3 a) (ricciScalar3 b)

private def eps3Bilin {ι : Type*} [Fintype ι]
    (L R : (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) → Fin 3 → ι → 𝓢(Space3, ℝ))
    (a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) : ℝ :=
  ∑ i, ∑ j, ∑ k, eps3 i j k * ∑ m : ι, ip3 (L a i m) (sd3 j (R b k m))

private lemma eps3Bilin_quad_of_anti {ι : Type*} [Fintype ι]
    (L R : (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) → Fin 3 → ι → 𝓢(Space3, ℝ))
    (hLl : ∀ a b (c : ℝ) i m, L (a + c • b) i m = L a i m + c • L b i m)
    (hRl : ∀ a b (c : ℝ) k m, R (a + c • b) k m = R a k m + c • R b k m)
    (hanti : ∀ a b i j k m, ip3 (L a i m) (sd3 j (R b k m)) = -ip3 (L b k m) (sd3 j (R a i m)))
    (a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (ε : ℝ) :
    eps3Bilin L R (a + ε • b) (a + ε • b) =
      eps3Bilin L R a a + ε * (2 * eps3Bilin L R b a) + ε ^ 2 * eps3Bilin L R b b := by
  have hS : eps3Bilin L R a b = eps3Bilin L R b a := by
    have ht : ∀ i j k m, eps3 i j k * ip3 (L a i m) (sd3 j (R b k m)) =
        eps3 k j i * ip3 (L b k m) (sd3 j (R a i m)) := fun i j k m ↦ by
      rw [hanti, eps3_swap_fst_trd i j k]; ring
    simp only [eps3Bilin, Finset.mul_sum, ht]; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  exact bilin_quad (eps3Bilin L R)
    (fun _ _ _ _ ↦ by simp only [eps3Bilin, hLl, ip3_add_left, ip3_smul_left,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_add_const])
    (fun _ _ _ _ ↦ by simp only [eps3Bilin, hRl, map_add, map_smul, ip3_add_right,
      ip3_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add_const]) a b hS ε

private abbrev csKBilin := eps3Bilin (fun a i (l : Fin 3) ↦ a i l) (fun b k l ↦ b k l)
private abbrev csH1Bilin := eps3Bilin (fun a i (_ : Unit) ↦ ∑ m, sd3 m (a i m))
  (fun b k _ ↦ ∑ l, sd3 l (b k l))
private abbrev csH2Bilin := eps3Bilin (fun a i (m : Fin 3) ↦ slap3 (a i m)) (fun b k m ↦ b k m)

private lemma canonicalHam_eq_bilin (μ : ℝ) (w : PhasePoint) :
    canonicalHam μ w = 2 * ip3 (symTensorTrace3 w.K) (symTensorTrace3 w.K) -
      2 * (∑ i, ∑ j, ip3 (w.K i j) (w.K i j)) + ip3 w.h00 (ricciScalar3 w.h) + ehBilin w.h w.h -
      (1 / μ) * (4 * csKBilin w.K w.K + csH1Bilin w.h w.h + csH2Bilin w.h w.h) -
      2 * (∑ i, ∑ j, ip3 (w.h0 j) (sd3 i (w.pi i j))) +
      2 * (∑ i, ∑ j, ip3 (w.K i j) (w.pi i j)) := by
  have hH1 : ∀ i j k, (∑ m, ∑ l, ip3 (sd3 m (w.h i m)) (sd3 j (sd3 l (w.h k l)))) =
      ∑ _ : Unit, ip3 (∑ m, sd3 m (w.h i m)) (sd3 j (∑ l, sd3 l (w.h k l))) := fun _ _ _ ↦ by
    simp only [Fintype.sum_unique, ip3_sum_left, map_sum, ip3_sum_right]; exact Finset.sum_comm
  have h4 : ∀ i j k, eps3 i j k * (4 * ∑ l, ip3 (w.K i l) (sd3 j (w.K k l))) =
      4 * (eps3 i j k * ∑ l, ip3 (w.K i l) (sd3 j (w.K k l))) := fun _ _ _ ↦ by ring
  have hcs : (∑ i, ∑ j, ∑ k, eps3 i j k * (4 * (∑ l, ip3 (w.K i l) (sd3 j (w.K k l))) +
        (∑ m, ∑ l, ip3 (sd3 m (w.h i m)) (sd3 j (sd3 l (w.h k l)))) +
        (∑ m, ip3 (slap3 (w.h i m)) (sd3 j (w.h k m))))) =
      4 * csKBilin w.K w.K + csH1Bilin w.h w.h + csH2Bilin w.h w.h := by
    simp only [hH1, mul_add, Finset.sum_add_distrib, h4, ← Finset.mul_sum]; rfl
  rw [canonicalHam_def, hcs]; simp only [ehBilin]; ring

private lemma sum_ip3_symm_double {a : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (ha : ∀ i j, a i j = a j i)
    (g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    2 * (∑ i, ∑ j, ip3 (g i j) (a i j)) = ∑ i, ∑ j, ip3 (g i j + g j i) (a i j) := by
  have hs : (∑ i, ∑ j, ip3 (g i j) (a i j)) = ∑ i, ∑ j, ip3 (g j i) (a i j) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [ha j i])
  rw [two_mul]; conv_lhs => arg 2; rw [hs]
  simp only [← Finset.sum_add_distrib, ← ip3_add_left]

private lemma csH1_pair {a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (ha : ∀ i j, a i j = a j i) :
    2 * csH1Bilin a b = -(∑ i, ∑ j, ip3 (∑ k, ∑ l, ∑ m, (eps3 i k l • sd3 j (sd3 k
      (sd3 m (b l m))) + eps3 j k l • sd3 i (sd3 k (sd3 m (b l m))))) (a i j)) := by
  have ht : csH1Bilin a b = -∑ i, ∑ m, ip3 (∑ j, ∑ k, ∑ l,
      eps3 i j k • sd3 m (sd3 j (sd3 l (b k l)))) (a i m) := by
    simp only [csH1Bilin, eps3Bilin, Fintype.sum_unique, ip3_sum_left, map_sum, ip3_sum_right]
    simp_rw [ip3_sd3_left, ip3_comm (a _ _)]
    simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, ip3_smul_left]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
    conv_lhs => arg 2; ext j; arg 2; ext k; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [ht, mul_neg, sum_ip3_symm_double ha]; simp only [Finset.sum_add_distrib]

private lemma csH2_pair {a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (ha : ∀ i j, a i j = a j i) :
    2 * csH2Bilin a b = ∑ i, ∑ j, ip3 (∑ k, ∑ l, (eps3 i k l • sd3 k (slap3 (b l j)) +
      eps3 j k l • sd3 k (slap3 (b l i)))) (a i j) := by
  have ht : csH2Bilin a b =
      ∑ i, ∑ m, ip3 (∑ j, ∑ k, eps3 i j k • sd3 j (slap3 (b k m))) (a i m) := by
    have hp : ∀ i j k m, ip3 (slap3 (a i m)) (sd3 j (b k m)) =
        ip3 (sd3 j (slap3 (b k m))) (a i m) := fun _ _ _ _ ↦ by
      rw [← ip3_slap3_right, sd3_slap3, ip3_comm]
    simp_rw [csH2Bilin, eps3Bilin, hp, Finset.mul_sum, ip3_sum_left, ip3_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [ht, sum_ip3_symm_double ha]; simp only [Finset.sum_add_distrib]

private lemma csK_pair {a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (ha : ∀ i j, a i j = a j i) :
    2 * csKBilin a b = -∑ i, ∑ j, ip3 (tensorCurlSym b i j) (a i j) := by
  have ht : csKBilin a b = ∑ i, ∑ l, ip3 (∑ j, ∑ k, eps3 i j k • sd3 j (b k l)) (a i l) := by
    simp only [csKBilin, eps3Bilin, ip3_comm (a _ _), ip3_sum_left, ip3_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hcurl : ∀ i l, (∑ j, ∑ k, eps3 i j k • sd3 j (b k l)) +
      (∑ j, ∑ k, eps3 l j k • sd3 j (b k i)) = -tensorCurlSym b i l := by
    intro i l
    rw [← Finset.sum_add_distrib, tensorCurlSym_def, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eps3_swap_snd_trd i k j, eps3_swap_snd_trd l k j, neg_smul, neg_smul, neg_add, neg_neg,
      neg_neg]
  rw [ht, sum_ip3_symm_double ha]; simp only [hcurl, ip3_neg_left, Finset.sum_neg_distrib]

private lemma sum2_ip3_add_smul (a₁ a₂ b₁ b₂ : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (ε : ℝ) :
    (∑ i, ∑ j, ip3 ((a₁ + ε • a₂) i j) ((b₁ + ε • b₂) i j)) =
      (∑ i, ∑ j, ip3 (a₁ i j) (b₁ i j)) +
        ε * (∑ i, ∑ j, ip3 (a₂ i j) (b₁ i j) + ∑ i, ∑ j, ip3 (a₁ i j) (b₂ i j)) +
        ε ^ 2 * ∑ i, ∑ j, ip3 (a₂ i j) (b₂ i j) :=
  bilin_add_smul (fun u v ↦ ∑ i, ∑ j, ip3 (u i j) (v i j))
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, ip3_add_left, ip3_smul_left,
      Finset.sum_add_distrib, ← Finset.mul_sum])
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, ip3_add_right, ip3_smul_right,
      Finset.sum_add_distrib, ← Finset.mul_sum]) a₁ a₂ b₁ b₂ ε

/-- Gateaux variational derivative theorem for the canonical Hamiltonian `canonicalHam μ`. -/
theorem hasVarDerivAt_canonicalHam (μ : ℝ) {z : PhasePoint} (hz : IsSymmPhase z) :
    HasVarDerivAt (canonicalHam μ) (canonicalHamGrad μ) z := by
  rw [hasVarDerivAt_iff]
  rw [isSymmPhase_iff] at hz
  intro δz hδz
  rw [isSymmPhase_iff] at hδz
  have hricci_lin : ∀ (a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (c : ℝ) (i j : Fin 3),
      ricci3 (a + c • b) i j = ricci3 a i j + c • ricci3 b i j := fun a b c i j ↦ by
    ext x; simp only [ricci3_apply, Pi.add_apply, Pi.smul_apply, smul_apply, smul_eq_mul,
      add_apply, map_add, map_smul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have htr_lin : ∀ (a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (c : ℝ),
      symTensorTrace3 (a + c • b) = symTensorTrace3 a + c • symTensorTrace3 b := fun a b c ↦ by
    simp only [symTensorTrace3_def, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
      ← Finset.smul_sum]
  have hEH_exp := bilin_quad ehBilin
    (fun _ _ _ _ ↦ by simp only [ehBilin, htr_lin, Pi.add_apply, Pi.smul_apply, ip3_add_left,
      ip3_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum]; ring)
    (fun _ _ _ _ ↦ by simp only [ehBilin, hricci_lin, ricciScalar3_add, ricciScalar3_smul,
      ip3_add_right, ip3_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]; ring)
    z.h δz.h (ip3_einstein3_symm hz.1 hδz.1)
  have hKq := eps3Bilin_quad_of_anti (fun a i (l : Fin 3) ↦ a i l) (fun b k l ↦ b k l)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ _ ↦ by rw [ip3_sd3_right, ip3_comm]) z.K δz.K
  have hH1q := eps3Bilin_quad_of_anti (fun a i (_ : Unit) ↦ ∑ m, sd3 m (a i m))
    (fun b k _ ↦ ∑ l, sd3 l (b k l))
    (fun _ _ _ _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum])
    (fun _ _ _ _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum])
    (fun _ _ _ _ _ _ ↦ by rw [ip3_sd3_right, ip3_comm]) z.h δz.h
  have hH2q := eps3Bilin_quad_of_anti (fun a i (m : Fin 3) ↦ slap3 (a i m)) (fun b k m ↦ b k m)
    (fun _ _ _ _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul])
    (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ _ ↦ by rw [ip3_sd3_right, sd3_slap3, ← ip3_slap3_right, ip3_comm]) z.h δz.h
  have hpair : phasePairing (canonicalHamGrad μ z) δz =
      4 * ip3 (symTensorTrace3 z.K) (symTensorTrace3 δz.K) -
        4 * (∑ i, ∑ j, ip3 (z.K i j) (δz.K i j)) + ip3 δz.h00 (ricciScalar3 z.h) +
        ip3 z.h00 (ricciScalar3 δz.h) + 2 * ehBilin δz.h z.h -
        (1 / μ) * (4 * (2 * csKBilin δz.K z.K) + 2 * csH1Bilin δz.h z.h +
          2 * csH2Bilin δz.h z.h) -
        2 * (∑ i, ∑ j, ip3 (δz.h0 j) (sd3 i (z.pi i j)) +
          ∑ i, ∑ j, ip3 (z.h0 j) (sd3 i (δz.pi i j))) +
        2 * (∑ i, ∑ j, ip3 (z.pi i j) (δz.K i j) + ∑ i, ∑ j, ip3 (z.K i j) (δz.pi i j)) := by
    have hp1 : (∑ j, ip3 ((-2 : ℝ) • ∑ i, sd3 i (z.pi i j)) (δz.h0 j)) =
        -2 * ∑ i, ∑ j, ip3 (δz.h0 j) (sd3 i (z.pi i j)) := by
      simp_rw [ip3_smul_left, ip3_sum_left, ip3_comm _ (δz.h0 _), ← Finset.mul_sum]
      rw [Finset.sum_comm]
    have hp2 : (∑ i, ∑ j, ip3 ((2 : ℝ) • z.K i j + sd3 i (z.h0 j) + sd3 j (z.h0 i))
        (δz.pi i j)) = 2 * ∑ i, ∑ j, ip3 (z.K i j) (δz.pi i j) -
          2 * ∑ i, ∑ j, ip3 (z.h0 j) (sd3 i (δz.pi i j)) := by
      simp only [ip3_add_left, ip3_smul_left, ip3_sd3_left, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hs : (∑ i, ∑ j, ip3 (z.h0 i) (sd3 j (δz.pi i j))) =
          ∑ i, ∑ j, ip3 (z.h0 j) (sd3 i (δz.pi i j)) := Finset.sum_comm.trans
        (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hδz.2.2.2.1 j i])
      rw [hs]; ring
    have hp3 : (∑ i, ∑ j, ip3 ((2 : ℝ) • (z.pi i j - stage2BracketOp (-μ) z.K i j)) (δz.K i j)) =
        2 * ∑ i, ∑ j, ip3 (z.pi i j) (δz.K i j) - 4 * ∑ i, ∑ j, ip3 (z.K i j) (δz.K i j) +
          4 * ip3 (symTensorTrace3 z.K) (symTensorTrace3 δz.K) -
          (4 / μ) * (2 * csKBilin δz.K z.K) := by
      simp only [stage2BracketOp_def, tensorTracePart_def, smul_sub, smul_add, smul_smul,
        ip3_sub_left, ip3_add_left, ip3_smul_left, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, mul_assoc, div_neg, ← Finset.mul_sum]
      have htrK : (∑ i, ∑ j, eta3 i j * ip3 (symTensorTrace3 z.K) (δz.K i j)) =
          ip3 (symTensorTrace3 z.K) (symTensorTrace3 δz.K) := by
        simp_rw [sum_eta3_mul_left, symTensorTrace3_def, ip3_sum_right]
      rw [htrK, csK_pair hδz.2.1]; ring
    have hp4 : (∑ i, ∑ j, ip3 ((sd3 i (sd3 j z.h00) - eta3 i j • slap3 z.h00) +
          ((2 : ℝ) • ricci3 z.h i j - eta3 i j • ricciScalar3 z.h) +
          (1 / μ) • ∑ k, ∑ l, ∑ m, (eps3 i k l • sd3 j (sd3 k (sd3 m (z.h l m))) +
            eps3 j k l • sd3 i (sd3 k (sd3 m (z.h l m)))) -
          (1 / μ) • ∑ k, ∑ l, (eps3 i k l • sd3 k (slap3 (z.h l j)) +
            eps3 j k l • sd3 k (slap3 (z.h l i)))) (δz.h i j)) =
        ip3 z.h00 (ricciScalar3 δz.h) + 2 * ehBilin δz.h z.h -
          (1 / μ) * (2 * csH1Bilin δz.h z.h + 2 * csH2Bilin δz.h z.h) := by
      have heh : (∑ i, ∑ j, ip3 ((2 : ℝ) • ricci3 z.h i j) (δz.h i j)) -
          (∑ i, ∑ j, ip3 (eta3 i j • ricciScalar3 z.h) (δz.h i j)) = 2 * ehBilin δz.h z.h := by
        simp only [ip3_smul_left, ← Finset.mul_sum, ehBilin]
        have htrh : (∑ i, ∑ j, eta3 i j * ip3 (ricciScalar3 z.h) (δz.h i j)) =
            ip3 (symTensorTrace3 δz.h) (ricciScalar3 z.h) := by
          simp_rw [sum_eta3_mul_left, symTensorTrace3_def, ip3_sum_left, ip3_comm]
        simp_rw [ip3_comm (ricci3 z.h _ _) (δz.h _ _)]; rw [htrh]; ring
      have h00 := ip3_ricciScalar3_eq z.h00 δz.h
      simp only [ip3_sub_left, Finset.sum_sub_distrib] at h00 heh
      simp only [ip3_sub_left, ip3_add_left, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← h00, heh]
      simp only [ip3_smul_left, ← Finset.mul_sum, csH1_pair hδz.1, csH2_pair hδz.1,
        Finset.sum_add_distrib]; ring
    rw [phasePairing_def, canonicalHamGrad_def]; dsimp only
    simp only [ip3_zero_left, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    rw [hp1, hp2, hp3, hp4, ip3_comm (ricciScalar3 z.h)]; ring
  let q : ℝ := 2 * ip3 (symTensorTrace3 δz.K) (symTensorTrace3 δz.K) -
    2 * (∑ i, ∑ j, ip3 (δz.K i j) (δz.K i j)) + ip3 δz.h00 (ricciScalar3 δz.h) +
    ehBilin δz.h δz.h -
    (1 / μ) * (4 * csKBilin δz.K δz.K + csH1Bilin δz.h δz.h + csH2Bilin δz.h δz.h) -
    2 * (∑ i, ∑ j, ip3 (δz.h0 j) (sd3 i (δz.pi i j))) +
    2 * (∑ i, ∑ j, ip3 (δz.K i j) (δz.pi i j))
  have hfun : (fun ε : ℝ ↦ canonicalHam μ (z + ε • δz)) =
      fun ε : ℝ ↦ canonicalHam μ z + ε * phasePairing (canonicalHamGrad μ z) δz + ε ^ 2 * q := by
    ext ε
    have h00_R := bilin_add_smul (fun a b ↦ ip3 a (ricciScalar3 b))
      (fun _ _ _ _ ↦ by rw [ip3_add_left, ip3_smul_left])
      (fun _ _ _ _ ↦ by rw [ricciScalar3_add, ricciScalar3_smul, ip3_add_right, ip3_smul_right])
      z.h00 δz.h00 z.h δz.h ε
    have hpi0 := bilin_add_smul (fun u v ↦ ∑ i, ∑ j, ip3 (u j) (sd3 i (v i j)))
      (fun _ _ _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, ip3_add_left, ip3_smul_left,
        Finset.sum_add_distrib, ← Finset.mul_sum])
      (fun _ _ _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, ip3_add_right,
        ip3_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]) z.h0 δz.h0 z.pi δz.pi ε
    rw [canonicalHam_eq_bilin, canonicalHam_eq_bilin μ z, hpair]; dsimp only [q]
    simp only [PhasePoint.add_h00, PhasePoint.add_h0, PhasePoint.add_h, PhasePoint.add_K,
      PhasePoint.add_pi, PhasePoint.smul_h00, PhasePoint.smul_h0, PhasePoint.smul_h,
      PhasePoint.smul_K, PhasePoint.smul_pi, htr_lin, ip3_add_left, ip3_add_right,
      ip3_smul_left, ip3_smul_right, sum2_ip3_add_smul, h00_R, hEH_exp, hKq, hH1q, hH2q, hpi0,
      ip3_comm (symTensorTrace3 δz.K) (symTensorTrace3 z.K), ip3_comm (δz.K _ _) (z.K _ _),
      ip3_comm (δz.K _ _) (z.pi _ _)]
    ring
  rw [hfun]; exact hasVarDerivAt_quadratic_zero _ _ _

/-- Ostrogradsky-healed canonical Hamiltonian `H₀'` with linear momentum terms removed. -/
def canonicalHamHealed (μ : ℝ) (z : PhasePoint) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, ∑ j, ip3 (z.pi i j) (z.pi i j)) -
    (1 / 4 : ℝ) * ip3 (symTensorTrace3 z.pi) (symTensorTrace3 z.pi) +
    (∑ i, ∑ j, ip3 (z.h i j) (ricci3 z.h i j)) -
    (1 / μ) * ∑ i, ∑ j, ∑ k, eps3 i j k * (4 * (∑ l, ip3 (z.K i l) (sd3 j (z.K k l))) +
      (∑ m, ∑ l, ip3 (sd3 m (z.h i m)) (sd3 j (sd3 l (z.h k l)))) +
      (∑ m, ip3 (slap3 (z.h i m)) (sd3 j (z.h k m)))) -
    (4 / μ ^ 2) * (2 * (∑ i, ∑ j, ip3 (sd3 i (z.K i j)) (sd3 j (symTensorTrace3 z.K))) +
      2 * (∑ i, ∑ j, ∑ k, ip3 (sd3 i (z.K j k)) (sd3 i (z.K j k))) -
      2 * (∑ i, ∑ j, ∑ k, ip3 (sd3 j (z.K i k)) (sd3 i (z.K j k))) -
      (∑ i, ∑ j, ∑ k, ip3 (sd3 j (z.K i k)) (sd3 k (z.K i j))) -
      (∑ k, ip3 (sd3 k (symTensorTrace3 z.K)) (sd3 k (symTensorTrace3 z.K))))
/-- Definitional expansion of `canonicalHamHealed`. -/
theorem canonicalHamHealed_def (μ : ℝ) (z : PhasePoint) :
    canonicalHamHealed μ z =
      (1 / 2 : ℝ) * (∑ i, ∑ j, ip3 (z.pi i j) (z.pi i j)) -
        (1 / 4 : ℝ) * ip3 (symTensorTrace3 z.pi) (symTensorTrace3 z.pi) +
        (∑ i, ∑ j, ip3 (z.h i j) (ricci3 z.h i j)) -
        (1 / μ) * ∑ i, ∑ j, ∑ k, eps3 i j k * (4 * (∑ l, ip3 (z.K i l) (sd3 j (z.K k l))) +
          (∑ m, ∑ l, ip3 (sd3 m (z.h i m)) (sd3 j (sd3 l (z.h k l)))) +
          (∑ m, ip3 (slap3 (z.h i m)) (sd3 j (z.h k m)))) -
        (4 / μ ^ 2) * (2 * (∑ i, ∑ j, ip3 (sd3 i (z.K i j)) (sd3 j (symTensorTrace3 z.K))) +
          2 * (∑ i, ∑ j, ∑ k, ip3 (sd3 i (z.K j k)) (sd3 i (z.K j k))) -
          2 * (∑ i, ∑ j, ∑ k, ip3 (sd3 j (z.K i k)) (sd3 i (z.K j k))) -
          (∑ i, ∑ j, ∑ k, ip3 (sd3 j (z.K i k)) (sd3 k (z.K i j))) -
          (∑ k, ip3 (sd3 k (symTensorTrace3 z.K)) (sd3 k (symTensorTrace3 z.K)))) := by
  rw [canonicalHamHealed]

/-- Under `H₆ = 0`, `H₇ = 0`, and `H₈ = 0`, the canonical Hamiltonian `H₀` equals the
Ostrogradsky-healed Hamiltonian `H₀'` for `μ ≠ 0` and symmetric phase points. -/
theorem canonicalHam_eq_canonicalHamHealed {μ : ℝ} (hμ : μ ≠ 0) {z : PhasePoint}
    (hz : IsSymmPhase z) (h6 : ricciScalar3 z.h = 0)
    (h7 : ∀ j : Fin 3, ∑ i : Fin 3, sd3 i (z.pi i j) = 0)
    (h8 : ∀ i j : Fin 3, z.pi i j = stage2BracketOp (-μ) z.K i j) :
    canonicalHam μ z = canonicalHamHealed μ z := by
  rw [isSymmPhase_iff] at hz
  let T : 𝓢(Space3, ℝ) := symTensorTrace3 z.K
  let C : Fin 3 → Fin 3 → 𝓢(Space3, ℝ) := tensorCurlSym z.K
  have hT : symTensorTrace3 z.K = T := rfl
  have htrC : ∑ i, C i i = 0 := by
    simp only [C, tensorCurlSym_def, Finset.sum_add_distrib]
    have hc : (∑ i, ∑ k, ∑ m, eps3 i k m • sd3 m (z.K k i)) = 0 := by
      have hswap : (∑ i, ∑ k, ∑ m, eps3 i k m • sd3 m (z.K k i)) =
          -∑ i, ∑ k, ∑ m, eps3 i k m • sd3 m (z.K k i) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [eps3_swap_fst_snd k i m, hz.2.1 k i, neg_smul, neg_neg]
      have h2 : (2 : ℝ) • (∑ i, ∑ k, ∑ m, eps3 i k m • sd3 m (z.K k i)) = 0 := by
        rw [two_smul]; conv_lhs => arg 1; rw [hswap]
        exact neg_add_cancel _
      exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h2
    rw [hc, add_zero]
  have hpi_eq : ∀ i j, z.pi i j = (2 : ℝ) • z.K i j - (2 : ℝ) • (eta3 i j • T) - (2 / μ) • C i j :=
    fun i j ↦ by
      rw [h8 i j, stage2BracketOp_def, tensorTracePart_def, smul_smul, div_neg]
      ext x; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  have htr_pi : symTensorTrace3 z.pi = (-4 : ℝ) • T := by
    simp only [symTensorTrace3_def, hpi_eq, Finset.sum_sub_distrib, ← Finset.smul_sum, htrC,
      smul_zero, sub_zero]
    have heta : ∑ i, eta3 i i • T = (3 : ℝ) • T := by rw [← Finset.sum_smul]; simp
    rw [heta, ← symTensorTrace3_def]; ext x; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
  have hK_tr : (∑ i, ∑ j, eta3 i j * ip3 (z.K i j) T) = ip3 T T := by
    simp_rw [sum_eta3_mul_left, ← ip3_sum_left, ← symTensorTrace3_def]; rfl
  have hC_tr : (∑ i, ∑ j, eta3 i j * ip3 T (C i j)) = 0 := by
    simp_rw [sum_eta3_mul_left, ← ip3_sum_right, htrC, ip3_zero_right]
  have heta_sq : (∑ i, ∑ j, eta3 i j * (eta3 i j * ip3 T T)) = 3 * ip3 T T := by
    simp only [sum_eta3_mul_left, eta3_self, one_mul, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]; ring
  have hK_pi : (∑ i, ∑ j, ip3 (z.K i j) (z.pi i j)) =
      2 * (∑ i, ∑ j, ip3 (z.K i j) (z.K i j)) - 2 * ip3 T T -
        (2 / μ) * (∑ i, ∑ j, ip3 (z.K i j) (C i j)) := by
    simp_rw [hpi_eq, ip3_sub_right, ip3_smul_right, Finset.sum_sub_distrib, ← Finset.mul_sum, hK_tr]
  have hpi_pi : (∑ i, ∑ j, ip3 (z.pi i j) (z.pi i j)) =
      4 * (∑ i, ∑ j, ip3 (z.K i j) (z.K i j)) + 4 * ip3 T T -
        (8 / μ) * (∑ i, ∑ j, ip3 (z.K i j) (C i j)) +
        (4 / μ ^ 2) * (∑ i, ∑ j, ip3 (C i j) (C i j)) := by
    simp only [hpi_eq, ip3_sub_left, ip3_sub_right, ip3_smul_left, ip3_smul_right,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hK_tr, ip3_comm T (z.K _ _),
      ip3_comm (C _ _) (z.K _ _), ip3_comm (C _ _) T, hC_tr]
    simp only [mul_sub, mul_left_comm (eta3 _ _) (2 : ℝ), mul_left_comm (eta3 _ _) (2 / μ),
      Finset.sum_sub_distrib, ← Finset.mul_sum, hK_tr, heta_sq, hC_tr]; ring
  have hCC : (∑ i, ∑ j, ip3 (C i j) (C i j)) =
      2 * (2 * (∑ i, ∑ j, ip3 (sd3 i (z.K i j)) (sd3 j T)) +
        2 * (∑ i, ∑ j, ∑ k, ip3 (sd3 i (z.K j k)) (sd3 i (z.K j k))) -
        2 * (∑ i, ∑ j, ∑ k, ip3 (sd3 j (z.K i k)) (sd3 i (z.K j k))) -
        (∑ i, ∑ j, ∑ k, ip3 (sd3 j (z.K i k)) (sd3 k (z.K i j))) -
        (∑ k, ip3 (sd3 k T) (sd3 k T))) := by
    dsimp only [C]; rw [ip3_tensorCurlSym_right (tensorCurlSym_symm z.K) hz.2.1]
    simp_rw [ip3_comm (tensorCurlSym (tensorCurlSym z.K) _ _) (z.K _ _),
      tensorCurlSym_tensorCurlSym hz.2.1, tensorTracePart_def, map_smul, hT, ip3_sub_right,
      ip3_add_right, ip3_smul_right, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have t1 : (∑ i, ∑ j, ip3 (z.K i j) (slap3 (z.K i j))) =
        -∑ i, ∑ j, ∑ k, ip3 (sd3 i (z.K j k)) (sd3 i (z.K j k)) := by
      simp_rw [ip3_slap3_eq_neg_sum, Finset.sum_neg_distrib]
      exact congrArg Neg.neg
        ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm)
    have hdiv_sym : ∀ F : Fin 3 → Fin 3 → 𝓢(Space3, ℝ), (∀ i j, F i j = F j i) →
        (∑ i, ∑ j, ip3 (F i j) (sd3 i (∑ k, sd3 k (F j k)))) =
        -∑ j, ip3 (∑ i, sd3 i (F i j)) (∑ k, sd3 k (F k j)) := fun F hFs ↦ by
      have h1 : ∀ i j, ip3 (F i j) (sd3 i (∑ k, sd3 k (F j k))) =
          -ip3 (sd3 i (F i j)) (∑ k, sd3 k (F k j)) := fun i j ↦ by
        rw [ip3_sd3_right]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [hFs j k]
      simp_rw [h1, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ (ip3_sum_left _ _ _).symm)
    have t2 : (∑ i, ∑ j, ip3 (z.K i j) (sd3 i (∑ k, sd3 k (z.K j k)) +
        sd3 j (∑ k, sd3 k (z.K i k)))) =
        -2 * ∑ j, ip3 (∑ i, sd3 i (z.K i j)) (∑ k, sd3 k (z.K k j)) := by
      have sb : (∑ i, ∑ j, ip3 (z.K i j) (sd3 j (∑ k, sd3 k (z.K i k)))) =
          ∑ i, ∑ j, ip3 (z.K i j) (sd3 i (∑ k, sd3 k (z.K j k))) := Finset.sum_comm.trans
        (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hz.2.1 i j])
      simp_rw [ip3_add_right, Finset.sum_add_distrib, sb, hdiv_sym z.K hz.2.1]; ring
    have t3 : (∑ i, ∑ j, eta3 i j * ip3 (z.K i j) (slap3 T)) = -∑ k, ip3 (sd3 k T) (sd3 k T) := by
      simp_rw [sum_eta3_mul_left, ← ip3_sum_left, ← symTensorTrace3_def, hT, ip3_slap3_eq_neg_sum]
    have t4 : (∑ i, ∑ j, eta3 i j * ip3 (z.K i j) (∑ k, ∑ l, sd3 k (sd3 l (z.K k l)))) =
        -∑ i, ∑ j, ip3 (sd3 i (z.K i j)) (sd3 j T) := by
      simp_rw [sum_eta3_mul_left, ← ip3_sum_left, ← symTensorTrace3_def, hT, ip3_sum_right]
      have h1 : ∀ k l, ip3 T (sd3 k (sd3 l (z.K k l))) = -ip3 (sd3 l (z.K l k)) (sd3 k T) :=
        fun k l ↦ by rw [ip3_sd3_right, ip3_comm, hz.2.1 k l]
      simp_rw [h1, Finset.sum_neg_distrib]; exact congrArg Neg.neg Finset.sum_comm
    have t5 : (∑ i, ∑ j, ip3 (z.K i j) (sd3 i (sd3 j T))) =
        -∑ i, ∑ j, ip3 (sd3 i (z.K i j)) (sd3 j T) := by
      simp_rw [ip3_sd3_right, Finset.sum_neg_distrib]
    have s23 : (∑ i, ∑ j, ∑ k, ip3 (sd3 j (z.K i k)) (sd3 i (z.K j k))) =
        ∑ j, ip3 (∑ i, sd3 i (z.K i j)) (∑ k, sd3 k (z.K k j)) := by
      have hswap : ∀ i j k, ip3 (sd3 j (z.K i k)) (sd3 i (z.K j k)) =
          ip3 (sd3 i (z.K i k)) (sd3 j (z.K k j)) := fun i j k ↦ by
        rw [ip3_sd3_sd3_swap, hz.2.1 j k]
      simp_rw [hswap]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [hz.2.1 k _, ← ip3_sum_right, ← ip3_sum_left]
    have s24 : (∑ i, ∑ j, ∑ k, ip3 (sd3 j (z.K i k)) (sd3 k (z.K i j))) =
        ∑ j, ip3 (∑ i, sd3 i (z.K i j)) (∑ k, sd3 k (z.K k j)) := by
      have hs : (∑ i, ∑ j, ∑ k, ip3 (sd3 j (z.K i k)) (sd3 k (z.K i j))) =
          ∑ i, ∑ j, ∑ k, ip3 (sd3 k (z.K k i)) (sd3 j (z.K j i)) := Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [ip3_sd3_sd3_swap, hz.2.1 i k, hz.2.1 i j]
      rw [hs]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; simp_rw [← ip3_sum_right, ← ip3_sum_left]
    rw [t1, t2, t3, t4, t5, s23, s24]; ring
  have hdiv0 : (∑ i, ∑ j, ip3 (z.h0 j) (sd3 i (z.pi i j))) = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← ip3_sum_right, h7 j, ip3_zero_right]
  rw [canonicalHam_def, canonicalHamHealed_def, h6, ip3_zero_right, ip3_zero_right, hdiv0,
    hK_pi, hpi_pi, htr_pi, ip3_smul_left, ip3_smul_right, hCC, hT]
  field_simp [hμ]; ring

end CanonicalHamiltonianAndHealing

end

end Papers.arxiv_2301_00787

end
