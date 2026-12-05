module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa Ibrahim, Bruno Salvy, "Positivity
   certificates for linear recurrences", arXiv:2306.05930, https://arxiv.org/abs/2306.05930.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05930.Birkhoff
public import Papers.arxiv_2306_05930.Defs

import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Archimedean
import PaperLib.LinearAlgebra.Matrix.PerronReducible

/-!
# Spectral Reduction and Friedland's Rational Change of Basis

Formalizes the simple-eigenvalue block-diagonalization and Friedland's Lemma (`lemma:Friedland`,
`main.tex:451-468`) together with its positive-power corollary (`main.tex:458-459`) from
Alaa Ibrahim and Bruno Salvy, *"Positivity certificates for linear recurrences"*
(`arXiv:2306.05930`).

## Main results

- `Papers.arxiv_2306_05930.exists_dual_eigenvectors_of_simple_eigenvalue`
- `Papers.arxiv_2306_05930.exists_blockDiag_of_simple_eigenvalue`
- `Papers.arxiv_2306_05930.friedland_rational_change_of_basis` (`lemma:Friedland`)
- `Papers.arxiv_2306_05930.exists_rational_conjugate_pow_pos`
-/

public section

namespace Papers.arxiv_2306_05930

open scoped BigOperators
open Filter Matrix Polynomial Topology

/-! ### 1. Dual Eigenvectors and Block Decomposition for Simple Eigenvalues -/

/-- If `lam` is a simple root of `A.charpoly` over a field `𝕜`, then `A` admits right and left
eigenvectors `u, w` for `lam` normalized so that `w ⬝ᵥ u = 1`. -/
theorem exists_dual_eigenvectors_of_simple_eigenvalue {𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) 𝕜) (lam : 𝕜) (hmult : A.charpoly.rootMultiplicity lam = 1) :
    ∃ u w : Fin d → 𝕜, A *ᵥ u = lam • u ∧ Aᵀ *ᵥ w = lam • w ∧ w ⬝ᵥ u = 1 := by
  have hroot : A.charpoly.IsRoot lam :=
    (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic A).ne_zero).mp (by omega)
  have hhasR : Module.End.HasEigenvalue A.toLin' lam :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLin' lam).mpr (by
      rwa [Matrix.charpoly_toLin'])
  obtain ⟨u, hu_mem, hu_ne⟩ := hhasR.exists_hasEigenvector
  have hAu : A *ᵥ u = lam • u := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hu_mem
  have hhasL : Module.End.HasEigenvalue Aᵀ.toLin' lam :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly Aᵀ.toLin' lam).mpr (by
      rwa [Matrix.charpoly_toLin', Matrix.charpoly_transpose])
  obtain ⟨w₀, hw_mem, hw_ne⟩ := hhasL.exists_hasEigenvector
  have hAw : Aᵀ *ᵥ w₀ = lam • w₀ := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hw_mem
  -- Prove `w₀ ⬝ᵥ u ≠ 0` by comparing `range (A - λI)` and `ker (w₀ ⬝ᵥ ·)`.
  have hdot_ne : w₀ ⬝ᵥ u ≠ 0 := by
    intro hdot0
    let φ : Module.End 𝕜 (Fin d → 𝕜) := A.toLin' - lam • LinearMap.id
    have hker_eq : LinearMap.ker φ = Module.End.eigenspace A.toLin' lam := by
      ext x
      simp [φ, sub_eq_zero]
    have hker_le : Module.finrank 𝕜 (LinearMap.ker φ) ≤ 1 := by
      rw [hker_eq]
      exact (LinearMap.finrank_eigenspace_le A.toLin' lam).trans (by
        rw [Matrix.charpoly_toLin', hmult])
    have hker_pos : 0 < Module.finrank 𝕜 (LinearMap.ker φ) := by
      have hu_ker : (⟨u, by rw [hker_eq]; exact hu_mem⟩ : LinearMap.ker φ) ≠ 0 := by
        intro h; exact hu_ne (congrArg Subtype.val h)
      exact Module.finrank_pos_iff.mpr ⟨⟨⟨u, by rw [hker_eq]; exact hu_mem⟩, 0, hu_ker⟩⟩
    have hker_one : Module.finrank 𝕜 (LinearMap.ker φ) = 1 := le_antisymm hker_le hker_pos
    have hrange_fin : Module.finrank 𝕜 (LinearMap.range φ) + 1 = d := by
      have h := LinearMap.finrank_range_add_finrank_ker φ
      rw [hker_one, Module.finrank_fin_fun] at h
      exact h
    let ψ : (Fin d → 𝕜) →ₗ[𝕜] 𝕜 :=
      { toFun := fun x ↦ w₀ ⬝ᵥ x
        map_add' := fun x y ↦ dotProduct_add w₀ x y
        map_smul' := fun c x ↦ by simp [dotProduct_smul] }
    have hψ_surj : LinearMap.range ψ = ⊤ := by
      rw [eq_top_iff]
      intro c _
      have hex : ∃ i₀ : Fin d, w₀ i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨Pi.single i₀ (c * (w₀ i₀)⁻¹), ?_⟩
      change w₀ ⬝ᵥ Pi.single i₀ (c * (w₀ i₀)⁻¹) = c
      rw [dotProduct_single]
      field_simp [hi₀]
    have hkerψ_fin : Module.finrank 𝕜 (LinearMap.ker ψ) + 1 = d := by
      have h := LinearMap.finrank_range_add_finrank_ker ψ
      rw [hψ_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    have hle_sub : LinearMap.range φ ≤ LinearMap.ker ψ := by
      rintro _ ⟨x, rfl⟩
      change w₀ ⬝ᵥ (A *ᵥ x - lam • x) = 0
      rw [dotProduct_sub, dotProduct_smul, dotProduct_mulVec,
        show w₀ ᵥ* A = Aᵀ *ᵥ w₀ from (Matrix.mulVec_transpose A w₀).symm, hAw, smul_dotProduct,
        smul_eq_mul, sub_self]
    have hrange_eq : LinearMap.range φ = LinearMap.ker ψ :=
      Submodule.eq_of_le_of_finrank_eq hle_sub (by omega)
    have hu_range : u ∈ LinearMap.range φ := by
      rw [hrange_eq]; exact hdot0
    obtain ⟨z, hz⟩ := hu_range
    -- Both `u` and `z` lie in `genEigenspace A.toLin' lam 2` and are linearly independent.
    have hgen_of : ∀ y : Fin d → 𝕜, φ (φ y) = 0 → y ∈ Module.End.genEigenspace A.toLin' lam 2 := by
      intro y hy
      rw [Module.End.mem_genEigenspace]
      refine ⟨2, le_rfl, ?_⟩
      change (φ * φ) y = 0
      exact hy
    have hu_gen : u ∈ Module.End.genEigenspace A.toLin' lam 2 := by
      apply hgen_of
      have hφu : φ u = 0 := by
        change A *ᵥ u - lam • u = 0
        rw [hAu, sub_self]
      rw [hφu, map_zero]
    have hz_gen : z ∈ Module.End.genEigenspace A.toLin' lam 2 := by
      apply hgen_of
      rw [hz]
      change A *ᵥ u - lam • u = 0
      rw [hAu, sub_self]
    let f2 : Fin 2 → Module.End.genEigenspace A.toLin' lam 2 :=
      ![⟨u, hu_gen⟩, ⟨z, hz_gen⟩]
    have hind : LinearIndependent 𝕜 f2 := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hval : g 0 • u + g 1 • z = 0 := by
        have h := congrArg Subtype.val hg
        simpa [f2, Fin.sum_univ_two] using h
      have hφu : φ u = 0 := by change A *ᵥ u - lam • u = 0; rw [hAu, sub_self]
      have hφ_app : g 1 • u = 0 := by
        have := congrArg φ hval
        simp only [map_add, map_smul, map_zero, hφu, smul_zero, zero_add, hz] at this
        exact this
      have hg1 : g 1 = 0 := (smul_eq_zero.mp hφ_app).resolve_right hu_ne
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hval
        exact (smul_eq_zero.mp hval).resolve_right hu_ne
      intro i
      fin_cases i <;> assumption
    have hle2 : 2 ≤ Module.finrank 𝕜 (Module.End.genEigenspace A.toLin' lam 2) := by
      simpa using hind.fintype_card_le_finrank
    have hge2 : Module.finrank 𝕜 (Module.End.genEigenspace A.toLin' lam 2) ≤ 1 :=
      (LinearMap.finrank_genEigenspace_le A.toLin' lam 2).trans (by
        rw [Matrix.charpoly_toLin', hmult])
    omega
  refine ⟨u, (w₀ ⬝ᵥ u)⁻¹ • w₀, hAu, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hAw, smul_comm]
  · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hdot_ne]

/-- Construct an invertible matrix `M` whose 0-th column is `u` and whose remaining `m` columns
form a basis of `ker (w ⬝ᵥ ·)` whenever `w ⬝ᵥ u = 1`. -/
private theorem exists_basis_matrix_of_dot_eq_one {𝕜 : Type*} [Field 𝕜] {m : ℕ}
    {u w : Fin (m + 1) → 𝕜} (hdot : w ⬝ᵥ u = 1) :
    ∃ M : GL (Fin (m + 1)) 𝕜,
      (M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) *ᵥ Pi.single 0 1 = u ∧
      (M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)ᵀ *ᵥ w = Pi.single 0 1 := by
  let ψ : (Fin (m + 1) → 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦ w ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add w x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hψ_surj : LinearMap.range ψ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact ⟨c • u, by change w ⬝ᵥ (c • u) = c; rw [dotProduct_smul, hdot, smul_eq_mul, mul_one]⟩
  have hker_fin : Module.finrank 𝕜 (LinearMap.ker ψ) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hψ_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  let bW : Module.Basis (Fin m) 𝕜 (LinearMap.ker ψ) := Module.finBasisOfFinrankEq 𝕜 _ hker_fin
  let cols : Fin (m + 1) → Fin (m + 1) → 𝕜 := Fin.cons u fun k ↦ (bW k).1
  have hcols_ind : LinearIndependent 𝕜 cols := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 = 0 := by
      have hψ0 := congrArg ψ hg
      rw [map_sum, map_zero, Fin.sum_univ_succ] at hψ0
      have htail : ∑ k : Fin m, ψ (g k.succ • cols k.succ) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_smul]
        have hk : ψ (cols k.succ) = 0 := (bW k).2
        rw [hk, smul_zero]
      rw [htail, add_zero, map_smul] at hψ0
      have hu1 : ψ (cols 0) = 1 := hdot
      rw [hu1, smul_eq_mul, mul_one] at hψ0
      exact hψ0
    have hsumW : ∑ k : Fin m, g k.succ • bW k = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      rw [Fin.sum_univ_succ, hg0, zero_smul, zero_add] at hg
      simpa [cols] using hg
    have hgk : ∀ k : Fin m, g k.succ = 0 :=
      Fintype.linearIndependent_iff.mp bW.linearIndependent (fun k ↦ g k.succ) hsumW
    intro i
    refine Fin.cases hg0 hgk i
  let b : Module.Basis (Fin (m + 1)) 𝕜 (Fin (m + 1) → 𝕜) :=
    basisOfLinearIndependentOfCardEqFinrank hcols_ind (by simp)
  let Mmat : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Matrix.of fun i j ↦ cols j i
  have hM_mulVec : ∀ j, Mmat *ᵥ Pi.single j 1 = cols j := by
    intro j
    ext i
    simp [Mmat, Matrix.mulVec_single]
  have hM_unit : IsUnit Mmat := by
    let MmatInv : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
      Matrix.of fun i j ↦ b.equivFun (Pi.single j 1) i
    have hmul_eval : ∀ x : Fin (m + 1) → 𝕜, Mmat *ᵥ (b.equivFun x) = x := by
      intro x
      have hx : x = ∑ j : Fin (m + 1), b.equivFun x j • b j := by
        have hsr := (b.sum_repr x).symm
        simpa only [Module.Basis.equivFun_apply] using hsr
      conv_rhs => rw [hx]
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Mmat, Matrix.of_apply, b, coe_basisOfLinearIndependentOfCardEqFinrank]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hLR : Mmat * MmatInv = 1 := by
      ext i j
      have h1 : (Mmat * MmatInv) *ᵥ Pi.single j 1 = Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec]
        have hcol : MmatInv *ᵥ Pi.single j 1 = b.equivFun (Pi.single j 1) := by
          ext k; simp [MmatInv, Matrix.mulVec_single]
        rw [hcol, hmul_eval]
      have hi := congrFun h1 i
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
    have hRL : MmatInv * Mmat = 1 := mul_eq_one_comm.mp hLR
    exact ⟨⟨Mmat, MmatInv, hLR, hRL⟩, rfl⟩
  refine ⟨hM_unit.unit, ?_, ?_⟩
  · simpa [cols] using hM_mulVec 0
  · change Mmatᵀ *ᵥ w = Pi.single 0 1
    ext j
    rw [Matrix.mulVec, dotProduct]
    have hdot_j : ∑ i : Fin (m + 1), Mmatᵀ j i * w i = w ⬝ᵥ cols j := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Mmat, mul_comm]
    rw [hdot_j]
    refine Fin.cases ?_ ?_ j
    · simp [cols, hdot]
    · intro k
      have hk : w ⬝ᵥ (bW k).1 = 0 := (bW k).2
      simp [cols, hk]

/-- Block-diagonal reduction `Q A Q⁻¹ = diag(λ, B')` for a matrix `A` with simple eigenvalue `λ`
(`main.tex:462`), preserving `A.charpoly = (X - C λ) * B'.charpoly`. -/
theorem exists_blockDiag_of_simple_eigenvalue {𝕜 : Type*} [Field 𝕜] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (lam : 𝕜)
    (hmult : A.charpoly.rootMultiplicity lam = 1) :
    ∃ (Q : GL (Fin (m + 1)) 𝕜) (u : Fin (m + 1) → 𝕜) (B' : Matrix (Fin m) (Fin m) 𝕜),
      u ≠ 0 ∧ A *ᵥ u = lam • u ∧
      ((Q⁻¹ : GL (Fin (m + 1)) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) *ᵥ Pi.single 0 1 = u ∧
      let M := (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) * A *
        ((Q⁻¹ : GL (Fin (m + 1)) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
      M 0 0 = lam ∧
      (∀ j : Fin m, M 0 j.succ = 0) ∧
      (∀ i : Fin m, M i.succ 0 = 0) ∧
      (∀ i j : Fin m, M i.succ j.succ = B' i j) ∧
      A.charpoly = (X - C lam) * B'.charpoly := by
  obtain ⟨u, w, hAu, hAw, hdot⟩ := exists_dual_eigenvectors_of_simple_eigenvalue A lam hmult
  obtain ⟨P, hPu, hPw⟩ := exists_basis_matrix_of_dot_eq_one hdot
  let Q : GL (Fin (m + 1)) 𝕜 := P⁻¹
  let Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := P
  let Qmat : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Q
  have hQP : Qmat * Pmat = 1 := Units.inv_mul P
  have hPQ : Pmat * Qmat = 1 := Units.mul_inv P
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Qmat * A * Pmat
  let B' : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j ↦ M i.succ j.succ
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, dotProduct_zero] at hdot; exact zero_ne_one hdot
  have hM_col0 : M *ᵥ Pi.single 0 1 = lam • Pi.single 0 1 := by
    calc M *ᵥ Pi.single 0 1 = Qmat *ᵥ (A *ᵥ (Pmat *ᵥ Pi.single 0 1)) := by
          dsimp only [M]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Qmat *ᵥ (A *ᵥ u) := by rw [hPu]
      _ = Qmat *ᵥ (lam • u) := by rw [hAu]
      _ = lam • (Qmat *ᵥ (Pmat *ᵥ Pi.single 0 1)) := by rw [Matrix.mulVec_smul, hPu]
      _ = lam • Pi.single 0 1 := by rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
  have hM_row0 : Mᵀ *ᵥ Pi.single 0 1 = lam • Pi.single 0 1 := by
    have hP_T : Pmatᵀ *ᵥ w = Pi.single 0 1 := hPw
    have hQT_PT : Pmatᵀ * Qmatᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
    have hPT_QT : Qmatᵀ * Pmatᵀ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
    have hQ_T : Qmatᵀ *ᵥ Pi.single 0 1 = w := by
      calc Qmatᵀ *ᵥ Pi.single 0 1 = Qmatᵀ *ᵥ (Pmatᵀ *ᵥ w) := by rw [hP_T]
        _ = (Qmatᵀ * Pmatᵀ) *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = w := by rw [hPT_QT, Matrix.one_mulVec]
    calc Mᵀ *ᵥ Pi.single 0 1 = Pmatᵀ *ᵥ (Aᵀ *ᵥ (Qmatᵀ *ᵥ Pi.single 0 1)) := by
          dsimp only [M]
          rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
      _ = Pmatᵀ *ᵥ (Aᵀ *ᵥ w) := by rw [hQ_T]
      _ = Pmatᵀ *ᵥ (lam • w) := by rw [hAw]
      _ = lam • (Pmatᵀ *ᵥ w) := Matrix.mulVec_smul _ _ _
      _ = lam • Pi.single 0 1 := by rw [hP_T]
  have hM00 : M 0 0 = lam := by
    have := congrFun hM_col0 0
    simpa [Matrix.mulVec_single] using this
  have hMi0 : ∀ i : Fin m, M i.succ 0 = 0 := by
    intro i
    have := congrFun hM_col0 i.succ
    simpa [Matrix.mulVec_single, Pi.single_apply] using this
  have hM0j : ∀ j : Fin m, M 0 j.succ = 0 := by
    intro j
    have := congrFun hM_row0 j.succ
    simpa [Matrix.mulVec_single, Pi.single_apply] using this
  have hchar : A.charpoly = (X - C lam) * B'.charpoly := by
    have hsim : M.charpoly = A.charpoly := by
      dsimp only [M]
      rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hPQ, mul_one]
    rw [← hsim]
    -- Reindex `M` to `fromBlocks (1×1 lam) 0 0 B'`.
    let e0 : Fin (m + 1) ≃ Unit ⊕ Fin m :=
      { toFun := Fin.cases (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ ↦ 0) Fin.succ
        left_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun s ↦ by cases s with | inl u => cases u; rfl | inr k => rfl }
    have hre : Matrix.reindex e0 e0 M =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ lam) 0 0 B' := by
      ext s t
      cases s with
      | inl a =>
        cases t with
        | inl b => simp [e0, hM00]
        | inr j => simp [e0, hM0j j]
      | inr i =>
        cases t with
        | inl b => simp [e0, hMi0 i]
        | inr j => simp [e0, B']
    rw [← Matrix.charpoly_reindex e0 M, hre, Matrix.charpoly_fromBlocks_zero₁₂]
    congr 1
    rw [Matrix.charpoly, Matrix.charmatrix]
    have hdet : (Matrix.scalar Unit X - (Matrix.of fun _ _ : Unit ↦ lam).map C).det =
        X - C lam := by
      rw [Matrix.det_unique]
      simp
    exact hdet
  refine ⟨Q, u, B', hu_ne, hAu, ?_, hM00, hM0j, hMi0, fun i j ↦ rfl, hchar⟩
  simpa [Q] using hPu

/-! ### 2. Friedland's Rational Change of Basis Lemma (`lemma:Friedland`, `main.tex:451-468`) -/

/-- **Lemma `lemma:Friedland` (`main.tex:451-457`)**: for any real matrix `A ∈ ℝ^{d × d}` with a
simple real eigenvalue `lam`, there exists an invertible rational matrix `T ∈ GL_d(ℚ)` such that
`T A T⁻¹` has strictly positive right and left eigenvectors `a, b` for `lam` (with `b ⬝ᵥ a = 1`). -/
theorem friedland_rational_change_of_basis {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (hmult : A.charpoly.rootMultiplicity lam = 1) :
    ∃ (T : GL (Fin d) ℚ) (a b : Fin d → ℝ),
      VecPos a ∧ VecPos b ∧ b ⬝ᵥ a = 1 ∧
      let Tℝ := castMat (T : Matrix (Fin d) (Fin d) ℚ)
      let Tinvℝ := castMat ((T⁻¹ : GL (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ)
      (Tℝ * A * Tinvℝ) *ᵥ a = lam • a ∧
      (Tℝ * A * Tinvℝ)ᵀ *ᵥ b = lam • b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨u, w, hAu, hAw, hdot⟩ := exists_dual_eigenvectors_of_simple_eigenvalue A lam hmult
  obtain ⟨M₁, hM₁u, hM₁w⟩ := exists_basis_matrix_of_dot_eq_one hdot
  let a₀ : Fin (m + 1) → ℝ := fun _ ↦ 1
  let b₀ : Fin (m + 1) → ℝ := fun _ ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  have hdot₀ : b₀ ⬝ᵥ a₀ = 1 := by
    simp only [dotProduct, a₀, b₀, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact mul_inv_cancel₀ hne
  obtain ⟨M₂, hM₂a, hM₂b⟩ := exists_basis_matrix_of_dot_eq_one hdot₀
  let T₀ : GL (Fin (m + 1)) ℝ := M₂ * M₁⁻¹
  let T₀mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := T₀
  have hT₀_det : T₀mat.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det T₀mat).mp T₀.isUnit)
  have hT₀u : T₀mat *ᵥ u = a₀ := by
    let M₁m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M₁
    let M₁inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (M₁⁻¹ : GL (Fin (m + 1)) ℝ)
    let M₂m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M₂
    have hinv : M₁inv *ᵥ u = Pi.single 0 1 := by
      calc M₁inv *ᵥ u = M₁inv *ᵥ (M₁m *ᵥ Pi.single 0 1) := by rw [hM₁u]
        _ = (M₁inv * M₁m) *ᵥ Pi.single 0 1 := by rw [Matrix.mulVec_mulVec]
        _ = Pi.single 0 1 := by rw [Units.inv_mul M₁, Matrix.one_mulVec]
    calc T₀mat *ᵥ u = (M₂m * M₁inv) *ᵥ u := rfl
      _ = M₂m *ᵥ (M₁inv *ᵥ u) := (Matrix.mulVec_mulVec u M₂m M₁inv).symm
      _ = M₂m *ᵥ Pi.single 0 1 := by rw [hinv]
      _ = a₀ := hM₂a
  have hT₀w : (T₀mat.det⁻¹ • T₀mat.adjugate)ᵀ *ᵥ w = b₀ := by
    have hinv_eq : T₀mat.det⁻¹ • T₀mat.adjugate = (T₀⁻¹ : GL (Fin (m + 1)) ℝ).val := by
      have hmul : T₀mat * (T₀mat.det⁻¹ • T₀mat.adjugate) = 1 := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hT₀_det, one_smul]
      calc T₀mat.det⁻¹ • T₀mat.adjugate
          = ((T₀⁻¹ : GL (Fin (m + 1)) ℝ).val * T₀mat) * (T₀mat.det⁻¹ • T₀mat.adjugate) := by
              rw [Units.inv_mul T₀, one_mul]
        _ = (T₀⁻¹ : GL (Fin (m + 1)) ℝ).val * (T₀mat * (T₀mat.det⁻¹ • T₀mat.adjugate)) := by
              rw [Matrix.mul_assoc]
        _ = (T₀⁻¹ : GL (Fin (m + 1)) ℝ).val := by rw [hmul, mul_one]
    rw [hinv_eq]
    let M₁m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M₁
    let M₂m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M₂
    let M₂inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (M₂⁻¹ : GL (Fin (m + 1)) ℝ)
    have hT₀inv : (T₀⁻¹ : GL (Fin (m + 1)) ℝ).val = M₁m * M₂inv := by simp [T₀, M₁m, M₂inv]
    rw [hT₀inv, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hM₁w]
    have hmulT : M₂invᵀ * M₂mᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv M₂, Matrix.transpose_one]
    calc M₂invᵀ *ᵥ Pi.single 0 1 = M₂invᵀ *ᵥ (M₂mᵀ *ᵥ b₀) := by rw [hM₂b]
      _ = (M₂invᵀ * M₂mᵀ) *ᵥ b₀ := Matrix.mulVec_mulVec b₀ M₂invᵀ M₂mᵀ
      _ = b₀ := by rw [hmulT, Matrix.one_mulVec]
  -- Define the open neighborhood of `T₀` where `det ≠ 0`, `M *ᵥ u > 0`, and `(M⁻¹)ᵀ *ᵥ w > 0`.
  let invFormula : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun M ↦ M.det⁻¹ • M.adjugate
  let U : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
    {M | M.det ≠ 0 ∧ VecPos (M *ᵥ u) ∧ VecPos ((invFormula M)ᵀ *ᵥ w)}
  have hT₀_mem : T₀mat ∈ U := by
    refine ⟨hT₀_det, ?_, ?_⟩
    · rw [hT₀u]; exact vecPos_iff.mpr fun _ ↦ zero_lt_one
    · rw [hT₀w]; exact vecPos_iff.mpr fun _ ↦ by positivity
  have hU_open : IsOpen U := by
    have h1 : IsOpen {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | M.det ≠ 0} :=
      isOpen_ne.preimage continuous_id.matrix_det
    have h2 : IsOpen {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | VecPos (M *ᵥ u)} :=
      isOpen_vecPos.preimage (Continuous.matrix_mulVec continuous_id continuous_const)
    have hcont_inv : ContinuousOn (fun M ↦ (invFormula M)ᵀ *ᵥ w)
        {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | M.det ≠ 0} := by
      have hdet_inv : ContinuousOn (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M.det⁻¹)
          {M | M.det ≠ 0} :=
        (continuous_id.matrix_det.continuousOn).inv₀ fun _ hM ↦ hM
      have hadj : ContinuousOn (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M.adjugate)
          {M | M.det ≠ 0} :=
        continuous_id.matrix_adjugate.continuousOn
      have hinv_c : ContinuousOn invFormula {M | M.det ≠ 0} := hdet_inv.smul hadj
      have htr_c : ContinuousOn (fun M ↦ (invFormula M)ᵀ) {M | M.det ≠ 0} :=
        (continuous_id.matrix_transpose).comp_continuousOn hinv_c
      exact (Continuous.matrix_mulVec continuous_id continuous_const).comp_continuousOn htr_c
    have h3 : IsOpen ({M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | M.det ≠ 0} ∩
        (fun M ↦ (invFormula M)ᵀ *ᵥ w) ⁻¹' {v | VecPos v}) :=
      hcont_inv.isOpen_inter_preimage h1 isOpen_vecPos
    have hEq : U = ({M | M.det ≠ 0} ∩ (fun M ↦ (invFormula M)ᵀ *ᵥ w) ⁻¹' {v | VecPos v}) ∩
        {M | VecPos (M *ᵥ u)} := by
      ext M; simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hEq]
    exact h3.inter h2
  -- Density of rational matrices in real matrices.
  have hdense : DenseRange (castMat (ι := Fin (m + 1)) (κ := Fin (m + 1))) := by
    intro M
    rw [mem_closure_iff_nhds]
    intro t ht
    let t' : Set (Fin (m + 1) → Fin (m + 1) → ℝ) := t
    have ht' : t' ∈ 𝓝 (fun i j ↦ M i j) := ht
    rw [nhds_pi] at ht'
    obtain ⟨I₁, _, s₁, hs₁, hsub₁⟩ := Filter.mem_pi.mp ht'
    have hex_row : ∀ i : Fin (m + 1), ∃ q : Fin (m + 1) → ℚ,
        (fun j ↦ (q j : ℝ)) ∈ s₁ i := by
      intro i
      have hi : s₁ i ∈ 𝓝 (fun j ↦ M i j) := hs₁ i
      rw [nhds_pi] at hi
      obtain ⟨I₂, _, s₂, hs₂, hsub₂⟩ := Filter.mem_pi.mp hi
      have hex_entry : ∀ j : Fin (m + 1), ∃ q : ℚ, (q : ℝ) ∈ s₂ j := fun j ↦ by
        obtain ⟨_, hq, q, rfl⟩ :=
          (mem_closure_iff_nhds.mp (Rat.denseRange_cast (M i j))) (s₂ j) (hs₂ j)
        exact ⟨q, hq⟩
      choose q hq using hex_entry
      exact ⟨q, hsub₂ fun j _ ↦ hq j⟩
    choose Q hQ using hex_row
    refine ⟨castMat (Matrix.of Q), ?_, ⟨Matrix.of Q, rfl⟩⟩
    exact hsub₁ fun i _ ↦ by
      have : (castMat (Matrix.of Q) i) = fun j ↦ (Q i j : ℝ) := by
        ext j; simp [castMat_apply]
      rw [this]
      exact hQ i
  obtain ⟨Tq, hTq_mem⟩ := hdense.exists_mem_open hU_open ⟨T₀mat, hT₀_mem⟩
  obtain ⟨hTq_detR, hTqu_pos, hTqw_pos⟩ := hTq_mem
  have hTq_detQ : Tq.det ≠ 0 := by
    intro h0
    have h1 : (castMat Tq).det = (Tq.det : ℝ) := castMat_det Tq
    rw [h1, h0, Rat.cast_zero] at hTq_detR
    exact hTq_detR rfl
  let T : GL (Fin (m + 1)) ℚ := ((Matrix.isUnit_iff_isUnit_det Tq).mpr
    (isUnit_iff_ne_zero.mpr hTq_detQ)).unit
  let Tℝ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    castMat (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
  let Tinvℝ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    castMat ((T⁻¹ : GL (Fin (m + 1)) ℚ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
  have hTℝ_eq : Tℝ = castMat Tq := rfl
  have hLT : Tinvℝ * Tℝ = 1 := by
    rw [← castMat_mul, Units.inv_mul T, castMat_one]
  have hRT : Tℝ * Tinvℝ = 1 := by
    rw [← castMat_mul, Units.mul_inv T, castMat_one]
  have hTinv_eq : Tinvℝ = invFormula Tℝ := by
    have hmul : Tℝ * invFormula Tℝ = 1 := by
      dsimp only [invFormula]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hTℝ_eq, inv_mul_cancel₀ hTq_detR,
        one_smul]
    calc Tinvℝ = Tinvℝ * (Tℝ * invFormula Tℝ) := by rw [hmul, mul_one]
      _ = (Tinvℝ * Tℝ) * invFormula Tℝ := by rw [Matrix.mul_assoc]
      _ = invFormula Tℝ := by rw [hLT, one_mul]
  refine ⟨T, Tℝ *ᵥ u, Tinvℝᵀ *ᵥ w, hTqu_pos, ?_, ?_, ?_, ?_⟩
  · rw [hTinv_eq]; exact hTqw_pos
  · calc (Tinvℝᵀ *ᵥ w) ⬝ᵥ (Tℝ *ᵥ u)
        = (w ᵥ* Tinvℝ) ⬝ᵥ (Tℝ *ᵥ u) := by rw [Matrix.mulVec_transpose]
      _ = w ⬝ᵥ (Tinvℝ *ᵥ (Tℝ *ᵥ u)) := (Matrix.dotProduct_mulVec w Tinvℝ (Tℝ *ᵥ u)).symm
      _ = w ⬝ᵥ ((Tinvℝ * Tℝ) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = w ⬝ᵥ u := by rw [hLT, Matrix.one_mulVec]
      _ = 1 := hdot
  · calc (Tℝ * A * Tinvℝ) *ᵥ (Tℝ *ᵥ u)
        = (Tℝ * A * (Tinvℝ * Tℝ)) *ᵥ u := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Tℝ *ᵥ (A *ᵥ u) := by rw [hLT, mul_one, ← Matrix.mulVec_mulVec]
      _ = lam • (Tℝ *ᵥ u) := by rw [hAu, Matrix.mulVec_smul]
  · have htr : (Tℝ * A * Tinvℝ)ᵀ = Tinvℝᵀ * Aᵀ * Tℝᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hRT_tr : Tℝᵀ * Tinvℝᵀ = 1 := by rw [← Matrix.transpose_mul, hLT, Matrix.transpose_one]
    calc (Tℝ * A * Tinvℝ)ᵀ *ᵥ (Tinvℝᵀ *ᵥ w)
        = (Tinvℝᵀ * Aᵀ * (Tℝᵀ * Tinvℝᵀ)) *ᵥ w := by
            rw [htr, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Tinvℝᵀ *ᵥ (Aᵀ *ᵥ w) := by rw [hRT_tr, mul_one, ← Matrix.mulVec_mulVec]
      _ = lam • (Tinvℝᵀ *ᵥ w) := by rw [hAw, Matrix.mulVec_smul]

/-- Every complex spectrum element of a matrix is a root of its characteristic polynomial. -/
theorem isRoot_charpoly_of_mem_spectrum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) : M.charpoly.IsRoot μ := by
  have h1 : μ ∈ spectrum ℂ M.toLin' := by
    let e : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin d → ℂ) := Matrix.toLinAlgEquiv'
    have hEq : spectrum ℂ (e M) = spectrum ℂ M := AlgEquiv.spectrum_eq e M
    change μ ∈ spectrum ℂ (e M)
    rwa [hEq]
  have h2 := (Module.End.mem_spectrum_iff_isRoot_charpoly M.toLin' μ).mp h1
  rwa [Matrix.charpoly_toLin'] at h2

/-- Real root multiplicity is preserved under embedding `ℝ[X] → ℂ[X]`. -/
theorem rootMultiplicity_map_ofReal (p : ℝ[X]) (a : ℝ) :
    (p.map Complex.ofRealHom).rootMultiplicity (a : ℂ) = p.rootMultiplicity a :=
  (Polynomial.eq_rootMultiplicity_map (f := Complex.ofRealHom) Complex.ofReal_injective a).symm

/-- Corollary of `lemma:Friedland` (`main.tex:458-459`): if `A` has a unique simple dominant
eigenvalue `lam > 0`, then there exist `T ∈ GL_d(ℚ)` and positive vectors `a, b` with
`b ⬝ᵥ a = 1` such that `lam⁻ᵐ (T Aᵐ T⁻¹) → a bᵀ`, and in particular `T Aᵐ T⁻¹ > 0` for some
`m > 0`. -/
theorem exists_rational_conjugate_pow_pos {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (hdom : HasUniqueSimpleDominantEigenvalue A lam) (hlam : 0 < lam) :
    ∃ (T : GL (Fin d) ℚ) (m : ℕ), 0 < m ∧
      MatPos (castMat (T : Matrix (Fin d) (Fin d) ℚ) * A ^ m *
        castMat ((T⁻¹ : GL (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ)) := by
  have hmultR : A.charpoly.rootMultiplicity lam = 1 := by
    have hmap : (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom :=
      Matrix.charpoly_map A Complex.ofRealHom
    have h1 := hdom.rootMultiplicity
    rw [hmap, rootMultiplicity_map_ofReal] at h1
    exact h1
  obtain ⟨T, a, b, ha, hb, hba, hBa, hBb⟩ := friedland_rational_change_of_basis A lam hmultR
  let Tℝ := castMat (T : Matrix (Fin d) (Fin d) ℚ)
  let Tinvℝ := castMat ((T⁻¹ : GL (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ)
  have hLT : Tinvℝ * Tℝ = 1 := by rw [← castMat_mul, Units.inv_mul T, castMat_one]
  have hRT : Tℝ * Tinvℝ = 1 := by rw [← castMat_mul, Units.mul_inv T, castMat_one]
  let B : Matrix (Fin d) (Fin d) ℝ := Tℝ * A * Tinvℝ
  let P : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec a b
  let Bperp : Matrix (Fin d) (Fin d) ℝ := B - lam • P
  have hP_mulVec : ∀ x : Fin d → ℝ, P *ᵥ x = (b ⬝ᵥ x) • a := fun x ↦ by
    ext i
    simp [P, Matrix.mulVec, dotProduct, Matrix.vecMulVec, Finset.mul_sum, mul_left_comm, mul_comm]
  have hPP : P * P = P := by
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.vecMulVec_apply]
    calc ∑ k : Fin d, a i * b k * (a k * b j)
        = a i * (∑ k : Fin d, b k * a k) * b j := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = a i * b j := by rw [show ∑ k : Fin d, b k * a k = b ⬝ᵥ a from rfl, hba, mul_one]
  have hBP : B * P = lam • P := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, P, Matrix.vecMulVec_apply, smul_eq_mul]
    have hi := congrFun hBa i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc ∑ k : Fin d, B i k * (a k * b j)
        = (∑ k : Fin d, B i k * a k) * b j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = lam * (a i * b j) := by rw [hi]; ring
  have hPB : P * B = lam • P := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, P, Matrix.vecMulVec_apply, smul_eq_mul]
    have hj := congrFun hBb j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] at hj
    calc ∑ k : Fin d, a i * b k * B k j
        = a i * ∑ k : Fin d, B k j * b k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = lam * (a i * b j) := by rw [hj]; ring
  have hBperp_P : Bperp * P = 0 := by
    simp [Bperp, sub_mul, hBP, hPP]
  have hP_Bperp : P * Bperp = 0 := by
    simp [Bperp, mul_sub, hPB, hPP]
  have hB_pow : ∀ m : ℕ, 1 ≤ m → B ^ m = lam ^ m • P + Bperp ^ m := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
    induction k with
    | zero =>
      simp only [pow_one, Bperp]
      abel
    | succ k ih =>
      have h1 : B ^ (k + 1) = lam ^ (k + 1) • P + Bperp ^ (k + 1) := ih (Nat.succ_pos k)
      calc B ^ (k + 1 + 1) = B ^ (k + 1) * B := pow_succ B (k + 1)
        _ = (lam ^ (k + 1) • P + Bperp ^ (k + 1)) * (lam • P + Bperp) := by
            rw [h1]; congr 1; simp [Bperp]
        _ = lam ^ (k + 1) • (lam • (P * P)) + lam ^ (k + 1) • (P * Bperp) +
            lam • (Bperp ^ (k + 1) * P) + Bperp ^ (k + 1) * Bperp := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
            rw [smul_comm lam (lam ^ (k + 1)) (P * P)]
            abel
        _ = lam ^ (k + 1 + 1) • P + Bperp ^ (k + 1 + 1) := by
            have hBpP : Bperp ^ (k + 1) * P = 0 := by
              rw [pow_succ, Matrix.mul_assoc, hBperp_P, mul_zero]
            rw [hPP, hP_Bperp, hBpP, smul_zero, smul_zero, add_zero, add_zero, smul_smul,
              ← pow_succ, ← pow_succ]
  -- Bound the Perron root (spectral radius) of `Bperp` strictly below `lam`.
  have hperron_lt : Matrix.perronRoot Bperp < lam := by
    have hB_char : (B.map Complex.ofReal).charpoly = (A.map Complex.ofReal).charpoly := by
      have hsim : B.charpoly = A.charpoly := by
        dsimp only [B]
        rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hLT, mul_one]
      have hBmap : (B.map Complex.ofReal).charpoly = B.charpoly.map Complex.ofRealHom :=
        Matrix.charpoly_map B Complex.ofRealHom
      have hAmap : (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom :=
        Matrix.charpoly_map A Complex.ofRealHom
      rw [hBmap, hsim, hAmap]
    -- Every `μ ∈ spectrum ℂ (Bperp.map Complex.ofReal)` satisfies `‖μ‖ < lam`.
    have hspec_lt : ∀ μ ∈ spectrum ℂ (Bperp.map Complex.ofReal), ‖μ‖ < lam := by
      intro μ hμ
      by_cases hμ0 : μ = 0
      · rwa [hμ0, norm_zero]
      · have hroot := isRoot_charpoly_of_mem_spectrum (Bperp.map Complex.ofReal) hμ
        have heig : Module.End.HasEigenvalue (Bperp.map Complex.ofReal).toLin' μ :=
          (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr (by rwa [Matrix.charpoly_toLin'])
        obtain ⟨z, hz_mem, hz_ne⟩ := heig.exists_hasEigenvector
        have hBz : (Bperp.map Complex.ofReal) *ᵥ z = μ • z := by
          simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hz_mem
        -- Show `(b.map ofReal) ⬝ᵥ z = 0`.
        have hbz : (fun i ↦ (b i : ℂ)) ⬝ᵥ z = 0 := by
          have hP_z : (P.map Complex.ofReal) *ᵥ z =
              ((fun i ↦ (b i : ℂ)) ⬝ᵥ z) • (fun i ↦ (a i : ℂ)) := by
            ext i
            simp [P, Matrix.mulVec, dotProduct, Matrix.vecMulVec, Finset.mul_sum,
              mul_left_comm, mul_comm]
          have hzero : (P.map Complex.ofReal) *ᵥ ((Bperp.map Complex.ofReal) *ᵥ z) = 0 := by
            rw [Matrix.mulVec_mulVec]
            have hPB0 : P.map Complex.ofReal * Bperp.map Complex.ofReal = 0 := by
              ext i j
              have hij := congrFun (congrFun hP_Bperp i) j
              simpa [Matrix.mul_apply] using congrArg Complex.ofReal hij
            rw [hPB0, Matrix.zero_mulVec]
          rw [hBz, Matrix.mulVec_smul, hP_z, smul_smul] at hzero
          have haC_ne : (fun i : Fin d ↦ (a i : ℂ)) ≠ 0 := by
            intro h
            have h0 := congrFun h 0
            exact ne_of_gt (ha.apply 0) (Complex.ofReal_eq_zero.mp h0)
          have hmul0 := (smul_eq_zero.mp hzero).resolve_right haC_ne
          exact (mul_eq_zero.mp hmul0).resolve_left hμ0
        -- Hence `B_ℂ *ᵥ z = μ • z`.
        have hBCz : (B.map Complex.ofReal) *ᵥ z = μ • z := by
          have hP_z0 : (P.map Complex.ofReal) *ᵥ z = 0 := by
            ext i
            have hmul : ∑ j : Fin d, (a i : ℂ) * (b j : ℂ) * z j =
                (a i : ℂ) * ((fun j ↦ (b j : ℂ)) ⬝ᵥ z) := by
              rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            change ∑ j : Fin d, (a i * b j : ℝ) * z j = 0
            simp only [Complex.ofReal_mul]
            rw [hmul, hbz, mul_zero]
          have hsub : (Bperp.map Complex.ofReal) *ᵥ z =
              (B.map Complex.ofReal) *ᵥ z - (lam : ℂ) • ((P.map Complex.ofReal) *ᵥ z) := by
            ext i
            simp [Bperp, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
              Finset.mul_sum, mul_assoc]
          rw [hP_z0, smul_zero, sub_zero] at hsub
          rwa [← hsub]
        have hrootA : (A.map Complex.ofReal).charpoly.IsRoot μ := by
          rw [← hB_char, ← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
          exact Module.End.hasEigenvalue_of_hasEigenvector
            ⟨by simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hBCz, hz_ne⟩
        have hμ_ne_lam : μ ≠ (lam : ℂ) := by
          intro hEq
          subst hEq
          -- `a` and `z` are eigenvectors of `B_ℂ` for `lam`, contradicting `rootMultiplicity = 1`.
          let aC : Fin d → ℂ := fun i ↦ (a i : ℂ)
          have hBa' : B *ᵥ a = lam • a := hBa
          have haC_eig : (B.map Complex.ofReal) *ᵥ aC = (lam : ℂ) • aC := by
            ext i
            have hi := congrFun hBa' i
            simpa [aC, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal hi
          have haC_ne : aC ≠ 0 := by
            intro h; exact ne_of_gt (ha.apply 0) (Complex.ofReal_eq_zero.mp (congrFun h 0))
          have hind : LinearIndependent ℂ ![
              (⟨aC, by simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using haC_eig⟩ :
                Module.End.eigenspace (B.map Complex.ofReal).toLin' (lam : ℂ)),
              ⟨z, by simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hBCz⟩] := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have hval : g 0 • aC + g 1 • z = 0 := by
              simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
            have hdot1 : (fun i ↦ (b i : ℂ)) ⬝ᵥ aC = 1 := by
              simpa [dotProduct, aC] using congrArg Complex.ofReal hba
            have hg0 : g 0 = 0 := by
              have h := congrArg ((fun i ↦ (b i : ℂ)) ⬝ᵥ ·) hval
              rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_zero, hdot1, hbz,
                smul_eq_mul, mul_one, smul_zero, add_zero] at h
              exact h
            have hg1 : g 1 = 0 := by
              rw [hg0, zero_smul, zero_add] at hval
              exact (smul_eq_zero.mp hval).resolve_right hz_ne
            intro i; fin_cases i <;> assumption
          have h2le : 2 ≤ Module.finrank ℂ
              (Module.End.eigenspace (B.map Complex.ofReal).toLin' (lam : ℂ)) := by
            simpa using hind.fintype_card_le_finrank
          have hle1 : Module.finrank ℂ
              (Module.End.eigenspace (B.map Complex.ofReal).toLin' (lam : ℂ)) ≤ 1 :=
            (LinearMap.finrank_eigenspace_le _ _).trans (by
              rw [Matrix.charpoly_toLin', hB_char, hdom.rootMultiplicity])
          omega
        have hlt := hdom.norm_lt hrootA hμ_ne_lam
        rwa [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlam)] at hlt
    -- Convert pointwise bound on the finite spectrum into `perronRoot Bperp < lam`.
    let roots := (Bperp.map Complex.ofReal).charpoly.roots
    let ρ₀ : ℝ := if h : roots.toFinset.Nonempty then
      roots.toFinset.sup' h (fun μ ↦ ‖μ‖) else 0
    have hρ₀_nn : 0 ≤ ρ₀ := by
      dsimp only [ρ₀]
      split_ifs with h
      · obtain ⟨μ, hμ⟩ := h
        exact (norm_nonneg μ).trans (Finset.le_sup' (fun μ ↦ ‖μ‖) hμ)
      · exact le_rfl
    have hρ₀_lt : ρ₀ < lam := by
      dsimp only [ρ₀]
      split_ifs with h
      · rw [Finset.sup'_lt_iff]
        intro μ hμ
        have hroot : (Bperp.map Complex.ofReal).charpoly.IsRoot μ :=
          (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
            (Multiset.mem_toFinset.mp hμ)
        have hmem_spec : μ ∈ spectrum ℂ (Bperp.map Complex.ofReal) := by
          have h1 : μ ∈ spectrum ℂ (Bperp.map Complex.ofReal).toLin' :=
            (Module.End.mem_spectrum_iff_isRoot_charpoly _ μ).mpr (by
              rwa [Matrix.charpoly_toLin'])
          let e : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin d → ℂ) := Matrix.toLinAlgEquiv'
          have hEq : spectrum ℂ (e (Bperp.map Complex.ofReal)) =
              spectrum ℂ (Bperp.map Complex.ofReal) := AlgEquiv.spectrum_eq e _
          rwa [← hEq]
        exact hspec_lt μ hmem_spec
      · exact hlam
    have hsr_le : spectralRadius ℂ (Bperp.map Complex.ofReal) ≤ ENNReal.ofReal ρ₀ := by
      rw [spectralRadius]
      refine iSup₂_le fun μ hμ ↦ ?_
      rw [quasispectrum_eq_spectrum_union_zero] at hμ
      rcases hμ with hμ_spec | hμ0
      · have hroot := isRoot_charpoly_of_mem_spectrum (Bperp.map Complex.ofReal) hμ_spec
        have hmem : μ ∈ roots.toFinset :=
          Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot)
        have hne : roots.toFinset.Nonempty := ⟨μ, hmem⟩
        have hle : ‖μ‖ ≤ ρ₀ := by
          simp only [ρ₀, hne, ↓reduceDIte]
          exact Finset.le_sup' (fun z ↦ ‖z‖) hmem
        have hcoe : (‖μ‖₊ : ENNReal) = ENNReal.ofReal ‖μ‖ := by
          rw [ENNReal.ofReal]
          exact congrArg ENNReal.ofNNReal Real.toNNReal_coe.symm
        rw [hcoe]
        exact ENNReal.ofReal_le_ofReal hle
      · rw [Set.mem_singleton_iff.mp hμ0, nnNorm_zero, ENNReal.coe_zero]
        exact bot_le
    have hpr_le : Matrix.perronRoot Bperp ≤ ρ₀ := by
      rw [← ENNReal.ofReal_le_ofReal_iff hρ₀_nn,
        Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
      exact hsr_le
    exact lt_of_le_of_lt hpr_le hρ₀_lt
  obtain ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, hdecay⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt hperron_lt
  -- Choose `m > 0` large enough that `C * (ρ / lam)^m < min_{i,j} (a i * b j)`.
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin d × Fin d ↦ a p.1 * b p.2
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    rintro ⟨i, j⟩ _
    exact mul_pos (ha.apply i) (hb.apply j)
  have hratio_tend : Tendsto (fun m : ℕ ↦ C * (ρ / lam) ^ m) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (le_of_lt hρ_pos) (le_of_lt hlam))
      ((div_lt_one hlam).mpr hρ_lt)
    simpa using h1.const_mul C
  have hev := hratio_tend.eventually (gt_mem_nhds hδ_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  let m := M₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos M₀
  refine ⟨T, m, hm_pos, matPos_iff.mpr fun i j ↦ ?_⟩
  have hconj_pow : Tℝ * A ^ m * Tinvℝ = B ^ m := by
    clear hB_pow hM₀
    induction m with
    | zero => simp [hRT]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc Tℝ * (A ^ k * A) * Tinvℝ
          = Tℝ * A ^ k * (Tinvℝ * Tℝ) * A * Tinvℝ := by rw [hLT, mul_one]; simp [Matrix.mul_assoc]
        _ = (Tℝ * A ^ k * Tinvℝ) * (Tℝ * A * Tinvℝ) := by simp [Matrix.mul_assoc]
  rw [hconj_pow, hB_pow m hm_pos, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hδ_le : δ ≤ a i * b j :=
    Finset.inf'_le (f := fun p : Fin d × Fin d ↦ a p.1 * b p.2) (Finset.mem_univ (i, j))
  have hlt_ij : C * (ρ / lam) ^ m < a i * b j := lt_of_lt_of_le (hM₀ m (Nat.le_succ M₀)) hδ_le
  have hlamp : 0 < lam ^ m := pow_pos hlam m
  have habs : |(Bperp ^ m) i j| ≤ C * ρ ^ m := hdecay m i j
  have hmul : C * ρ ^ m < lam ^ m * (a i * b j) := by
    have := mul_lt_mul_of_pos_left hlt_ij hlamp
    rwa [← mul_assoc, mul_comm (lam ^ m) C, mul_assoc, div_pow, mul_div_cancel₀ _ (ne_of_gt hlamp)]
      at this
  have hneg : -(lam ^ m * (a i * b j)) < (Bperp ^ m) i j := by
    linarith [(abs_le.mp habs).1]
  change 0 < lam ^ m * (a i * b j) + (Bperp ^ m) i j
  linarith


end Papers.arxiv_2306_05930
