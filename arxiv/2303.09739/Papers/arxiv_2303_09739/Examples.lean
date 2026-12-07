/-
Copyright (c) 2026 Lean Formalization Authors. Released under CC0 1.0 Universal.
Source: arXiv:2303.09739v1 (CC0 1.0) — R. C. Díaz, A. I. Julio,
"New results about the Inverse Eigenvalue Problem of a Graph",
J. Algebra Appl. (2026), doi:10.1142/s0219498827502483.
-/
module

public import Papers.arxiv_2303_09739.ClusterCliqueInsert

/-!
# Worked Spectral Realization Examples on Nine-Vertex Graphs

This module formalizes all five concrete graph and matrix constructions from the paper:

1. **Nine-vertex cluster graph** (`example1Graph` and `isCluster_example1Graph`): a $9$-vertex
   graph (`Fin 9`, zero-indexed for $\{1, \dots, 9\}$) consisting of an independent set
   $C = \{0, 1, 2\}$ joined to $S = \{3, 4\}$ inside a $6$-clique $Q = \{3, 4, 5, 6, 7, 8\}$.
2. **Clique-inserted cluster graph** (`example2Graph` and `example2GraphIso`): the graph $G(K_3)$
   obtained by inserting $K_3$ on $C = \{0, 1, 2\}$, canonically isomorphic to
   `joinCliqueUnionGraph 9 3 2` ($K_2 \vee (K_3 \cup K_4)$).
3. **Explicit matrix realization in $\mathcal{S}(G)$** (`example3Matrix` and `example3_spec`):
   explicit $9 \times 9$ symmetric matrix realizing $\Lambda = \{7, 7, 1, 1, -3, -3, -3, -5, -5\}$
   on `example1Graph` with verified radical and rational entries.
4. **Explicit matrix realization in $\mathcal{S}(G(K_3))$** (`example4Matrix` and `example4_spec`):
   explicit $9 \times 9$ symmetric matrix realizing
   $\Lambda = \{7, -3, -3, -3, -3, -5, -5, -5, -5\}$ on `example2Graph`.
5. **Explicit matrix realization in $\mathcal{S}(K_4 \vee (K_2 \cup K_3))$** (`example5Matrix` and
   `example5_spec`): explicit $9 \times 9$ symmetric matrix realizing
   $\Lambda = \{8, -1, -1, -1, -2, -2, -2, -2, -2\}$ on `joinCliqueUnionGraph 9 2 4`.
-/

@[expose] public section

namespace Papers.arxiv_2303_09739

open Polynomial
open scoped Matrix

/-! ### Nine-Vertex Cluster Graph and Clique Insertion -/

/-- Nine-vertex graph on `Fin 9` with independent twin cluster $C = \{0, 1, 2\}$ attached to the
two vertices $S = \{3, 4\}$ of the $6$-clique $Q = \{3, 4, 5, 6, 7, 8\}$. -/
def example1Graph : SimpleGraph (Fin 9) where
  Adj u v :=
    u ≠ v ∧ ((u.1 < 3 ∧ (v.1 = 3 ∨ v.1 = 4)) ∨
      (v.1 < 3 ∧ (u.1 = 3 ∨ u.1 = 4)) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Verification that $(C, S) = (\{0, 1, 2\}, \{3, 4\})$ is a cluster of `example1Graph` disjoint
from the $6$-clique $Q = \{3, 4, 5, 6, 7, 8\}$. -/
theorem isCluster_example1Graph :
    let C : Set (Fin 9) := {0, 1, 2}
    let S : Set (Fin 9) := {3, 4}
    let Q : Finset (Fin 9) := {3, 4, 5, 6, 7, 8}
    IsCluster example1Graph C S ∧
      example1Graph.IsNClique 6 Q ∧
      Disjoint C (Q : Set (Fin 9)) ∧
      C.ncard = 3 ∧
      S.ncard = 2 := by
  intro C S Q
  have hC_card : C.ncard = 3 := by
    have h1 : C = insert (0 : Fin 9) ({1, 2} : Set (Fin 9)) := rfl
    rw [h1, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  have hS_card : S.ncard = 2 := Set.ncard_pair (by decide)
  have hCS : IsCluster example1Graph C S := by
    rw [isCluster_iff_eq_setOf_neighborSet_eq]
    refine ⟨by omega, ?_⟩
    ext u
    simp only [C, S, Set.mem_insert_iff, Set.mem_singleton_iff]
    change (u = 0 ∨ u = 1 ∨ u = 2) ↔ example1Graph.neighborSet u = {3, 4}
    constructor
    · rintro (rfl | rfl | rfl) <;>
        (ext v; fin_cases v <;> simp [example1Graph])
    · intro hN
      fin_cases u
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · dsimp at hN
        have h5 : (5 : Fin 9) ∈ example1Graph.neighborSet 3 := by simp [example1Graph]
        rw [hN] at h5; simp at h5
      · dsimp at hN
        have h5 : (5 : Fin 9) ∈ example1Graph.neighborSet 4 := by simp [example1Graph]
        rw [hN] at h5; simp at h5
      · dsimp at hN
        have h6 : (6 : Fin 9) ∈ example1Graph.neighborSet 5 := by simp [example1Graph]
        rw [hN] at h6; simp at h6
      · dsimp at hN
        have h5 : (5 : Fin 9) ∈ example1Graph.neighborSet 6 := by simp [example1Graph]
        rw [hN] at h5; simp at h5
      · dsimp at hN
        have h5 : (5 : Fin 9) ∈ example1Graph.neighborSet 7 := by simp [example1Graph]
        rw [hN] at h5; simp at h5
      · dsimp at hN
        have h5 : (5 : Fin 9) ∈ example1Graph.neighborSet 8 := by simp [example1Graph]
        rw [hN] at h5; simp at h5
  have hQ : example1Graph.IsNClique 6 Q := by
    refine ⟨?_, by decide⟩
    intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all [Q, example1Graph]
  have hdisj : Disjoint C (Q : Set (Fin 9)) := by
    rw [Set.disjoint_left]
    intro u huC huQ
    fin_cases u <;> simp_all [C, Q]
  exact ⟨hCS, hQ, hdisj, hC_card, hS_card⟩

/-- The clique-inserted graph $G(K_3)$ obtained by inserting $K_3$ into the cluster
$C = \{0, 1, 2\}$ of `example1Graph`. -/
def example2Graph : SimpleGraph (Fin 9) :=
  clusterInsertClique example1Graph {0, 1, 2}

/-- Explicit isomorphism `example2Graph ≃g joinCliqueUnionGraph 9 3 2` ($K_2 \vee (K_3 \cup K_4)$).
-/
noncomputable def example2GraphIso : example2Graph ≃g joinCliqueUnionGraph 9 3 2 := by
  rcases isCluster_example1Graph with ⟨hCS, hQ, hdisj, hC, hS⟩
  exact clusterInsertCliqueIsoJoinCliqueUnion (Fintype.card_fin 9) hCS hQ hdisj hC hS (by omega)

/-! ### Explicit Realization on `example1Graph` -/

private lemma diazJulioMatrix_isSymm_and_ne_zero {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ)
    (hval : validFrom n (d ⟨0, hn⟩)
      (List.ofFn (fun t : Fin (n - 1) ↦ d ⟨t.1 + 1, by omega⟩))) :
    (diazJulioMatrix d).IsSymm ∧ ∀ i j : Fin n, i ≠ j → diazJulioMatrix d i j ≠ 0 :=
  (SimpleGraph.mem_symmPattern_top_iff _).mp
    (diazJulioMatrix_mem_symmPattern_of_validFrom hn d hval)

/-- Explicit $9 \times 9$ symmetric matrix realizing $\Lambda = \{7, 7, 1, 1, -3, -3, -3, -5, -5\}$
in $\mathcal{S}(\text{example1Graph})$. -/
noncomputable def example3Matrix : Matrix (Fin 9) (Fin 9) ℝ :=
  let mu : Fin 3 → ℝ := ![6, 0, -4]
  let b : Fin 3 → ℝ := ![-Real.sqrt 33 / 2, Real.sqrt 70 / 4, -Real.sqrt 22 / 4]
  let dB : Fin 6 → ℝ := ![7, 1, -3, -3, -5, -2]
  let B : Matrix (Fin 6) (Fin 6) ℝ := diazJulioMatrix dB
  let u : Fin 6 → ℝ := (Real.sqrt 2)⁻¹ • diazJulioEigvec 6 5
  let e : Fin 3 ⊕ Fin 6 ≃ Fin 9 := finSumFinEquiv
  (smigocBlockMatrix (Matrix.diagonal mu) b u B).reindex e e

/-- Verification that `example3Matrix` belongs to `example1Graph.symmPattern ℝ`, has spectrum
$\{7, 7, 1, 1, -3, -3, -3, -5, -5\}$, and reproduces the exact closed-form entries. -/
theorem example3_spec :
    example3Matrix ∈ example1Graph.symmPattern ℝ ∧
      symmSpectrum example3Matrix = ([7, 7, 1, 1, -3, -3, -3, -5, -5] : List ℝ) ∧
      example3Matrix 0 3 = -Real.sqrt 66 / 4 ∧
      example3Matrix 2 3 = -Real.sqrt 11 / 4 ∧
      example3Matrix 3 3 = -31 / 30 ∧
      example3Matrix 8 8 = 2 := by
  let mu : Fin 3 → ℝ := ![6, 0, -4]
  let b : Fin 3 → ℝ := ![-Real.sqrt 33 / 2, Real.sqrt 70 / 4, -Real.sqrt 22 / 4]
  let dB : Fin 6 → ℝ := ![7, 1, -3, -3, -5, -2]
  let B : Matrix (Fin 6) (Fin 6) ℝ := diazJulioMatrix dB
  let u : Fin 6 → ℝ := (Real.sqrt 2)⁻¹ • diazJulioEigvec 6 5
  let e : Fin 3 ⊕ Fin 6 ≃ Fin 9 := finSumFinEquiv
  have hb_nz : ∀ i : Fin 3, b i ≠ 0 := by
    intro i
    fin_cases i
    · dsimp [b]
      exact div_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') (by norm_num)
    · dsimp [b]
      exact div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)
    · dsimp [b]
      exact div_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') (by norm_num)
  have hu_norm : u ⬝ᵥ u = 1 := by
    dsimp [u]
    rw [smul_dotProduct, dotProduct_smul, dotProduct_diazJulioEigvec_self, smul_eq_mul,
      smul_eq_mul]
    have hnsq : diazJulioNormSq 6 5 = 2 := by rw [diazJulioNormSq_def]; norm_num
    rw [hnsq]
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    exact (Real.sq_sqrt h2).symm
  have hu_eig : B *ᵥ u = (-2 : ℝ) • u := by
    dsimp [u, B]
    rw [Matrix.mulVec_smul, diazJulioMatrix_mulVec_eigvec, smul_comm]
    have hd : dB 5 = -2 := by norm_num [dB]
    rw [hd]
  have hu_supp : ∀ w : Fin 6, u w ≠ 0 ↔ w.1 < 2 := by
    intro w
    change (Real.sqrt 2)⁻¹ * diazJulioEigvec 6 5 w ≠ 0 ↔ w.1 < 2
    have hne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [mul_ne_zero_iff, and_iff_right hne, diazJulioEigvec_ne_zero_iff]
    fin_cases w <;> decide
  have hB_pat : B.IsSymm ∧ ∀ i j : Fin 6, i ≠ j → B i j ≠ 0 := by
    have hfn : List.ofFn (fun t : Fin (6 - 1) ↦ dB ⟨t.1 + 1, by omega⟩) =
        [1, -3, -3, -5, -2] := rfl
    refine diazJulioMatrix_isSymm_and_ne_zero (by omega) dB ?_
    rw [hfn]
    norm_num [dB, validFrom_cons, validFrom_nil, stepAvg_def]
  have hC_symm : (smigocBlockMatrix (Matrix.diagonal mu) b u B).IsSymm := by
    refine Matrix.IsSymm.fromBlocks (Matrix.isSymm_diagonal mu) ?_ hB_pat.1
    ext i w
    simp [mul_comm]
  have he_inl : ∀ i : Fin 3, (e (.inl i)).1 = i.1 := by intro i; fin_cases i <;> rfl
  have he_inr : ∀ w : Fin 6, (e (.inr w)).1 = 3 + w.1 := by intro w; fin_cases w <;> rfl
  have hpat : example3Matrix ∈ example1Graph.symmPattern ℝ := by
    rw [example1Graph.mem_symmPattern_iff]
    refine ⟨hC_symm.submatrix e.symm, fun x y hxy ↦ ?_⟩
    change (smigocBlockMatrix (Matrix.diagonal mu) b u B) (e.symm x) (e.symm y) ≠ 0 ↔ _
    have hx_e := e.apply_symm_apply x
    have hy_e := e.apply_symm_apply y
    generalize e.symm x = sx at hx_e hxy ⊢
    generalize e.symm y = sy at hy_e hxy ⊢
    rw [← hx_e, ← hy_e]
    rcases sx with i | w₁ <;> rcases sy with j | w₂
    · have hij : i ≠ j := fun h ↦ hxy (hx_e ▸ hy_e ▸ congr_arg (e ∘ Sum.inl) h)
      simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
        Matrix.diagonal_apply_ne _ hij, ne_eq, not_true_eq_false, false_iff, example1Graph,
        he_inl]
      have hi := i.2
      have hj := j.2
      omega
    · simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      rw [mul_ne_zero_iff, and_iff_right (hb_nz i), hu_supp w₂]
      dsimp only [example1Graph]
      rw [he_inl, he_inr]
      have hne_LR : e (.inl i) ≠ e (.inr w₂) := e.injective.ne Sum.inl_ne_inr
      have hi := i.2
      exact ⟨fun hw ↦ ⟨hne_LR, Or.inl ⟨hi, by omega⟩⟩, fun h ↦ by omega⟩
    · simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      rw [mul_ne_zero_iff, and_iff_left (hb_nz j), hu_supp w₁]
      dsimp only [example1Graph]
      rw [he_inr, he_inl]
      have hne_RL : e (.inr w₁) ≠ e (.inl j) := e.injective.ne Sum.inr_ne_inl
      have hj := j.2
      exact ⟨fun hw ↦ ⟨hne_RL, Or.inr (Or.inl ⟨hj, by omega⟩)⟩, fun h ↦ by omega⟩
    · have hw : w₁ ≠ w₂ := fun h ↦ hxy (hx_e ▸ hy_e ▸ congr_arg (e ∘ Sum.inr) h)
      simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₂]
      refine ⟨fun _ ↦ ?_, fun _ ↦ hB_pat.2 w₁ w₂ hw⟩
      dsimp only [example1Graph]
      rw [he_inr, he_inr]
      exact ⟨e.injective.ne (Sum.inr_injective.ne hw), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  -- Spectrum calculation via charpoly_borderedDiagMatrix + symmSpectrum_smigocBlockMatrix
  have hbord_char : (borderedDiagMatrix mu b (-2)).charpoly =
      (X - C 7) * (X - C 1) * (X - C (-3)) * (X - C (-5)) := by
    rw [charpoly_borderedDiagMatrix mu b (-2), Fin.prod_univ_three, Fin.sum_univ_three]
    have hb0 : b 0 ^ 2 = 33 / 4 := by
      dsimp [b]; rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
    have hb1 : b 1 ^ 2 = 35 / 8 := by
      dsimp [b]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hb2 : b 2 ^ 2 = 11 / 8 := by
      dsimp [b]; rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
    have her0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    have her1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    have her2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [her0, her1, her2,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    apply Polynomial.funext
    intro x
    have hm0 : mu 0 = 6 := rfl
    have hm1 : mu 1 = 0 := rfl
    have hm2 : mu 2 = -4 := rfl
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, hb0, hb1, hb2, hm0, hm1, hm2]
    ring
  have hbord_roots : symmSpectrum (borderedDiagMatrix mu b (-2)) =
      ([7, 1, -3, -5] : List ℝ) := by
    let lam4 : Fin 4 → ℝ := ![7, 1, -3, -5]
    have hprod4 : (X - C 7) * (X - C 1) * (X - C (-3)) * (X - C (-5)) =
        ∏ i : Fin 4, (X - C (lam4 i)) := by
      rw [Fin.prod_univ_four]
      simp [lam4, mul_assoc]
    change (borderedDiagMatrix mu b (-2)).charpoly.roots = _
    rw [hbord_char, hprod4, roots_prod_X_sub_C_fin]
    rfl
  have hspec : symmSpectrum example3Matrix = ([7, 7, 1, 1, -3, -3, -3, -5, -5] : List ℝ) := by
    change ((smigocBlockMatrix (Matrix.diagonal mu) b u B).reindex e e).charpoly.roots = _
    rw [Matrix.charpoly_reindex]
    change symmSpectrum (smigocBlockMatrix (Matrix.diagonal mu) b u B) = _
    rw [symmSpectrum_smigocBlockMatrix (Matrix.diagonal mu) b (-2) B u hu_norm hu_eig]
    have hbord_eq : Matrix.fromBlocks (Matrix.diagonal mu) (Matrix.of fun i (_ : Unit) ↦ b i)
        (Matrix.of fun (_ : Unit) j ↦ b j) (Matrix.of fun _ _ ↦ (-2 : ℝ)) =
        borderedDiagMatrix mu b (-2) := rfl
    rw [hbord_eq, hbord_roots, symmSpectrum_diazJulioMatrix]
    have hdB_list : (List.ofFn dB : Multiset ℝ).erase (-2) = ([7, 1, -3, -3, -5] : List ℝ) := by
      have hfn : List.ofFn dB = [7, 1, -3, -3, -5, -2] := rfl
      rw [hfn]
      norm_num [Multiset.erase_cons_tail]
    rw [hdB_list, Multiset.coe_add]
    have hperm : ([7, 1, -3, -5, 7, 1, -3, -3, -5] : List ℤ).Perm
        [7, 7, 1, 1, -3, -3, -3, -5, -5] := by decide
    simpa using Multiset.coe_eq_coe.mpr (hperm.map (Int.cast : ℤ → ℝ))
  -- Explicit entry verifications
  have he0 : e.symm 0 = .inl 0 := by decide
  have he2 : e.symm 2 = .inl 2 := by decide
  have he3 : e.symm 3 = .inr 0 := by decide
  have he8 : e.symm 8 = .inr 5 := by decide
  have hent03 : example3Matrix 0 3 = -Real.sqrt 66 / 4 := by
    change (smigocBlockMatrix (Matrix.diagonal mu) b u B) (e.symm 0) (e.symm 3) = _
    rw [he0, he3]
    simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, b, u,
      Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, diazJulioEigvec_def]
    norm_num
    have hsqrt : Real.sqrt 66 = Real.sqrt 33 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hsqrt]
    field_simp [hne2]
    nlinarith [hsq2]
  have hent23 : example3Matrix 2 3 = -Real.sqrt 11 / 4 := by
    change (smigocBlockMatrix (Matrix.diagonal mu) b u B) (e.symm 2) (e.symm 3) = _
    rw [he2, he3]
    simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, b, u,
      Matrix.cons_val_two, Pi.smul_apply, smul_eq_mul, diazJulioEigvec_def]
    norm_num
    have hsqrt : Real.sqrt 22 = Real.sqrt 11 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hsqrt]
    field_simp [hne2]
  have hent33 : example3Matrix 3 3 = -31 / 30 := by
    change (smigocBlockMatrix (Matrix.diagonal mu) b u B) (e.symm 3) (e.symm 3) = _
    rw [he3]
    simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₂, B]
    rw [diazJulioMatrix_eq_conj_transpose, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_six,
      diazJulioR_def, diazJulioEigvec_def, diazJulioNormSq_def, dB]
    norm_num
  have hent88 : example3Matrix 8 8 = 2 := by
    change (smigocBlockMatrix (Matrix.diagonal mu) b u B) (e.symm 8) (e.symm 8) = _
    rw [he8]
    simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₂, B]
    rw [show (5 : Fin 6) = ⟨6 - 1, by omega⟩ from rfl, diazJulioMatrix_last_diag (by omega) dB]
    norm_num [dB]
  exact ⟨hpat, hspec, hent03, hent23, hent33, hent88⟩

/-! ### Explicit Realization on `example2Graph` ($G(K_3)$) -/

/-- Explicit $9 \times 9$ symmetric matrix realizing
$\Lambda = \{7, -3, -3, -3, -3, -5, -5, -5, -5\}$ in $\mathcal{S}(\text{example2Graph})$. -/
noncomputable def example4Matrix : Matrix (Fin 9) (Fin 9) ℝ :=
  let dA : Fin 4 → ℝ := ![7, -3, -3, -3]
  let A : Matrix (Fin 4) (Fin 4) ℝ := diazJulioMatrix dA
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ A i.castSucc j.castSucc
  let b : Fin 3 → ℝ := fun i ↦ A i.castSucc 3
  let dB : Fin 6 → ℝ := ![-3, -5, -5, -5, -5, -1 / 2]
  let B : Matrix (Fin 6) (Fin 6) ℝ := diazJulioMatrix dB
  let u : Fin 6 → ℝ := (Real.sqrt 2)⁻¹ • diazJulioEigvec 6 5
  let e : Fin 3 ⊕ Fin 6 ≃ Fin 9 := finSumFinEquiv
  (smigocBlockMatrix A₁ b u B).reindex e e

/-- Verification that `example4Matrix` belongs to `example2Graph.symmPattern ℝ`, has spectrum
$\{7, -3, -3, -3, -3, -5, -5, -5, -5\}$, and reproduces the exact closed-form entries. -/
theorem example4_spec :
    example4Matrix ∈ example2Graph.symmPattern ℝ ∧
      symmSpectrum example4Matrix = ([7, -3, -3, -3, -3, -5, -5, -5, -5] : List ℝ) ∧
      example4Matrix 0 0 = -1 / 2 ∧
      example4Matrix 0 1 = 5 / 2 ∧
      example4Matrix 0 3 = 5 * Real.sqrt 2 / 4 ∧
      example4Matrix 3 3 = -29 / 12 ∧
      example4Matrix 8 8 = -14 / 3 := by
  let dA : Fin 4 → ℝ := ![7, -3, -3, -3]
  let A : Matrix (Fin 4) (Fin 4) ℝ := diazJulioMatrix dA
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ A i.castSucc j.castSucc
  let b : Fin 3 → ℝ := fun i ↦ A i.castSucc 3
  let dB : Fin 6 → ℝ := ![-3, -5, -5, -5, -5, -1 / 2]
  let B : Matrix (Fin 6) (Fin 6) ℝ := diazJulioMatrix dB
  let u : Fin 6 → ℝ := (Real.sqrt 2)⁻¹ • diazJulioEigvec 6 5
  let e : Fin 3 ⊕ Fin 6 ≃ Fin 9 := finSumFinEquiv
  have hA_entries : ∀ i j : Fin 4, A i j = if i = j then -1 / 2 else 5 / 2 := by
    intro i j
    dsimp only [A]
    rw [diazJulioMatrix_eq_conj_transpose, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_four,
      diazJulioR_def, diazJulioEigvec_def, diazJulioNormSq_def, dA]
    fin_cases i <;> fin_cases j <;> norm_num
  have hb_eq : ∀ i : Fin 3, b i = 5 / 2 := by
    intro i
    dsimp [b]
    rw [hA_entries]
    have hne : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
    simp [hne]
  have hu_norm : u ⬝ᵥ u = 1 := by
    dsimp [u]
    rw [smul_dotProduct, dotProduct_smul, dotProduct_diazJulioEigvec_self, smul_eq_mul,
      smul_eq_mul]
    have hnsq : diazJulioNormSq 6 5 = 2 := by rw [diazJulioNormSq_def]; norm_num
    rw [hnsq]
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    exact (Real.sq_sqrt (by norm_num)).symm
  have hu_eig : B *ᵥ u = (-1 / 2 : ℝ) • u := by
    dsimp [u, B]
    rw [Matrix.mulVec_smul, diazJulioMatrix_mulVec_eigvec, smul_comm]
    have hd : dB 5 = -1 / 2 := by norm_num [dB]
    rw [hd]
  have hu_supp : ∀ w : Fin 6, u w ≠ 0 ↔ w.1 < 2 := by
    intro w
    change (Real.sqrt 2)⁻¹ * diazJulioEigvec 6 5 w ≠ 0 ↔ w.1 < 2
    have hne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [mul_ne_zero_iff, and_iff_right hne, diazJulioEigvec_ne_zero_iff]
    fin_cases w <;> decide
  have hB_pat : B.IsSymm ∧ ∀ i j : Fin 6, i ≠ j → B i j ≠ 0 := by
    have hfn : List.ofFn (fun t : Fin (6 - 1) ↦ dB ⟨t.1 + 1, by omega⟩) =
        [-5, -5, -5, -5, -1 / 2] := rfl
    refine diazJulioMatrix_isSymm_and_ne_zero (by omega) dB ?_
    rw [hfn]
    norm_num [dB, validFrom_cons, validFrom_nil, stepAvg_def]
  have hA₁_symm : A₁.IsSymm := by
    ext i j
    simp only [A₁, Matrix.transpose_apply, Matrix.of_apply]
    exact (isSymm_diazJulioMatrix dA).apply i.castSucc j.castSucc
  have hC_symm : (smigocBlockMatrix A₁ b u B).IsSymm := by
    refine Matrix.IsSymm.fromBlocks hA₁_symm ?_ hB_pat.1
    ext i w
    simp [mul_comm]
  have he_inl : ∀ i : Fin 3, (e (.inl i)).1 = i.1 := by intro i; fin_cases i <;> rfl
  have he_inr : ∀ w : Fin 6, (e (.inr w)).1 = 3 + w.1 := by intro w; fin_cases w <;> rfl
  have hmemC : ∀ v : Fin 9, v ∈ ({0, 1, 2} : Set (Fin 9)) ↔ v.1 < 3 := by
    intro v; fin_cases v <;> simp
  have hpat : example4Matrix ∈ example2Graph.symmPattern ℝ := by
    rw [example2Graph.mem_symmPattern_iff]
    refine ⟨hC_symm.submatrix e.symm, fun x y hxy ↦ ?_⟩
    change (smigocBlockMatrix A₁ b u B) (e.symm x) (e.symm y) ≠ 0 ↔ _
    have hx_e := e.apply_symm_apply x
    have hy_e := e.apply_symm_apply y
    generalize e.symm x = sx at hx_e hxy ⊢
    generalize e.symm y = sy at hy_e hxy ⊢
    rw [← hx_e, ← hy_e]
    rcases sx with i | w₁ <;> rcases sy with j | w₂
    · have hij : i ≠ j := fun h ↦ hxy (hx_e ▸ hy_e ▸ congr_arg (e ∘ Sum.inl) h)
      have hA₁_ne : A₁ i j ≠ 0 := by
        dsimp [A₁]
        rw [hA_entries]
        simp [Fin.castSucc_injective 3 |>.ne hij]
      simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁, hA₁_ne, ne_eq,
        not_false_eq_true, true_iff, example2Graph, clusterInsertClique_adj, hmemC, he_inl]
      exact Or.inr ⟨i.2, j.2, e.injective.ne (Sum.inl_injective.ne hij)⟩
    · simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      rw [hb_eq i, mul_ne_zero_iff, and_iff_right (by norm_num : (5 / 2 : ℝ) ≠ 0), hu_supp w₂]
      simp only [example2Graph, clusterInsertClique_adj, hmemC, example1Graph, he_inl, he_inr]
      have hne_LR : e (.inl i) ≠ e (.inr w₂) := e.injective.ne Sum.inl_ne_inr
      have hi := i.2
      exact ⟨fun hw ↦ Or.inl ⟨hne_LR, Or.inl ⟨hi, by omega⟩⟩, fun h ↦ by omega⟩
    · simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      rw [hb_eq j, mul_ne_zero_iff, and_iff_left (by norm_num : (5 / 2 : ℝ) ≠ 0), hu_supp w₁]
      simp only [example2Graph, clusterInsertClique_adj, hmemC, example1Graph, he_inr, he_inl]
      have hne_RL : e (.inr w₁) ≠ e (.inl j) := e.injective.ne Sum.inr_ne_inl
      have hj := j.2
      exact ⟨fun hw ↦ Or.inl ⟨hne_RL, Or.inr (Or.inl ⟨hj, by omega⟩)⟩, fun h ↦ by omega⟩
    · have hw : w₁ ≠ w₂ := fun h ↦ hxy (hx_e ▸ hy_e ▸ congr_arg (e ∘ Sum.inr) h)
      simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₂]
      refine ⟨fun _ ↦ ?_, fun _ ↦ hB_pat.2 w₁ w₂ hw⟩
      simp only [example2Graph, clusterInsertClique_adj, hmemC, example1Graph, he_inr]
      exact Or.inl ⟨e.injective.ne (Sum.inr_injective.ne hw),
        Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  -- Spectrum via symmSpectrum_smigocBlockMatrix
  let eA : (Fin 3 ⊕ Unit) ≃ Fin 4 :=
    { toFun := fun x ↦ match x with | .inl i => i.castSucc | .inr () => 3
      invFun := fun y ↦ if hy : y.1 < 3 then .inl ⟨y.1, hy⟩ else .inr ()
      left_inv := by rintro (i | ⟨⟩) <;> [fin_cases i <;> rfl; rfl]
      right_inv := by intro y; fin_cases y <;> rfl }
  have hfromA : Matrix.fromBlocks A₁ (Matrix.of fun i (_ : Unit) ↦ b i)
      (Matrix.of fun (_ : Unit) j ↦ b j) (Matrix.of fun _ _ ↦ (-1 / 2 : ℝ)) =
      A.reindex eA.symm eA.symm := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · rfl
    · rfl
    · dsimp [b, eA, A]
      exact (isSymm_diazJulioMatrix dA).apply 3 j.castSucc
    · simp [eA, hA_entries 3 3]
  have hspec : symmSpectrum example4Matrix = ([7, -3, -3, -3, -3, -5, -5, -5, -5] : List ℝ) := by
    change ((smigocBlockMatrix A₁ b u B).reindex e e).charpoly.roots = _
    rw [Matrix.charpoly_reindex]
    change symmSpectrum (smigocBlockMatrix A₁ b u B) = _
    rw [symmSpectrum_smigocBlockMatrix A₁ b (-1 / 2) B u hu_norm hu_eig, hfromA]
    change (A.reindex eA.symm eA.symm).charpoly.roots + _ = _
    rw [Matrix.charpoly_reindex]
    change symmSpectrum A + (symmSpectrum B).erase (-1 / 2) = _
    rw [symmSpectrum_diazJulioMatrix, symmSpectrum_diazJulioMatrix]
    have hdB_er : (List.ofFn dB : Multiset ℝ).erase (-1 / 2) =
        ([-3, -5, -5, -5, -5] : List ℝ) := by
      have hfn : List.ofFn dB = [-3, -5, -5, -5, -5, -1 / 2] := rfl
      rw [hfn]
      norm_num [Multiset.erase_cons_tail]
    have hdA_fn : (List.ofFn dA : Multiset ℝ) = ([7, -3, -3, -3] : List ℝ) := rfl
    rw [hdA_fn, hdB_er, Multiset.coe_add]
    rfl
  have he0 : e.symm 0 = .inl 0 := by decide
  have he1 : e.symm 1 = .inl 1 := by decide
  have he3 : e.symm 3 = .inr 0 := by decide
  have he8 : e.symm 8 = .inr 5 := by decide
  have hent00 : example4Matrix 0 0 = -1 / 2 := by
    change (smigocBlockMatrix A₁ b u B) (e.symm 0) (e.symm 0) = _
    rw [he0]; simp [smigocBlockMatrix_def, A₁, hA_entries]
  have hent01 : example4Matrix 0 1 = 5 / 2 := by
    change (smigocBlockMatrix A₁ b u B) (e.symm 0) (e.symm 1) = _
    rw [he0, he1]; simp [smigocBlockMatrix_def, A₁, hA_entries]
  have hent03 : example4Matrix 0 3 = 5 * Real.sqrt 2 / 4 := by
    change (smigocBlockMatrix A₁ b u B) (e.symm 0) (e.symm 3) = _
    rw [he0, he3]
    simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hb_eq 0, u,
      Pi.smul_apply, smul_eq_mul, diazJulioEigvec_def]
    norm_num
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hne2]
    nlinarith [hsq2]
  have hent33 : example4Matrix 3 3 = -29 / 12 := by
    change (smigocBlockMatrix A₁ b u B) (e.symm 3) (e.symm 3) = _
    rw [he3]
    simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₂, B]
    rw [diazJulioMatrix_eq_conj_transpose, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_six,
      diazJulioR_def, diazJulioEigvec_def, diazJulioNormSq_def, dB]
    norm_num
  have hent88 : example4Matrix 8 8 = -14 / 3 := by
    change (smigocBlockMatrix A₁ b u B) (e.symm 8) (e.symm 8) = _
    rw [he8]
    simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₂, B]
    rw [show (5 : Fin 6) = ⟨6 - 1, by omega⟩ from rfl, diazJulioMatrix_last_diag (by omega) dB]
    norm_num [dB]
  exact ⟨hpat, hspec, hent00, hent01, hent03, hent33, hent88⟩

/-! ### Explicit Realization on `joinCliqueUnionGraph 9 2 4` ($K_4 \vee (K_2 \cup K_3)$) -/

/-- Explicit symmetric matrix realizing $\Lambda = \{8, -1, -1, -1, -2, -2, -2, -2, -2\}$ in
$\mathcal{S}(\text{joinCliqueUnionGraph } 9\; 2\; 4)$. -/
noncomputable def example5Matrix :
    Matrix (Fin 2 ⊕ Fin 4 ⊕ Fin 3) (Fin 2 ⊕ Fin 4 ⊕ Fin 3) ℝ :=
  let dA : Fin 3 → ℝ := ![8, -1, -1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := diazJulioMatrix dA
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ A i.castSucc j.castSucc
  let b : Fin 2 → ℝ := fun i ↦ A i.castSucc 2
  let dB : Fin 7 → ℝ := ![-1, -2, -2, -2, 2, -2, -2]
  let B : Matrix (Fin 7) (Fin 7) ℝ := diazJulioMatrix dB
  let u : Fin 7 → ℝ := (-(2 * Real.sqrt 3)⁻¹) • diazJulioEigvec 7 4
  let eR : (Fin 4 ⊕ Fin 3) ≃ Fin 7 := finSumFinEquiv
  let e : (Fin 2 ⊕ Fin 4 ⊕ Fin 3) ≃ (Fin 2 ⊕ Fin 7) := (Equiv.refl (Fin 2)).sumCongr eR
  (smigocBlockMatrix A₁ b u B).reindex e.symm e.symm

/-- Verification that `example5Matrix` belongs to `(joinCliqueUnionGraph 9 2 4).symmPattern ℝ`, has
spectrum $\{8, -1, -1, -1, -2, -2, -2, -2, -2\}$, and reproduces the exact closed-form entries. -/
theorem example5_spec :
    example5Matrix ∈ (joinCliqueUnionGraph 9 2 4).symmPattern ℝ ∧
      symmSpectrum example5Matrix = ([8, -1, -1, -1, -2, -2, -2, -2, -2] : List ℝ) ∧
      example5Matrix (.inl 0) (.inl 1) = 3 ∧
      example5Matrix (.inl 0) (.inr (.inl 0)) = -Real.sqrt 3 / 2 ∧
      example5Matrix (.inl 0) (.inr (.inl 3)) = 3 * Real.sqrt 3 / 2 ∧
      example5Matrix (.inr (.inl 0)) (.inr (.inl 0)) = -32 / 21 ∧
      example5Matrix (.inr (.inr 0)) (.inr (.inr 0)) = -13 / 7 := by
  let dA : Fin 3 → ℝ := ![8, -1, -1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := diazJulioMatrix dA
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ A i.castSucc j.castSucc
  let b : Fin 2 → ℝ := fun i ↦ A i.castSucc 2
  let dB : Fin 7 → ℝ := ![-1, -2, -2, -2, 2, -2, -2]
  let B : Matrix (Fin 7) (Fin 7) ℝ := diazJulioMatrix dB
  let u : Fin 7 → ℝ := (-(2 * Real.sqrt 3)⁻¹) • diazJulioEigvec 7 4
  let eR : (Fin 4 ⊕ Fin 3) ≃ Fin 7 := finSumFinEquiv
  let e : (Fin 2 ⊕ Fin 4 ⊕ Fin 3) ≃ (Fin 2 ⊕ Fin 7) := (Equiv.refl (Fin 2)).sumCongr eR
  have hA_entries : ∀ i j : Fin 3, A i j = if i = j then 2 else 3 := by
    intro i j
    dsimp only [A]
    rw [diazJulioMatrix_eq_conj_transpose, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_three,
      diazJulioR_def, diazJulioEigvec_def, diazJulioNormSq_def, dA]
    fin_cases i <;> fin_cases j <;> norm_num
  have hb_eq : ∀ i : Fin 2, b i = 3 := by
    intro i
    dsimp [b]
    rw [hA_entries]
    have hne : i.castSucc ≠ (2 : Fin 3) := by fin_cases i <;> decide
    simp [hne]
  have hu_norm : u ⬝ᵥ u = 1 := by
    dsimp [u]
    rw [smul_dotProduct, dotProduct_smul, dotProduct_diazJulioEigvec_self, smul_eq_mul,
      smul_eq_mul]
    have hnsq : diazJulioNormSq 7 4 = 12 := by rw [diazJulioNormSq_def]; norm_num
    rw [hnsq]
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [hne]
    nlinarith [hsq3]
  have hu_eig : B *ᵥ u = (2 : ℝ) • u := by
    dsimp [u, B]
    rw [Matrix.mulVec_smul, diazJulioMatrix_mulVec_eigvec, smul_comm]
    have hd : dB 4 = 2 := by norm_num [dB]
    rw [hd]
  have hu_supp : ∀ w : Fin 7, u w ≠ 0 ↔ w.1 < 4 := by
    intro w
    change -(2 * Real.sqrt 3)⁻¹ * diazJulioEigvec 7 4 w ≠ 0 ↔ w.1 < 4
    have hne : -(2 * Real.sqrt 3)⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero
        (Real.sqrt_pos.mpr (by norm_num)).ne'))
    rw [mul_ne_zero_iff, and_iff_right hne, diazJulioEigvec_ne_zero_iff]
    fin_cases w <;> decide
  have hB_top : B ∈ (⊤ : SimpleGraph (Fin 7)).symmPattern ℝ := by
    have hfn : List.ofFn (fun t : Fin (7 - 1) ↦ dB ⟨t.1 + 1, by omega⟩) =
        [-2, -2, -2, 2, -2, -2] := rfl
    refine diazJulioMatrix_mem_symmPattern_of_validFrom (by omega) dB ?_
    rw [hfn]
    norm_num [dB, validFrom_cons, validFrom_nil, stepAvg_def]
  have hA₁_top : A₁ ∈ (⊤ : SimpleGraph (Fin 2)).symmPattern ℝ := by
    rw [SimpleGraph.mem_symmPattern_top_iff]
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · ext i j
      simp only [A₁, Matrix.transpose_apply, Matrix.of_apply]
      exact (isSymm_diazJulioMatrix dA).apply i.castSucc j.castSucc
    · dsimp [A₁]
      rw [hA_entries]
      simp [Fin.castSucc_injective 2 |>.ne hij]
  have hC_symm : (smigocBlockMatrix A₁ b u B).IsSymm := by
    rw [SimpleGraph.mem_symmPattern_top_iff] at hA₁_top hB_top
    refine Matrix.IsSymm.fromBlocks hA₁_top.1 ?_ hB_top.1
    ext i w
    simp [mul_comm]
  have hpat : example5Matrix ∈ (joinCliqueUnionGraph 9 2 4).symmPattern ℝ := by
    rw [SimpleGraph.mem_symmPattern_top_iff] at hA₁_top hB_top
    rw [(joinCliqueUnionGraph 9 2 4).mem_symmPattern_iff]
    refine ⟨hC_symm.submatrix e, fun x y hxy ↦ ?_⟩
    change (smigocBlockMatrix A₁ b u B) (e x) (e y) ≠ 0 ↔ _
    rcases x with u₁ | (u₁ | u₁) <;> rcases y with v₁ | (v₁ | v₁)
    · have huv : u₁ ≠ v₁ := fun h ↦ hxy (congr_arg Sum.inl h)
      exact ⟨fun _ ↦ huv, fun _ ↦ hA₁_top.2 u₁ v₁ huv⟩
    · simp only [e, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
        smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      rw [hb_eq u₁, mul_ne_zero_iff, and_iff_right (by norm_num : (3 : ℝ) ≠ 0), hu_supp]
      have hv : (eR (.inl v₁)).1 < 4 := by fin_cases v₁ <;> decide
      exact ⟨fun _ ↦ trivial, fun _ ↦ hv⟩
    · simp only [e, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
        smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      rw [hb_eq u₁, mul_ne_zero_iff, and_iff_right (by norm_num : (3 : ℝ) ≠ 0), hu_supp]
      have hv : ¬ (eR (.inr v₁)).1 < 4 := by fin_cases v₁ <;> decide
      exact ⟨fun h ↦ absurd h hv, False.elim⟩
    · simp only [e, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
        smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      rw [hb_eq v₁, mul_ne_zero_iff, and_iff_left (by norm_num : (3 : ℝ) ≠ 0), hu_supp]
      have hu : (eR (.inl u₁)).1 < 4 := by fin_cases u₁ <;> decide
      exact ⟨fun _ ↦ trivial, fun _ ↦ hu⟩
    · have hne : eR (.inl u₁) ≠ eR (.inl v₁) :=
        eR.injective.ne (fun h ↦ hxy (congr_arg (Sum.inr ∘ Sum.inl) (Sum.inl.inj h)))
      exact ⟨fun _ h ↦ hxy (congr_arg (Sum.inr ∘ Sum.inl) h), fun _ ↦ hB_top.2 _ _ hne⟩
    · have hne : eR (.inl u₁) ≠ eR (.inr v₁) := eR.injective.ne Sum.inl_ne_inr
      exact ⟨fun _ ↦ trivial, fun _ ↦ hB_top.2 _ _ hne⟩
    · simp only [e, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
        smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      rw [hb_eq v₁, mul_ne_zero_iff, and_iff_left (by norm_num : (3 : ℝ) ≠ 0), hu_supp]
      have hu : ¬ (eR (.inr u₁)).1 < 4 := by fin_cases u₁ <;> decide
      exact ⟨fun h ↦ absurd h hu, False.elim⟩
    · have hne : eR (.inr u₁) ≠ eR (.inl v₁) := eR.injective.ne Sum.inr_ne_inl
      exact ⟨fun _ ↦ trivial, fun _ ↦ hB_top.2 _ _ hne⟩
    · have hne : eR (.inr u₁) ≠ eR (.inr v₁) :=
        eR.injective.ne (fun h ↦ hxy (congr_arg (Sum.inr ∘ Sum.inr) (Sum.inr.inj h)))
      exact ⟨fun _ h ↦ hxy (congr_arg (Sum.inr ∘ Sum.inr) h), fun _ ↦ hB_top.2 _ _ hne⟩
  -- Spectrum via symmSpectrum_smigocBlockMatrix
  let eA : (Fin 2 ⊕ Unit) ≃ Fin 3 :=
    { toFun := fun x ↦ match x with | .inl i => i.castSucc | .inr () => 2
      invFun := fun y ↦ if hy : y.1 < 2 then .inl ⟨y.1, hy⟩ else .inr ()
      left_inv := by rintro (i | ⟨⟩) <;> [fin_cases i <;> rfl; rfl]
      right_inv := by intro y; fin_cases y <;> rfl }
  have hfromA : Matrix.fromBlocks A₁ (Matrix.of fun i (_ : Unit) ↦ b i)
      (Matrix.of fun (_ : Unit) j ↦ b j) (Matrix.of fun _ _ ↦ (2 : ℝ)) =
      A.reindex eA.symm eA.symm := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · rfl
    · rfl
    · dsimp [b, eA, A]
      exact (isSymm_diazJulioMatrix dA).apply 2 j.castSucc
    · simp [eA, hA_entries 2 2]
  have hspec : symmSpectrum example5Matrix = ([8, -1, -1, -1, -2, -2, -2, -2, -2] : List ℝ) := by
    change ((smigocBlockMatrix A₁ b u B).reindex e.symm e.symm).charpoly.roots = _
    rw [Matrix.charpoly_reindex]
    change symmSpectrum (smigocBlockMatrix A₁ b u B) = _
    rw [symmSpectrum_smigocBlockMatrix A₁ b 2 B u hu_norm hu_eig, hfromA]
    change (A.reindex eA.symm eA.symm).charpoly.roots + _ = _
    rw [Matrix.charpoly_reindex]
    change symmSpectrum A + (symmSpectrum B).erase 2 = _
    rw [symmSpectrum_diazJulioMatrix, symmSpectrum_diazJulioMatrix]
    have hdB_er : (List.ofFn dB : Multiset ℝ).erase 2 =
        ([-1, -2, -2, -2, -2, -2] : List ℝ) := by
      have hfn : List.ofFn dB = [-1, -2, -2, -2, 2, -2, -2] := rfl
      rw [hfn]
      norm_num [Multiset.erase_cons_tail]
    have hdA_fn : (List.ofFn dA : Multiset ℝ) = ([8, -1, -1] : List ℝ) := rfl
    rw [hdA_fn, hdB_er, Multiset.coe_add]
    rfl
  have hent_01 : example5Matrix (.inl 0) (.inl 1) = 3 := by
    change A₁ 0 1 = 3
    simp [A₁, hA_entries]
  have hent_cross0 : example5Matrix (.inl 0) (.inr (.inl 0)) = -Real.sqrt 3 / 2 := by
    change b 0 * u 0 = _
    rw [hb_eq 0]
    simp only [u, Pi.smul_apply, smul_eq_mul, diazJulioEigvec_def]
    norm_num
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [hne]
    nlinarith [hsq3]
  have hent_cross3 : example5Matrix (.inl 0) (.inr (.inl 3)) = 3 * Real.sqrt 3 / 2 := by
    change b 0 * u 3 = _
    rw [hb_eq 0]
    simp only [u, Pi.smul_apply, smul_eq_mul, diazJulioEigvec_def]
    norm_num
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [hne]
    nlinarith [hsq3]
  have hsum7 : ∀ f : Fin 7 → ℝ, (∑ k : Fin 7, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
    intro f
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
    ring
  have hent_B00 : example5Matrix (.inr (.inl 0)) (.inr (.inl 0)) = -32 / 21 := by
    change B 0 0 = -32 / 21
    dsimp only [B]
    rw [diazJulioMatrix_eq_conj_transpose, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [hsum7]
    simp only [diazJulioR_def, diazJulioEigvec_def, diazJulioNormSq_def, dB]
    norm_num
  have hent_B44 : example5Matrix (.inr (.inr 0)) (.inr (.inr 0)) = -13 / 7 := by
    change B 4 4 = -13 / 7
    dsimp only [B]
    rw [diazJulioMatrix_eq_conj_transpose, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [hsum7]
    simp only [diazJulioR_def, diazJulioEigvec_def, diazJulioNormSq_def, dB]
    norm_num
  exact ⟨hpat, hspec, hent_01, hent_cross0, hent_cross3, hent_B00, hent_B44⟩

end Papers.arxiv_2303_09739

end
