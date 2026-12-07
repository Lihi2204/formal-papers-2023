module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v3), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08241.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Projection

/-!
# General Comparison Bound Between Length and Wie-Length (Lemma 2)

This module completes the formalization of Lemma 2 (`lem:paz_implies_wielandt`) from
`ReviewVersionQuantumfinal.tex` by proving the general upper bound
`wieLength A ≤ (n ^ 2 + n) * genLength A` for every Wie-generating system
`A : Fin g → Matrix (Fin n) (Fin n) ℂ`, together with an unconditional non-degenerate joint
witness theorem for `IsGeneratingSystem` and `IsWieGeneratingSystem`.

## Main declarations

- `wieLength_le_of_isWieGeneratingSystem`: proves `wieLength A ≤ (n ^ 2 + n) * genLength A` for
  every Wie-generating system `A : Fin g → Matrix (Fin n) (Fin n) ℂ`.
- `lemma2_repaired`: combines `genLength_le_wieLength` and `wieLength_le_of_isWieGeneratingSystem`
  into the repaired two-sided inequality of Lemma 2 under `IsWieGeneratingSystem A`.
- `exists_isWieGeneratingSystem_nondegenerate`: unconditional non-degenerate joint witness for
  `IsGeneratingSystem`, `IsWieGeneratingSystem`, `genLength A = 1`, and `wieLength A = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2301_08241

section Helpers

variable {g n : ℕ}

private lemma span_eq_top_of_vecMulVec_mem {W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hW : ∀ i j : Fin n, Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) ∈ W) : W = ⊤ := by
  classical
  rw [eq_top_iff]; intro M _
  have hdecomp : M = ∑ i : Fin n, ∑ j : Fin n,
      M i j • Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [Ne.symm hia]) (by simp),
      Finset.sum_eq_single b (fun j _ hjb ↦ by simp [Ne.symm hjb]) (by simp)]
    simp
  rw [hdecomp]
  exact Submodule.sum_mem W fun i _ ↦ Submodule.sum_mem W fun j _ ↦ Submodule.smul_mem W _ (hW i j)

private lemma vecMulVec_mulVec (u v w : Fin n → ℂ) :
    (Matrix.vecMulVec u v).mulVec w = (dotProduct v w) • u := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_comm, mul_left_comm,
    Finset.mul_sum]

private lemma matrix_eq_of_mulVec_eq {M₁ M₂ : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ z : Fin n → ℂ, M₁.mulVec z = M₂.mulVec z) : M₁ = M₂ := by
  ext i j
  simpa [Matrix.mulVec_single] using congr_fun (h (Pi.single j 1)) i

private lemma wordSpan_pow_mem {B : Fin g → Matrix (Fin n) (Fin n) ℂ} {k m : ℕ}
    (hm : 1 ≤ m) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ wordSpan B k) :
    X ^ m ∈ wordSpan B (m * k) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 m']
  induction m' with
  | zero => simpa using hX
  | succ m' ih =>
    rw [Nat.add_assoc, pow_succ, show (m' + (1 + 1)) * k = (m' + 1) * k + k by ring]
    exact wordSpan_mul_wordSpan_le (ih (by omega)) hX

private lemma exists_trace_ne_zero_wordProd {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hn : 2 ≤ n) (hA : IsGeneratingSystem A) :
    ∃ (k₀ : ℕ) (w₀ : Fin k₀ → Fin g),
      1 ≤ k₀ ∧ k₀ ≤ genLength A + 1 ∧ Matrix.trace (wordProd A w₀) ≠ 0 := by
  by_contra h; push Not at h
  have hspan_tr : ∀ k, 1 ≤ k → k ≤ genLength A + 1 →
      ∀ Y ∈ wordSpan A k, Matrix.trace Y = 0 := by
    intro k hk1 hkl Y hY; rw [wordSpan_def] at hY
    induction hY using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨w, rfl⟩; exact h k w hk1 hkl
    | zero => simp
    | add a b _ _ iha ihb => simp [Matrix.trace_add, iha, ihb]
    | smul c a _ iha => simp [Matrix.trace_smul, iha]
  have hmul_tr : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (j : Fin g), Matrix.trace (X * A j) = 0 := by
    intro X j
    let kerTr : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (A j))
    have hle : cumulWordSpan A (genLength A) ≤ kerTr := by
      refine iSup₂_le fun k hk ↦ Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩; change Matrix.trace (wordProd A w * A j) = 0; rw [← wordProd_snoc]
      exact hspan_tr (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ hk) _
        (wordProd_mem_wordSpan A _)
    exact hle (cumulWordSpan_genLength_eq_top hA ▸ Submodule.mem_top)
  have hA0 : ∀ (j : Fin g) (a b : Fin n), A j a b = 0 := fun j a b ↦ by
    simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and] using
      hmul_tr (Matrix.single b a 1) j
  have hcumul0 : cumulWordSpan A (genLength A) ≤ wordSpan A 0 := by
    refine iSup₂_le fun k _ ↦ ?_
    cases k with
    | zero => exact le_rfl
    | succ k =>
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩; rw [wordProd_succ]
      have hw0 : A (w 0) = 0 := by ext a b; exact hA0 (w 0) a b
      rw [hw0, zero_mul]; exact Submodule.zero_mem _
  have hfin : Module.finrank ℂ (cumulWordSpan A (genLength A)) ≤ 1 :=
    (Submodule.finrank_mono hcumul0).trans
      (by rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp))
  rw [cumulWordSpan_genLength_eq_top hA, finrank_top, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one] at hfin; nlinarith

private lemma exists_eigenvector_of_isRoot_charpoly {M : Matrix (Fin n) (Fin n) ℂ}
    {lam : ℂ} (hroot : M.charpoly.IsRoot lam) :
    ∃ u : Fin n → ℂ, u ≠ 0 ∧ M.mulVec u = lam • u := by
  classical
  have hdet : (Matrix.scalar (Fin n) lam - M).det = 0 := by
    have hev : (Polynomial.evalRingHom lam) M.charpoly = 0 := Polynomial.IsRoot.def.mp hroot
    dsimp [Matrix.charpoly, Matrix.charmatrix] at hev
    change (Polynomial.evalRingHom lam) _ = 0 at hev
    rw [RingHom.map_det] at hev
    convert hev using 2
    ext i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.sub_apply, map_sub, Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
      (Matrix.toLin' (Matrix.scalar (Fin n) lam - M)) = Matrix.scalar (Fin n) lam - M := by
    ext i j
    simp [Pi.single_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hnot_unit : ¬ IsUnit (Matrix.toLin' (Matrix.scalar (Fin n) lam - M)) := by
    rw [← LinearMap.isUnit_toMatrix_iff (Pi.basisFun ℂ (Fin n)), hmat,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact not_not.mpr hdet
  rw [Module.End.isUnit_iff] at hnot_unit
  have hnot_inj : ¬ Function.Injective (Matrix.toLin' (Matrix.scalar (Fin n) lam - M)) :=
    fun hinj ↦ hnot_unit ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [← LinearMap.ker_eq_bot] at hnot_inj
  have hex_u : ∃ u ∈ LinearMap.ker (Matrix.toLin' (Matrix.scalar (Fin n) lam - M)), u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [eq_bot_iff]
    intro x hx
    exact hall x hx
  obtain ⟨u, hu_ker, hu_ne⟩ := hex_u
  refine ⟨u, hu_ne, ?_⟩
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, sub_eq_zero] at hu_ker
  have hsc : (Matrix.scalar (Fin n) lam).mulVec u = lam • u := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [← hsc, hu_ker]

private lemma exists_nonzero_eigenvalue_of_trace_ne_zero (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℂ} (htr : Matrix.trace M ≠ 0) :
    ∃ (lam : ℂ) (u : Fin n → ℂ),
      lam ≠ 0 ∧ u ≠ 0 ∧ M.mulVec u = lam • u := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
  have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hex_root : ∃ lam ∈ M.charpoly.roots, lam ≠ 0 := by
    by_contra hall
    push Not at hall
    have hprod := hsplits.eq_prod_roots_of_monic hmonic
    have hroots0 : (M.charpoly.roots.map fun a ↦ Polynomial.X - Polynomial.C a) =
        Multiset.replicate M.charpoly.roots.card Polynomial.X := by
      refine Multiset.eq_replicate.mpr ⟨by simp, fun p hp ↦ ?_⟩
      rcases Multiset.mem_map.mp hp with ⟨a, ha, rfl⟩
      simp [hall a ha]
    rw [hroots0, Multiset.prod_replicate] at hprod
    have hdeg : M.charpoly.roots.card = n := by
      have hc := hsplits.natDegree_eq_card_roots
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hc
      exact hc.symm
    rw [hdeg] at hprod
    have hcoeff : M.charpoly.coeff (n - 1) = 0 := by
      rw [hprod, Polynomial.coeff_X_pow]
      simp [show n - 1 ≠ n by omega]
    rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, hcoeff, neg_zero] at htr
    exact htr rfl
  obtain ⟨lam, hlam_mem, hlam_ne⟩ := hex_root
  have hroot : M.charpoly.IsRoot lam := (Polynomial.mem_roots hmonic.ne_zero).mp hlam_mem
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_eigenvector_of_isRoot_charpoly hroot
  exact ⟨lam, u, hlam_ne, hu_ne, hu_eq⟩

private lemma wordSpan_mulVec_eq_top_of_eigenvector (hn : 2 ≤ n)
    {B : Fin g → Matrix (Fin n) (Fin n) ℂ} (hB : IsWieGeneratingSystem B)
    {k : ℕ} (hk : 1 ≤ k) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ wordSpan B k)
    {lam : ℂ} (hlam : lam ≠ 0) {u : Fin n → ℂ} (hu : u ≠ 0) (hXu : X.mulVec u = lam • u)
    (z : Fin n → ℂ) :
    ∃ Y ∈ wordSpan B ((n - 1) * k), Y.mulVec u = z := by
  classical
  let ev : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun Y ↦ Y.mulVec u
      map_add' := fun Y₁ Y₂ ↦ Matrix.add_mulVec Y₁ Y₂ u
      map_smul' := fun c Y ↦ Matrix.smul_mulVec c Y u }
  let U : ℕ → Submodule ℂ (Fin n → ℂ) := fun t ↦ (wordSpan B (t * k)).map ev
  have hU0 : U 0 = Submodule.span ℂ ({u} : Set _) := by
    ext y
    simp only [U, zero_mul, wordSpan_zero, Submodule.mem_map, Submodule.mem_span_singleton, ev,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, by simp [Matrix.smul_mulVec, Matrix.one_mulVec]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c • 1, ⟨c, rfl⟩, by simp [Matrix.smul_mulVec, Matrix.one_mulVec]⟩
  have hU0_fin : Module.finrank ℂ (U 0) = 1 := by
    rw [hU0, finrank_span_singleton hu]
  have hU_step : ∀ t : ℕ, U t ≤ U (t + 1) := by
    intro t y hy
    rcases hy with ⟨Y, hY, rfl⟩
    refine ⟨lam⁻¹ • (Y * X), ?_, ?_⟩
    · have hYX : Y * X ∈ wordSpan B (t * k + k) := wordSpan_mul_wordSpan_le hY hX
      rw [show (t + 1) * k = t * k + k by ring]
      exact Submodule.smul_mem _ _ hYX
    · change (lam⁻¹ • (Y * X)).mulVec u = Y.mulVec u
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hXu, Matrix.mulVec_smul,
        smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have hU_mono : Monotone U := monotone_nat_of_le_succ hU_step
  have hU_stab : ∀ t : ℕ, U t = U (t + 1) → U t = ⊤ := by
    intro t heq
    have hshift : ∀ m : ℕ, U (t + m) = U t := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        apply le_antisymm _ (hU_mono (Nat.le_add_right t (m + 1)))
        rintro _ ⟨Z, hZ, rfl⟩
        rw [show t + (m + 1) = 1 + (t + m) by ring, Nat.add_mul, one_mul] at hZ
        have hstep : ∀ W ∈ wordSpan B (k + (t + m) * k), W.mulVec u ∈ U t := by
          intro W hW
          rw [wordSpan_def] at hW
          induction hW using Submodule.span_induction with
          | mem _ hw =>
            rcases hw with ⟨w, rfl⟩
            let w₁ : Fin k → Fin g := fun i ↦ w (Fin.castAdd ((t + m) * k) i)
            let w₂ : Fin ((t + m) * k) → Fin g := fun i ↦ w (Fin.natAdd k i)
            have hw_eq : wordProd B w = wordProd B w₁ * wordProd B w₂ := by
              rw [← wordProd_append]
              congr 1
              ext i
              refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp [w₁, w₂]
            change (wordProd B w).mulVec u ∈ U t
            rw [hw_eq, ← Matrix.mulVec_mulVec]
            have hmem₂ : (wordProd B w₂).mulVec u ∈ U t := by
              rw [← ih]
              exact ⟨wordProd B w₂, wordProd_mem_wordSpan B w₂, rfl⟩
            rcases hmem₂ with ⟨Y₂, hY₂, hY₂_eq⟩
            rw [← hY₂_eq]
            dsimp [ev]
            rw [Matrix.mulVec_mulVec]
            have hmem1 : (wordProd B w₁ * Y₂).mulVec u ∈ U (t + 1) := by
              refine ⟨wordProd B w₁ * Y₂, ?_, rfl⟩
              rw [show (t + 1) * k = k + t * k by ring]
              exact wordSpan_mul_wordSpan_le (wordProd_mem_wordSpan B w₁) hY₂
            rwa [← heq] at hmem1
          | zero => simp
          | add a b _ _ iha ihb =>
            change (a + b).mulVec u ∈ U t
            rw [Matrix.add_mulVec]
            exact Submodule.add_mem _ iha ihb
          | smul c a _ ih =>
            change (c • a).mulVec u ∈ U t
            rw [Matrix.smul_mulVec]
            exact Submodule.smul_mem _ c ih
        exact hstep Z hZ
    let m := max (wieLength B) 1
    have hmk : wieLength B ≤ m * k :=
      (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ hk)
    have htop_mk : wordSpan B (m * k) = ⊤ :=
      wordSpan_eq_top_of_two_le hn (wordSpan_wieLength_eq_top hB) hmk
    have hUm : U m = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨p, hp⟩ : ∃ p : Fin n, u p ≠ 0 := by
        by_contra h; push Not at h; exact hu (funext h)
      refine ⟨Matrix.vecMulVec ((u p)⁻¹ • y) (Pi.single p 1), htop_mk ▸ Submodule.mem_top, ?_⟩
      change (Matrix.vecMulVec ((u p)⁻¹ • y) (Pi.single p 1)).mulVec u = y
      rw [vecMulVec_mulVec]
      have hdot : dotProduct (Pi.single p 1) u = u p := by simp [dotProduct, Pi.single_apply]
      rw [hdot, smul_smul, mul_inv_cancel₀ hp, one_smul]
    have hle_top : U m ≤ U (t + m) := hU_mono (Nat.le_add_left m t)
    rw [hUm, hshift m] at hle_top
    exact top_unique hle_top
  have hUn1 : U (n - 1) = ⊤ := by
    by_contra hne
    have hstrict : ∀ t < n - 1, U t < U (t + 1) := by
      intro t ht
      refine lt_of_le_of_ne (hU_step t) fun heq ↦ ?_
      exact hne (top_unique ((hU_stab t heq) ▸ hU_mono (Nat.le_of_lt ht)))
    have hfin : ∀ t ≤ n - 1, t + 1 ≤ Module.finrank ℂ (U t) := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        have ht_lt : t < n - 1 := Nat.lt_of_succ_le ht
        have h1 := ih (Nat.le_of_lt ht_lt)
        have h2 := Submodule.finrank_lt_finrank_of_lt (hstrict t ht_lt)
        omega
    have h1 := hfin (n - 1) le_rfl
    have h2 : Module.finrank ℂ (U (n - 1)) < Module.finrank ℂ (Fin n → ℂ) :=
      Submodule.finrank_lt hne
    rw [Module.finrank_pi, Fintype.card_fin] at h2
    omega
  have hz : z ∈ U (n - 1) := hUn1 ▸ Submodule.mem_top
  rcases hz with ⟨Y, hY, hYz⟩
  exact ⟨Y, hY, hYz⟩

private lemma toLin'_pow_mulVec {M : Matrix (Fin n) (Fin n) ℂ} (m : ℕ) (z : Fin n → ℂ) :
    ((Matrix.toLin' M) ^ m) z = (M ^ m).mulVec z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have h1 : ((Matrix.toLin' M) ^ (m + 1)) z = ((Matrix.toLin' M) ^ m) (Matrix.toLin' M z) := by
      rw [pow_succ]; rfl
    rw [h1, ih]
    change (M ^ m).mulVec (M.mulVec z) = (M ^ (m + 1)).mulVec z
    rw [Matrix.mulVec_mulVec, ← pow_succ]

private lemma finrank_biSup_le_sum
    {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (F : Finset ℕ) (U : ℕ → Submodule ℂ E) :
    Module.finrank ℂ (⨆ x ∈ F, U x : Submodule ℂ E) ≤
      ∑ s ∈ F, Module.finrank ℂ (U s) := by
  induction F using Finset.induction with
  | empty =>
    have hbot : (⨆ x ∈ (∅ : Finset ℕ), U x : Submodule ℂ E) = ⊥ := by simp
    rw [hbot]; simp
  | insert a F' ha ih =>
    have hins : (⨆ x ∈ insert a F', U x : Submodule ℂ E) =
        U a ⊔ (⨆ x ∈ F', U x : Submodule ℂ E) := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun s hs ↦ ?_
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact le_sup_left
        · exact le_sup_of_le_right (le_biSup U hs')
      · refine sup_le (le_biSup U (Finset.mem_insert_self a F')) ?_
        exact iSup₂_le fun s hs ↦ le_biSup U (Finset.mem_insert_of_mem hs)
    rw [hins, Finset.sum_insert ha]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K := ℂ) (V := E)
      (U a) (⨆ x ∈ F', U x : Submodule ℂ E)
    omega

private lemma exists_le_card_mul_of_le_sum
    (F : Finset ℕ) (f : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hfin : N ≤ ∑ s ∈ F, f s) :
    ∃ s ∈ F, N ≤ F.card * f s := by
  by_contra hall
  push Not at hall
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp at hfin; omega
  · have hlt : ∑ s ∈ F, F.card * f s < ∑ _s ∈ F, N :=
      Finset.sum_lt_sum_of_nonempty hne hall
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
    have hcard : 0 < F.card := Finset.Nonempty.card_pos hne
    have hlt' : ∑ s ∈ F, f s < N := Nat.lt_of_mul_lt_mul_left hlt
    omega

private structure GeneralizedEigenspaceSetup (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) where
  T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)
  hT_def : T = Matrix.toLin' X
  V : Submodule ℂ (Fin n → ℂ)
  K : Submodule ℂ (Fin n → ℂ)
  hV_def : V = LinearMap.range (T ^ n)
  hK_def : K = LinearMap.ker (T ^ n)
  r : ℕ
  hr_def : r = Module.finrank ℂ V
  hr_pos : 1 ≤ r
  hr_le : r ≤ n
  hR_sub : LinearMap.range (T ^ (n - r)) = V
  hK_nr : LinearMap.ker (T ^ (n - r)) = K
  hdisj : V ⊓ K = ⊥
  hVK : IsCompl V K
  P : (Fin n → ℂ) →ₗ[ℂ] V
  hker_P : LinearMap.ker P = K
  hPV_left : ∀ v : V, P (V.subtype v) = v
  hsub_K : ∀ z : Fin n → ℂ, z - (P z : Fin n → ℂ) ∈ K
  eV : V ≃ₗ[ℂ] V
  hPT : ∀ z : Fin n → ℂ, P (T z) = eV (P z)
  Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] V)
  hΦ_apply : ∀ Y z, Φ Y z = P (Y.mulVec z)
  postEV : ((Fin n → ℂ) →ₗ[ℂ] V) ≃ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] V)
  hpostEV_apply : ∀ L, postEV L = eV.toLinearMap ∘ₗ L
  hΦ_X_mul : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Φ (X * Y) = postEV (Φ Y)
  hΦ_surj : Function.Surjective Φ

private noncomputable def mkGeneralizedEigenspaceSetup
    {X : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} (hlam : lam ≠ 0)
    {u : Fin n → ℂ} (hu : u ≠ 0) (hXu : X.mulVec u = lam • u) :
    GeneralizedEigenspaceSetup n X := by
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.toLin' X
  have hT_succ : ∀ (m : ℕ) (z : Fin n → ℂ), (T ^ (m + 1)) z = (T ^ m) (T z) := by
    intro m z; rw [pow_succ]; rfl
  have hT_succ' : ∀ (m : ℕ) (z : Fin n → ℂ), (T ^ (m + 1)) z = T ((T ^ m) z) := by
    intro m z; rw [pow_succ']; rfl
  have hT_add : ∀ (a b : ℕ) (z : Fin n → ℂ), (T ^ (a + b)) z = (T ^ a) ((T ^ b) z) := by
    intro a b z; rw [pow_add]; rfl
  have hR_anti : ∀ m : ℕ, LinearMap.range (T ^ (m + 1)) ≤ LinearMap.range (T ^ m) := by
    rintro m _ ⟨z, rfl⟩
    exact ⟨T z, (hT_succ m z).symm⟩
  have hR_map : ∀ m : ℕ, LinearMap.range (T ^ (m + 1)) = (LinearMap.range (T ^ m)).map T := by
    intro m; ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨z, rfl⟩; refine ⟨(T ^ m) z, ⟨z, rfl⟩, ?_⟩; exact (hT_succ' m z).symm
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, hT_succ' m z⟩
  have hR_stab : ∀ m : ℕ, LinearMap.range (T ^ (m + 1)) = LinearMap.range (T ^ m) →
      ∀ d : ℕ, LinearMap.range (T ^ (m + d)) = LinearMap.range (T ^ m) := by
    intro m hm d
    induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc, hR_map, ih, ← hR_map, hm]
  let V : Submodule ℂ (Fin n → ℂ) := LinearMap.range (T ^ n)
  let K : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (T ^ n)
  let r : ℕ := Module.finrank ℂ V
  have hT_pow_u : ∀ m : ℕ, (T ^ m) u = lam ^ m • u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hTu : T u = lam • u := hXu
      rw [hT_succ, hTu, map_smul, ih, smul_smul, pow_succ']
  have huV : u ∈ V := by
    refine ⟨(lam ^ n)⁻¹ • u, ?_⟩
    rw [map_smul, hT_pow_u, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hlam), one_smul]
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hu (funext fun i ↦ i.elim0)
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : Module.finrank ℂ V = 0 := by omega
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at hr0
    exact hu (hr0 u huV)
  have hr_le : r ≤ n := by
    have hle := Submodule.finrank_le V
    simpa [Module.finrank_pi, Fintype.card_fin] using hle
  have hR_pow_anti : ∀ a b : ℕ, a ≤ b → LinearMap.range (T ^ b) ≤ LinearMap.range (T ^ a) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc]; exact (hR_anti _).trans ih
  have hR_sub : LinearMap.range (T ^ (n - r)) = V := by
    by_contra hne
    have hstrict : ∀ m ≤ n - r,
        Module.finrank ℂ (LinearMap.range (T ^ (m + 1))) <
          Module.finrank ℂ (LinearMap.range (T ^ m)) := by
      intro m hm
      have hle_m : LinearMap.range (T ^ (m + 1)) ≤ LinearMap.range (T ^ m) := hR_anti m
      by_contra hnot
      have heq_m : LinearMap.range (T ^ (m + 1)) = LinearMap.range (T ^ m) :=
        Submodule.eq_of_le_of_finrank_eq hle_m
          (le_antisymm (Submodule.finrank_mono hle_m) (not_lt.mp hnot))
      have h1 := hR_stab m heq_m (n - r - m)
      have h2 := hR_stab m heq_m (n - m)
      rw [show m + (n - r - m) = n - r by omega] at h1
      rw [show m + (n - m) = n by omega] at h2
      exact hne (h1.trans h2.symm)
    have hdrop : ∀ m ≤ n - r + 1,
        Module.finrank ℂ (LinearMap.range (T ^ m)) + m ≤ n := by
      intro m hm
      induction m with
      | zero =>
        rw [pow_zero, LinearMap.range_eq_top.mpr Function.surjective_id, finrank_top,
          Module.finrank_pi, Fintype.card_fin]
        omega
      | succ m ih =>
        have h1 := ih (by omega)
        have h2 := hstrict m (by omega)
        omega
    have h1 := hdrop (n - r + 1) le_rfl
    have hle_nr : V ≤ LinearMap.range (T ^ (n - r + 1)) := hR_pow_anti (n - r + 1) n (by omega)
    have hfin_nr := Submodule.finrank_mono hle_nr
    change r ≤ Module.finrank ℂ (LinearMap.range (T ^ (n - r + 1))) at hfin_nr
    omega
  have hR_step_nr : LinearMap.range (T ^ (n - r + 1)) = LinearMap.range (T ^ (n - r)) :=
    le_antisymm (hR_anti _) (hR_sub ▸ hR_pow_anti (n - r + 1) n (by omega))
  have hR_2n : LinearMap.range (T ^ (2 * n)) = V := by
    have h2n_eq : T ^ (2 * n) = T ^ (n - r + (n + r)) := by congr 1; omega
    rw [h2n_eq, hR_stab (n - r) hR_step_nr (n + r), hR_sub]
  have hker_eq : ∀ {a b : ℕ}, a ≤ b → LinearMap.range (T ^ a) = LinearMap.range (T ^ b) →
      LinearMap.ker (T ^ a) = LinearMap.ker (T ^ b) := by
    intro a b hab hreq
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · intro z hz
      rw [LinearMap.mem_ker] at hz ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Nat.add_comm a d, hT_add, hz, map_zero]
    · have h1 := LinearMap.finrank_range_add_finrank_ker (T ^ a)
      have h2 := LinearMap.finrank_range_add_finrank_ker (T ^ b)
      rw [hreq] at h1
      omega
  have hK_nr : LinearMap.ker (T ^ (n - r)) = K := hker_eq (Nat.sub_le n r) hR_sub
  have hK_2n : LinearMap.ker (T ^ (2 * n)) = K := (hker_eq (by omega) hR_2n.symm).symm
  have hdisj : V ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨⟨x, rfl⟩, hyK⟩
    change (T ^ n) ((T ^ n) x) = 0 at hyK
    have hx2n : x ∈ LinearMap.ker (T ^ (2 * n)) := by
      rw [LinearMap.mem_ker]
      have h2n_eq : T ^ (2 * n) = T ^ (n + n) := by congr 1; omega
      rw [h2n_eq, hT_add]
      exact hyK
    rw [hK_2n, LinearMap.mem_ker] at hx2n
    rw [hx2n, Submodule.mem_bot]
  have hVK : IsCompl V K := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨hdisj, ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V K
    have hrk := LinearMap.finrank_range_add_finrank_ker (T ^ n)
    rw [hdisj, finrank_bot, add_zero] at hsum
    rw [hsum, hrk]
  have hVK' : IsCompl (LinearMap.range V.subtype) K := by
    simpa [Submodule.range_subtype] using hVK
  let P : (Fin n → ℂ) →ₗ[ℂ] V :=
    LinearMap.linearProjOfIsCompl K V.subtype V.injective_subtype hVK'
  have hker_P : LinearMap.ker P = K :=
    LinearMap.ker_linearProjOfIsCompl K V.subtype V.injective_subtype hVK'
  have hsub_K : ∀ z : Fin n → ℂ, z - (P z : Fin n → ℂ) ∈ K := by
    intro z
    rw [← hker_P, LinearMap.mem_ker, map_sub]
    change P z - P (V.subtype (P z)) = 0
    rw [LinearMap.linearProjOfIsCompl_apply_left, sub_self]
  have hTV : ∀ y ∈ V, T y ∈ V := by
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, by rw [← hT_succ', hT_succ]⟩
  have hTK : ∀ y ∈ K, T y ∈ K := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    rw [← hT_succ, hT_succ', hy, map_zero]
  let TV : V →ₗ[ℂ] V := T.restrict hTV
  have hTV_inj : Function.Injective TV := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, hyV⟩ hy0
    have hTy : T y = 0 := Subtype.ext_iff.mp hy0
    have hyK : y ∈ K := by
      rw [LinearMap.mem_ker]
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [hT_succ, hTy, map_zero]
    have hy_bot : y ∈ V ⊓ K := ⟨hyV, hyK⟩
    rw [hdisj, Submodule.mem_bot] at hy_bot
    exact Subtype.ext hy_bot
  let eV : V ≃ₗ[ℂ] V := LinearEquiv.ofInjectiveEndo TV hTV_inj
  have hPT : ∀ z : Fin n → ℂ, P (T z) = eV (P z) := by
    intro z
    have hz : z = V.subtype (P z) + (z - (P z : Fin n → ℂ)) := by simp
    conv_lhs => rw [hz, map_add, map_add]
    have h1 : P (T (V.subtype (P z))) = eV (P z) := by
      have hTV_eq : T (V.subtype (P z)) = V.subtype (eV (P z)) := by
        simp [eV, TV, LinearEquiv.coe_ofInjectiveEndo]
      rw [hTV_eq, LinearMap.linearProjOfIsCompl_apply_left]
    have h2 : P (T (z - (P z : Fin n → ℂ))) = 0 :=
      LinearMap.mem_ker.mp (hker_P ▸ hTK _ (hsub_K z))
    rw [h1, h2, add_zero]
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] V) :=
    { toFun := fun Y ↦ P ∘ₗ Matrix.toLin' Y
      map_add' := fun Y₁ Y₂ ↦ by ext z; simp
      map_smul' := fun c Y ↦ by ext z; simp }
  let postEV : ((Fin n → ℂ) →ₗ[ℂ] V) ≃ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] V) :=
    { toFun := fun L ↦ eV.toLinearMap ∘ₗ L
      invFun := fun L ↦ eV.symm.toLinearMap ∘ₗ L
      left_inv := fun L ↦ by ext z; simp
      right_inv := fun L ↦ by ext z; simp
      map_add' := fun L₁ L₂ ↦ by ext z; simp
      map_smul' := fun c L ↦ by ext z; simp }
  have hΦ_X_mul : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Φ (X * Y) = postEV (Φ Y) := by
    intro Y
    refine LinearMap.ext fun z ↦ ?_
    change P ((X * Y).mulVec z) = eV (P (Y.mulVec z))
    rw [← Matrix.mulVec_mulVec]
    exact hPT (Y.mulVec z)
  have hΦ_surj : Function.Surjective Φ := by
    intro L
    let M₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (L (Pi.single j 1) : Fin n → ℂ) i
    have hM₀_mul : ∀ z : Fin n → ℂ, M₀.mulVec z = (L z : Fin n → ℂ) := by
      intro z
      have hz : z = ∑ j : Fin n, z j • Pi.single j (1 : ℂ) := by
        ext i; simp [Pi.single_apply]
      conv_rhs => rw [hz, map_sum]
      ext i
      simp [M₀, Matrix.mulVec, dotProduct, mul_comm]
    refine ⟨M₀, LinearMap.ext fun z ↦ ?_⟩
    change P (M₀.mulVec z) = L z
    rw [hM₀_mul z]
    exact LinearMap.linearProjOfIsCompl_apply_left K V.subtype V.injective_subtype hVK' (L z)
  exact
    { T := T
      hT_def := rfl
      V := V
      K := K
      hV_def := rfl
      hK_def := rfl
      r := r
      hr_def := rfl
      hr_pos := hr_pos
      hr_le := hr_le
      hR_sub := hR_sub
      hK_nr := hK_nr
      hdisj := hdisj
      hVK := hVK
      P := P
      hker_P := hker_P
      hPV_left := fun v ↦
        LinearMap.linearProjOfIsCompl_apply_left K V.subtype V.injective_subtype hVK' v
      hsub_K := hsub_K
      eV := eV
      hPT := hPT
      Φ := Φ
      hΦ_apply := fun Y z ↦ rfl
      postEV := postEV
      hpostEV_apply := fun _ ↦ rfl
      hΦ_X_mul := hΦ_X_mul
      hΦ_surj := hΦ_surj }

private lemma wordSpan_map_step_eq_top (hn : 2 ≤ n)
    {B : Fin g → Matrix (Fin n) (Fin n) ℂ} (hB : IsWieGeneratingSystem B)
    {step : ℕ} (hstep : 1 ≤ step) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ wordSpan B step)
    (G : GeneralizedEigenspaceSetup n X) (s : ℕ) :
    (wordSpan B (s + (n * G.r - Module.finrank ℂ ((wordSpan B s).map G.Φ)) * step)).map G.Φ =
      ⊤ := by
  classical
  let U : ℕ → Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V) :=
    fun t ↦ (wordSpan B (s + t * step)).map G.Φ
  have hΦ_mul : ∀ (A B₀ : Matrix (Fin n) (Fin n) ℂ),
      G.Φ (A * B₀) = (G.Φ A) ∘ₗ Matrix.toLin' B₀ := by
    intro A B₀
    refine LinearMap.ext fun z ↦ ?_
    rw [G.hΦ_apply, LinearMap.comp_apply, G.hΦ_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  have hU_step : ∀ t : ℕ, (U t).map G.postEV.toLinearMap ≤ U (t + 1) := by
    rintro t _ ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    refine ⟨X * Y, ?_, ?_⟩
    · rw [show s + (t + 1) * step = step + (s + t * step) by ring]
      exact wordSpan_mul_wordSpan_le hX hY
    · rw [G.hΦ_X_mul Y]; rfl
  have hU_fin_mono : ∀ t : ℕ, Module.finrank ℂ (U t) ≤ Module.finrank ℂ (U (t + 1)) := by
    intro t
    have hfeq :=
      (Submodule.equivMapOfInjective G.postEV.toLinearMap G.postEV.injective (U t)).finrank_eq
    rw [hfeq]
    exact Submodule.finrank_mono (hU_step t)
  have hU_stab : ∀ t : ℕ, Module.finrank ℂ (U (t + 1)) ≤ Module.finrank ℂ (U t) → U t = ⊤ := by
    intro t hle_fin
    have heq_step : (U t).map G.postEV.toLinearMap = U (t + 1) := by
      refine Submodule.eq_of_le_of_finrank_eq (K := ℂ) (V := (Fin n → ℂ) →ₗ[ℂ] G.V)
        (hU_step t) ?_
      have hfeq :=
        (Submodule.equivMapOfInjective G.postEV.toLinearMap G.postEV.injective (U t)).finrank_eq
      rw [← hfeq]
      exact le_antisymm (hU_fin_mono t) hle_fin
    have hshift : ∀ m : ℕ, U (t + m) ≤ (U t).map ((G.postEV.toLinearMap) ^ m) := by
      intro m
      induction m with
      | zero =>
        intro x hx
        exact ⟨x, hx, by simp⟩
      | succ m ih =>
        rintro _ ⟨Z, hZ, rfl⟩
        rw [show t + (m + 1) = (t + m) + 1 by ring, Nat.add_mul, one_mul, ← Nat.add_assoc] at hZ
        rw [wordSpan_def] at hZ
        induction hZ using Submodule.span_induction with
        | mem _ hw =>
          rcases hw with ⟨w, rfl⟩
          let w₁ : Fin (s + (t + m) * step) → Fin g := fun i ↦ w (Fin.castAdd step i)
          let w₂ : Fin step → Fin g := fun i ↦ w (Fin.natAdd (s + (t + m) * step) i)
          have hw_eq : wordProd B w = wordProd B w₁ * wordProd B w₂ := by
            rw [← wordProd_append]
            congr 1
            ext i
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp [w₁, w₂]
          rw [hw_eq, hΦ_mul]
          have hmem1 : G.Φ (wordProd B w₁) ∈ (U t).map ((G.postEV.toLinearMap) ^ m) :=
            ih ⟨wordProd B w₁, wordProd_mem_wordSpan B w₁, rfl⟩
          rcases hmem1 with ⟨L₁, hL₁, hL₁_eq⟩
          rcases hL₁ with ⟨Y₁, hY₁, rfl⟩
          have hpow_apply : ∀ (q : ℕ) (L : (Fin n → ℂ) →ₗ[ℂ] G.V),
              ((G.postEV.toLinearMap) ^ q) L = (G.eV.toLinearMap ^ q) ∘ₗ L := by
            intro q L
            induction q with
            | zero => refine LinearMap.ext fun z ↦ rfl
            | succ q ihq =>
              refine LinearMap.ext fun z ↦ ?_
              have h1 : ((G.postEV.toLinearMap) ^ (q + 1)) L z =
                  G.eV (((G.postEV.toLinearMap) ^ q) L z) := by
                rw [pow_succ']
                change G.postEV (((G.postEV.toLinearMap) ^ q) L) z = _
                rw [G.hpostEV_apply]
                rfl
              have h2 : ((G.eV.toLinearMap ^ (q + 1)) ∘ₗ L) z =
                  G.eV ((G.eV.toLinearMap ^ q) (L z)) := by
                rw [LinearMap.comp_apply, pow_succ']; rfl
              rw [h1, h2, ihq]
              rfl
          rw [← hL₁_eq, hpow_apply m (G.Φ Y₁)]
          have hassoc : ((G.eV.toLinearMap ^ m) ∘ₗ G.Φ Y₁) ∘ₗ Matrix.toLin' (wordProd B w₂) =
              (G.eV.toLinearMap ^ m) ∘ₗ G.Φ (Y₁ * wordProd B w₂) := by
            rw [hΦ_mul, LinearMap.comp_assoc]
          rw [hassoc]
          have hmem_succ : G.Φ (Y₁ * wordProd B w₂) ∈ U (t + 1) := by
            refine ⟨Y₁ * wordProd B w₂, ?_, rfl⟩
            rw [show s + (t + 1) * step = (s + t * step) + step by ring]
            exact wordSpan_mul_wordSpan_le hY₁ (wordProd_mem_wordSpan B w₂)
          rw [← heq_step] at hmem_succ
          rcases hmem_succ with ⟨L₀, hL₀, hL₀_eq⟩
          refine ⟨L₀, hL₀, ?_⟩
          have hpow_m1 : ((G.postEV.toLinearMap) ^ (m + 1)) L₀ =
              ((G.postEV.toLinearMap) ^ m) (G.postEV.toLinearMap L₀) := by
            rw [pow_succ]; rfl
          rw [hpow_m1, hL₀_eq, hpow_apply m (G.Φ (Y₁ * wordProd B w₂))]
        | zero => simp
        | add a b _ _ iha ihb =>
          rw [map_add]
          exact Submodule.add_mem _ iha ihb
        | smul c a _ ih =>
          rw [map_smul]
          exact Submodule.smul_mem _ c ih
    let m := max (wieLength B) 1
    have hmk : wieLength B ≤ s + (t + m) * step := by
      have h1 : wieLength B ≤ m := le_max_left _ _
      have h2 : m ≤ m * step := Nat.le_mul_of_pos_right m hstep
      have h3 : m * step ≤ s + (t + m) * step := by rw [Nat.add_mul]; omega
      exact h1.trans (h2.trans h3)
    have htop_mk : wordSpan B (s + (t + m) * step) = ⊤ :=
      wordSpan_eq_top_of_two_le hn (wordSpan_wieLength_eq_top hB) hmk
    have hUtm : U (t + m) = ⊤ := by
      rw [eq_top_iff]
      intro L _
      obtain ⟨M, rfl⟩ := G.hΦ_surj L
      exact ⟨M, htop_mk ▸ Submodule.mem_top, rfl⟩
    have hmap_top : (U t).map ((G.postEV.toLinearMap) ^ m) = ⊤ :=
      top_unique (hUtm ▸ hshift m)
    have hinj_pow : Function.Injective ((G.postEV.toLinearMap) ^ m) := by
      induction m with
      | zero => simp [Function.injective_id]
      | succ m ih =>
        rw [pow_succ]
        exact ih.comp G.postEV.injective
    refine Submodule.eq_top_of_finrank_eq (K := ℂ) (V := (Fin n → ℂ) →ₗ[ℂ] G.V) ?_
    have hfin_map :=
      (Submodule.equivMapOfInjective ((G.postEV.toLinearMap) ^ m) hinj_pow (U t)).finrank_eq
    rw [hmap_top, finrank_top] at hfin_map
    exact hfin_map
  let d := Module.finrank ℂ (U 0)
  have hd_le : d ≤ n * G.r := by
    have hle := Submodule.finrank_le (U 0)
    rw [Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin, ← G.hr_def] at hle
    exact hle
  have hU_top : U (n * G.r - d) = ⊤ := by
    by_contra hne
    have hstrict : ∀ t < n * G.r - d, Module.finrank ℂ (U t) < Module.finrank ℂ (U (t + 1)) := by
      intro t ht
      by_contra hle
      rw [not_lt] at hle
      have htop := hU_stab t hle
      have hmono : ∀ a b : ℕ, a ≤ b → Module.finrank ℂ (U a) ≤ Module.finrank ℂ (U b) := by
        intro a b hab
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction q with
        | zero => simp
        | succ q ih =>
          rw [← Nat.add_assoc]
          exact (ih (Nat.le_add_right a q)).trans (hU_fin_mono (a + q))
      have hfin_eq : Module.finrank ℂ (U (n * G.r - d)) =
          Module.finrank ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V) := by
        apply le_antisymm (Submodule.finrank_le _)
        have h1 := hmono t (n * G.r - d) (Nat.le_of_lt ht)
        rw [htop, finrank_top] at h1
        exact h1
      exact hne
        (Submodule.eq_top_of_finrank_eq (K := ℂ) (V := (Fin n → ℂ) →ₗ[ℂ] G.V) hfin_eq)
    have hfin_ge : ∀ t ≤ n * G.r - d, d + t ≤ Module.finrank ℂ (U t) := by
      intro t ht
      induction t with
      | zero => simp [d]
      | succ t ih =>
        have ht_lt : t < n * G.r - d := Nat.lt_of_succ_le ht
        have h1 := ih (Nat.le_of_lt ht_lt)
        have h2 := hstrict t ht_lt
        omega
    have h1 := hfin_ge (n * G.r - d) le_rfl
    have h2 : Module.finrank ℂ (U (n * G.r - d)) <
        Module.finrank ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V) :=
      Submodule.finrank_lt (K := ℂ) (V := (Fin n → ℂ) →ₗ[ℂ] G.V) hne
    rw [Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin, ← G.hr_def] at h2
    change d + (n * G.r - d) ≤ Module.finrank ℂ (U (n * G.r - d)) at h1
    omega
  have hs0 : s + 0 * step = s := by ring
  have hd0 : Module.finrank ℂ (U 0) = Module.finrank ℂ ((wordSpan B s).map G.Φ) := by
    change Module.finrank ℂ ((wordSpan B (s + 0 * step)).map G.Φ) =
      Module.finrank ℂ ((wordSpan B s).map G.Φ)
    rw [hs0]
  rw [← hd0]
  exact hU_top

private lemma wordSpan_eq_top_of_step_and_base (hn : 2 ≤ n)
    {B : Fin g → Matrix (Fin n) (Fin n) ℂ} (hB : IsWieGeneratingSystem B)
    {step : ℕ} (hstep : 1 ≤ step) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ wordSpan B step)
    {lam : ℂ} (hlam : lam ≠ 0) {u : Fin n → ℂ} (hu : u ≠ 0) (hXu : X.mulVec u = lam • u)
    (G : GeneralizedEigenspaceSetup n X) (huV : u ∈ G.V) (s : ℕ) :
    let d := Module.finrank ℂ ((wordSpan B s).map G.Φ)
    1 ≤ d →
    (G.r = n → wordSpan B (s + (n * n - d) * step) = ⊤) ∧
    (G.r < n → wordSpan B ((n - 1) * step + ((n - G.r) * step + (s + (n * G.r - d) * step))) =
      ⊤) := by
  intro d hd1
  have hUt0 : (wordSpan B (s + (n * G.r - d) * step)).map G.Φ = ⊤ :=
    wordSpan_map_step_eq_top hn hB hstep hX G s
  refine ⟨fun hrn ↦ ?_, fun hr_lt ↦ ?_⟩
  · have hV_top : G.V = ⊤ := Submodule.eq_top_of_finrank_eq
      (by simpa [← G.hr_def, Module.finrank_pi, Fintype.card_fin] using hrn)
    have hK_bot : G.K = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      have hsum := Submodule.finrank_add_eq_of_isCompl G.hVK
      rw [← G.hr_def, hrn, Module.finrank_pi, Fintype.card_fin] at hsum
      omega
    refine span_eq_top_of_vecMulVec_mem fun i j ↦ ?_
    let Lij : (Fin n → ℂ) →ₗ[ℂ] G.V :=
      { toFun := fun z ↦ ⟨z j • Pi.single i (1 : ℂ), hV_top ▸ Submodule.mem_top⟩
        map_add' := fun z₁ z₂ ↦ Subtype.ext (by ext a; simp [add_mul])
        map_smul' := fun c z ↦ Subtype.ext (by ext a; simp [mul_assoc]) }
    have hexp : s + (n * n - d) * step = s + (n * G.r - d) * step := by rw [hrn]
    have hLij : Lij ∈ (wordSpan B (s + (n * n - d) * step)).map G.Φ := by
      rw [hexp]
      exact hUt0 ▸ Submodule.mem_top
    rcases hLij with ⟨Y, hY, hYL⟩
    have hY_eq : Y = Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
      refine matrix_eq_of_mulVec_eq fun z ↦ ?_
      have hsub : Y.mulVec z - (G.P (Y.mulVec z) : Fin n → ℂ) ∈ G.K := G.hsub_K (Y.mulVec z)
      rw [hK_bot, Submodule.mem_bot, sub_eq_zero] at hsub
      have hP_eq : (G.P (Y.mulVec z) : Fin n → ℂ) = z j • Pi.single i (1 : ℂ) := by
        have h1 : (G.Φ Y z : Fin n → ℂ) = (Lij z : Fin n → ℂ) :=
          congrArg Subtype.val (LinearMap.congr_fun hYL z)
        rwa [G.hΦ_apply] at h1
      rw [hsub, hP_eq, vecMulVec_mulVec]
      have hdot : dotProduct (Pi.single j (1 : ℂ)) z = z j := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot]
    exact hY_eq ▸ hY
  · refine span_eq_top_of_vecMulVec_mem fun i j ↦ ?_
    let Lj : (Fin n → ℂ) →ₗ[ℂ] G.V :=
      { toFun := fun z ↦ ⟨z j • u, Submodule.smul_mem G.V (z j) huV⟩
        map_add' := fun z₁ z₂ ↦ Subtype.ext (by ext a; simp [add_mul])
        map_smul' := fun c z ↦ Subtype.ext (by ext a; simp [mul_assoc]) }
    have hLj : Lj ∈ (wordSpan B (s + (n * G.r - d) * step)).map G.Φ :=
      hUt0 ▸ Submodule.mem_top
    rcases hLj with ⟨Y, hY, hYL⟩
    obtain ⟨Y₁, hY₁, hY₁u⟩ := wordSpan_mulVec_eq_top_of_eigenvector hn hB hstep hX hlam hu hXu
      ((lam ^ (n - G.r))⁻¹ • Pi.single i (1 : ℂ))
    have hXnr : X ^ (n - G.r) ∈ wordSpan B ((n - G.r) * step) :=
      wordSpan_pow_mem (by omega) hX
    have hprod_mem : Y₁ * (X ^ (n - G.r) * Y) ∈
        wordSpan B ((n - 1) * step + ((n - G.r) * step + (s + (n * G.r - d) * step))) :=
      wordSpan_mul_wordSpan_le hY₁ (wordSpan_mul_wordSpan_le hXnr hY)
    have hprod_eq : Y₁ * (X ^ (n - G.r) * Y) =
        Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
      refine matrix_eq_of_mulVec_eq fun z ↦ ?_
      have hsub : Y.mulVec z - (G.P (Y.mulVec z) : Fin n → ℂ) ∈ G.K := G.hsub_K (Y.mulVec z)
      rw [← G.hK_nr, LinearMap.mem_ker, map_sub, sub_eq_zero, G.hT_def] at hsub
      have hP_eq : (G.P (Y.mulVec z) : Fin n → ℂ) = z j • u := by
        have h1 : (G.Φ Y z : Fin n → ℂ) = (Lj z : Fin n → ℂ) :=
          congrArg Subtype.val (LinearMap.congr_fun hYL z)
        rwa [G.hΦ_apply] at h1
      have hT_pow_u : ∀ m : ℕ, ((Matrix.toLin' X) ^ m) u = lam ^ m • u := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 : ((Matrix.toLin' X) ^ (m + 1)) u =
              ((Matrix.toLin' X) ^ m) (Matrix.toLin' X u) := by
            rw [pow_succ]; rfl
          have hTu : Matrix.toLin' X u = lam • u := hXu
          rw [h1, hTu, map_smul, ih, smul_smul, pow_succ']
      have hXnrY : (X ^ (n - G.r) * Y).mulVec z = (z j * lam ^ (n - G.r)) • u := by
        rw [← Matrix.mulVec_mulVec, ← toLin'_pow_mulVec, hsub, hP_eq, map_smul,
          hT_pow_u (n - G.r), smul_smul]
      rw [← Matrix.mulVec_mulVec, hXnrY, Matrix.mulVec_smul, hY₁u, smul_smul,
        mul_assoc, mul_inv_cancel₀ (pow_ne_zero (n - G.r) hlam), mul_one, vecMulVec_mulVec]
      have hdot : dotProduct (Pi.single j (1 : ℂ)) z = z j := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot]
    exact hprod_eq ▸ hprod_mem

private lemma wordSpan_eq_top_of_nonnilpotent_le (hn : 2 ≤ n)
    {B : Fin g → Matrix (Fin n) (Fin n) ℂ} (hB : IsWieGeneratingSystem B)
    {k : ℕ} (hk : 1 ≤ k) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ wordSpan B k)
    {lam : ℂ} (hlam : lam ≠ 0) {u : Fin n → ℂ} (hu : u ≠ 0) (hXu : X.mulVec u = lam • u)
    (hk_le : k ≤ genLength B) :
    ∃ L ≤ (n ^ 2 + n) * genLength B, wordSpan B L = ⊤ := by
  classical
  let G := mkGeneralizedEigenspaceSetup hlam hu hXu
  have huV : u ∈ G.V := by
    rw [G.hV_def]
    refine ⟨(lam ^ n)⁻¹ • u, ?_⟩
    have hT_pow_u : ∀ m : ℕ, (G.T ^ m) u = lam ^ m • u := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : (G.T ^ (m + 1)) u = (G.T ^ m) (G.T u) := by rw [pow_succ]; rfl
        have hTu : G.T u = lam • u := by rw [G.hT_def]; exact hXu
        rw [h1, hTu, map_smul, ih, smul_smul, pow_succ']
    rw [map_smul, hT_pow_u, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hlam), one_smul]
  have hd0 : 1 ≤ Module.finrank ℂ ((wordSpan B 0).map G.Φ) := by
    have hP_ne : G.Φ 1 ≠ 0 := by
      intro h0
      have hu0 : G.P u = 0 := by
        have h1 : G.Φ 1 u = G.P ((1 : Matrix (Fin n) (Fin n) ℂ).mulVec u) := G.hΦ_apply 1 u
        rw [LinearMap.congr_fun h0 u, LinearMap.zero_apply] at h1
        simpa [Matrix.one_mulVec] using h1.symm
      have hu_eq : G.P (G.V.subtype ⟨u, huV⟩) = ⟨u, huV⟩ := G.hPV_left ⟨u, huV⟩
      change G.P u = ⟨u, huV⟩ at hu_eq
      rw [hu_eq] at hu0
      exact hu (Subtype.ext_iff.mp hu0)
    have h1_mem : G.Φ 1 ∈ (wordSpan B 0).map G.Φ :=
      ⟨1, by rw [wordSpan_zero]; exact Submodule.subset_span (Set.mem_singleton 1), rfl⟩
    by_contra h0
    have hfin0 : Module.finrank ℂ ((wordSpan B 0).map G.Φ) = 0 := by omega
    rw [Submodule.finrank_eq_zero (R := ℂ) (M := (Fin n → ℂ) →ₗ[ℂ] G.V),
      Submodule.eq_bot_iff] at hfin0
    exact hP_ne (hfin0 _ h1_mem)
  rcases wordSpan_eq_top_of_step_and_base hn hB hk hX hlam hu hXu G huV 0 hd0 with ⟨hr_eq, hr_lt⟩
  rcases eq_or_lt_of_le G.hr_le with hrn | hr_lt_n
  · refine ⟨0 + (n * n - Module.finrank ℂ ((wordSpan B 0).map G.Φ)) * k, ?_, hr_eq hrn⟩
    have h1 : n * n - Module.finrank ℂ ((wordSpan B 0).map G.Φ) ≤ n ^ 2 + n := by
      rw [sq]; omega
    rw [zero_add]
    exact Nat.mul_le_mul h1 hk_le
  · refine ⟨(n - 1) * k + ((n - G.r) * k +
        (0 + (n * G.r - Module.finrank ℂ ((wordSpan B 0).map G.Φ)) * k)), ?_, hr_lt hr_lt_n⟩
    have hcoef : (n - 1) + (n - G.r) +
        (n * G.r - Module.finrank ℂ ((wordSpan B 0).map G.Φ)) ≤ n ^ 2 + n := by
      have h1 : n * G.r ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
      have h2 : n * (n - 1) = n ^ 2 - n := by rw [Nat.mul_sub_left_distrib, mul_one, sq]
      have h3 : n ≤ n ^ 2 := by nlinarith
      omega
    have hlen_eq : (n - 1) * k + ((n - G.r) * k +
        (0 + (n * G.r - Module.finrank ℂ ((wordSpan B 0).map G.Φ)) * k)) =
        ((n - 1) + (n - G.r) +
          (n * G.r - Module.finrank ℂ ((wordSpan B 0).map G.Φ))) * k := by
      ring
    rw [hlen_eq]
    exact Nat.mul_le_mul hcoef hk_le

private lemma wordSpan_eq_top_of_nonnilpotent_traceZero (hn : 2 ≤ n)
    {B : Fin g → Matrix (Fin n) (Fin n) ℂ} (hB : IsWieGeneratingSystem B)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ wordSpan B (genLength B + 1))
    {lam : ℂ} (hlam : lam ≠ 0) {u : Fin n → ℂ} (hu : u ≠ 0) (hXu : X.mulVec u = lam • u)
    (htr0 : ∀ m ∈ Finset.Icc 1 (genLength B), ∀ Y ∈ wordSpan B m, Matrix.trace Y = 0) :
    ∃ L ≤ (n ^ 2 + n) * genLength B, wordSpan B L = ⊤ := by
  classical
  have hgen : IsGeneratingSystem B := isWieGeneratingSystem_imp_isGeneratingSystem hB
  set ℓ := genLength B
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    have htop0 : cumulWordSpan B 0 = ⊤ := hℓ0 ▸ cumulWordSpan_genLength_eq_top hgen
    have hfin := congrArg (fun S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) ↦
      Module.finrank ℂ S) htop0
    rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one] at hfin
    have h0' : Module.finrank ℂ (cumulWordSpan B 0) ≤ 1 := by
      rw [cumulWordSpan_def]
      have hle0 : (⨆ k ≤ 0, wordSpan B k) ≤ wordSpan B 0 :=
        iSup₂_le fun k (hk : k ≤ 0) ↦ by
          obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
          exact le_rfl
      refine (Submodule.finrank_mono hle0).trans ?_
      rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
    nlinarith
  let G := mkGeneralizedEigenspaceSetup hlam hu hXu
  have huV : u ∈ G.V := by
    rw [G.hV_def]
    refine ⟨(lam ^ n)⁻¹ • u, ?_⟩
    have hT_pow_u : ∀ m : ℕ, (G.T ^ m) u = lam ^ m • u := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : (G.T ^ (m + 1)) u = (G.T ^ m) (G.T u) := by rw [pow_succ]; rfl
        have hTu : G.T u = lam • u := by rw [G.hT_def]; exact hXu
        rw [h1, hTu, map_smul, ih, smul_smul, pow_succ']
    rw [map_smul, hT_pow_u, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hlam), one_smul]
  have hcumul_split : cumulWordSpan B ℓ =
      wordSpan B 0 ⊔ ⨆ s ∈ Finset.Icc 1 ℓ, wordSpan B s := by
    rw [cumulWordSpan_def]
    apply le_antisymm
    · refine iSup₂_le fun m hm ↦ ?_
      cases m with
      | zero => exact le_sup_left
      | succ m =>
        exact le_sup_of_le_right
          (le_biSup (fun s ↦ wordSpan B s) (Finset.mem_Icc.mpr ⟨by omega, hm⟩))
    · refine sup_le (wordSpan_le_cumulWordSpan B (Nat.zero_le ℓ)) ?_
      exact iSup₂_le fun s hs ↦ wordSpan_le_cumulWordSpan B (Finset.mem_Icc.mp hs).2
  have hcard_Icc : (Finset.Icc 1 ℓ).card = ℓ := by simp
  have hbiSup_le : ∀ (U₀ : ℕ → Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V)) (F : Finset ℕ),
      Module.finrank ℂ (⨆ s ∈ F, U₀ s : Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V)) ≤
        ∑ s ∈ F, Module.finrank ℂ (U₀ s) := by
    intro U₀ F₀
    induction F₀ using Finset.induction with
    | empty =>
      have hbot : (⨆ s ∈ (∅ : Finset ℕ), U₀ s : Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V)) = ⊥ := by
        simp
      rw [hbot]; simp
    | insert a F' ha ih =>
      have hins : (⨆ s ∈ insert a F', U₀ s : Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V)) =
          U₀ a ⊔ (⨆ s ∈ F', U₀ s : Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V)) := by
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun s hs ↦ ?_
          rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact le_sup_left
          · exact le_sup_of_le_right (le_biSup U₀ hs')
        · refine sup_le (le_biSup U₀ (Finset.mem_insert_self a F')) ?_
          exact iSup₂_le fun s hs ↦ le_biSup U₀ (Finset.mem_insert_of_mem hs)
      rw [hins, Finset.sum_insert ha]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        (K := ℂ) (V := (Fin n → ℂ) →ₗ[ℂ] G.V)
        (U₀ a) (⨆ s ∈ F', U₀ s : Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V))
      omega
  rcases eq_or_lt_of_le G.hr_le with hrn | hr_lt_n
  · have hK_bot : G.K = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      have hsum := Submodule.finrank_add_eq_of_isCompl G.hVK
      rw [← G.hr_def, hrn, Module.finrank_pi, Fintype.card_fin] at hsum
      omega
    have hΦ_inj : Function.Injective G.Φ := by
      rw [injective_iff_map_eq_zero]
      intro Y hY
      refine matrix_eq_of_mulVec_eq fun z ↦ ?_
      have hsub : Y.mulVec z - (G.P (Y.mulVec z) : Fin n → ℂ) ∈ G.K := G.hsub_K (Y.mulVec z)
      rw [hK_bot, Submodule.mem_bot, sub_eq_zero] at hsub
      have hP0 : G.P (Y.mulVec z) = 0 := LinearMap.congr_fun hY z
      rw [hsub, hP0, ZeroMemClass.coe_zero, Matrix.zero_mulVec]
    let W_biSup : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      ⨆ s ∈ Finset.Icc 1 ℓ, wordSpan B s
    let U₀ : ℕ → Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V) := fun s ↦ (wordSpan B s).map G.Φ
    have hfin_biSup : n ^ 2 - 1 ≤
        Module.finrank ℂ (⨆ s ∈ Finset.Icc 1 ℓ, U₀ s : Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V)) := by
      have hmap_eq : W_biSup.map G.Φ = ⨆ s ∈ Finset.Icc 1 ℓ, U₀ s := by
        simp only [W_biSup, U₀, Submodule.map_iSup]
      rw [← hmap_eq, ← (Submodule.equivMapOfInjective G.Φ hΦ_inj W_biSup).finrank_eq]
      have htop_c := cumulWordSpan_genLength_eq_top hgen
      change cumulWordSpan B ℓ = ⊤ at htop_c
      rw [hcumul_split] at htop_c
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (wordSpan B 0) W_biSup
      rw [htop_c, finrank_top, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one, ← sq] at hsum
      have h0 : Module.finrank ℂ (wordSpan B 0) ≤ 1 := by
        rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
      omega
    have hN1 : 1 ≤ n ^ 2 - 1 := by
      have h4 : 4 ≤ n ^ 2 := by nlinarith
      omega
    obtain ⟨s, hs, hld⟩ := exists_le_card_mul_of_le_sum (Finset.Icc 1 ℓ)
      (fun s ↦ Module.finrank ℂ (U₀ s)) hN1 (hfin_biSup.trans (hbiSup_le U₀ (Finset.Icc 1 ℓ)))
    rw [hcard_Icc] at hld
    have hs_le : s ≤ ℓ := (Finset.mem_Icc.mp hs).2
    set ds := Module.finrank ℂ ((wordSpan B s).map G.Φ)
    have hd1 : 1 ≤ ds := by
      by_contra h0
      have hd0 : ds = 0 := by omega
      rw [hd0, mul_zero] at hld
      exact absurd hld (Nat.not_le_of_gt hN1)
    have hd_le : ds ≤ n * n := by
      have hle := Submodule.finrank_le ((wordSpan B s).map G.Φ)
      rw [Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin] at hle
      change ds ≤ n * G.r at hle
      rw [hrn] at hle
      exact hle
    have hspan_top := (wordSpan_eq_top_of_step_and_base hn hB (by omega : 1 ≤ ℓ + 1)
      hX hlam hu hXu G huV s hd1).1 hrn
    refine ⟨s + (n * n - ds) * (ℓ + 1), ?_, hspan_top⟩
    have hmul_le : ℓ * (s + (n * n - ds) * (ℓ + 1)) ≤ ℓ * ((n ^ 2 + n) * ℓ) := by
      obtain ⟨n', hn'⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
      have hsq_pos : 1 ≤ n ^ 2 := by nlinarith
      zify [hd_le, hsq_pos]
      have hs_z : (s : ℤ) ≤ (ℓ : ℤ) := Int.ofNat_le.mpr hs_le
      have hld_z : (n : ℤ) ^ 2 - 1 ≤ (ℓ : ℤ) * (ds : ℤ) := by
        zify [hsq_pos] at hld
        exact hld
      have hn_z : (n : ℤ) = (n' : ℤ) + 2 := by exact_mod_cast hn'
      have hℓ_z : (ℓ : ℤ) = (ℓ' : ℤ) + 1 := by exact_mod_cast hℓ'
      have h1 : (ℓ : ℤ) * ((s : ℤ) + ((n : ℤ) * (n : ℤ) - (ds : ℤ)) * ((ℓ : ℤ) + 1)) ≤
          (ℓ : ℤ) * (ℓ : ℤ) + ((n : ℤ) ^ 2 * (ℓ : ℤ) - ((n : ℤ) ^ 2 - 1)) * ((ℓ : ℤ) + 1) := by
        nlinarith only [hs_z, hld_z]
      have h2 : (ℓ : ℤ) * (ℓ : ℤ) + ((n : ℤ) ^ 2 * (ℓ : ℤ) - ((n : ℤ) ^ 2 - 1)) * ((ℓ : ℤ) + 1) ≤
          (ℓ : ℤ) * (((n : ℤ) ^ 2 + (n : ℤ)) * (ℓ : ℤ)) := by
        rw [← sub_nonneg, hn_z, hℓ_z]
        ring_nf
        positivity
      exact h1.trans h2
    exact Nat.le_of_mul_le_mul_left hmul_le hℓ_pos
  · have hbiSup_top : (⨆ s ∈ Finset.Icc 1 ℓ, (wordSpan B s).map G.Φ) = ⊤ := by
      rw [eq_top_iff]
      intro L _
      have hK_pos : 1 ≤ Module.finrank ℂ G.K := by
        have hsum := Submodule.finrank_add_eq_of_isCompl G.hVK
        rw [← G.hr_def, Module.finrank_pi, Fintype.card_fin] at hsum
        omega
      have hK_ne : G.K ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hK_pos; omega
      obtain ⟨z₀, hz₀K, hz₀_ne⟩ : ∃ z₀ ∈ G.K, z₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hK_ne (eq_bot_iff.mpr fun x hx ↦ hall x hx)
      obtain ⟨p, hp⟩ : ∃ p : Fin n, z₀ p ≠ 0 := by
        by_contra hall; push Not at hall; exact hz₀_ne (funext hall)
      let M₀ : Matrix (Fin n) (Fin n) ℂ :=
        Matrix.of fun i j ↦ (L (Pi.single j 1) : Fin n → ℂ) i
      have hM₀_mul : ∀ z : Fin n → ℂ, M₀.mulVec z = (L z : Fin n → ℂ) := by
        intro z
        have hz : z = ∑ j : Fin n, z j • Pi.single j (1 : ℂ) := by
          ext i; simp [Pi.single_apply]
        conv_rhs => rw [hz, map_sum]
        ext i
        simp [M₀, Matrix.mulVec, dotProduct, mul_comm]
      let N₀ : Matrix (Fin n) (Fin n) ℂ :=
        Matrix.vecMulVec ((z₀ p)⁻¹ • z₀) (Pi.single p 1)
      have hN₀_tr : Matrix.trace N₀ = 1 := by
        simp [N₀, Matrix.trace, Matrix.vecMulVec_apply, Pi.single_apply, inv_mul_cancel₀ hp]
      have hN₀_K : ∀ z : Fin n → ℂ, N₀.mulVec z ∈ G.K := by
        intro z
        rw [vecMulVec_mulVec]
        exact Submodule.smul_mem G.K _ (Submodule.smul_mem G.K _ hz₀K)
      let M : Matrix (Fin n) (Fin n) ℂ := M₀ - (Matrix.trace M₀) • N₀
      have hM_tr : Matrix.trace M = 0 := by
        rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hN₀_tr, mul_one, sub_self]
      have hΦM : G.Φ M = L := by
        refine LinearMap.ext fun z ↦ ?_
        rw [G.hΦ_apply]
        dsimp [M]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, map_sub, map_smul, hM₀_mul z]
        have h1 : G.P (G.V.subtype (L z)) = L z := G.hPV_left (L z)
        have h2 : G.P (N₀.mulVec z) = 0 :=
          LinearMap.mem_ker.mp (G.hker_P ▸ hN₀_K z)
        change G.P (G.V.subtype (L z)) - Matrix.trace M₀ • G.P (N₀.mulVec z) = L z
        rw [h1, h2, smul_zero, sub_zero]
      have hM_mem : M ∈ wordSpan B 0 ⊔ ⨆ s ∈ Finset.Icc 1 ℓ, wordSpan B s := by
        rw [← hcumul_split]
        exact cumulWordSpan_genLength_eq_top hgen ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hM_mem with ⟨Y₀, hY₀, Y_rest, hY_rest, hM_eq⟩
      rw [wordSpan_zero, Submodule.mem_span_singleton] at hY₀
      rcases hY₀ with ⟨c, rfl⟩
      have htrace_biSup : ∀ Z ∈ ⨆ s ∈ Finset.Icc 1 ℓ, wordSpan B s, Matrix.trace Z = 0 := by
        intro Z hZ
        induction hZ using Submodule.iSup_induction' with
        | mem s z₁ hz₁ =>
          induction hz₁ using Submodule.iSup_induction' with
          | mem hs z₂ hz₂ => exact htr0 s hs z₂ hz₂
          | zero => simp
          | add _ _ _ _ iha ihb => rw [Matrix.trace_add, iha, ihb, add_zero]
        | zero => simp
        | add _ _ _ _ iha ihb => rw [Matrix.trace_add, iha, ihb, add_zero]
      have hY_rest_tr : Matrix.trace Y_rest = 0 := htrace_biSup Y_rest hY_rest
      have hc0 : c = 0 := by
        have htr_sum : Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) ℂ) + Y_rest) =
            c * (n : ℂ) := by
          simp [Matrix.trace_add, Matrix.trace_smul, hY_rest_tr]
        rw [hM_eq, hM_tr] at htr_sum
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (mul_eq_zero.mp htr_sum.symm).resolve_right hn_ne
      have hM_rest : M = Y_rest := by
        rw [← hM_eq, hc0, zero_smul, zero_add]
      have hmap_eq : (⨆ s ∈ Finset.Icc 1 ℓ, wordSpan B s).map G.Φ =
          ⨆ s ∈ Finset.Icc 1 ℓ, (wordSpan B s).map G.Φ := by
        simp only [Submodule.map_iSup]
      rw [← hmap_eq]
      exact ⟨Y_rest, hY_rest, hM_rest ▸ hΦM⟩
    let U₀ : ℕ → Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V) := fun s ↦ (wordSpan B s).map G.Φ
    have hfin_biSup : n * G.r ≤
        Module.finrank ℂ (⨆ s ∈ Finset.Icc 1 ℓ, U₀ s : Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] G.V)) := by
      have hS_top : (⨆ s ∈ Finset.Icc 1 ℓ, U₀ s) = ⊤ := hbiSup_top
      rw [hS_top, finrank_top, Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin,
        ← G.hr_def]
    obtain ⟨s, hs, hld⟩ := exists_le_card_mul_of_le_sum (Finset.Icc 1 ℓ)
      (fun s ↦ Module.finrank ℂ (U₀ s)) (by have := G.hr_pos; nlinarith)
      (hfin_biSup.trans (hbiSup_le U₀ (Finset.Icc 1 ℓ)))
    rw [hcard_Icc] at hld
    have hs_le : s ≤ ℓ := (Finset.mem_Icc.mp hs).2
    set d := Module.finrank ℂ ((wordSpan B s).map G.Φ)
    have hd1 : 1 ≤ d := by have := G.hr_pos; nlinarith
    have hd_le : d ≤ n * G.r := by
      have hle := Submodule.finrank_le ((wordSpan B s).map G.Φ)
      rw [Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin, ← G.hr_def] at hle
      exact hle
    have hspan_top := (wordSpan_eq_top_of_step_and_base hn hB (by omega : 1 ≤ ℓ + 1)
      hX hlam hu hXu G huV s hd1).2 hr_lt_n
    refine ⟨(n - 1) * (ℓ + 1) +
        ((n - G.r) * (ℓ + 1) + (s + (n * G.r - d) * (ℓ + 1))), ?_, hspan_top⟩
    obtain ⟨r'', hr''⟩ : ∃ r'', G.r = r'' + 1 := ⟨G.r - 1, by have := G.hr_pos; omega⟩
    obtain ⟨r', hr'⟩ : ∃ r', n = r'' + 2 + r' := ⟨n - (r'' + 2), by omega⟩
    obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
    have hmul_le : ℓ * ((n - 1) * (ℓ + 1) +
        ((n - G.r) * (ℓ + 1) + (s + (n * G.r - d) * (ℓ + 1)))) ≤ ℓ * ((n ^ 2 + n) * ℓ) := by
      zify [show 1 ≤ n by omega, G.hr_le, hd_le]
      have hs_z : (s : ℤ) ≤ (ℓ : ℤ) := Int.ofNat_le.mpr hs_le
      have hld_z : (n : ℤ) * (G.r : ℤ) ≤ (ℓ : ℤ) * (d : ℤ) := by exact_mod_cast hld
      have hr_z : (G.r : ℤ) = (r'' : ℤ) + 1 := by exact_mod_cast hr''
      have hn_z : (n : ℤ) = (r'' : ℤ) + 2 + (r' : ℤ) := by exact_mod_cast hr'
      have hℓ_z : (ℓ : ℤ) = (ℓ' : ℤ) + 1 := by exact_mod_cast hℓ'
      have h1 : (ℓ : ℤ) * (((n : ℤ) - 1) * ((ℓ : ℤ) + 1) +
          (((n : ℤ) - (G.r : ℤ)) * ((ℓ : ℤ) + 1) +
            ((s : ℤ) + ((n : ℤ) * (G.r : ℤ) - (d : ℤ)) * ((ℓ : ℤ) + 1)))) ≤
          (ℓ : ℤ) * (((n : ℤ) - 1) * ((ℓ : ℤ) + 1) +
            ((n : ℤ) - (G.r : ℤ)) * ((ℓ : ℤ) + 1) + (ℓ : ℤ)) +
            ((n : ℤ) * (G.r : ℤ) * (ℓ : ℤ) - (n : ℤ) * (G.r : ℤ)) * ((ℓ : ℤ) + 1) := by
        nlinarith
      have h2 : (ℓ : ℤ) * (((n : ℤ) - 1) * ((ℓ : ℤ) + 1) +
          ((n : ℤ) - (G.r : ℤ)) * ((ℓ : ℤ) + 1) + (ℓ : ℤ)) +
          ((n : ℤ) * (G.r : ℤ) * (ℓ : ℤ) - (n : ℤ) * (G.r : ℤ)) * ((ℓ : ℤ) + 1) ≤
          (ℓ : ℤ) * (((n : ℤ) ^ 2 + (n : ℤ)) * (ℓ : ℤ)) := by
        have hid : (ℓ : ℤ) * (((n : ℤ) ^ 2 + (n : ℤ)) * (ℓ : ℤ)) -
            ((ℓ : ℤ) * (((n : ℤ) - 1) * ((ℓ : ℤ) + 1) +
              ((n : ℤ) - (G.r : ℤ)) * ((ℓ : ℤ) + 1) + (ℓ : ℤ)) +
              ((n : ℤ) * (G.r : ℤ) * (ℓ : ℤ) - (n : ℤ) * (G.r : ℤ)) * ((ℓ : ℤ) + 1)) =
            (r'' : ℤ) ^ 2 +
            (r'' : ℤ) * ((r' : ℤ) * (ℓ' : ℤ) ^ 2 + 2 * (r' : ℤ) * (ℓ' : ℤ) + 2 * (r' : ℤ) +
              (ℓ' : ℤ) ^ 2 + (ℓ' : ℤ) + 3) +
            (r' : ℤ) ^ 2 * ((ℓ' : ℤ) ^ 2 + 2 * (ℓ' : ℤ) + 1) +
            (r' : ℤ) * (2 * (ℓ' : ℤ) ^ 2 + 2 * (ℓ' : ℤ) + 1) +
            (ℓ' : ℤ) ^ 2 + 1 := by
          rw [hr_z, hn_z, hℓ_z]
          ring
        have hpos : (0 : ℤ) ≤
            (r'' : ℤ) ^ 2 +
            (r'' : ℤ) * ((r' : ℤ) * (ℓ' : ℤ) ^ 2 + 2 * (r' : ℤ) * (ℓ' : ℤ) + 2 * (r' : ℤ) +
              (ℓ' : ℤ) ^ 2 + (ℓ' : ℤ) + 3) +
            (r' : ℤ) ^ 2 * ((ℓ' : ℤ) ^ 2 + 2 * (ℓ' : ℤ) + 1) +
            (r' : ℤ) * (2 * (ℓ' : ℤ) ^ 2 + 2 * (ℓ' : ℤ) + 1) +
            (ℓ' : ℤ) ^ 2 + 1 := by positivity
        linarith only [hid, hpos]
      exact h1.trans h2
    exact Nat.le_of_mul_le_mul_left hmul_le hℓ_pos

private lemma wordSpan_eq_top_of_nonnilpotent_aux (hn : 2 ≤ n)
    {B : Fin g → Matrix (Fin n) (Fin n) ℂ} (hB : IsWieGeneratingSystem B)
    {k : ℕ} (hk : 1 ≤ k) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ wordSpan B k)
    {lam : ℂ} (hlam : lam ≠ 0) {u : Fin n → ℂ} (hu : u ≠ 0) (hXu : X.mulVec u = lam • u)
    (hmode : k ≤ genLength B ∨
      (k = genLength B + 1 ∧ ∀ m ∈ Finset.Icc 1 (genLength B),
        ∀ Y ∈ wordSpan B m, Matrix.trace Y = 0)) :
    ∃ L ≤ (n ^ 2 + n) * genLength B, wordSpan B L = ⊤ := by
  rcases hmode with hk_le | ⟨rfl, htr0⟩
  · exact wordSpan_eq_top_of_nonnilpotent_le hn hB hk hX hlam hu hXu hk_le
  · exact wordSpan_eq_top_of_nonnilpotent_traceZero hn hB hX hlam hu hXu htr0

end Helpers

section MainTheorems

variable {g n : ℕ}

/-- Upper bound comparing algebra length and Wie-length: for every Wie-generating system
`A : Fin g → Matrix (Fin n) (Fin n) ℂ`, `wieLength A ≤ (n ^ 2 + n) * genLength A`. -/
theorem wieLength_le_of_isWieGeneratingSystem {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsWieGeneratingSystem A) :
    wieLength A ≤ (n ^ 2 + n) * genLength A := by
  by_cases hn : 2 ≤ n
  · have hgen : IsGeneratingSystem A := isWieGeneratingSystem_imp_isGeneratingSystem hA
    by_cases hex_le : ∃ k ∈ Finset.Icc 1 (genLength A),
        ∃ Y ∈ wordSpan A k, Matrix.trace Y ≠ 0
    · rcases hex_le with ⟨k, hk_mem, X, hX, htr⟩
      rcases Finset.mem_Icc.mp hk_mem with ⟨hk1, hk_le⟩
      obtain ⟨lam, u, hlam, hu, hXu⟩ := exists_nonzero_eigenvalue_of_trace_ne_zero hn htr
      obtain ⟨L, hL_le, hL_top⟩ :=
        wordSpan_eq_top_of_nonnilpotent_aux hn hA hk1 hX hlam hu hXu (Or.inl hk_le)
      exact (wieLength_le_of_wordSpan_eq_top hL_top).trans hL_le
    · push Not at hex_le
      obtain ⟨k₀, w₀, hk₀1, hk₀_le, htr⟩ := exists_trace_ne_zero_wordProd hn hgen
      have hk₀_eq : k₀ = genLength A + 1 := by
        by_contra hne
        have hk₀_le' : k₀ ≤ genLength A := by omega
        exact htr (hex_le k₀ (Finset.mem_Icc.mpr ⟨hk₀1, hk₀_le'⟩)
          (wordProd A w₀) (wordProd_mem_wordSpan A w₀))
      obtain ⟨lam, u, hlam, hu, hXu⟩ := exists_nonzero_eigenvalue_of_trace_ne_zero hn htr
      obtain ⟨L, hL_le, hL_top⟩ := wordSpan_eq_top_of_nonnilpotent_aux hn hA hk₀1
        (wordProd_mem_wordSpan A w₀) hlam hu hXu (Or.inr ⟨hk₀_eq, hex_le⟩)
      exact (wieLength_le_of_wordSpan_eq_top hL_top).trans hL_le
  · have htop : wordSpan A 0 = ⊤ := by
      rw [eq_top_iff]; intro X _
      match n with
      | 0 =>
        have hX0 : X = 0 := by ext i; exact i.elim0
        rw [hX0]; exact Submodule.zero_mem _
      | 1 =>
        have hX1 : X = (X 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]
        rw [hX1, wordSpan_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
      | n + 2 => omega
    have hle : wieLength A ≤ 0 := wieLength_le_of_wordSpan_eq_top htop
    omega

/-- Repaired two-sided comparison bound between algebra length and Wie-length: for every
Wie-generating system `A : Fin g → Matrix (Fin n) (Fin n) ℂ`,
`genLength A ≤ wieLength A ∧ wieLength A ≤ (n ^ 2 + n) * genLength A`. -/
theorem lemma2_repaired {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsWieGeneratingSystem A) :
    genLength A ≤ wieLength A ∧ wieLength A ≤ (n ^ 2 + n) * genLength A :=
  ⟨genLength_le_wieLength hA, wieLength_le_of_isWieGeneratingSystem hA⟩

/-- Unconditional non-degenerate joint witness for `IsGeneratingSystem` and
`IsWieGeneratingSystem` on `Matrix (Fin n) (Fin n) ℂ` for every `2 ≤ n`. -/
theorem exists_isWieGeneratingSystem_nondegenerate {n : ℕ} (hn : 2 ≤ n) :
    ∃ (g : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ),
      2 ≤ g ∧ IsGeneratingSystem A ∧ IsWieGeneratingSystem A ∧
        genLength A = 1 ∧ wieLength A = 1 ∧ A ≠ 0 := by
  classical
  let g := n * n
  let e : Fin g ≃ Fin n × Fin n := (Fintype.equivFinOfCardEq (by simp [g])).symm
  let A : Fin g → Matrix (Fin n) (Fin n) ℂ := fun k ↦ Matrix.single (e k).1 (e k).2 1
  have htop1 : wordSpan A 1 = ⊤ := by
    refine span_eq_top_of_vecMulVec_mem fun i j ↦ ?_
    have hsingle : Matrix.vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) =
        A (e.symm (i, j)) := by
      ext a b
      simp only [A, Matrix.vecMulVec_apply, Matrix.single_apply, Pi.single_apply,
        Equiv.apply_symm_apply]
      split_ifs <;> simp_all
    have hword : wordProd A (fun _ : Fin 1 ↦ e.symm (i, j)) = A (e.symm (i, j)) := by
      rw [wordProd_succ, wordProd_zero, mul_one]
    rw [hsingle, ← hword]
    exact wordProd_mem_wordSpan A _
  have hwie : IsWieGeneratingSystem A := ⟨1, htop1⟩
  have hgen : IsGeneratingSystem A := isWieGeneratingSystem_imp_isGeneratingSystem hwie
  have hwie_pos : 1 ≤ wieLength A := by
    by_contra h0
    have hw0 : wieLength A = 0 := by omega
    have htop0 : wordSpan A 0 = ⊤ := hw0 ▸ wordSpan_wieLength_eq_top hwie
    have hfin := congrArg (fun S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) ↦
      Module.finrank ℂ S) htop0
    rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hfin
    have h0' : Module.finrank ℂ (wordSpan A 0) ≤ 1 := by
      rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
    nlinarith
  have hwie_eq : wieLength A = 1 :=
    le_antisymm (wieLength_le_of_wordSpan_eq_top htop1) hwie_pos
  have hgen_eq : genLength A = 1 := by
    have hle1 : genLength A ≤ 1 := hwie_eq ▸ genLength_le_wieLength hwie
    have hpos : 1 ≤ genLength A := by
      by_contra h0
      have hg0 : genLength A = 0 := by omega
      have htop0 : cumulWordSpan A 0 = ⊤ := hg0 ▸ cumulWordSpan_genLength_eq_top hgen
      have hfin := congrArg (fun S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) ↦
        Module.finrank ℂ S) htop0
      rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
        mul_one] at hfin
      have h0' : Module.finrank ℂ (cumulWordSpan A 0) ≤ 1 := by
        rw [cumulWordSpan_def]
        have hle0 : (⨆ k ≤ 0, wordSpan A k) ≤ wordSpan A 0 :=
          iSup₂_le fun k (hk : k ≤ 0) ↦ by
            obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
            exact le_rfl
        refine (Submodule.finrank_mono hle0).trans ?_
        rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
      nlinarith
    omega
  have hA_ne : A ≠ 0 := by
    intro h0
    let i₀ : Fin n := ⟨0, by omega⟩
    have h1 := congr_fun (congr_fun (congr_fun h0 (e.symm (i₀, i₀))) i₀) i₀
    simp [A, Matrix.single_apply] at h1
  have hg2 : 2 ≤ g := show 2 ≤ n * n by nlinarith
  exact ⟨g, A, hg2, hgen, hwie, hgen_eq, hwie_eq, hA_ne⟩

end MainTheorems

end Papers.arxiv_2301_08241
