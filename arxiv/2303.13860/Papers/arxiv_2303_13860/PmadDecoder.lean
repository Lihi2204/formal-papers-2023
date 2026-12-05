module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhusudan Kumar Sinha, Arun Pachai Kannu,
   "Generalized Sparse Regression Codes for Short Block Lengths", arXiv:2303.13860 (v1),
   https://arxiv.org/abs/2303.13860v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Spark
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Papers.arxiv_2303_13860.MadDecoder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Parallel MAD Decoder, Spark Uniqueness, and Offset-QPSK Interference

Formalization of Section IV-C (Algorithm 2: Parallel Match and Decode, PMAD) and Section VI
offset-QPSK constellation properties from Sinha and Kannu, *Generalized Sparse Regression Codes
for Short Block Lengths* (`arXiv:2303.13860v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. `injOn_sparse_of_two_mul_lt_sparkNat`: uniqueness of `K`-sparse solutions when `2 * K < spark`.
2. `pmadCandidates`, `pmadBranch`, `pmadRun`: explicit top-`T` parallel MAD decoder picking the
   minimum-residual estimate.
3. `pmad_norm_residual_le_mad`: PMAD achieves residual norm at most that of standard MAD.
4. `pmad_recovery`, `pmad_recovery_of_two_mul_lt_sparkNat`: noiseless recovery guarantees for PMAD.
5. `offsetQPSK`, `madCorr_active_eq`, `norm_madCorr_active_sub_le`,
   `norm_add_offsetQPSK_mul_lt_two`: Section VI phase-offset QPSK constellations and
   anti-alignment of coherent four-phase interference across distinct sub-blocks.
-/

public section

namespace Papers.arxiv_2303_13860

open scoped InnerProductSpace ComplexConjugate BigOperators Matrix

/-! ### 1. Spark-based uniqueness of K-sparse solutions -/

section SparkRecovery

/-- Spark-based uniqueness of `K`-sparse solutions when `2 * K < A.sparkNat`. -/
theorem injOn_sparse_of_two_mul_lt_sparkNat {N L K : ℕ} {𝕜 : Type*} [Field 𝕜]
    (A : Matrix (Fin N) (Fin L) 𝕜) (hK : 2 * K < A.sparkNat) :
    Set.InjOn A.mulVec {x : Fin L → 𝕜 | (Function.support x).ncard ≤ K} := by
  classical
  intro x₁ hx₁ x₂ hx₂ hAx; by_contra hne
  let x := x₁ - x₂; let S : Finset (Fin L) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hsupp_eq : Function.support x = (S : Set (Fin L)) := by ext j; simp [S, x]
  have hsub : Function.support x ⊆ Function.support x₁ ∪ Function.support x₂ := fun j hj ↦ by
    by_contra h; simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hj (by simp [x, h.1, h.2])
  have hS_lt : S.card < A.sparkNat := by
    have hnc : S.card = (Function.support x).ncard := by rw [hsupp_eq, Set.ncard_coe_finset]
    have hle := (Set.ncard_le_ncard hsub).trans
      ((Set.ncard_union_le _ _).trans (add_le_add hx₁ hx₂))
    omega
  have hsum0 : ∑ j : S, x j.1 • Matrix.frameCol A j.1 = 0 := by
    refine PiLp.ext fun r ↦ ?_
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.frameCol_apply, WithLp.ofLp_zero, Pi.zero_apply]
    have hmr := congr_fun (show A.mulVec x = 0 by rw [Matrix.mulVec_sub, hAx, sub_self]) r
    rw [Matrix.mulVec, dotProduct] at hmr
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]),
      ← Finset.sum_coe_sort S] at hmr
    simpa [mul_comm] using hmr
  have h0 := (Fintype.linearIndependent_iff.mp
    (Matrix.linearIndependent_of_card_lt_sparkNat hS_lt)) (fun j ↦ x j.1) hsum0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne)
  exact hj (h0 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)

end SparkRecovery

/-! ### 2. Algorithm 2: Parallel Match and Decode (PMAD) -/

section PMAD
variable {N L M : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Iteratively extracts `T` candidate pairs `(i_n, m_n)` with distinct columns. -/
noncomputable def pmadCandidatesAux (hL : 0 < L) (hM : 0 < M) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N)) :
    ℕ → Finset (Fin L) → List (Fin L × Fin M)
  | 0, _ => []
  | T + 1, D => let p := selectBestPair hL hM A constel y D
    p :: pmadCandidatesAux hL hM A constel y T (insert p.1 D)

/-- Top `T` initial candidate pairs selected by PMAD. -/
noncomputable def pmadCandidates (hL : 0 < L) (hM : 0 < M) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N)) (T : ℕ) : List (Fin L × Fin M) :=
  pmadCandidatesAux hL hM A constel y T ∅

theorem pmadCandidates_def (hL : 0 < L) (hM : 0 < M) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N)) (T : ℕ) :
    pmadCandidates hL hM A constel y T = pmadCandidatesAux hL hM A constel y T ∅ := by rfl

/-- Runs MAD initialized with the `1`-sparse estimate `b_{p.2} e_{p.1}` from candidate `p`. -/
noncomputable def pmadBranch {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N))
    (p : Fin L × Fin M) : MadOutput N L M 𝕜 :=
  madRun hL hM mode A constel y (fun j ↦ if j = p.1 then constel p.2 else 0) {p.1}

theorem pmadBranch_def {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N))
    (p : Fin L × Fin M) : pmadBranch hL hM mode A constel y p =
      madRun hL hM mode A constel y (fun j ↦ if j = p.1 then constel p.2 else 0) {p.1} := by rfl

/-- Selects the MAD branch minimizing Euclidean residual norm `‖o.residual‖`. -/
noncomputable def selectMinResidualAux :
    MadOutput N L M 𝕜 → List (MadOutput N L M 𝕜) → MadOutput N L M 𝕜
  | best, [] => best
  | best, o :: os => by
    classical exact if ‖o.residual‖ < ‖best.residual‖ then selectMinResidualAux o os
      else selectMinResidualAux best os

/-- Parallel MAD decoder: branches on the top `T` candidates and picks minimum residual norm. -/
noncomputable def pmadRun {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N))
    (T : ℕ) : MadOutput N L M 𝕜 :=
  match (pmadCandidates hL hM A constel y T).map (pmadBranch hL hM mode A constel y) with
  | [] => madRun hL hM mode A constel y 0 ∅ | o :: os => selectMinResidualAux o os

theorem pmadRun_def {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N)) (T : ℕ) :
    pmadRun hL hM mode A constel y T =
      match (pmadCandidates hL hM A constel y T).map (pmadBranch hL hM mode A constel y) with
      | [] => madRun hL hM mode A constel y 0 ∅ | o :: os => selectMinResidualAux o os := by rfl

private lemma selectMinResidualAux_mem_and_le :
    ∀ (os : List (MadOutput N L M 𝕜)) (b : MadOutput N L M 𝕜),
      selectMinResidualAux b os ∈ b :: os ∧
        ∀ o ∈ b :: os, ‖(selectMinResidualAux b os).residual‖ ≤ ‖o.residual‖ := by
  classical intro os; induction os with
  | nil => intro b; exact ⟨List.mem_cons_self, fun o ho ↦ (List.mem_singleton.mp ho) ▸ le_rfl⟩
  | cons o os ih =>
    intro b; rw [selectMinResidualAux]; split_ifs with hlt
    · obtain ⟨hm, hle⟩ := ih o; refine ⟨List.mem_cons_of_mem _ hm, fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with hbq | hq'
      exacts [hbq ▸ (hle o List.mem_cons_self).trans hlt.le, hle q hq']
    · obtain ⟨hm, hle⟩ := ih b; refine ⟨?_, fun q hq ↦ ?_⟩
      · rcases List.mem_cons.mp hm with hm_eq | hm'
        exacts [by rw [hm_eq]; exact List.mem_cons_self,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm')]
      · rcases List.mem_cons.mp hq with hbq | hq'
        · rw [hbq]; exact hle b List.mem_cons_self
        · rcases List.mem_cons.mp hq' with hoq | hqp
          exacts [hoq ▸ (hle b List.mem_cons_self).trans (not_lt.mp hlt),
            hle q (List.mem_cons_of_mem _ hqp)]

private lemma madLoop_state_congr {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) :
    ∀ rem (s₁ s₂ : MadOutput N L M 𝕜),
      s₁.vec = s₂.vec → s₁.codeword = s₂.codeword → s₁.residual = s₂.residual →
      s₁.support = s₂.support → s₁.discarded = s₂.discarded →
      (madLoop hL hM mode A constel rem s₁).residual =
        (madLoop hL hM mode A constel rem s₂).residual := by
  intro rem; induction rem with
  | zero => exact fun s₁ s₂ _ _ hres _ _ ↦ by rw [madLoop_zero, madLoop_zero]; exact hres
  | succ rem ih =>
    intro s₁ s₂ hv hc hr hs hd; rw [madLoop_succ, madLoop_succ]
    refine ih _ _ ?_ ?_ ?_ ?_ ?_ <;> simp [madStep_def, hv, hc, hr, hs, hd]

private lemma pmadRun_residual_and_card {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N))
    (T : ℕ) (hK : 1 ≤ K) : let o := pmadRun hL hM mode A constel y T
    o.residual = y - WithLp.toLp 2 (A.mulVec o.vec) ∧ (Function.support o.vec).ncard ≤ K := by
  rw [pmadRun_def]
  cases hlist : (pmadCandidates hL hM A constel y T).map (pmadBranch hL hM mode A constel y) with
  | nil =>
    exact madRun_residual_and_card_le hL hM mode A constel y 0 ∅
      (fun _ h ↦ absurd rfl h) (by simp)
  | cons o os =>
    have hmem := (selectMinResidualAux_mem_and_le os o).1
    rw [← hlist, List.mem_map] at hmem; rcases hmem with ⟨p, _, hp⟩
    dsimp only; rw [← hp, pmadBranch_def]
    exact madRun_residual_and_card_le hL hM mode A constel y _ {p.1} (fun j hj ↦ by
      split_ifs at hj with h; exacts [h ▸ Finset.mem_singleton_self _, absurd rfl hj])
      (by simpa using hK)

/-- PMAD achieves residual norm at most that of standard MAD when `1 ≤ K` and `1 ≤ T`. -/
theorem pmad_norm_residual_le_mad {K T : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N))
    (hK : 1 ≤ K) (hT : 1 ≤ T) :
    ‖y - WithLp.toLp 2 (A.mulVec (pmadRun hL hM mode A constel y T).vec)‖ ≤
      ‖y - WithLp.toLp 2 (A.mulVec (madRun hL hM mode A constel y 0 ∅).vec)‖ := by
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  let p₀ := selectBestPair hL hM A constel y ∅
  have hle : ‖(pmadRun hL hM mode A constel y (T' + 1)).residual‖ ≤
      ‖(pmadBranch hL hM mode A constel y p₀).residual‖ := by
    rw [pmadRun_def, pmadCandidates_def, pmadCandidatesAux, List.map_cons]
    exact (selectMinResidualAux_mem_and_le _ _).2 _ List.mem_cons_self
  have hy0 : y - WithLp.toLp 2 (A.mulVec 0) = y := by simp
  have hp₀' : selectBestPair hL hM A constel (y - WithLp.toLp 2 (A.mulVec 0)) ∅ = p₀ := by
    rw [hy0]
  have hmv0 : WithLp.toLp 2 (A.mulVec fun j ↦ if j = p₀.1 then constel p₀.2 else 0) =
      constel p₀.2 • Matrix.frameCol A p₀.1 := by
    simpa using mulVec_add_single A 0 p₀.1 (constel p₀.2)
  have hbr : (pmadBranch hL hM mode A constel y p₀).residual =
      (madRun hL hM mode A constel y 0 ∅).residual := by
    rw [pmadBranch_def, madRun_def, madRun_def]
    simp only [Finset.card_singleton, Finset.card_empty, Nat.sub_zero, initDiscarded_empty,
      madLoop_succ]
    refine madLoop_state_congr hL hM mode A constel K' _ _ ?_ ?_ ?_ ?_ ?_
    · funext j; simp only [madStep_def]; rw [hp₀']; split_ifs <;> simp
    · simp only [madStep_def]; rw [hp₀', Matrix.mulVec_zero, WithLp.toLp_zero, zero_add, hmv0]
    · simp only [madStep_def]; rw [hp₀', hy0, hmv0]
    · simp only [madStep_def]; simp [p₀]
    · simp only [madStep_def]; rw [hp₀']
      cases mode <;> simp [initDiscarded_def, updateDiscarded_def]
  rw [hbr] at hle
  rw [← (pmadRun_residual_and_card hL hM mode A constel y (T' + 1) (by omega)).1,
    ← (madRun_residual hL hM mode A constel y 0 ∅).2]
  exact hle

private lemma pmadRun_recovery_of_inj {K T : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (hpsk : IsPSKConstel constel)
    {α : Fin K → Fin L} (hα : ModeValidSelection mode α) (mTrue : Fin K → Fin M) (hK : 1 ≤ K)
    (hinj : Set.InjOn A.mulVec {x : Fin L → 𝕜 | (Function.support x).ncard ≤ K})
    (h0 : (pmadRun hL hM mode A constel (sseCodeword A α (constel ∘ mTrue)) T).residual = 0) :
    let xTrue := sparseVec α (constel ∘ mTrue)
    let out := pmadRun hL hM mode A constel (sseCodeword A α (constel ∘ mTrue)) T
    out.vec = xTrue ∧ out.residual = 0 := by
  let xTrue := sparseVec α (constel ∘ mTrue)
  have h1 := (pmadRun_residual_and_card hL hM mode A constel (sseCodeword A α (constel ∘ mTrue))
    T hK).1
  have heq : WithLp.toLp 2 (A.mulVec xTrue) = WithLp.toLp 2 (A.mulVec
      (pmadRun hL hM mode A constel (sseCodeword A α (constel ∘ mTrue)) T).vec) := by
    rw [← sseCodeword_eq_mulVec, ← sub_eq_zero, ← h1, h0]
  have hsupp_true : (Function.support xTrue).ncard ≤ K := by
    rw [ncard_support_sparseVec hα.injective fun k ↦
      norm_ne_zero_iff.mp (by rw [Function.comp_apply,
        isPSKConstel_iff.mp hpsk]; exact one_ne_zero)]
  exact ⟨hinj (pmadRun_residual_and_card hL hM mode A constel _ T hK).2 hsupp_true
    (congrArg WithLp.ofLp heq.symm), h0⟩

/-- Under `\eqref{cond12}`, `pmadRun` also recovers the exact sparse signal and zero residual. -/
theorem pmad_recovery {K T : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (hA : HasUnitNormCols A)
    (hpsk : IsPSKConstel constel) {α : Fin K → Fin L} (hα : ModeValidSelection mode α)
    (mTrue : Fin K → Fin M) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hcond : 2 * (K : ℝ) * A.colMutualCoherence <
      min (1 + A.colMutualCoherence) (1 + 2 * A.colMutualCoherence - constelCoherence constel)) :
    let xTrue := sparseVec α (constel ∘ mTrue); let y := sseCodeword A α (constel ∘ mTrue)
    let out := pmadRun hL hM mode A constel y T; out.vec = xTrue ∧ out.residual = 0 := by
  classical let y := sseCodeword A α (constel ∘ mTrue)
  have hmad := mad_recovery_of_mul_lt hL hM mode A constel hA hpsk hα mTrue hcond
  have hnorm := pmad_norm_residual_le_mad hL hM mode A constel y hK hT
  have hmad_res : y - WithLp.toLp 2 (A.mulVec (madRun hL hM mode A constel y 0 ∅).vec) = 0 := by
    rw [← (madRun_residual hL hM mode A constel y 0 ∅).2]; exact hmad.2.2.1
  rw [hmad_res, norm_zero] at hnorm
  have hnz : ∀ j : Fin L, Matrix.frameCol A j ≠ 0 := fun j h0 ↦
    zero_ne_one ((h0 ▸ norm_zero : ‖Matrix.frameCol A j‖ = 0).symm.trans
      ((hasUnitNormCols_def A).mp hA j))
  exact pmadRun_recovery_of_inj hL hM mode A constel hpsk hα mTrue hK
    (Matrix.injOn_sparse_of_two_mul_lt_one_add_inv_colMutualCoherence hnz
      (lt_of_lt_of_le hcond (min_le_left _ _)))
    ((pmadRun_residual_and_card hL hM mode A constel y T hK).1.trans (norm_le_zero_iff.mp hnorm))

/-- If some candidate among the top `T` lies in the true active set with matching symbol,
`2 * (K - 1) * μ < min (1 + μ) (1 + 2 * μ - γ)`, and `2 * K < A.sparkNat`, then PMAD recovers
the exact sparse vector and zero residual. -/
theorem pmad_recovery_of_two_mul_lt_sparkNat {K T : ℕ} (hL : 0 < L) (hM : 0 < M)
    (mode : DecodeMode K L) (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (hA : HasUnitNormCols A) (hpsk : IsPSKConstel constel) {α : Fin K → Fin L}
    (hα : ModeValidSelection mode α) (mTrue : Fin K → Fin M) (hK : 1 ≤ K)
    (hspark : 2 * K < A.sparkNat) (hcond : 2 * ((K - 1 : ℕ) : ℝ) * A.colMutualCoherence <
      min (1 + A.colMutualCoherence) (1 + 2 * A.colMutualCoherence - constelCoherence constel))
    (hcand : ∃ k₀ : Fin K, (α k₀, mTrue k₀) ∈
      pmadCandidates hL hM A constel (sseCodeword A α (constel ∘ mTrue)) T) :
    let xTrue := sparseVec α (constel ∘ mTrue); let y := sseCodeword A α (constel ∘ mTrue)
    let out := pmadRun hL hM mode A constel y T; out.vec = xTrue ∧ out.residual = 0 := by
  classical let y := sseCodeword A α (constel ∘ mTrue); obtain ⟨k₀, hk₀⟩ := hcand
  have hbr_rec := madRun_recovery_of_mul_lt hL hM mode A constel hA hpsk hα mTrue
    (fun j ↦ if j = α k₀ then constel (mTrue k₀) else 0) {α k₀}
    (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ Finset.mem_singleton_self _) hj)
    (fun k hk ↦ by
      rw [Finset.mem_singleton] at hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, hα.injective hk])
    (by simp) hcond
  have hmem_map : pmadBranch hL hM mode A constel y (α k₀, mTrue k₀) ∈
      (pmadCandidates hL hM A constel y T).map (pmadBranch hL hM mode A constel y) :=
    List.mem_map.mpr ⟨_, hk₀, rfl⟩
  have hnorm : ‖(pmadRun hL hM mode A constel y T).residual‖ ≤
      ‖(pmadBranch hL hM mode A constel y (α k₀, mTrue k₀)).residual‖ := by
    rw [pmadRun_def]
    cases hlist : (pmadCandidates hL hM A constel y T).map (pmadBranch hL hM mode A constel y) with
    | nil => rw [hlist] at hmem_map; simp at hmem_map
    | cons o os =>
      rw [hlist] at hmem_map; exact (selectMinResidualAux_mem_and_le os o).2 _ hmem_map
  have hbr0 : (pmadBranch hL hM mode A constel y (α k₀, mTrue k₀)).residual = 0 := by
    simpa [pmadBranch_def] using hbr_rec.2.2.1
  rw [hbr0, norm_zero] at hnorm
  exact pmadRun_recovery_of_inj hL hM mode A constel hpsk hα mTrue hK
    (injOn_sparse_of_two_mul_lt_sparkNat A hspark) (norm_le_zero_iff.mp hnorm)

private lemma witnessDict_unitNorm {N : ℕ} (hN : 4 ≤ N) {c : ℝ} (hNsq : (N : ℝ) * c ^ 2 = 1) :
    HasUnitNormCols (Matrix.of fun (i : Fin N) (j : Fin 5) ↦
      if j.1 < 4 then (if i.1 = j.1 then (1 : ℝ) else 0) else c) := by
  rw [hasUnitNormCols_def]
  intro j
  set M : Matrix (Fin N) (Fin 5) ℝ := Matrix.of fun i j ↦
    if j.1 < 4 then (if i.1 = j.1 then (1 : ℝ) else 0) else c
  have hsq : ‖Matrix.frameCol M j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    by_cases hj : j.1 < 4
    · have hsum : (∑ i : Fin N, ‖Matrix.frameCol M j i‖ ^ 2) =
          ‖Matrix.frameCol M j ⟨j.1, by omega⟩‖ ^ 2 := by
        refine Finset.sum_eq_single (⟨j.1, by omega⟩ : Fin N) (fun i _ hi ↦ ?_) (fun hm ↦
          absurd (Finset.mem_univ _) hm)
        have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
        simp [M, Matrix.frameCol_apply, hj, hne]
      rw [hsum]
      simp [M, Matrix.frameCol_apply, hj]
    · have hsum : (∑ i : Fin N, ‖Matrix.frameCol M j i‖ ^ 2) = ∑ _i : Fin N, c ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [M, Matrix.frameCol_apply, hj, Real.norm_eq_abs, sq_abs]
      rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hNsq]
  nlinarith [norm_nonneg (Matrix.frameCol M j)]

private lemma witnessDict_inner {N : ℕ} (hN : 4 ≤ N) {c : ℝ} {j₁ j₂ : Fin 5} (hne : j₁ ≠ j₂) :
    let M : Matrix (Fin N) (Fin 5) ℝ := Matrix.of fun i j ↦
      if j.1 < 4 then (if i.1 = j.1 then (1 : ℝ) else 0) else c
    ⟪Matrix.frameCol M j₁, Matrix.frameCol M j₂⟫_ℝ =
      if j₁.1 < 4 ∧ j₂.1 < 4 then 0 else c := by
  intro M
  rw [PiLp.inner_apply]
  by_cases hj₁ : j₁.1 < 4 <;> by_cases hj₂ : j₂.1 < 4
  · simp only [hj₁, hj₂, and_self, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi1 : i.1 = j₁.1
    · simp [M, Matrix.frameCol_apply, hj₁, hj₂, hi1, Fin.val_ne_of_ne hne]
    · simp [M, Matrix.frameCol_apply, hj₁, hi1]
  · simp only [hj₁, hj₂, and_false, ↓reduceIte]
    have hsum : (∑ i : Fin N, inner ℝ (Matrix.frameCol M j₁ i) (Matrix.frameCol M j₂ i)) =
        inner ℝ (Matrix.frameCol M j₁ ⟨j₁.1, by omega⟩)
          (Matrix.frameCol M j₂ ⟨j₁.1, by omega⟩) := by
      refine Finset.sum_eq_single (⟨j₁.1, by omega⟩ : Fin N) (fun i _ hi ↦ ?_) (fun hm ↦
        absurd (Finset.mem_univ _) hm)
      have hne' : i.1 ≠ j₁.1 := fun h ↦ hi (Fin.ext h)
      simp [M, Matrix.frameCol_apply, hj₁, hne']
    rw [hsum]
    simp [M, Matrix.frameCol_apply, hj₁, hj₂]
  · simp only [hj₁, hj₂, false_and, ↓reduceIte]
    have hsum : (∑ i : Fin N, inner ℝ (Matrix.frameCol M j₁ i) (Matrix.frameCol M j₂ i)) =
        inner ℝ (Matrix.frameCol M j₁ ⟨j₂.1, by omega⟩)
          (Matrix.frameCol M j₂ ⟨j₂.1, by omega⟩) := by
      refine Finset.sum_eq_single (⟨j₂.1, by omega⟩ : Fin N) (fun i _ hi ↦ ?_) (fun hm ↦
        absurd (Finset.mem_univ _) hm)
      have hne' : i.1 ≠ j₂.1 := fun h ↦ hi (Fin.ext h)
      simp [M, Matrix.frameCol_apply, hj₂, hne']
    rw [hsum]
    simp [M, Matrix.frameCol_apply, hj₁, hj₂]
  · exact absurd (Fin.ext (by omega)) hne

private lemma witnessDict_colMutualCoherence {N : ℕ} (hN : 4 ≤ N) {c : ℝ} (hc : 0 ≤ c)
    (hNsq : (N : ℝ) * c ^ 2 = 1) :
    (Matrix.of fun (i : Fin N) (j : Fin 5) ↦
      if j.1 < 4 then (if i.1 = j.1 then (1 : ℝ) else 0) else c).colMutualCoherence = c := by
  set M : Matrix (Fin N) (Fin 5) ℝ := Matrix.of fun i j ↦
    if j.1 < 4 then (if i.1 = j.1 then (1 : ℝ) else 0) else c
  have hunit := (hasUnitNormCols_def M).mp (witnessDict_unitNorm hN hNsq)
  refine le_antisymm ?_ ?_
  · rw [Matrix.colMutualCoherence_le_iff M hc]
    intro j₁ j₂ hne
    rw [hunit j₁, hunit j₂, mul_one, div_one, witnessDict_inner hN hne]
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg hc, hc]
  · have hbd := Matrix.norm_inner_frameCol_le_colMutualCoherence M (by decide : (0 : Fin 5) ≠ 4)
    rw [hunit 0, hunit 4, mul_one, mul_one, witnessDict_inner hN (by decide : (0 : Fin 5) ≠ 4)]
      at hbd
    have h04 : ¬ ((0 : Fin 5).1 < 4 ∧ (4 : Fin 5).1 < 4) := by decide
    simp only [h04, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg hc] at hbd
    exact hbd

private lemma witnessSubblock_valid :
    let Q : SubblockPartition 2 5 := ⟨![2, 3], fun k ↦ by fin_cases k <;> decide, by decide⟩
    let α : Fin 2 → Fin 5 := ![0, 4]
    ModeValidSelection (.sse Q) α := by
  intro Q α
  rw [modeValidSelection_def]
  dsimp only
  rw [SubblockPartition.isValidSelection_def]
  intro k
  fin_cases k <;> dsimp
  · rw [SubblockPartition.blockCols_def, Finset.mem_image]
    refine ⟨⟨0, by simp [Q]⟩, Finset.mem_univ _, Fin.ext ?_⟩
    have hs : Q.blockStart 0 = 0 := by rw [SubblockPartition.blockStart_def]; decide
    simp [SubblockPartition.blockCol_def, hs, α]
  · rw [SubblockPartition.blockCols_def, Finset.mem_image]
    refine ⟨⟨2, by simp [Q]⟩, Finset.mem_univ _, Fin.ext ?_⟩
    have hs : Q.blockStart 1 = 2 := by rw [SubblockPartition.blockStart_def]; decide
    simp [SubblockPartition.blockCol_def, hs, α]

/-- Unconditional non-degenerate (`K = 2`, `T = 2`) joint-hypothesis witness for `pmad_recovery`
in SSE mode with `N = 16, L = 5, M = 2` and BPSK constellation. -/
theorem pmad_recovery_joint_witness :
    let B : Matrix (Fin 16) (Fin 5) ℝ := Matrix.of fun i j ↦
      if j.1 < 4 then (if i.1 = j.1 then 1 else 0) else (1 / 4 : ℝ)
    let Q : SubblockPartition 2 5 := ⟨![2, 3], fun k ↦ by fin_cases k <;> decide, by decide⟩
    let α : Fin 2 → Fin 5 := ![0, 4]
    let mTrue : Fin 2 → Fin 2 := ![0, 0]
    let y := sseCodeword B α (bpsk ℝ ∘ mTrue)
    let out := pmadRun (by decide : 0 < 5) (by decide : 0 < 2) (.sse Q) B (bpsk ℝ) y 2
    HasUnitNormCols B ∧ B.colMutualCoherence = 1 / 4 ∧ IsPSKConstel (bpsk ℝ) ∧
      ModeValidSelection (.sse Q) α ∧
      2 * (2 : ℝ) * B.colMutualCoherence <
        min (1 + B.colMutualCoherence)
          (1 + 2 * B.colMutualCoherence - constelCoherence (bpsk ℝ)) ∧
      out.vec = sparseVec α (bpsk ℝ ∘ mTrue) ∧ out.residual = 0 := by
  intro B Q α mTrue y out
  have hB : HasUnitNormCols B := witnessDict_unitNorm (by decide) (by norm_num)
  have hμ : B.colMutualCoherence = 1 / 4 :=
    witnessDict_colMutualCoherence (by decide) (by norm_num) (by norm_num)
  have hpsk : IsPSKConstel (bpsk ℝ) := isPSKConstel_bpsk
  have hα : ModeValidSelection (.sse Q) α := witnessSubblock_valid
  have hcond : 2 * (2 : ℝ) * B.colMutualCoherence <
      min (1 + B.colMutualCoherence)
        (1 + 2 * B.colMutualCoherence - constelCoherence (bpsk ℝ)) := by
    rw [hμ, constelCoherence_bpsk]
    norm_num
  have hrec := pmad_recovery (T := 2) (by decide) (by decide) (.sse Q) B (bpsk ℝ) hB hpsk hα
    mTrue (by decide) (by decide) hcond
  exact ⟨hB, hμ, hpsk, hα, hcond, hrec.1, hrec.2⟩

private lemma witnessA_sparkNat :
    (Matrix.of fun (i : Fin 4) (j : Fin 5) ↦
      if j.1 < 4 then (if i.1 = j.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ)).sparkNat = 5 := by
  set A : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i j ↦
    if j.1 < 4 then (if i.1 = j.1 then 1 else 0) else (1 / 2 : ℝ)
  have hdep_univ : Matrix.IsLinearlyDependentSubfamily A Finset.univ := by
    rw [Matrix.isLinearlyDependentSubfamily_iff_exists_sum_eq_zero]
    refine ⟨![1, 1, 1, 1, -2], ⟨4, Finset.mem_univ _, by norm_num⟩, PiLp.ext fun i ↦ ?_⟩
    simp only [WithLp.ofLp_zero, Pi.zero_apply, Fin.sum_univ_five]
    fin_cases i <;> simp [A]
  have hmin : ∀ S : Finset (Fin 5), Matrix.IsLinearlyDependentSubfamily A S → S = Finset.univ := by
    intro S hS
    rw [Matrix.isLinearlyDependentSubfamily_iff_exists_sum_eq_zero] at hS
    obtain ⟨c, ⟨j₀, hj₀S, hcj₀⟩, hsum⟩ := hS
    let c' : Fin 5 → ℝ := fun j ↦ if j ∈ S then c j else 0
    have hrow (i : Fin 4) : c' ⟨i.1, by omega⟩ + c' 4 * (1 / 2 : ℝ) = 0 := by
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ WithLp.ofLp x i) hsum
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.frameCol_apply, WithLp.ofLp_zero, Pi.zero_apply] at hi
      have hrewrite : (∑ j ∈ S, c j * A i j) = ∑ j : Fin 5, c' j * A i j := by
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [c', hj])]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [c', hj]
      rw [hrewrite, Fin.sum_univ_five] at hi
      fin_cases i <;> dsimp <;> simp [A] at hi <;> linarith
    have hc4 : c' 4 ≠ 0 := by
      intro hc40
      have hc_lt (i : Fin 4) : c' ⟨i.1, by omega⟩ = 0 := by have := hrow i; linarith
      have hc_all : ∀ j : Fin 5, c' j = 0 := fun j ↦ by
        fin_cases j
        exacts [hc_lt 0, hc_lt 1, hc_lt 2, hc_lt 3, hc40]
      have h0 := hc_all j₀
      dsimp only [c'] at h0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj₀S h] at h0
      exact hcj₀ h0
    have h4S : (4 : Fin 5) ∈ S := by
      by_contra h4
      exact hc4 (by simp [c', h4])
    have hlt4S : ∀ i : Fin 4, (⟨i.1, by omega⟩ : Fin 5) ∈ S := by
      intro i
      by_contra hiS
      have h0 : c' ⟨i.1, by omega⟩ = 0 := by simp [c', hiS]
      have hr := hrow i
      rw [h0, zero_add] at hr
      exact hc4 (by linarith)
    refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
    fin_cases j
    exacts [hlt4S 0, hlt4S 1, hlt4S 2, hlt4S 3, h4S]
  obtain ⟨S, hScard, hSdep⟩ :=
    Matrix.exists_isLinearlyDependentSubfamily_card_eq_sparkNat_of_exists ⟨Finset.univ, hdep_univ⟩
  rw [hmin S hSdep] at hScard
  simpa using hScard.symm

/-- Unconditional non-degenerate (`K = 2`, `T = 2`) joint-hypothesis witness for
`pmad_recovery_of_two_mul_lt_sparkNat` in SSE mode with `N = 4, L = 5, M = 2` and BPSK. -/
theorem pmad_recovery_spark_joint_witness :
    let A : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i j ↦
      if j.1 < 4 then (if i.1 = j.1 then 1 else 0) else (1 / 2 : ℝ)
    let Q : SubblockPartition 2 5 := ⟨![2, 3], fun k ↦ by fin_cases k <;> decide, by decide⟩
    let α : Fin 2 → Fin 5 := ![0, 4]
    let mTrue : Fin 2 → Fin 2 := ![0, 0]
    let y := sseCodeword A α (bpsk ℝ ∘ mTrue)
    let out := pmadRun (by decide : 0 < 5) (by decide : 0 < 2) (.sse Q) A (bpsk ℝ) y 2
    HasUnitNormCols A ∧ A.colMutualCoherence = 1 / 2 ∧ IsPSKConstel (bpsk ℝ) ∧
      ModeValidSelection (.sse Q) α ∧ A.sparkNat = 5 ∧ 2 * 2 < A.sparkNat ∧
      2 * ((2 - 1 : ℕ) : ℝ) * A.colMutualCoherence <
        min (1 + A.colMutualCoherence)
          (1 + 2 * A.colMutualCoherence - constelCoherence (bpsk ℝ)) ∧
      (∃ k₀ : Fin 2, (α k₀, mTrue k₀) ∈
        pmadCandidates (by decide) (by decide) A (bpsk ℝ) y 2) ∧
      out.vec = sparseVec α (bpsk ℝ ∘ mTrue) ∧ out.residual = 0 := by
  intro A Q α mTrue y out
  have hA : HasUnitNormCols A := witnessDict_unitNorm (by decide) (by norm_num)
  have hμ : A.colMutualCoherence = 1 / 2 :=
    witnessDict_colMutualCoherence (by decide) (by norm_num) (by norm_num)
  have hpsk : IsPSKConstel (bpsk ℝ) := isPSKConstel_bpsk
  have hα : ModeValidSelection (.sse Q) α := witnessSubblock_valid
  have hspark_eq : A.sparkNat = 5 := witnessA_sparkNat
  have hspark : 2 * 2 < A.sparkNat := by rw [hspark_eq]; decide
  have hcond : 2 * ((2 - 1 : ℕ) : ℝ) * A.colMutualCoherence <
      min (1 + A.colMutualCoherence)
        (1 + 2 * A.colMutualCoherence - constelCoherence (bpsk ℝ)) := by
    rw [hμ, constelCoherence_bpsk]
    norm_num
  have hcorr (i : Fin 5) :
      madCorr A y i = if i = 0 ∨ i = 4 then (3 / 2 : ℝ) else 1 / 2 := by
    have hy_sum : y = Matrix.frameCol A 0 + Matrix.frameCol A 4 := by
      dsimp [y]
      rw [sseCodeword_def, Fin.sum_univ_two]
      simp [α, mTrue, bpsk_def]
    rw [hy_sum, madCorr_def, inner_add_right]
    have h0 : ⟪Matrix.frameCol A 0, Matrix.frameCol A 0⟫_ℝ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (hasUnitNormCols_def A).mp hA 0]; norm_num
    have h4 : ⟪Matrix.frameCol A 4, Matrix.frameCol A 4⟫_ℝ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (hasUnitNormCols_def A).mp hA 4]; norm_num
    fin_cases i <;> dsimp
    · rw [h0, witnessDict_inner (N := 4) (c := (1 / 2 : ℝ)) (by decide)
        (by decide : (0 : Fin 5) ≠ 4)]
      norm_num
    · rw [witnessDict_inner (N := 4) (c := (1 / 2 : ℝ)) (by decide) (by decide : (1 : Fin 5) ≠ 0),
        witnessDict_inner (N := 4) (c := (1 / 2 : ℝ)) (by decide) (by decide : (1 : Fin 5) ≠ 4)]
      norm_num
    · rw [witnessDict_inner (N := 4) (c := (1 / 2 : ℝ)) (by decide) (by decide : (2 : Fin 5) ≠ 0),
        witnessDict_inner (N := 4) (c := (1 / 2 : ℝ)) (by decide) (by decide : (2 : Fin 5) ≠ 4)]
      norm_num
    · rw [witnessDict_inner (N := 4) (c := (1 / 2 : ℝ)) (by decide) (by decide : (3 : Fin 5) ≠ 0),
        witnessDict_inner (N := 4) (c := (1 / 2 : ℝ)) (by decide) (by decide : (3 : Fin 5) ≠ 4)]
      norm_num
    · rw [witnessDict_inner (N := 4) (c := (1 / 2 : ℝ)) (by decide) (by decide : (4 : Fin 5) ≠ 0),
        h4]
      norm_num
  have hmet (i : Fin 5) (m : Fin 2) : madMetric A (bpsk ℝ) y i m ≤ 1 := by
    rw [madMetric_def, hcorr i]
    fin_cases m <;> split_ifs <;> simp [bpsk_def] <;> norm_num
  have hmet00 : madMetric A (bpsk ℝ) y 0 0 = 1 := by
    rw [madMetric_def, hcorr 0]
    simp [bpsk_def]; norm_num
  have hsel : selectBestPair (by decide) (by decide) A (bpsk ℝ) y ∅ = (0, 0) :=
    selectBestPair_eq_of_max_lex (by decide) (by decide) A (bpsk ℝ) y
      (Finset.notMem_empty 0) 0 (fun i _ m ↦ hmet00 ▸ hmet i m)
      (fun _ _ _ _ ↦ by rw [pairRank_def, pairRank_def]; exact Nat.zero_le _)
  have hcand : ∃ k₀ : Fin 2, (α k₀, mTrue k₀) ∈
      pmadCandidates (by decide) (by decide) A (bpsk ℝ) y 2 := by
    refine ⟨0, ?_⟩
    rw [pmadCandidates_def, pmadCandidatesAux, hsel]
    exact List.mem_cons_self
  have hrec := pmad_recovery_of_two_mul_lt_sparkNat (T := 2) (by decide) (by decide) (.sse Q) A
    (bpsk ℝ) hA hpsk hα mTrue (by decide) hspark hcond hcand
  exact ⟨hA, hμ, hpsk, hα, hspark_eq, hspark, hcond, hcand, hrec.1, hrec.2⟩

end PMAD

/-! ### 3. Section VI: Offset-QPSK constellations and interference anti-alignment -/

section OffsetQPSK

/-- Offset-QPSK constellation for sub-block `k : Fin K`: standard QPSK rotated by `k π / (2K)`. -/
noncomputable def offsetQPSK {K : ℕ} (k : Fin K) : Fin 4 → ℂ :=
  fun m ↦ Complex.exp (Complex.I * (((k.1 : ℝ) * Real.pi / (2 * K) : ℝ) : ℂ)) * qpsk m

theorem offsetQPSK_def {K : ℕ} (k : Fin K) (m : Fin 4) : offsetQPSK k m =
    Complex.exp (Complex.I * (((k.1 : ℝ) * Real.pi / (2 * K) : ℝ) : ℂ)) * qpsk m := by rfl

theorem isPSKConstel_offsetQPSK {K : ℕ} (k : Fin K) : IsPSKConstel (offsetQPSK k) := by
  rw [isPSKConstel_iff]
  intro m
  rw [offsetQPSK_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact isPSKConstel_iff.mp isPSKConstel_qpsk m

theorem constelCoherence_offsetQPSK {K : ℕ} (k : Fin K) : constelCoherence (offsetQPSK k) = 0 := by
  have hu : ‖Complex.exp (Complex.I * (((k.1 : ℝ) * Real.pi / (2 * K) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
  exact (constelCoherence_phase_invariant qpsk hu).trans constelCoherence_qpsk

/-- Decomposition of correlation `⟪a_{α i}, s + v⟫` on an active column `α i`. -/
theorem madCorr_active_eq {N L K : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin N) (Fin L) 𝕜)
    (hA : HasUnitNormCols A) (α : Fin K → Fin L) (β : Fin K → 𝕜)
    (v : EuclideanSpace 𝕜 (Fin N)) (i : Fin K) :
    madCorr A (sseCodeword A α β + v) (α i) = β i + (∑ k ∈ Finset.univ.erase i,
      β k * ⟪Matrix.frameCol A (α i), Matrix.frameCol A (α k)⟫_𝕜) + madCorr A v (α i) := by
  rw [madCorr_def, inner_add_right, sseCodeword_def, ← madCorr_def, madCorr_sum_smul,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hself : ⟪Matrix.frameCol A (α i), Matrix.frameCol A (α i)⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, (hasUnitNormCols_def A).mp hA (α i)]; norm_num
  rw [hself, mul_one, ← madCorr_def]

/-- Interference-sum bound for `madCorr` on active column `α i`. -/
theorem norm_madCorr_active_sub_le {N L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin L) 𝕜) (hA : HasUnitNormCols A) {α : Fin K → Fin L}
    (hα : Function.Injective α) (β : Fin K → 𝕜) (v : EuclideanSpace 𝕜 (Fin N)) (i : Fin K) :
    ‖madCorr A (sseCodeword A α β + v) (α i) - β i - madCorr A v (α i)‖ ≤
      (∑ k ∈ Finset.univ.erase i, ‖β k‖) * A.colMutualCoherence := by
  rw [madCorr_active_eq A hA α β v i]
  have hsub : β i + (∑ k ∈ Finset.univ.erase i,
        β k * ⟪Matrix.frameCol A (α i), Matrix.frameCol A (α k)⟫_𝕜) + madCorr A v (α i) -
      β i - madCorr A v (α i) =
      ∑ k ∈ Finset.univ.erase i, β k * ⟪Matrix.frameCol A (α i), Matrix.frameCol A (α k)⟫_𝕜 := by
    ring
  rw [hsub, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hc := Matrix.norm_inner_frameCol_le_colMutualCoherence A
    (hα.ne (Finset.ne_of_mem_erase hk).symm)
  rwa [(hasUnitNormCols_def A).mp hA _, (hasUnitNormCols_def A).mp hA _, mul_one, mul_one] at hc

theorem norm_madCorr_active_sub_le_of_unit {N L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin L) 𝕜) (hA : HasUnitNormCols A) {α : Fin K → Fin L}
    (hα : Function.Injective α) {β : Fin K → 𝕜} (hβ : ∀ k, ‖β k‖ = 1)
    (v : EuclideanSpace 𝕜 (Fin N)) (i : Fin K) :
    ‖madCorr A (sseCodeword A α β + v) (α i) - β i - madCorr A v (α i)‖ ≤
      ((K - 1 : ℕ) : ℝ) * A.colMutualCoherence := by
  have h := norm_madCorr_active_sub_le A hA hα β v i
  simpa [hβ, Finset.card_erase_of_mem (Finset.mem_univ i)] using h

/-- Strict anti-alignment of offset-QPSK interference across distinct sub-blocks: for `k₁ < k₂`
and any four-phase factor `s ∈ {±1, ±i}`, `‖offsetQPSK k₁ m₁ + offsetQPSK k₂ m₂ * s‖ < 2`. -/
theorem norm_add_offsetQPSK_mul_lt_two {K : ℕ} {k₁ k₂ : Fin K} (hk : k₁ < k₂)
    (m₁ m₂ : Fin 4) {s : ℂ} (hs : s ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) :
    ‖offsetQPSK k₁ m₁ + offsetQPSK k₂ m₂ * s‖ < 2 := by
  let δ : ℝ := ((k₂.1 : ℝ) - k₁.1) * Real.pi / (2 * K)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) k₁.2)
  have hδ_pos : 0 < δ := by
    have : (k₁.1 : ℝ) < k₂.1 := Nat.cast_lt.mpr hk; dsimp [δ]; positivity
  have hδ_lt : δ < Real.pi / 2 := by
    have : (k₂.1 : ℝ) < K := Nat.cast_lt.mpr k₂.2; have : (0 : ℝ) ≤ k₁.1 := Nat.cast_nonneg _
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
  let u₁ : ℂ := Complex.exp (Complex.I * (((k₁.1 : ℝ) * Real.pi / (2 * K) : ℝ) : ℂ))
  let w : ℂ := star (qpsk m₁) * (qpsk m₂ * s)
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
  have hq₁ : qpsk m₁ * star (qpsk m₁) = 1 := by fin_cases m₁ <;> simp [qpsk_def]
  have hw_mem : w ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
    dsimp [w]
    rcases hs with rfl | rfl | rfl | rfl <;> fin_cases m₁ <;> fin_cases m₂ <;> simp [qpsk_def]
  have hfac : offsetQPSK k₁ m₁ + offsetQPSK k₂ m₂ * s =
      u₁ * qpsk m₁ * (1 + Complex.exp (Complex.I * (δ : ℂ)) * w) := by
    have hexp : Complex.exp (Complex.I * (((k₂.1 : ℝ) * Real.pi / (2 * K) : ℝ) : ℂ)) =
        u₁ * Complex.exp (Complex.I * (δ : ℂ)) := by
      dsimp [u₁, δ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [RCLike.star_def] at hq₁; dsimp [offsetQPSK, w]; rw [hexp]
    linear_combination -(u₁ * Complex.exp (Complex.I * (δ : ℂ)) * qpsk m₂ * s) * hq₁
  have hnorm_fac : ‖1 + Complex.exp (Complex.I * (δ : ℂ)) * w‖ < 2 := by
    have hcos_lt : Real.cos δ < 1 := lt_of_le_of_ne (Real.cos_le_one δ) fun heq ↦ by
      have hsin0 : Real.sin δ = 0 := by nlinarith [Real.sin_sq_add_cos_sq δ]
      linarith [Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])]
    have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_lt⟩
    have hsin_lt : |Real.sin δ| < 1 := abs_lt.mpr
      ⟨by linarith [Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])],
       by have := Real.sin_sq_add_cos_sq δ; nlinarith [sq_nonneg (Real.sin δ)]⟩
    have hexp_eq : Complex.exp (Complex.I * (δ : ℂ)) =
        (Real.cos δ : ℂ) + (Real.sin δ : ℂ) * Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre_z : (Complex.exp (Complex.I * (δ : ℂ)) * w).re < 1 := by
      have hmul_re (a b : ℝ) (z : ℂ) :
          (((a : ℂ) + (b : ℂ) * Complex.I) * z).re = a * z.re - b * z.im := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hexp_eq, hmul_re]; rcases hw_mem with hw | hw | hw | hw <;> rw [hw]
      · simpa using hcos_lt
      · simp; linarith
      · simp; linarith [(abs_lt.mp hsin_lt).1]
      · simp; linarith [(abs_lt.mp hsin_lt).2]
    have hw_norm : ‖w‖ = 1 := by rcases hw_mem with hw | hw | hw | hw <;> rw [hw] <;> simp
    have h1w : ‖Complex.exp (Complex.I * (δ : ℂ)) * w‖ = 1 := by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, hw_norm, mul_one]
    have hsq : ‖1 + Complex.exp (Complex.I * (δ : ℂ)) * w‖ ^ 2 =
        2 + 2 * (Complex.exp (Complex.I * (δ : ℂ)) * w).re := by
      rw [norm_add_sq_real, norm_one, h1w, one_pow, Complex.inner]; simp; ring
    nlinarith [norm_nonneg (1 + Complex.exp (Complex.I * (δ : ℂ)) * w)]
  rw [hfac, norm_mul, norm_mul, hu₁, isPSKConstel_iff.mp isPSKConstel_qpsk m₁, one_mul, one_mul]
  exact hnorm_fac

end OffsetQPSK

end Papers.arxiv_2303_13860
