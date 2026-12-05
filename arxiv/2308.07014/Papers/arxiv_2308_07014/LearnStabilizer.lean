module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.LearnStabilizerDef

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer-Group Learning Theorem (`arXiv:2308.07014`, Theorem 8)

This module proves **Theorem 8** (`\label{thm:learn-cs}`, `main.tex:489-596`) for **Algorithm 1**
(`learnStabilizerAlgo` from `LearnStabilizerDef.lean`): given single-copy access to an unknown
$n$-qubit pure state $|\psi\rangle$ of stabilizer dimension at least $r = n - t$ and precision
$\epsilon > 0$, `learnStabilizerAlgo n t ε` outputs independent commuting Hermitian generators of
a stabilizer group $\mathcal{S}$ with $\mathrm{rank}(\mathcal{S}) \ge r$ and
$D(|\psi\rangle, \mathcal{S}) < \epsilon$ with failure probability at most $2^{-n}$, using
$O(n^2 2^t + n^2 / \epsilon^2)$ single-copy Clifford measurements and
$O(n^4 2^t + n^4 / \epsilon^2)$ total time.

## Main results

* `Papers.arxiv_2308_07014.theorem_learn_cs`: **Theorem 8**.
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding Cslib.Quantum
open scoped BigOperators Matrix

public section

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-! ### 1. Step 2 invariant, false-positive bound, and supermartingale progress -/

private lemma finrank_le_of_isIsotropic {n : ℕ} {W : Submodule (ZMod 2) (SymplecticSpace n)}
    (hiso : IsIsotropic W) : Module.finrank (ZMod 2) W ≤ n := by
  have hle : W ≤ PauliOp.symplecticBilin.orthogonal W := fun u hu v hv ↦ by
    rw [PauliOp.symplecticBilin_apply]
    exact hiso v hv u hu
  have hfin : Module.finrank (ZMod 2) W ≤
      Module.finrank (ZMod 2) (PauliOp.symplecticBilin.orthogonal W) := Submodule.finrank_mono hle
  have hadd := finrank_orthogonal_add W
  omega

/-- Good invariant for Step 2 states: every accumulated generator squares to `1` and has `+1`
measurement probability at least `0.99` on `|ψ⟩`. -/
private def GoodStep2State {n : ℕ} (ψ : QubitHilbert (Fin n)) (st : ValidBasisState n) : Prop :=
  ∀ P ∈ st.1.gens, P * P = 1 ∧ (99 / 100 : ℝ) ≤ (pauliProj P * Cslib.Quantum.pureState ψ).trace.re

private lemma goodStep2State_commute {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    {st : ValidBasisState n} (hgood : GoodStep2State ψ st) :
    ∀ P ∈ st.1.gens, ∀ Q ∈ st.1.gens, Commute P Q :=
  fun P hP Q hQ ↦ lemma_comm hψ (hgood P hP).2 (hgood Q hQ).2

private lemma goodStep2State_length_le {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    {st : ValidBasisState n} (hgood : GoodStep2State ψ st) :
    st.1.gens.length ≤ n := by
  have hcomm := goodStep2State_commute hψ hgood
  have hiso : IsIsotropic st.1.sympSpan := by
    intro u hu v hv
    rw [← PauliOp.symplecticBilin_apply]
    rw [SympBasisState.sympSpan_eq_span_gens] at hu hv
    refine Submodule.span_induction (p := fun x _ ↦
        PauliOp.symplecticBilin x v = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨P, hP, rfl⟩
      refine Submodule.span_induction (p := fun y _ ↦
          PauliOp.symplecticBilin P.symplecticVec y = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨Q, hQ, rfl⟩
        rw [PauliOp.symplecticBilin_apply]
        exact (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mp (hcomm P hP Q hQ)
      · rw [map_zero]
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro a x _ hx; rw [map_smul, hx, smul_zero]
    · rw [map_zero, LinearMap.zero_apply]
    · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    · intro a x _ hx; rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hspan_eq : st.1.sympSpan =
      Submodule.span (ZMod 2) (Set.range fun i : Fin st.1.gens.length ↦
        (st.1.gens.get i).symplecticVec) := by
    rw [SympBasisState.sympSpan_eq_span_gens]
    apply le_antisymm <;> refine Submodule.span_mono ?_
    · rintro _ ⟨P, hP, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
      exact ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨st.1.gens.get i, List.get_mem _ i, rfl⟩
  have hrk : Module.finrank (ZMod 2) st.1.sympSpan = st.1.gens.length := by
    rw [hspan_eq, finrank_span_eq_card (SympBasisState.valid_gens_linearIndependent st.2),
      Fintype.card_fin]
  rw [← hrk]
  exact finrank_le_of_isIsotropic hiso

/-- Step 2 single-round false-positive bound: conditioned on a good state `st`, the probability of
inserting any operator with `+1` probability `< 0.99` is at most `2^(n + 1) * (99 / 100)^m`. -/
private lemma step2Round_bad_le {n m : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    {st : ValidBasisState n} (hgood : GoodStep2State ψ st) :
    ((step2Round n m st).run ψ hψ).toOuterMeasure {s : ValidBasisState n | GoodStep2State ψ s}ᶜ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (99 / 100 : ℝ) ^ m) := by
  classical
  rw [step2Round_run, pmf_toOuterMeasure_bind]
  have hT_bound : ∀ T : StabilizerBasisSample n,
      (((SingleCopyAlgo.replicate m
          (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ).bind fun Y ↦
          PMF.pure (⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
              signedPauli p.2 (pauliProd T.gens p.1)),
            SympBasisState.valid_addList st.2 _⟩ : ValidBasisState n)).toOuterMeasure
          {s : ValidBasisState n | GoodStep2State ψ s}ᶜ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (99 / 100 : ℝ) ^ m) := by
    intro T
    rw [pmf_toOuterMeasure_bind]
    simp_rw [pmf_toOuterMeasure_pure]
    let pY := (SingleCopyAlgo.replicate m
      (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ
    let badPair : ((Fin n → ZMod 2) × ZMod 2) → Prop := fun pr ↦
      (pauliProj (signedPauli pr.2 (pauliProd T.gens pr.1)) *
        Cslib.Quantum.pureState ψ).trace.re < 99 / 100
    let E : ((Fin n → ZMod 2) × ZMod 2) → Set (Fin m → Fin n → ZMod 2) := fun pr ↦
      if badPair pr then {Y | ∀ i : Fin m, ∑ j : Fin n, pr.1 j * Y i j = pr.2} else ∅
    let BadY : Set (Fin m → Fin n → ZMod 2) :=
      {Y | ¬ GoodStep2State ψ ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
          signedPauli p.2 (pauliProd T.gens p.1)),
        SympBasisState.valid_addList st.2 _⟩}
    have hsub : BadY ⊆ ⋃ pr ∈ (Finset.univ : Finset ((Fin n → ZMod 2) × ZMod 2)), E pr := by
      intro Y hY
      change ¬ GoodStep2State ψ _ at hY
      simp only [GoodStep2State, not_forall] at hY
      rcases hY with ⟨P, hP_mem, hP_bad⟩
      rcases SympBasisState.mem_gens_addList_or st.1 _ P hP_mem with hst_mem | hcand_mem
      · exact (hP_bad (hgood P hst_mem)).elim
      · rcases List.mem_map.mp hcand_mem with ⟨pr, hpr_sol, rfl⟩
        have hsqP : signedPauli pr.2 (pauliProd T.gens pr.1) *
            signedPauli pr.2 (pauliProd T.gens pr.1) = 1 :=
          signedPauli_mul_self pr.2 (pauliProd_mul_self T.gens T.sq T.comm pr.1)
        have hlt : badPair pr := lt_of_not_ge fun hge ↦ hP_bad ⟨hsqP, hge⟩
        refine Set.mem_iUnion₂.mpr ⟨pr, Finset.mem_univ pr, ?_⟩
        simp only [E, hlt, ↓reduceIte]
        intro i
        have hsol := affineKernelBasis_mem_sol Y hpr_sol i
        simpa only [mul_comm] using hsol
    have hmeas_eq :
        (∑' Y : Fin m → Fin n → ZMod 2, pY Y *
            ({s : ValidBasisState n | GoodStep2State ψ s}ᶜ).indicator (fun _ ↦ (1 : ENNReal))
              ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
                  signedPauli p.2 (pauliProd T.gens p.1)),
                SympBasisState.valid_addList st.2 _⟩) =
          pY.toOuterMeasure BadY := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun Y ↦ ?_
      by_cases h : Y ∈ BadY
      · have hc : (⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
            signedPauli p.2 (pauliProd T.gens p.1)),
            SympBasisState.valid_addList st.2 _⟩ : ValidBasisState n) ∈
            {s : ValidBasisState n | GoodStep2State ψ s}ᶜ := h
        rw [Set.indicator_of_mem hc, Set.indicator_of_mem h, mul_one]
      · have hnc : (⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
            signedPauli p.2 (pauliProd T.gens p.1)),
            SympBasisState.valid_addList st.2 _⟩ : ValidBasisState n) ∉
            {s : ValidBasisState n | GoodStep2State ψ s}ᶜ := h
        rw [Set.indicator_of_notMem hnc, Set.indicator_of_notMem h, mul_zero]
    rw [hmeas_eq]
    calc pY.toOuterMeasure BadY
        ≤ pY.toOuterMeasure (⋃ pr ∈ (Finset.univ : Finset ((Fin n → ZMod 2) × ZMod 2)), E pr) :=
          pY.toOuterMeasure.mono hsub
      _ ≤ ∑ pr ∈ (Finset.univ : Finset ((Fin n → ZMod 2) × ZMod 2)), pY.toOuterMeasure (E pr) :=
          pmf_toOuterMeasure_biUnion_le pY Finset.univ E
      _ ≤ ∑ _pr ∈ (Finset.univ : Finset ((Fin n → ZMod 2) × ZMod 2)),
            ENNReal.ofReal ((99 / 100 : ℝ) ^ m) := by
          refine Finset.sum_le_sum fun pr _ ↦ ?_
          dsimp only [E]
          split_ifs with hlt
          · have hrep := pmf_replicate_all_event m
              (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0) ψ hψ
              (fun y ↦ ∑ j : Fin n, pr.1 j * y j = pr.2)
            have hrun1 : (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0).run ψ hψ =
                cliffordMeasure T.circuit ψ hψ := by
              simp [SingleCopyAlgo.run_measureClifford, SingleCopyAlgo.run_done, PMF.bind_pure]
            rw [hrun1] at hrep
            change pY.toOuterMeasure {Y | ∀ i : Fin m, ∑ j : Fin n, pr.1 j * Y i j = pr.2} ≤ _
            rw [hrep]
            have h1 := cliffordMeasure_pauliProj_eq le_rfl T.circuit T.gens
              (fun i ↦ by simpa using T.diag i) pr.1 pr.2 hψ
            have hfin : (cliffordMeasure T.circuit ψ hψ).toOuterMeasure
                {y : Fin n → ZMod 2 | ∑ j : Fin n, pr.1 j * y j = pr.2} ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
            have hsingle : (cliffordMeasure T.circuit ψ hψ).toOuterMeasure
                {y : Fin n → ZMod 2 | ∑ j : Fin n, pr.1 j * y j = pr.2} ≤
                ENNReal.ofReal (99 / 100 : ℝ) := by
              rw [← ENNReal.ofReal_toReal hfin]
              refine ENNReal.ofReal_le_ofReal ?_
              have hset_eq :
                  {y : Fin n → ZMod 2 | ∑ j : Fin n, pr.1 j * y j = pr.2} =
                    {y : Fin n → ZMod 2 |
                      ∑ j : Fin n, pr.1 j * y (Fin.castLE le_rfl j) = pr.2} := by
                ext y; simp
              rw [hset_eq, h1, ← signedPauli_eq]
              exact hlt.le
            calc ((cliffordMeasure T.circuit ψ hψ).toOuterMeasure
                    {y | ∑ j : Fin n, pr.1 j * y j = pr.2}) ^ m
                ≤ (ENNReal.ofReal (99 / 100 : ℝ)) ^ m := pow_le_pow_left' hsingle m
              _ = ENNReal.ofReal ((99 / 100 : ℝ) ^ m) :=
                  (ENNReal.ofReal_pow (by norm_num) m).symm
          · simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (99 / 100 : ℝ) ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : Fintype.card ((Fin n → ZMod 2) × ZMod 2) = 2 ^ (n + 1) := by
            simp [ZMod.card, pow_succ]
          rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast; ring
  calc (∑' T, (sampleRandomMaxStabilizer n).run ψ hψ T * _)
      ≤ ∑' T, (sampleRandomMaxStabilizer n).run ψ hψ T *
          ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (99 / 100 : ℝ) ^ m) :=
        tsum_le_tsum fun T ↦ mul_le_mul_right (hT_bound T) _
    _ = (∑' T, (sampleRandomMaxStabilizer n).run ψ hψ T) *
          ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (99 / 100 : ℝ) ^ m) := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (99 / 100 : ℝ) ^ m) := by
        rw [((sampleRandomMaxStabilizer n).run ψ hψ).tsum_coe, one_mul]

private lemma re_trace_pauliProj_eq_one_of_mem_stateStabilizer {n : ℕ} {ψ : QubitHilbert (Fin n)}
    (hψ : ‖ψ‖ = 1) {P : PauliOp (Fin n)} (hP : P ∈ (stateStabilizer ψ hψ).stabilizer) :
    (pauliProj P * Cslib.Quantum.pureState ψ).trace.re = 1 := by
  have hPψ : P.toLin ψ = ψ := (mem_stateStabilizer_iff hψ).mp hP
  have hmat : P.toMatrix *ᵥ ψ.ofLp = ψ.ofLp := by
    simpa [PauliOp.toLin_def] using congrArg WithLp.ofLp hPψ
  have hproj : pauliProj P *ᵥ ψ.ofLp = ψ.ofLp := by
    rw [pauliProj_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hmat]
    ext x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [trace_mul_pureState, hproj]
  change (inner ℂ ψ ψ).re = 1
  rw [inner_self_eq_norm_sq_to_K, hψ]
  simp

private lemma step2Round_progress_potential {n t m : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (hdim : n - t ≤ stabilizerDim ψ) (st : ValidBasisState n) :
    let Sfull := stateStabilizer ψ hψ
    let rfull := stabilizerRank Sfull
    let rk : ValidBasisState n → ℕ :=
      fun s ↦ Module.finrank (ZMod 2) ↥(Sfull.symplecticSubspace ⊓ s.1.sympSpan)
    let Φ : ValidBasisState n → ENNReal :=
      fun s ↦ if rk s < rfull then (2 : ENNReal) ^ (rfull - 1 - rk s) else 0
    let p0 : ℝ := 1 / (6 * (2 : ℝ) ^ t)
    (∑' st', (step2Round n m st).run ψ hψ st' * Φ st') ≤
      ENNReal.ofReal (1 - p0 / 2) * Φ st := by
  classical
  intro Sfull rfull rk Φ p0
  have hrfull_eq : rfull = stabilizerDim ψ := (stabilizerDim_eq_rank_stateStabilizer ψ hψ).symm
  have hrfull_ge : n - t ≤ rfull := hrfull_eq ▸ hdim
  have hmono_rk : ∀ L : List (PauliOp (Fin n)),
      rk st ≤ rk ⟨st.1.addList L, SympBasisState.valid_addList st.2 L⟩ := fun L ↦
    Submodule.finrank_mono (inf_le_inf_left _ (SympBasisState.sympSpan_le_addList st.1 L))
  have hmono_Φ : ∀ L : List (PauliOp (Fin n)),
      Φ ⟨st.1.addList L, SympBasisState.valid_addList st.2 L⟩ ≤ Φ st := by
    intro L
    have hle := hmono_rk L
    dsimp only [Φ]
    split_ifs with h1 h2
    · exact pow_le_pow_right₀ (by norm_num) (by omega)
    · omega
    · exact bot_le
    · exact le_rfl
  by_cases hlt : rk st < rfull
  · have hrfull_pos : 0 < rfull := lt_of_le_of_lt (Nat.zero_le _) hlt
    let U := Sfull.symplecticSubspace ⊓ st.1.sympSpan
    have hU_lt : U < Sfull.symplecticSubspace := by
      refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
      have h1 : rk st = rfull := by
        change Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) Sfull.symplecticSubspace
        rw [heq]
      omega
    let GoodT : Set (StabilizerBasisSample n) :=
      {T | ¬ (Sfull.symplecticSubspace ⊓ T.toMaxStabilizer.1.symplecticSubspace ≤ U)}
    have hgood_drop : ∀ T ∈ GoodT,
        (∑' Y : Fin m → Fin n → ZMod 2,
            (SingleCopyAlgo.replicate m
              (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y *
              Φ ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
                  signedPauli p.2 (pauliProd T.gens p.1)),
                SympBasisState.valid_addList st.2 _⟩) ≤
          ENNReal.ofReal (1 / 2 : ℝ) * Φ st := by
      intro T hT
      have hnotle : ¬ (Sfull.symplecticSubspace ⊓ T.toMaxStabilizer.1.symplecticSubspace ≤ U) := hT
      rw [IsConcreteLE.not_le_iff_exists] at hnotle
      rcases hnotle with ⟨v, ⟨hvS, hvT⟩, hvnotU⟩
      rcases Sfull.mem_symplecticSubspace_iff.mp hvS with ⟨P, hP_S, rfl⟩
      have hv_not_span : P.symplecticVec ∉ st.1.sympSpan := fun hmem ↦ hvnotU ⟨hvS, hmem⟩
      have hT_sub : T.toMaxStabilizer.1.symplecticSubspace =
          Submodule.span (ZMod 2) (Set.range fun j : Fin n ↦ (T.gens j).symplecticVec) := by
        rw [StabilizerBasisSample.toMaxStabilizer_val]
        exact symplecticSubspace_stabilizerOfGenerators T.gens T.sq T.comm T.indep
      have hvT' : P.symplecticVec ∈
          Submodule.span (ZMod 2) (Set.range fun j : Fin n ↦ (T.gens j).symplecticVec) :=
        hT_sub ▸ hvT
      rw [Submodule.mem_span_range_iff_exists_fun] at hvT'
      rcases hvT' with ⟨a, ha⟩
      have hsymp_eq : P.symplecticVec = (pauliProd T.gens a).symplecticVec := by
        rw [pauliProd_symplecticVec, ha]
      obtain ⟨σ, hP_eq⟩ := exists_sign_eq_of_symplecticVec_eq (Sfull.mul_self_eq_one hP_S)
        (pauliProd_mul_self T.gens T.sq T.comm a) hsymp_eq
      have hprob1 : (cliffordMeasure T.circuit ψ hψ).toOuterMeasure
          {y : Fin n → ZMod 2 | ∑ j : Fin n, a j * y j = σ} = 1 := by
        have h1 := cliffordMeasure_pauliProj_eq le_rfl T.circuit T.gens
          (fun i ↦ by simpa using T.diag i) a σ hψ
        have hset_eq :
            {y : Fin n → ZMod 2 | ∑ j : Fin n, a j * y j = σ} =
              {y : Fin n → ZMod 2 | ∑ j : Fin n, a j * y (Fin.castLE le_rfl j) = σ} := by
          ext y; simp
        rw [hset_eq]
        have hre1 : (pauliProj (signedPauli σ (pauliProd T.gens a)) *
            Cslib.Quantum.pureState ψ).trace.re = 1 :=
          hP_eq ▸ re_trace_pauliProj_eq_one_of_mem_stateStabilizer hψ hP_S
        have htoReal : ((cliffordMeasure T.circuit ψ hψ).toOuterMeasure
            {y : Fin n → ZMod 2 | ∑ j : Fin n, a j * y (Fin.castLE le_rfl j) = σ}).toReal = 1 := by
          rw [h1, ← signedPauli_eq]; exact hre1
        have hfin : (cliffordMeasure T.circuit ψ hψ).toOuterMeasure
            {y : Fin n → ZMod 2 | ∑ j : Fin n, a j * y (Fin.castLE le_rfl j) = σ} ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
        rw [← ENNReal.ofReal_toReal hfin, htoReal, ENNReal.ofReal_one]
      have hstep_drop : ∀ Y : Fin m → Fin n → ZMod 2,
          (SingleCopyAlgo.replicate m
            (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y ≠ 0 →
          Φ ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
              signedPauli p.2 (pauliProd T.gens p.1)),
            SympBasisState.valid_addList st.2 _⟩ ≤ ENNReal.ofReal (1 / 2 : ℝ) * Φ st := by
        intro Y hY
        have hrun1 : (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0).run ψ hψ =
            cliffordMeasure T.circuit ψ hψ := by
          simp [SingleCopyAlgo.run_measureClifford, SingleCopyAlgo.run_done, PMF.bind_pure]
        have hsol_all := pmf_replicate_all_of_support m
          (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0) ψ hψ
          (by rwa [hrun1]) hY
        have hmem_aff := affineKernelBasis_complete Y a σ fun i ↦ by
          simpa only [mul_comm] using hsol_all i
        set cand := (affineKernelBasis Y).map fun p ↦ signedPauli p.2 (pauliProd T.gens p.1)
        let ψmap : ((Fin n → ZMod 2) × ZMod 2) →ₗ[ZMod 2] SymplecticSpace n :=
          { toFun := fun p ↦ ∑ j : Fin n, p.1 j • (T.gens j).symplecticVec
            map_add' := fun p q ↦ by
              simp only [Prod.fst_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun c p ↦ by
              simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
                RingHom.id_apply] }
        have hP_in_span : P.symplecticVec ∈ (st.1.addList cand).sympSpan := by
          have hmap := Submodule.mem_map_of_mem (f := ψmap) hmem_aff
          have hval : ψmap (a, σ) = P.symplecticVec := by rw [← ha]; rfl
          rw [hval, Submodule.map_span] at hmap
          refine (Submodule.span_le.mpr ?_) hmap
          rintro _ ⟨pr, hpr, rfl⟩
          have hQ_mem : signedPauli pr.2 (pauliProd T.gens pr.1) ∈ cand :=
            List.mem_map.mpr ⟨pr, hpr, rfl⟩
          have hQ_symp := SympBasisState.mem_sympSpan_addList st.2 cand hQ_mem
          rwa [signedPauli_symplecticVec, pauliProd_symplecticVec] at hQ_symp
        have hU_strict : U < Sfull.symplecticSubspace ⊓ (st.1.addList cand).sympSpan := by
          refine lt_of_le_of_ne (inf_le_inf_left _ (SympBasisState.sympSpan_le_addList st.1 cand))
            fun heq ↦ hv_not_span ?_
          have hmem : P.symplecticVec ∈ U := heq ▸ ⟨hvS, hP_in_span⟩
          exact hmem.2
        have hrk_inc : rk st + 1 ≤ rk ⟨st.1.addList cand, SympBasisState.valid_addList st.2 cand⟩ :=
          Submodule.finrank_lt_finrank_of_lt hU_strict
        dsimp only [Φ]
        rw [ite_eq_left hlt]
        split_ifs with hlt'
        · have hpow_le : (2 : ENNReal) ^ (rfull - 1 - rk ⟨st.1.addList cand,
              SympBasisState.valid_addList st.2 cand⟩) * 2 ≤
              (2 : ENNReal) ^ (rfull - 1 - rk st) := by
            rw [← pow_succ]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hhalf_mul : ENNReal.ofReal (1 / 2 : ℝ) * (2 : ENNReal) = 1 := by
            rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
          calc (2 : ENNReal) ^ (rfull - 1 - rk ⟨st.1.addList cand,
                SympBasisState.valid_addList st.2 cand⟩)
              = ENNReal.ofReal (1 / 2 : ℝ) *
                  ((2 : ENNReal) ^ (rfull - 1 - rk ⟨st.1.addList cand,
                    SympBasisState.valid_addList st.2 cand⟩) * 2) := by
                rw [← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc, hhalf_mul, mul_one]
            _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * (2 : ENNReal) ^ (rfull - 1 - rk st) :=
                mul_le_mul_right hpow_le _
        · exact bot_le
      calc (∑' Y, (SingleCopyAlgo.replicate m
              (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y * _)
          ≤ ∑' Y, (SingleCopyAlgo.replicate m
              (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y *
                (ENNReal.ofReal (1 / 2 : ℝ) * Φ st) := by
            refine tsum_le_tsum fun Y ↦ ?_
            by_cases hY : (SingleCopyAlgo.replicate m
              (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y = 0
            · simp [hY]
            · exact mul_le_mul_right (hstep_drop Y hY) _
        _ = (∑' Y, (SingleCopyAlgo.replicate m
              (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y) *
              (ENNReal.ofReal (1 / 2 : ℝ) * Φ st) := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (1 / 2 : ℝ) * Φ st := by
            rw [((SingleCopyAlgo.replicate m _).run ψ hψ).tsum_coe, one_mul]
    have hany_le : ∀ T : StabilizerBasisSample n,
        (∑' Y : Fin m → Fin n → ZMod 2,
            (SingleCopyAlgo.replicate m
              (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y *
              Φ ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
                  signedPauli p.2 (pauliProd T.gens p.1)),
                SympBasisState.valid_addList st.2 _⟩) ≤ Φ st := by
      intro T
      calc (∑' Y, _ * _)
          ≤ ∑' Y, (SingleCopyAlgo.replicate m
              (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y * Φ st :=
            tsum_le_tsum fun Y ↦ mul_le_mul_right (hmono_Φ _) _
        _ = Φ st := by
            rw [ENNReal.tsum_mul_right, ((SingleCopyAlgo.replicate m _).run ψ hψ).tsum_coe, one_mul]
    have hp_good :
        ENNReal.ofReal p0 ≤ ((sampleRandomMaxStabilizer n).run ψ hψ).toOuterMeasure GoodT := by
      have hmap_eq : ((sampleRandomMaxStabilizer n).run ψ hψ).toOuterMeasure GoodT =
          (uniformMaxStabilizer n).toOuterMeasure
            {M : MaxStabilizer n | ¬ (Sfull.symplecticSubspace ⊓ M.1.symplecticSubspace ≤ U)} := by
        rw [← sampleRandomMaxStabilizer_run_map n ψ hψ, PMF.map, pmf_toOuterMeasure_bind]
        simp_rw [Function.comp_apply, pmf_toOuterMeasure_pure]
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun T ↦ ?_
        by_cases h : T ∈ GoodT
        · have hM : T.toMaxStabilizer ∈ {M : MaxStabilizer n |
              ¬ (Sfull.symplecticSubspace ⊓ M.1.symplecticSubspace ≤ U)} := h
          rw [Set.indicator_of_mem h, Set.indicator_of_mem hM, mul_one]
        · have hM : T.toMaxStabilizer ∉ {M : MaxStabilizer n |
              ¬ (Sfull.symplecticSubspace ⊓ M.1.symplecticSubspace ≤ U)} := h
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hM, mul_zero]
      rw [hmap_eq]
      have hfin : (uniformMaxStabilizer n).toOuterMeasure
          {M : MaxStabilizer n | ¬ (Sfull.symplecticSubspace ⊓ M.1.symplecticSubspace ≤ U)} ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
      rw [← ENNReal.ofReal_toReal hfin]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge := prob_stabilizerInter_not_subset_ge Sfull rfl hrfull_pos hU_lt
      refine le_trans ?_ hge
      dsimp only [p0]
      have hexp : n - rfull + 1 ≤ t + 1 := by omega
      have hpow : (2 : ℝ) ^ (n - rfull + 1) ≤ 2 * (2 : ℝ) ^ t := by
        calc (2 : ℝ) ^ (n - rfull + 1) ≤ (2 : ℝ) ^ (t + 1) :=
              pow_le_pow_right₀ (by norm_num) hexp
          _ = 2 * (2 : ℝ) ^ t := by rw [pow_succ']
      have hden : 2 * ((2 : ℝ) ^ (n - rfull + 1) + 1) ≤ 6 * (2 : ℝ) ^ t := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
        linarith
      exact one_div_le_one_div_of_le (by positivity) hden
    let q : PMF (StabilizerBasisSample n) := (sampleRandomMaxStabilizer n).run ψ hψ
    have hsplit_eq : (∑' st', (step2Round n m st).run ψ hψ st' * Φ st') =
        ∑' T, q T * (∑' Y, (SingleCopyAlgo.replicate m
          (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y *
            Φ ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
                signedPauli p.2 (pauliProd T.gens p.1)),
              SympBasisState.valid_addList st.2 _⟩) := by
      rw [step2Round_run]
      trans (∑' st', ∑' T, q T *
          ((SingleCopyAlgo.replicate m
            (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ).bind
              (fun Y ↦ PMF.pure ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
                  signedPauli p.2 (pauliProd T.gens p.1)),
                SympBasisState.valid_addList st.2 _⟩) st' * Φ st')
      · refine tsum_congr fun st' ↦ ?_
        rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      · rw [tsum_comm]
        refine tsum_congr fun T ↦ ?_
        simp_rw [mul_assoc, ENNReal.tsum_mul_left]
        congr 1
        trans (∑' st', ∑' Y, (SingleCopyAlgo.replicate m
            (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y *
              (PMF.pure ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
                  signedPauli p.2 (pauliProd T.gens p.1)),
                SympBasisState.valid_addList st.2 _⟩ st' * Φ st'))
        · refine tsum_congr fun st' ↦ ?_
          rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun Y ↦ mul_assoc _ _ _
        · rw [tsum_comm]
          refine tsum_congr fun Y ↦ ?_
          rw [ENNReal.tsum_mul_left]
          congr 1
          rw [tsum_eq_single (⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
              signedPauli p.2 (pauliProd T.gens p.1)),
            SympBasisState.valid_addList st.2 _⟩ : ValidBasisState n)]
          · simp
          · intro st' hne; simp [PMF.pure_apply, hne]
    rw [hsplit_eq]
    have hpg_fin : q.toOuterMeasure GoodT ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one q GoodT)
    have hpc_fin : q.toOuterMeasure GoodTᶜ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one q GoodTᶜ)
    have hsum_pg : q.toOuterMeasure GoodT + q.toOuterMeasure GoodTᶜ = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      have hfun : (fun T ↦ GoodT.indicator q T + GoodTᶜ.indicator q T) = fun T ↦ q T := by
        funext T
        by_cases h : T ∈ GoodT
        · have hnc : T ∉ GoodTᶜ := fun hc ↦ hc h
          simp [Set.indicator_of_mem h, Set.indicator_of_notMem hnc]
        · have hc : T ∈ GoodTᶜ := h
          simp [Set.indicator_of_notMem h, Set.indicator_of_mem hc]
      rw [hfun]; exact q.tsum_coe
    calc (∑' T, q T * _)
        ≤ ∑' T, (GoodT.indicator (fun T ↦ q T * (ENNReal.ofReal (1 / 2 : ℝ) * Φ st)) T +
            GoodTᶜ.indicator (fun T ↦ q T * Φ st) T) := by
          refine tsum_le_tsum fun T ↦ ?_
          by_cases hT : T ∈ GoodT
          · have hTnc : T ∉ GoodTᶜ := fun h ↦ h hT
            rw [Set.indicator_of_mem hT, Set.indicator_of_notMem hTnc, add_zero]
            exact mul_le_mul_right (hgood_drop T hT) _
          · have hTc : T ∈ GoodTᶜ := hT
            rw [Set.indicator_of_notMem hT, Set.indicator_of_mem hTc, zero_add]
            exact mul_le_mul_right (hany_le T) _
      _ = (q.toOuterMeasure GoodT * ENNReal.ofReal (1 / 2 : ℝ) + q.toOuterMeasure GoodTᶜ) *
            Φ st := by
          rw [tsum_add, add_mul, mul_assoc]
          congr 1
          · rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
            refine tsum_congr fun T ↦ ?_
            by_cases hT : T ∈ GoodT
            · rw [Set.indicator_of_mem hT, Set.indicator_of_mem hT]
            · rw [Set.indicator_of_notMem hT, Set.indicator_of_notMem hT, zero_mul]
          · rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
            refine tsum_congr fun T ↦ ?_
            by_cases hT : T ∈ GoodTᶜ
            · rw [Set.indicator_of_mem hT, Set.indicator_of_mem hT]
            · rw [Set.indicator_of_notMem hT, Set.indicator_of_notMem hT, zero_mul]
      _ ≤ ENNReal.ofReal (1 - p0 / 2) * Φ st := by
          refine mul_le_mul_left ?_ _
          have hreal_sum :
              (q.toOuterMeasure GoodT).toReal + (q.toOuterMeasure GoodTᶜ).toReal = 1 := by
            have := congrArg ENNReal.toReal hsum_pg
            rwa [ENNReal.toReal_add hpg_fin hpc_fin, ENNReal.toReal_one] at this
          have hp0_le : p0 ≤ (q.toOuterMeasure GoodT).toReal := by
            have := ENNReal.toReal_mono hpg_fin hp_good
            rwa [ENNReal.toReal_ofReal (by dsimp only [p0]; positivity)] at this
          rw [← ENNReal.ofReal_toReal hpg_fin, ← ENNReal.ofReal_toReal hpc_fin,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          linarith
  · have hΦ0 : Φ st = 0 := by simp [Φ, hlt]
    rw [hΦ0, mul_zero]
    refine le_of_eq ((tsum_eq_zero_iff).mpr fun st' ↦ ?_)
    by_cases hst' : (step2Round n m st).run ψ hψ st' = 0
    · simp [hst']
    · have hΦ' : Φ st' = 0 := by
        rw [step2Round_run, PMF.bind_apply, tsum_eq_zero_iff, not_forall] at hst'
        rcases hst' with ⟨T, hT⟩
        have hY_not0 : (∑' Y, (SingleCopyAlgo.replicate m
            (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ Y *
            PMF.pure ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
                signedPauli p.2 (pauliProd T.gens p.1)),
              SympBasisState.valid_addList st.2 _⟩ st') ≠ 0 := by
          intro h0
          apply hT
          rw [PMF.bind_apply, h0, mul_zero]
        rw [ne_eq, tsum_eq_zero_iff, not_forall] at hY_not0
        rcases hY_not0 with ⟨Y, hY⟩
        have heq : st' = ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
            signedPauli p.2 (pauliProd T.gens p.1)),
          SympBasisState.valid_addList st.2 _⟩ := by
          by_contra hne
          exact hY (by simp [PMF.pure_apply, hne])
        rw [heq]
        exact le_antisymm ((hmono_Φ _).trans_eq hΦ0) bot_le
      simp [hΦ']

/-! ### 2. Step 4 completeness and soundness -/

/-- Family of stabilizer codes contained in `{± pauliProd gCan a | a : Fin k → ZMod 2}`. -/
private def SubcodeOf {n k : ℕ} (gCan : Fin k → PauliOp (Fin n)) (H : StabilizerCode (Fin n)) :
    Prop :=
  ∀ P ∈ H.stabilizer, ∃ a : Fin k → ZMod 2, ∃ σ : ZMod 2, P = signedPauli σ (pauliProd gCan a)

private lemma natCard_subcodeOf_le {n k : ℕ} (gCan : Fin k → PauliOp (Fin n))
    (hsq : ∀ t, gCan t * gCan t = 1) (hcomm : ∀ i j, Commute (gCan i) (gCan j)) :
    Finite {H : StabilizerCode (Fin n) // SubcodeOf gCan H} ∧
      Nat.card {H : StabilizerCode (Fin n) // SubcodeOf gCan H} ≤ 2 ^ (k * k + k) := by
  classical
  have hcode : ∀ H : {H : StabilizerCode (Fin n) // SubcodeOf gCan H},
      ∃ data : (Fin k → Fin k → ZMod 2) × (Fin k → ZMod 2),
        ∀ P : PauliOp (Fin n), P ∈ H.1.stabilizer ↔
          ∃ a ∈ Submodule.span (ZMod 2) (Set.range data.1),
            P = signedPauli (∑ t : Fin k, a t * data.2 t) (pauliProd gCan a) := by
    rintro ⟨H, hH⟩
    let V : Submodule (ZMod 2) (Fin k → ZMod 2) :=
      { carrier := {a | ∃ σ : ZMod 2, signedPauli σ (pauliProd gCan a) ∈ H.stabilizer}
        add_mem' := by
          rintro a₁ a₂ ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
          refine ⟨σ₁ + σ₂, ?_⟩
          have hmul := H.stabilizer.mul_mem h₁ h₂
          rwa [signedPauli_mul_signedPauli, pauliProd_mul gCan hsq hcomm] at hmul
        zero_mem' := ⟨0, by simp [signedPauli_eq]⟩
        smul_mem' := by
          rintro c a ⟨σ, h⟩
          rcases zmod2_cases c with rfl | rfl
          · exact ⟨0, by simp [signedPauli_eq]⟩
          · exact ⟨σ, by simpa using h⟩ }
    have huniq_sign : ∀ a ∈ V, ∃! σ : ZMod 2,
        signedPauli σ (pauliProd gCan a) ∈ H.stabilizer := by
      intro a ⟨σ, hσ⟩
      refine ⟨σ, hσ, fun σ' hσ' ↦ ?_⟩
      by_contra hne
      have hsum : σ + σ' = 1 := by
        rcases zmod2_cases σ with rfl | rfl <;> rcases zmod2_cases σ' with rfl | rfl <;>
          first | exact (hne rfl).elim | decide
      have hmul := H.stabilizer.mul_mem hσ hσ'
      rw [signedPauli_mul_signedPauli, hsum, pauliProd_mul_self gCan hsq hcomm] at hmul
      have hneg : signedPauli (1 : ZMod 2) (1 : PauliOp (Fin n)) = PauliOp.negOne := by
        simp [signedPauli_eq]
      rw [hneg] at hmul
      exact H.negOne_notMem hmul
    let signV : V →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun a ↦ Classical.choose (huniq_sign a.1 a.2)
        map_add' := fun a b ↦ by
          have ha := (Classical.choose_spec (huniq_sign a.1 a.2)).1
          have hb := (Classical.choose_spec (huniq_sign b.1 b.2)).1
          have hmul := H.stabilizer.mul_mem ha hb
          rw [signedPauli_mul_signedPauli, pauliProd_mul gCan hsq hcomm] at hmul
          exact ((Classical.choose_spec (huniq_sign (a + b).1 (a + b).2)).2 _ hmul).symm
        map_smul' := fun c a ↦ by
          rcases zmod2_cases c with rfl | rfl
          · simp only [zero_smul, RingHom.id_apply]
            have h1 : signedPauli 0 (pauliProd gCan (0 : Fin k → ZMod 2)) ∈ H.stabilizer := by
              simp [signedPauli_eq]
            exact ((Classical.choose_spec (huniq_sign (0 : V).1 (0 : V).2)).2 0 h1).symm
          · simp }
    obtain ⟨L, hL⟩ := V.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype V)
    let χ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 := signV.comp L
    let v : Fin k → ZMod 2 := fun t ↦ χ (Pi.single t 1)
    have hχ_eq : ∀ a : Fin k → ZMod 2, χ a = ∑ t : Fin k, a t * v t := by
      intro a
      have ha_decomp : a = ∑ t : Fin k, a t • (Pi.single t (1 : ZMod 2) : Fin k → ZMod 2) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [ha_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hχ_on_V : ∀ a (ha : a ∈ V),
        signedPauli (∑ t : Fin k, a t * v t) (pauliProd gCan a) ∈ H.stabilizer := by
      intro a ha
      have hLa : L a = ⟨a, ha⟩ := congrFun (congrArg DFunLike.coe hL) ⟨a, ha⟩
      have hval : ∑ t : Fin k, a t * v t = signV ⟨a, ha⟩ := by
        rw [← hχ_eq]; exact congrArg signV hLa
      rw [hval]
      exact (Classical.choose_spec (huniq_sign a ha)).1
    let bV := Module.finBasis (ZMod 2) V
    have hdimV : Module.finrank (ZMod 2) V ≤ k := by
      simpa [Module.finrank_pi] using Submodule.finrank_le V
    let M : Fin k → Fin k → ZMod 2 := fun i ↦
      if hi : i.1 < Module.finrank (ZMod 2) V then (bV ⟨i.1, hi⟩).1 else 0
    have hspanM : Submodule.span (ZMod 2) (Set.range M) = V := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        dsimp only [M]
        split_ifs with hi
        · exact (bV ⟨i.1, hi⟩).2
        · exact V.zero_mem
      · intro a ha
        have hrepr := bV.sum_repr ⟨a, ha⟩
        have ha_eq : a = ∑ j : Fin (Module.finrank (ZMod 2) V),
            (bV.repr ⟨a, ha⟩ j) • M ⟨j.1, lt_of_lt_of_le j.2 hdimV⟩ := by
          have hsub_val : (∑ i : Fin (Module.finrank (ZMod 2) V),
              (bV.repr ⟨a, ha⟩ i) • (bV i).1) = a := by
            have := congrArg Subtype.val hrepr
            simpa only [Submodule.coe_sum, SetLike.val_smul] using this
          conv_lhs => rw [← hsub_val]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [M, j.2, ↓reduceDIte]
        rw [ha_eq]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 hdimV⟩, rfl⟩)
    refine ⟨(M, v), fun P ↦ ?_⟩
    constructor
    · intro hP
      rcases hH P hP with ⟨a, σ, rfl⟩
      have haV : a ∈ V := ⟨σ, hP⟩
      have hLa : L a = ⟨a, haV⟩ := congrFun (congrArg DFunLike.coe hL) ⟨a, haV⟩
      have hσ_eq : σ = ∑ t : Fin k, a t * v t := by
        rw [← hχ_eq]
        have h1 : signV ⟨a, haV⟩ = σ :=
          ((Classical.choose_spec (huniq_sign a haV)).2 σ hP).symm
        rw [← h1]
        exact (congrArg signV hLa).symm
      exact ⟨a, hspanM.symm ▸ haV, by rw [hσ_eq]⟩
    · rintro ⟨a, haM, rfl⟩
      exact hχ_on_V a (hspanM ▸ haM)
  let enc : {H : StabilizerCode (Fin n) // SubcodeOf gCan H} →
      (Fin k → Fin k → ZMod 2) × (Fin k → ZMod 2) := fun H ↦ Classical.choose (hcode H)
  have henc_inj : Function.Injective enc := by
    intro H₁ H₂ heq
    apply Subtype.ext
    cases H₁ with
    | mk C₁ hC₁ =>
      cases H₂ with
      | mk C₂ hC₂ =>
        cases C₁ with
        | mk S₁ c₁ n₁ =>
          cases C₂ with
          | mk S₂ c₂ n₂ =>
            congr 1
            ext P
            rw [Classical.choose_spec (hcode ⟨⟨S₁, c₁, n₁⟩, hC₁⟩) P,
              Classical.choose_spec (hcode ⟨⟨S₂, c₂, n₂⟩, hC₂⟩) P]
            change (∃ a ∈ Submodule.span (ZMod 2) (Set.range (enc _).1),
                P = signedPauli (∑ t, a t * (enc _).2 t) (pauliProd gCan a)) ↔
              (∃ a ∈ Submodule.span (ZMod 2) (Set.range (enc _).1),
                P = signedPauli (∑ t, a t * (enc _).2 t) (pauliProd gCan a))
            rw [heq]
  have hfin : Finite {H : StabilizerCode (Fin n) // SubcodeOf gCan H} :=
    Finite.of_injective enc henc_inj
  refine ⟨hfin, ?_⟩
  let _ : Fintype {H : StabilizerCode (Fin n) // SubcodeOf gCan H} := Fintype.ofFinite _
  have hle := Fintype.card_le_of_injective enc henc_inj
  rw [Nat.card_eq_fintype_card]
  refine hle.trans ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← pow_mul, ← pow_add]

/-- Soundness of Step 4: for any fixed canonical basis `gCan` of length `k ≤ n` diagonalized by
`W`, the probability that `buildOutputFromAffineSols` returns a code `H` with `D(ψ, H) ≥ ε` is at
most `2^(n^2 + n) * (1 - (min ε (1/2))^2)^m'`. -/
private lemma step4_soundness {n k m' : ℕ} (hk : k ≤ n) (hm' : 0 < m')
    (W : CliffordCircuit n)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    let gCan := canonicalGens hk W
    let pY := (SingleCopyAlgo.replicate m'
      (SingleCopyAlgo.measureClifford W 0 fun y ↦ .done y 0)).run ψ hψ
    pY.toOuterMeasure {Y : Fin m' → Fin n → ZMod 2 |
        ε ≤ stateGroupDist ψ (buildOutputFromAffineSols hk hm' gCan
          (canonicalGens_sq hk W) (canonicalGens_comm hk W) (canonicalGens_indep hk W)
          (fun i t ↦ Y i (Fin.castLE hk t))).toStabilizerCode} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n ^ 2 + n) * (1 - (min ε (1 / 2 : ℝ)) ^ 2) ^ m') := by
  classical
  intro gCan pY
  have hfin_card := natCard_subcodeOf_le gCan (canonicalGens_sq hk W) (canonicalGens_comm hk W)
  let _ : Finite {H : StabilizerCode (Fin n) // SubcodeOf gCan H} := hfin_card.1
  let _ : Fintype {H : StabilizerCode (Fin n) // SubcodeOf gCan H} := Fintype.ofFinite _
  let outOf : (Fin m' → Fin n → ZMod 2) → StabilizerCode (Fin n) := fun Y ↦
    (buildOutputFromAffineSols hk hm' gCan (canonicalGens_sq hk W) (canonicalGens_comm hk W)
      (canonicalGens_indep hk W) (fun i t ↦ Y i (Fin.castLE hk t))).toStabilizerCode
  have hout_prop : ∀ (Y : Fin m' → Fin n → ZMod 2) (P : PauliOp (Fin n)),
      P ∈ (outOf Y).stabilizer →
      ∃ a : Fin k → ZMod 2, ∃ σ : ZMod 2,
        P = signedPauli σ (pauliProd gCan a) ∧
        ∀ i : Fin m', ∑ t : Fin k, a t * Y i (Fin.castLE hk t) = σ := by
    intro Y P hP
    set B : Fin m' → Fin k → ZMod 2 := fun i t ↦ Y i (Fin.castLE hk t)
    set out := buildOutputFromAffineSols hk hm' gCan (canonicalGens_sq hk W)
      (canonicalGens_comm hk W) (canonicalGens_indep hk W) B
    have hP' : P ∈ (stabilizerOfGenerators out.gens out.sq out.comm out.indep).stabilizer := by
      rwa [← StabilizerGeneratorOutput.toStabilizerCode_eq]
    rcases (mem_stabilizerOfGenerators_iff out.gens out.sq out.comm out.indep P).mp hP' with
      ⟨c, rfl⟩
    set sols := affineKernelBasis B
    have hrk : out.rank = sols.length :=
      buildOutputFromAffineSols_rank hk hm' gCan (canonicalGens_sq hk W)
        (canonicalGens_comm hk W) (canonicalGens_indep hk W) B
    let c' : Fin sols.length → ZMod 2 := fun j ↦ c (j.cast hrk.symm)
    have hprod_eq : pauliProd out.gens c =
        pauliProd (fun j : Fin sols.length ↦
          signedPauli (sols.get j).2 (pauliProd gCan (sols.get j).1)) c' := by
      have hcast : ∀ {r₁ r₂ : ℕ} (h : r₁ = r₂) (f₁ : Fin r₁ → PauliOp (Fin n))
          (f₂ : Fin r₂ → PauliOp (Fin n)) (a₁ : Fin r₁ → ZMod 2) (a₂ : Fin r₂ → ZMod 2),
          (∀ j : Fin r₂, f₁ (j.cast h.symm) = f₂ j) →
          (∀ j : Fin r₂, a₁ (j.cast h.symm) = a₂ j) →
          pauliProd f₁ a₁ = pauliProd f₂ a₂ := by
        intro r₁ r₂ h
        subst h
        intro f₁ f₂ a₁ a₂ hf ha
        have hf' : f₁ = f₂ := funext hf
        have ha' : a₁ = a₂ := funext ha
        rw [hf', ha']
      exact hcast hrk out.gens _ c c'
        (fun j ↦ buildOutputFromAffineSols_gens hk hm' gCan (canonicalGens_sq hk W)
          (canonicalGens_comm hk W) (canonicalGens_indep hk W) B j)
        (fun _ ↦ rfl)
    refine ⟨∑ j : Fin sols.length, c' j • (sols.get j).1,
      ∑ j : Fin sols.length, c' j * (sols.get j).2, ?_, ?_⟩
    · rw [hprod_eq]
      exact pauliProd_signedPauli_eq gCan (canonicalGens_sq hk W) (canonicalGens_comm hk W)
        (fun j ↦ (sols.get j).1) (fun j ↦ (sols.get j).2) c'
    · intro i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsol := affineKernelBasis_mem_sol B (List.get_mem sols j) i
      calc ∑ t : Fin k, c' j * (sols.get j).1 t * Y i (Fin.castLE hk t)
          = c' j * ∑ t : Fin k, B i t * (sols.get j).1 t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by dsimp only [B]; ring
        _ = c' j * (sols.get j).2 := by rw [hsol]
  have hbasis_H : ∀ H : {H : StabilizerCode (Fin n) // SubcodeOf gCan H},
      ∃ (aH : Fin (stabilizerRank H.1) → Fin k → ZMod 2)
        (σH : Fin (stabilizerRank H.1) → ZMod 2),
        (∀ l, signedPauli (σH l) (pauliProd gCan (aH l)) ∈ H.1.stabilizer) ∧
        LinearIndependent (ZMod 2)
          (fun l ↦ (signedPauli (σH l) (pauliProd gCan (aH l))).symplecticVec) := by
    intro H
    obtain ⟨genH, hgen_mem, hgen_ind, _⟩ := exists_independent_generators H.1
    have hrepr : ∀ l, ∃ pr : (Fin k → ZMod 2) × ZMod 2,
        genH l = signedPauli pr.2 (pauliProd gCan pr.1) := fun l ↦ by
      rcases H.2 (genH l) (hgen_mem l) with ⟨a, σ, h⟩
      exact ⟨(a, σ), h⟩
    refine ⟨fun l ↦ (Classical.choose (hrepr l)).1, fun l ↦ (Classical.choose (hrepr l)).2, ?_, ?_⟩
    · intro l
      rw [← Classical.choose_spec (hrepr l)]
      exact hgen_mem l
    · have hfn : (fun l ↦ (signedPauli (Classical.choose (hrepr l)).2
          (pauliProd gCan (Classical.choose (hrepr l)).1)).symplecticVec) =
          fun l ↦ (genH l).symplecticVec :=
        funext fun l ↦ congrArg PauliOp.symplecticVec (Classical.choose_spec (hrepr l)).symm
      rw [hfn]
      exact hgen_ind
  let E_H : {H : StabilizerCode (Fin n) // SubcodeOf gCan H} → Set (Fin m' → Fin n → ZMod 2) :=
    fun H ↦
      if ε ≤ stateGroupDist ψ H.1 then
        let aH := Classical.choose (hbasis_H H)
        let σH := Classical.choose (Classical.choose_spec (hbasis_H H))
        {Y | ∀ i : Fin m', ∀ l : Fin (stabilizerRank H.1),
          ∑ t : Fin k, aH l t * Y i (Fin.castLE hk t) = σH l}
      else ∅
  have hsub : {Y | ε ≤ stateGroupDist ψ (outOf Y)} ⊆
      ⋃ H ∈ (Finset.univ : Finset {H : StabilizerCode (Fin n) // SubcodeOf gCan H}), E_H H := by
    intro Y hY
    have hsubY : SubcodeOf gCan (outOf Y) := fun P hP ↦ by
      rcases hout_prop Y P hP with ⟨a, σ, hPeq, _⟩
      exact ⟨a, σ, hPeq⟩
    let HY : {H : StabilizerCode (Fin n) // SubcodeOf gCan H} := ⟨outOf Y, hsubY⟩
    refine Set.mem_iUnion₂.mpr ⟨HY, Finset.mem_univ HY, ?_⟩
    have hdistY : ε ≤ stateGroupDist ψ HY.1 := hY
    simp only [E_H, hdistY, ↓reduceIte]
    intro i l
    set aH := Classical.choose (hbasis_H HY)
    set σH := Classical.choose (Classical.choose_spec (hbasis_H HY))
    have hmem : signedPauli (σH l) (pauliProd gCan (aH l)) ∈ (outOf Y).stabilizer :=
      (Classical.choose_spec (Classical.choose_spec (hbasis_H HY))).1 l
    rcases hout_prop Y _ hmem with ⟨a', σ', heq', hsol'⟩
    obtain ⟨rfl, rfl⟩ := signedPauli_pauliProd_injective gCan (canonicalGens_indep hk W) heq'
    exact hsol' i
  have hεeff_pos : 0 < min ε (1 / 2 : ℝ) := lt_min hε (by norm_num)
  have hεeff_le1 : min ε (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have h1sub_nn : 0 ≤ 1 - (min ε (1 / 2 : ℝ)) ^ 2 := by nlinarith
  calc pY.toOuterMeasure {Y | ε ≤ stateGroupDist ψ (outOf Y)}
      ≤ pY.toOuterMeasure (⋃ H ∈ (Finset.univ : Finset _), E_H H) := pY.toOuterMeasure.mono hsub
    _ ≤ ∑ H ∈ (Finset.univ : Finset _), pY.toOuterMeasure (E_H H) :=
        pmf_toOuterMeasure_biUnion_le pY Finset.univ E_H
    _ ≤ ∑ _H ∈ (Finset.univ : Finset _), ENNReal.ofReal ((1 - (min ε (1 / 2 : ℝ)) ^ 2) ^ m') := by
        refine Finset.sum_le_sum fun H _ ↦ ?_
        dsimp only [E_H]
        split_ifs with hdist
        · set aH := Classical.choose (hbasis_H H)
          set σH := Classical.choose (Classical.choose_spec (hbasis_H H))
          have hspec := Classical.choose_spec (Classical.choose_spec (hbasis_H H))
          have hrep := pmf_replicate_all_event m'
            (SingleCopyAlgo.measureClifford W 0 fun y ↦ .done y 0) ψ hψ
            (fun y ↦ ∀ l : Fin (stabilizerRank H.1),
              ∑ t : Fin k, aH l t * y (Fin.castLE hk t) = σH l)
          have hrun1 : (SingleCopyAlgo.measureClifford W 0 fun y ↦ .done y 0).run ψ hψ =
              cliffordMeasure W ψ hψ := by
            simp [SingleCopyAlgo.run_measureClifford, SingleCopyAlgo.run_done, PMF.bind_pure]
          rw [hrun1] at hrep
          change pY.toOuterMeasure _ ≤ _
          rw [hrep]
          have hsingle_eq := cliffordMeasure_subgroup_proj_eq hk W gCan (canonicalGens_diag hk W)
            aH σH hψ
          have hdev := lemma_dev_le H.1 rfl (fun l ↦ signedPauli (σH l) (pauliProd gCan (aH l)))
            hspec.1 hspec.2 hψ hεeff_pos.le ((min_le_left _ _).trans hdist)
          have hfin : (cliffordMeasure W ψ hψ).toOuterMeasure
              {y | ∀ l : Fin (stabilizerRank H.1),
                ∑ t : Fin k, aH l t * y (Fin.castLE hk t) = σH l} ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
          have hsingle_le : (cliffordMeasure W ψ hψ).toOuterMeasure
              {y | ∀ l : Fin (stabilizerRank H.1),
                ∑ t : Fin k, aH l t * y (Fin.castLE hk t) = σH l} ≤
              ENNReal.ofReal (1 - (min ε (1 / 2 : ℝ)) ^ 2) := by
            rw [← ENNReal.ofReal_toReal hfin, hsingle_eq]
            have hfn_eq : (fun l : Fin (stabilizerRank H.1) ↦
                (if σH l = 0 then (1 : PauliOp (Fin n)) else PauliOp.negOne) *
                  pauliProd gCan (aH l)) =
                fun l ↦ signedPauli (σH l) (pauliProd gCan (aH l)) :=
              funext fun l ↦ (signedPauli_eq _ _).symm
            rw [hfn_eq]
            exact ENNReal.ofReal_le_ofReal hdev
          calc ((cliffordMeasure W ψ hψ).toOuterMeasure _) ^ m'
              ≤ (ENNReal.ofReal (1 - (min ε (1 / 2 : ℝ)) ^ 2)) ^ m' :=
                pow_le_pow_left' hsingle_le m'
            _ = ENNReal.ofReal ((1 - (min ε (1 / 2 : ℝ)) ^ 2) ^ m') :=
                (ENNReal.ofReal_pow h1sub_nn m').symm
        · simp
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n ^ 2 + n) * (1 - (min ε (1 / 2 : ℝ)) ^ 2) ^ m') := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1sub_nn _))
        have hcard_nat : Fintype.card {H : StabilizerCode (Fin n) // SubcodeOf gCan H} ≤
            2 ^ (n ^ 2 + n) := by
          rw [← Nat.card_eq_fintype_card]
          refine hfin_card.2.trans (Nat.pow_le_pow_right (by norm_num) ?_)
          have hk2 : k * k ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hk
          omega
        exact_mod_cast hcard_nat

/-- Completeness + soundness of Step 3–4 conditioned on a good full-span Step 2 state. -/
private lemma step3And4_bad_of_good_full {n t m' : ℕ} (hm' : 0 < m')
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) (hdim : n - t ≤ stabilizerDim ψ)
    {ε : ℝ} (hε : 0 < ε) {st : ValidBasisState n} (hgood : GoodStep2State ψ st)
    (hfull : (stateStabilizer ψ hψ).symplecticSubspace ≤ st.1.sympSpan) :
    ((step3And4 n m' hm' st).run ψ hψ).toOuterMeasure
      {out : StabilizerGeneratorOutput n |
        ¬ (n - t ≤ stabilizerRank out.toStabilizerCode ∧
          stateGroupDist ψ out.toStabilizerCode < ε)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n ^ 2 + n) * (1 - (min ε (1 / 2 : ℝ)) ^ 2) ^ m') := by
  have hk : st.1.gens.length ≤ n := goodStep2State_length_le hψ hgood
  set k := st.1.gens.length
  set gB : Fin k → PauliOp (Fin n) := fun i ↦ st.1.gens.get i
  have hsqB : ∀ i : Fin k, gB i * gB i = 1 := fun i ↦ (hgood _ (List.get_mem _ i)).1
  have hcommB : ∀ i j : Fin k, Commute (gB i) (gB j) := fun i j ↦
    goodStep2State_commute hψ hgood _ (List.get_mem _ i) _ (List.get_mem _ j)
  have hindB : LinearIndependent (ZMod 2) (fun i ↦ (gB i).symplecticVec) :=
    SympBasisState.valid_gens_linearIndependent st.2
  set W := (decodingCircuitOfGenerators hk gB).val
  set gCan := canonicalGens hk W
  have hspan_gCan : Submodule.span (ZMod 2) (Set.range fun j : Fin k ↦ (gCan j).symplecticVec) =
      st.1.sympSpan := by
    have hle : Submodule.span (ZMod 2) (Set.range fun j : Fin k ↦ (gCan j).symplecticVec) ≤
        st.1.sympSpan := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hmaps := decodingCircuitOfGenerators_maps_span hk gB hsqB hcommB hindB j
      have hgCan_in : gCan j ∈ Subgroup.closure (Set.range gB) := by
        change canonicalGens hk W j ∈ Subgroup.closure (Set.range gB)
        rw [canonicalGens_apply]
        refine Subgroup.closure_induction (p := fun Q _ ↦
            CliffordCircuit.conjPauli W.inv Q ∈ Subgroup.closure (Set.range gB)) ?_ ?_ ?_ ?_ hmaps
        · rintro _ ⟨i, rfl⟩
          rw [CliffordCircuit.conjPauli_inv_conjPauli]
          exact Subgroup.subset_closure ⟨i, rfl⟩
        · rw [CliffordCircuit.conjPauli_one]; exact Subgroup.one_mem _
        · intro x y _ _ hx hy
          rw [CliffordCircuit.conjPauli_mul]; exact Subgroup.mul_mem _ hx hy
        · intro x _ hx
          have hinv : CliffordCircuit.conjPauli W.inv x⁻¹ = (CliffordCircuit.conjPauli W.inv x)⁻¹ :=
            (inv_eq_of_mul_eq_one_right (by
              rw [← CliffordCircuit.conjPauli_mul, mul_inv_cancel,
                CliffordCircuit.conjPauli_one])).symm
          rw [hinv]; exact Subgroup.inv_mem _ hx
      refine Subgroup.closure_induction (p := fun Q _ ↦ Q.symplecticVec ∈ st.1.sympSpan)
        ?_ ?_ ?_ ?_ hgCan_in
      · rintro _ ⟨i, rfl⟩
        rw [SympBasisState.sympSpan_eq_span_gens]
        exact Submodule.subset_span ⟨gB i, List.get_mem _ i, rfl⟩
      · simp
      · intro x y _ _ hx hy
        rw [PauliOp.symplecticVec_mul]; exact st.1.sympSpan.add_mem hx hy
      · intro x _ hx
        have hinv_symp : x⁻¹.symplecticVec = x.symplecticVec := by
          have hmul := congrArg PauliOp.symplecticVec (mul_inv_cancel x)
          rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_one] at hmul
          funext q
          have hq := congrFun hmul q
          apply Prod.ext
          · have h := congrArg Prod.fst hq
            simp only [Pi.add_apply, Pi.zero_apply, Prod.fst_add, Prod.fst_zero] at h
            generalize (x.symplecticVec q).1 = a at h
            generalize (x⁻¹.symplecticVec q).1 = b at h
            revert a b h; decide
          · have h := congrArg Prod.snd hq
            simp only [Pi.add_apply, Pi.zero_apply, Prod.snd_add, Prod.snd_zero] at h
            generalize (x.symplecticVec q).2 = a at h
            generalize (x⁻¹.symplecticVec q).2 = b at h
            revert a b h; decide
        rwa [hinv_symp]
    have hspan_st : st.1.sympSpan =
        Submodule.span (ZMod 2) (Set.range fun i : Fin k ↦ (gB i).symplecticVec) := by
      rw [SympBasisState.sympSpan_eq_span_gens]
      apply le_antisymm <;> refine Submodule.span_mono ?_
      · rintro _ ⟨P, hP, rfl⟩
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
        exact ⟨i, rfl⟩
      · rintro _ ⟨i, rfl⟩
        exact ⟨gB i, List.get_mem _ i, rfl⟩
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [hspan_st, finrank_span_eq_card (canonicalGens_indep hk W), finrank_span_eq_card hindB]
  rw [step3And4_run_of_pass n m' hm' st hk hsqB hcommB ψ hψ, pmf_toOuterMeasure_bind]
  simp_rw [pmf_toOuterMeasure_pure]
  set pY := (SingleCopyAlgo.replicate m'
    (SingleCopyAlgo.measureClifford W 0 fun y ↦ .done y 0)).run ψ hψ
  have hrank_supp : ∀ Y : Fin m' → Fin n → ZMod 2, pY Y ≠ 0 →
      n - t ≤ stabilizerRank (buildOutputFromAffineSols hk hm' gCan (canonicalGens_sq hk W)
        (canonicalGens_comm hk W) (canonicalGens_indep hk W)
        (fun i t ↦ Y i (Fin.castLE hk t))).toStabilizerCode := by
    intro Y hY
    set B : Fin m' → Fin k → ZMod 2 := fun i t ↦ Y i (Fin.castLE hk t)
    set out := buildOutputFromAffineSols hk hm' gCan (canonicalGens_sq hk W)
      (canonicalGens_comm hk W) (canonicalGens_indep hk W) B
    have hsub_symp : (stateStabilizer ψ hψ).symplecticSubspace ≤
        out.toStabilizerCode.symplecticSubspace := by
      intro v hv
      rcases (stateStabilizer ψ hψ).mem_symplecticSubspace_iff.mp hv with ⟨P, hP_S, rfl⟩
      have hP_span : P.symplecticVec ∈
          Submodule.span (ZMod 2) (Set.range fun j : Fin k ↦ (gCan j).symplecticVec) :=
        hspan_gCan.symm ▸ hfull hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hP_span
      rcases hP_span with ⟨a, ha⟩
      obtain ⟨σ, hP_eq⟩ := exists_sign_eq_of_symplecticVec_eq
        ((stateStabilizer ψ hψ).mul_self_eq_one hP_S)
        (pauliProd_mul_self gCan (canonicalGens_sq hk W) (canonicalGens_comm hk W) a)
        (by rw [pauliProd_symplecticVec, ha])
      have hprob1 : (cliffordMeasure W ψ hψ).toOuterMeasure
          {y : Fin n → ZMod 2 | ∑ t : Fin k, a t * y (Fin.castLE hk t) = σ} = 1 := by
        have h1 := cliffordMeasure_pauliProj_eq hk W gCan (canonicalGens_diag hk W) a σ hψ
        have hre1 : (pauliProj (signedPauli σ (pauliProd gCan a)) *
            Cslib.Quantum.pureState ψ).trace.re = 1 :=
          hP_eq ▸ re_trace_pauliProj_eq_one_of_mem_stateStabilizer hψ hP_S
        have hfin : (cliffordMeasure W ψ hψ).toOuterMeasure
            {y : Fin n → ZMod 2 | ∑ t : Fin k, a t * y (Fin.castLE hk t) = σ} ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
        rw [← ENNReal.ofReal_toReal hfin, h1, ← signedPauli_eq, hre1, ENNReal.ofReal_one]
      have hrun1 : (SingleCopyAlgo.measureClifford W 0 fun y ↦ .done y 0).run ψ hψ =
          cliffordMeasure W ψ hψ := by
        simp [SingleCopyAlgo.run_measureClifford, SingleCopyAlgo.run_done, PMF.bind_pure]
      have hsol_all := pmf_replicate_all_of_support m'
        (SingleCopyAlgo.measureClifford W 0 fun y ↦ .done y 0) ψ hψ
        (by rwa [hrun1]) hY
      have hmem_aff := affineKernelBasis_complete B a σ fun i ↦ by
        simpa only [B, mul_comm] using hsol_all i
      let ψmap : ((Fin k → ZMod 2) × ZMod 2) →ₗ[ZMod 2] SymplecticSpace n :=
        { toFun := fun p ↦ ∑ t : Fin k, p.1 t • (gCan t).symplecticVec
          map_add' := fun p q ↦ by
            simp only [Prod.fst_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c p ↦ by
            simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
              RingHom.id_apply] }
      have hmap := Submodule.mem_map_of_mem (f := ψmap) hmem_aff
      have hval : ψmap (a, σ) = P.symplecticVec := by rw [← ha]; rfl
      rw [hval, Submodule.map_span] at hmap
      rw [StabilizerGeneratorOutput.toStabilizerCode_eq, symplecticSubspace_stabilizerOfGenerators]
      refine (Submodule.span_le.mpr ?_) hmap
      rintro _ ⟨pr, hpr, rfl⟩
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hpr
      refine Submodule.subset_span ⟨j.cast (buildOutputFromAffineSols_rank hk hm' gCan
        (canonicalGens_sq hk W) (canonicalGens_comm hk W) (canonicalGens_indep hk W) B).symm, ?_⟩
      dsimp only [out]
      rw [buildOutputFromAffineSols_gens, signedPauli_symplecticVec, pauliProd_symplecticVec, hj]
      rfl
    calc n - t ≤ stabilizerDim ψ := hdim
      _ = stabilizerRank (stateStabilizer ψ hψ) := stabilizerDim_eq_rank_stateStabilizer ψ hψ
      _ ≤ stabilizerRank out.toStabilizerCode := Submodule.finrank_mono hsub_symp
  calc (∑' Y, pY Y * ({out : StabilizerGeneratorOutput n |
            ¬ (n - t ≤ stabilizerRank out.toStabilizerCode ∧
              stateGroupDist ψ out.toStabilizerCode < ε)}).indicator (fun _ ↦ (1 : ENNReal))
          (buildOutputFromAffineSols hk hm' gCan (canonicalGens_sq hk W)
            (canonicalGens_comm hk W) (canonicalGens_indep hk W)
            (fun i t ↦ Y i (Fin.castLE hk t))))
      ≤ pY.toOuterMeasure {Y | ε ≤ stateGroupDist ψ (buildOutputFromAffineSols hk hm' gCan
          (canonicalGens_sq hk W) (canonicalGens_comm hk W) (canonicalGens_indep hk W)
          (fun i t ↦ Y i (Fin.castLE hk t))).toStabilizerCode} := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_le_tsum fun Y ↦ ?_
        by_cases hY : pY Y = 0
        · simp [hY]
        · have hrk := hrank_supp Y hY
          by_cases hlt : stateGroupDist ψ (buildOutputFromAffineSols hk hm' gCan
              (canonicalGens_sq hk W) (canonicalGens_comm hk W) (canonicalGens_indep hk W)
              (fun i t ↦ Y i (Fin.castLE hk t))).toStabilizerCode < ε
          · have hnot : (buildOutputFromAffineSols hk hm' gCan (canonicalGens_sq hk W)
                (canonicalGens_comm hk W) (canonicalGens_indep hk W)
                (fun i t ↦ Y i (Fin.castLE hk t))) ∉
                {out : StabilizerGeneratorOutput n |
                  ¬ (n - t ≤ stabilizerRank out.toStabilizerCode ∧
                    stateGroupDist ψ out.toStabilizerCode < ε)} := fun h ↦ h ⟨hrk, hlt⟩
            rw [Set.indicator_of_notMem hnot, mul_zero]
            exact bot_le
          · have hge : Y ∈ {Y | ε ≤ stateGroupDist ψ (buildOutputFromAffineSols hk hm' gCan
                (canonicalGens_sq hk W) (canonicalGens_comm hk W) (canonicalGens_indep hk W)
                (fun i t ↦ Y i (Fin.castLE hk t))).toStabilizerCode} := le_of_not_gt hlt
            have hmem : (buildOutputFromAffineSols hk hm' gCan (canonicalGens_sq hk W)
                (canonicalGens_comm hk W) (canonicalGens_indep hk W)
                (fun i t ↦ Y i (Fin.castLE hk t))) ∈
                {out : StabilizerGeneratorOutput n |
                  ¬ (n - t ≤ stabilizerRank out.toStabilizerCode ∧
                    stateGroupDist ψ out.toStabilizerCode < ε)} := fun h ↦ hlt h.2
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hge, mul_one]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n ^ 2 + n) * (1 - (min ε (1 / 2 : ℝ)) ^ 2) ^ m') :=
        step4_soundness hk hm' W hψ hε

/-! ### 3. Exponential failure-probability arithmetic & Theorem 8 (`thm:learn-cs`) -/

private lemma exp_one_gt_27 : (27 / 10 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9
  linarith

private lemma one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpow : (1 - x) ^ m ≤ (Real.exp (-x)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
  rwa [← Real.exp_nat_mul, show (m : ℝ) * (-x) = -(m : ℝ) * x by ring] at hpow

private lemma step2_false_positive_bound {n t : ℕ} (ht : t < n) :
    (step2Rounds n t : ℝ) * ((2 : ℝ) ^ (n + 1) * (99 / 100 : ℝ) ^ step2Copies n) ≤
      (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  have he := exp_one_gt_27
  have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2t_le : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) ht.le
  have hpref : (step2Rounds n t : ℝ) * (2 : ℝ) ^ (n + 1) ≤ 72 * (8 : ℝ) ^ n := by
    rw [step2Rounds_eq]
    push_cast
    have h8 : (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n = (8 : ℝ) ^ n := by
      rw [← mul_pow, ← mul_pow]; norm_num
    have hpow1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    rw [hpow1]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hprod : (n : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ n ≤
        (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hn_le_2n h2t_le (by positivity) (by positivity)) hnn
    rw [h8] at hprod
    linarith
  have hexp1 : (99 / 100 : ℝ) ^ step2Copies n ≤ Real.exp (-(4 * (n : ℝ) + 10)) := by
    have h99 : (99 / 100 : ℝ) = 1 - 1 / 100 := by norm_num
    rw [h99]
    refine (one_sub_pow_le_exp (by norm_num) (step2Copies n)).trans ?_
    apply Real.exp_le_exp.mpr
    rw [step2Copies_eq]
    push_cast
    linarith
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    have h1 : (27 / 10 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he.le 4
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1 ⊢
    linarith
  have he10 : (288 : ℝ) ≤ Real.exp 10 := by
    have h1 : (27 / 10 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he.le 10
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1 ⊢
    linarith
  have hsplit : Real.exp (-(4 * (n : ℝ) + 10)) =
      (Real.exp 10)⁻¹ * ((Real.exp 4)⁻¹) ^ n := by
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have h10_inv : 72 * (Real.exp 10)⁻¹ ≤ 1 / 4 := by
    rw [mul_inv_le_iff₀ (Real.exp_pos 10)]
    linarith
  have h4_inv : (8 : ℝ) ^ n * ((Real.exp 4)⁻¹) ^ n ≤ (2 : ℝ)⁻¹ ^ n := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [mul_inv_le_iff₀ (Real.exp_pos 4)]
    linarith
  calc (step2Rounds n t : ℝ) * ((2 : ℝ) ^ (n + 1) * (99 / 100 : ℝ) ^ step2Copies n)
      = ((step2Rounds n t : ℝ) * (2 : ℝ) ^ (n + 1)) * (99 / 100 : ℝ) ^ step2Copies n := by ring
    _ ≤ (72 * (8 : ℝ) ^ n) * Real.exp (-(4 * (n : ℝ) + 10)) :=
        mul_le_mul hpref hexp1 (by positivity) (by positivity)
    _ = (72 * (Real.exp 10)⁻¹) * ((8 : ℝ) ^ n * ((Real.exp 4)⁻¹) ^ n) := by rw [hsplit]; ring
    _ ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n :=
        mul_le_mul h10_inv h4_inv (by positivity) (by norm_num)

private lemma step2_progress_bound {n t : ℕ} (hn : 1 ≤ n) :
    (1 - (1 / (6 * (2 : ℝ) ^ t)) / 2) ^ step2Rounds n t * (2 : ℝ) ^ (n - 1) ≤
      (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  have he := exp_one_gt_27
  have hp0_le1 : (1 / (6 * (2 : ℝ) ^ t)) / 2 ≤ 1 := by
    have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    rw [div_le_one (by norm_num), div_le_iff₀ (by positivity)]
    linarith
  have hexp : (1 - (1 / (6 * (2 : ℝ) ^ t)) / 2) ^ step2Rounds n t ≤ Real.exp (-3 * (n : ℝ)) := by
    refine (one_sub_pow_le_exp hp0_le1 (step2Rounds n t)).trans ?_
    apply Real.exp_le_exp.mpr
    rw [step2Rounds_eq]
    push_cast
    have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
    field_simp [h2t]
    linarith
  have he3 : (16 : ℝ) ≤ Real.exp 3 := by
    have h1 : (27 / 10 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1 ⊢
    linarith
  have h2pow : (2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn_eq, pow_succ]
    ring
  have hexp_eq : Real.exp (-3 * (n : ℝ)) = ((Real.exp 3)⁻¹) ^ n := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; ring
  have hratio : (2 : ℝ) * (Real.exp 3)⁻¹ ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ := by
    rw [mul_inv_le_iff₀ (Real.exp_pos 3)]
    linarith
  have hpow_le : ((2 : ℝ) * (Real.exp 3)⁻¹) ^ n ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq, pow_succ, pow_succ]
    have hbase1 : (2 : ℝ) * (Real.exp 3)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      have : (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by norm_num
      linarith
    have hpow1 : ((2 : ℝ) * (Real.exp 3)⁻¹) ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hbase1 (n - 1)
    have hbase2 : (2 : ℝ) * (Real.exp 3)⁻¹ ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ := by
      have : (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ := by norm_num
      linarith
    calc ((2 : ℝ) * (Real.exp 3)⁻¹) ^ (n - 1) * ((2 : ℝ) * (Real.exp 3)⁻¹)
        ≤ (2 : ℝ)⁻¹ ^ (n - 1) * ((1 / 2 : ℝ) * (2 : ℝ)⁻¹) :=
          mul_le_mul hpow1 hbase2 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ (n - 1) * (2 : ℝ)⁻¹) := by ring
  calc (1 - (1 / (6 * (2 : ℝ) ^ t)) / 2) ^ step2Rounds n t * (2 : ℝ) ^ (n - 1)
      ≤ Real.exp (-3 * (n : ℝ)) * (2 : ℝ) ^ (n - 1) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (1 / 2 : ℝ) * ((2 : ℝ) * (Real.exp 3)⁻¹) ^ n := by
        rw [h2pow, hexp_eq, mul_pow]; ring
    _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    _ = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n := by ring

private lemma step4_error_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (2 : ℝ) ^ (n ^ 2 + n) * (1 - (min ε (1 / 2 : ℝ)) ^ 2) ^ step4Copies n ε ≤
      (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  have he := exp_one_gt_27
  have hεeff_pos : 0 < min ε (1 / 2 : ℝ) := lt_min hε (by norm_num)
  have hεeff_le : min ε (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hx0 : 0 ≤ (min ε (1 / 2 : ℝ)) ^ 2 := by positivity
  have hx1 : (min ε (1 / 2 : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hm'_ge : ((n : ℝ) ^ 2 + 4 * (n : ℝ)) / (min ε (1 / 2 : ℝ)) ^ 2 ≤
      (step4Copies n ε : ℝ) := by
    have h1 : Nat.ceil (((n : ℝ) ^ 2 + 4 * (n : ℝ)) / (min ε (1 / 2 : ℝ)) ^ 2) ≤
        step4Copies n ε := by
      rw [step4Copies_eq]; exact le_max_right 1 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hexp : (1 - (min ε (1 / 2 : ℝ)) ^ 2) ^ step4Copies n ε ≤
      Real.exp (-((n : ℝ) ^ 2 + 4 * (n : ℝ))) := by
    refine (one_sub_pow_le_exp hx1 (step4Copies n ε)).trans ?_
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hm'_ge hx0
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  have h2_le_e : (2 : ℝ) ^ (n ^ 2 + n) ≤ Real.exp ((n : ℝ) ^ 2 + (n : ℝ)) := by
    have h1 : (2 : ℝ) ^ (n ^ 2 + n) ≤ (Real.exp 1) ^ (n ^ 2 + n) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    rw [← Real.exp_nat_mul] at h1
    convert h1 using 2
    push_cast; ring
  have he3 : (16 : ℝ) ≤ Real.exp 3 := by
    have h1 : (27 / 10 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1 ⊢
    linarith
  have hprod_exp : Real.exp ((n : ℝ) ^ 2 + (n : ℝ)) * Real.exp (-((n : ℝ) ^ 2 + 4 * (n : ℝ))) =
      ((Real.exp 3)⁻¹) ^ n := by
    rw [← Real.exp_add, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; ring
  have hpow_le : ((Real.exp 3)⁻¹) ^ n ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq, pow_succ, pow_succ]
    have h1 : (Real.exp 3)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 3)]; linarith
    have h2 : (Real.exp 3)⁻¹ ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 3)]; linarith
    have hpow1 : ((Real.exp 3)⁻¹) ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) h1 (n - 1)
    calc ((Real.exp 3)⁻¹) ^ (n - 1) * (Real.exp 3)⁻¹
        ≤ (2 : ℝ)⁻¹ ^ (n - 1) * ((1 / 4 : ℝ) * (2 : ℝ)⁻¹) :=
          mul_le_mul hpow1 h2 (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ (n - 1) * (2 : ℝ)⁻¹) := by ring
  calc (2 : ℝ) ^ (n ^ 2 + n) * (1 - (min ε (1 / 2 : ℝ)) ^ 2) ^ step4Copies n ε
      ≤ Real.exp ((n : ℝ) ^ 2 + (n : ℝ)) * Real.exp (-((n : ℝ) ^ 2 + 4 * (n : ℝ))) :=
        mul_le_mul h2_le_e hexp (by positivity) (by positivity)
    _ = ((Real.exp 3)⁻¹) ^ n := hprod_exp
    _ ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n := hpow_le

/-- Failure probability of `learnStabilizerAlgo n t ε` is at most `(3/4) * 2^{-n}`. -/
theorem learnStabilizerAlgo_fail_le_three_quarters (n t : ℕ) {ε : ℝ} (hε : 0 < ε)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) (hdim : n - t ≤ stabilizerDim ψ) :
    ((learnStabilizerAlgo n t ε).run ψ hψ).toOuterMeasure
      {out : StabilizerGeneratorOutput n |
        ¬ (n - t ≤ stabilizerRank out.toStabilizerCode ∧
          stateGroupDist ψ out.toStabilizerCode < ε)} ≤
      ENNReal.ofReal ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
  by_cases hnt : n ≤ t
  · rw [learnStabilizerAlgo_of_le hnt ε, SingleCopyAlgo.run_done, pmf_toOuterMeasure_pure]
    have htriv : StabilizerGeneratorOutput.trivial n ∉
        {out : StabilizerGeneratorOutput n |
          ¬ (n - t ≤ stabilizerRank out.toStabilizerCode ∧
            stateGroupDist ψ out.toStabilizerCode < ε)} := by
      intro hnot
      apply hnot
      rw [StabilizerGeneratorOutput.stabilizerRank_toStabilizerCode,
        StabilizerGeneratorOutput.rank_trivial,
        StabilizerGeneratorOutput.stateGroupDist_trivial hψ]
      exact ⟨by omega, hε⟩
    rw [Set.indicator_of_notMem htriv]
    exact bot_le
  · push Not at hnt
    have hn : 1 ≤ n := by omega
    rw [learnStabilizerAlgo_of_lt hnt ε]
    set K := step2Rounds n t
    set m := step2Copies n
    set m' := step4Copies n ε
    have hm' : 0 < m' := step4Copies_pos n ε
    set st0 : ValidBasisState n := ⟨SympBasisState.empty n, SympBasisState.valid_empty n⟩
    set p2 := (iterateAlgo K (step2Round n m) st0).run ψ hψ
    set Sfull := stateStabilizer ψ hψ
    set rfull := stabilizerRank Sfull
    let rk : ValidBasisState n → ℕ :=
      fun s ↦ Module.finrank (ZMod 2) ↥(Sfull.symplecticSubspace ⊓ s.1.sympSpan)
    let Good : Set (ValidBasisState n) := {s | GoodStep2State ψ s}
    let Full : Set (ValidBasisState n) := {s | Sfull.symplecticSubspace ≤ s.1.sympSpan}
    let BadOut : Set (StabilizerGeneratorOutput n) :=
      {out | ¬ (n - t ≤ stabilizerRank out.toStabilizerCode ∧
        stateGroupDist ψ out.toStabilizerCode < ε)}
    have hE1 : p2.toOuterMeasure Goodᶜ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
      have hst0 : st0 ∈ Good := fun P hP ↦ by
        simp [st0] at hP
      have h1 := toOuterMeasure_iterateAlgo_compl_le (step2Round n m) ψ hψ Good
        (ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (99 / 100 : ℝ) ^ m))
        (fun st hst ↦ step2Round_bad_le hψ hst) K hst0
      refine h1.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (step2_false_positive_bound hnt)
    have hE2 : p2.toOuterMeasure Fullᶜ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
      let Φ : ValidBasisState n → ENNReal :=
        fun s ↦ if rk s < rfull then (2 : ENNReal) ^ (rfull - 1 - rk s) else 0
      let p0 : ℝ := 1 / (6 * (2 : ℝ) ^ t)
      have hmarkov : p2.toOuterMeasure Fullᶜ ≤ ∑' s, p2 s * Φ s := by
        refine pmf_toOuterMeasure_le_tsum_of_indicator p2 Fullᶜ Φ fun s hs ↦ ?_
        have hlt : rk s < rfull := by
          have hne : Sfull.symplecticSubspace ⊓ s.1.sympSpan ≠ Sfull.symplecticSubspace := by
            intro heq
            exact hs (inf_eq_left.mp heq)
          exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hne)
        simp only [Φ, hlt, ↓reduceIte]
        exact one_le_pow₀ (by norm_num)
      have hpot := tsum_iterateAlgo_le_pow_mul (step2Round n m) ψ hψ Φ
        (ENNReal.ofReal (1 - p0 / 2))
        (fun s ↦ step2Round_progress_potential hψ hdim s) K st0
      have hrfull_le_n : rfull ≤ n := stabilizerRank_le Sfull
      have hΦ0 : Φ st0 ≤ ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) := by
        dsimp only [Φ]
        split_ifs with hlt0
        · have hle : (2 : ENNReal) ^ (rfull - 1 - rk st0) ≤ (2 : ENNReal) ^ (n - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          refine hle.trans_eq ?_
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        · exact bot_le
      have h1sub_nn : 0 ≤ 1 - p0 / 2 := by
        have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
        dsimp only [p0]
        rw [sub_nonneg, div_le_one (by norm_num), div_le_iff₀ (by positivity)]
        linarith
      calc p2.toOuterMeasure Fullᶜ
          ≤ ENNReal.ofReal (1 - p0 / 2) ^ K * Φ st0 := hmarkov.trans hpot
        _ ≤ ENNReal.ofReal (1 - p0 / 2) ^ K * ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) :=
            mul_le_mul_right hΦ0 _
        _ = ENNReal.ofReal ((1 - p0 / 2) ^ K * (2 : ℝ) ^ (n - 1)) := by
            rw [← ENNReal.ofReal_pow h1sub_nn K, ← ENNReal.ofReal_mul (pow_nonneg h1sub_nn _)]
        _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) :=
            ENNReal.ofReal_le_ofReal (step2_progress_bound hn)
    have hE3 : ∀ st ∈ Good ∩ Full,
        ((step3And4 n m' hm' st).run ψ hψ).toOuterMeasure BadOut ≤
          ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) := fun st ⟨hG, hF⟩ ↦
      (step3And4_bad_of_good_full hm' hψ hdim hε hG hF).trans
        (ENNReal.ofReal_le_ofReal (step4_error_bound hn hε))
    simp only [SingleCopyAlgo.run_bind, pmf_toOuterMeasure_bind]
    calc (∑' st, p2 st * ((step3And4 n m' hm' st).run ψ hψ).toOuterMeasure BadOut)
        ≤ ∑' st, ((Good ∩ Full).indicator
            (fun x ↦ p2 x * ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n)) st +
            (Good ∩ Full)ᶜ.indicator (fun x ↦ p2 x) st) := by
          refine tsum_le_tsum fun st ↦ ?_
          by_cases hGF : st ∈ Good ∩ Full
          · have hGFnc : st ∉ (Good ∩ Full)ᶜ := fun h ↦ h hGF
            rw [Set.indicator_of_mem hGF, Set.indicator_of_notMem hGFnc, add_zero]
            exact mul_le_mul_right (hE3 st hGF) _
          · have hGFc : st ∈ (Good ∩ Full)ᶜ := hGF
            rw [Set.indicator_of_notMem hGF, Set.indicator_of_mem hGFc, zero_add]
            simpa using mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) (p2 st)
      _ = p2.toOuterMeasure (Good ∩ Full) * ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) +
            p2.toOuterMeasure (Good ∩ Full)ᶜ := by
          rw [tsum_add, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
            ← ENNReal.tsum_mul_right]
          congr 1
          refine tsum_congr fun st ↦ ?_
          by_cases hGF : st ∈ Good ∩ Full
          · rw [Set.indicator_of_mem hGF, Set.indicator_of_mem hGF]
          · rw [Set.indicator_of_notMem hGF, Set.indicator_of_notMem hGF, zero_mul]
      _ ≤ 1 * ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) +
            (p2.toOuterMeasure Goodᶜ + p2.toOuterMeasure Fullᶜ) := by
          refine add_le_add (mul_le_mul_left (pmf_toOuterMeasure_le_one _ _) _) ?_
          rw [Set.compl_inter]
          exact MeasureTheory.measure_union_le Goodᶜ Fullᶜ
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) +
            (ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) +
              ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n)) := by
          rw [one_mul]
          exact add_le_add le_rfl (add_le_add hE1 hE2)
      _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          linarith

/-- **Theorem 8** (`\label{thm:learn-cs}`, `main.tex:489-596`):
Given single-copy access to an unknown $n$-qubit pure state $|\psi\rangle$ of stabilizer dimension
at least $r = n - t$ and precision $\epsilon > 0$, `learnStabilizerAlgo n t ε` outputs independent
commuting Hermitian generators of a stabilizer group $\mathcal{S}$ with
$\mathrm{rank}(\mathcal{S}) \ge n - t$ and $D(|\psi\rangle, \mathcal{S}) < \epsilon$ with failure
probability at most $2^{-n}$, using at most
$51000 \cdot (n^2 2^t + n^2 / \epsilon^2) = O(n^2 2^t + n^2 / \epsilon^2)$ single-copy
measurements and at most
$1500000 \cdot (n^4 2^t + n^4 / \epsilon^2) = O(n^4 2^t + n^4 / \epsilon^2)$ total time. -/
theorem theorem_learn_cs (n t : ℕ) {ε : ℝ} (hε : 0 < ε)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) (hdim : n - t ≤ stabilizerDim ψ) :
    ((learnStabilizerAlgo n t ε).sampleCount : ℝ) ≤
        51000 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ t + (n : ℝ) ^ 2 / ε ^ 2) ∧
      ((learnStabilizerAlgo n t ε).timeCost : ℝ) ≤
        1500000 * ((n : ℝ) ^ 4 * (2 : ℝ) ^ t + (n : ℝ) ^ 4 / ε ^ 2) ∧
      (((learnStabilizerAlgo n t ε).run ψ hψ).toOuterMeasure
        {out : StabilizerGeneratorOutput n |
          ¬ (n - t ≤ stabilizerRank out.toStabilizerCode ∧
            stateGroupDist ψ out.toStabilizerCode < ε)}).toReal ≤
        (2 : ℝ)⁻¹ ^ n := by
  refine ⟨sampleCount_learnStabilizerAlgo_le n t hε, timeCost_learnStabilizerAlgo_le n t hε, ?_⟩
  have hENN := (learnStabilizerAlgo_fail_le_three_quarters n t hε hψ hdim).trans
    (ENNReal.ofReal_le_ofReal
      (show (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ n by
        have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
        linarith))
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

end

end Papers.arxiv_2308_07014
