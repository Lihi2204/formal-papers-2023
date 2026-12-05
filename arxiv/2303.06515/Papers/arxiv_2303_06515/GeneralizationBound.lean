module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06515.AssumptionsAndLemmas
public import PaperLib.Probability.EmpiricalProcess.Basic
import PaperLib.Probability.EmpiricalProcess.Generalization
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt

/-!
# RKHS Separability, SMOK Trajectory Measurability, and Uniform Generalization Bounds

Establishes separability of stage and product RKHSs under `Assumption1`, Borel measurability and
causal Markov expectation identities for KOMP-pruned SMOK trajectories without external
`MeasurableSpace` instances on abstract RKHS types, and uniform Rademacher generalization bounds
over RKHS norm balls via fourth-moment Khintchine vector contraction and symmetrization, supporting
Dimitris Bertsimas and Kimberly Villalobos Carballo, *"Multistage Stochastic Optimization via
Kernels"* (`arXiv:2303.06515v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2303_06515

/-! ### 1. Separability and Second-Countability of Stage and Product RKHS -/

section Separability

private lemma dense_ratComb_of_dense_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs_sep : TopologicalSpace.IsSeparable s)
    (hs_span : (Submodule.span ℝ s).topologicalClosure = ⊤) :
    TopologicalSpace.SeparableSpace E := by
  obtain ⟨D₀, hD₀_cnt, hD₀_cl⟩ := hs_sep; have : Countable D₀ := hD₀_cnt.to_subtype
  let qComb : List (ℚ × D₀) → E := fun l ↦ (l.map fun p ↦ (p.1 : ℝ) • (p.2 : E)).sum
  let Q : Set E := Set.range qComb
  have hQ_add : ∀ {x y}, x ∈ Q → y ∈ Q → x + y ∈ Q := by
    rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, by simp [qComb]⟩
  have hQ_qsmul : ∀ (q : ℚ) {x}, x ∈ Q → (q : ℝ) • x ∈ Q := by
    rintro q _ ⟨l, rfl⟩; refine ⟨l.map fun p ↦ (q * p.1, p.2), ?_⟩
    induction l with
    | nil => simp [qComb]
    | cons hd tl ih =>
        dsimp only [qComb] at ih ⊢
        simp only [List.map_cons, List.sum_cons, Rat.cast_mul, mul_smul, smul_add, ih]
  let K : Submodule ℝ E :=
    { carrier := closure Q, zero_mem' := subset_closure ⟨[], by simp [qComb]⟩
      add_mem' := fun {x y} hx hy ↦ by
        obtain ⟨u, huQ, hut⟩ := mem_closure_iff_seq_limit.mp hx
        obtain ⟨v, hvQ, hvt⟩ := mem_closure_iff_seq_limit.mp hy
        exact mem_closure_iff_seq_limit.mpr ⟨fun k ↦ u k + v k, fun k ↦ hQ_add (huQ k) (hvQ k),
          hut.add hvt⟩
      smul_mem' := fun c {x} hx ↦ by
        obtain ⟨r_val, hr_mem, hr_lim⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast c)
        choose r hr using hr_mem
        have hrt : Tendsto (fun k ↦ (r k : ℝ)) atTop (𝓝 c) := by simpa only [hr] using hr_lim
        obtain ⟨u, huQ, hut⟩ := mem_closure_iff_seq_limit.mp hx
        exact mem_closure_iff_seq_limit.mpr
          ⟨fun k ↦ (r k : ℝ) • u k, fun k ↦ hQ_qsmul (r k) (huQ k), hrt.smul hut⟩ }
  have hs_le_K : Submodule.span ℝ s ≤ K := Submodule.span_le.mpr
    (hD₀_cl.trans (closure_mono fun d hd ↦ ⟨[(1, ⟨d, hd⟩)], by simp [qComb]⟩))
  have htop_le : (⊤ : Submodule ℝ E) ≤ K := by
    rw [← hs_span]; exact fun z hz ↦ isClosed_closure.closure_subset (closure_mono hs_le_K hz)
  exact ⟨⟨Q, Set.countable_range qComb, dense_iff_closure_eq.mpr
    (Set.Subset.antisymm (Set.subset_univ _) fun _ _ ↦ htop_le trivial)⟩⟩

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
  [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ]

/-- Separability of each stage Hilbert space $\mathcal{H}_t$ under `Assumption1`. -/
theorem separableSpace_stageRKHS_of_assumption1 {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (t : Fin T) : TopologicalSpace.SeparableSpace (H t) :=
  dense_ratComb_of_dense_span (isCompact_range (continuous_scalarKer_of_continuous_stageKernel H t
    (((assumption1_iff H κ).mp hA1).2.1 t))).isSeparable (scalarKer_dense H t)

/-- Second-countability of each stage Hilbert space $\mathcal{H}_t$ under `Assumption1`. -/
theorem secondCountableTopology_stageRKHS_of_assumption1 {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (t : Fin T) : SecondCountableTopology (H t) := by
  have := separableSpace_stageRKHS_of_assumption1 H hA1 t
  exact UniformSpace.secondCountable_of_separable (H t)

/-- Second-countability of `ProductRKHS H r` under `Assumption1`. -/
theorem secondCountableTopology_productRKHS_of_assumption1 {r : Fin T → ℕ} {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) : SecondCountableTopology (ProductRKHS H r) := by
  have := secondCountableTopology_stageRKHS_of_assumption1 H hA1
  have : ∀ t, SecondCountableTopology (PiLp 2 fun _ : Fin (r t) ↦ H t) := fun t ↦
    (PiLp.homeomorph 2 (fun _ : Fin (r t) ↦ H t)).secondCountableTopology
  exact (PiLp.homeomorph 2 (fun t : Fin T ↦ PiLp 2 fun _ : Fin (r t) ↦ H t)).secondCountableTopology

/-- Separability of `ProductRKHS H r` under `Assumption1`. -/
theorem separableSpace_productRKHS_of_assumption1 {r : Fin T → ℕ} {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) :
    TopologicalSpace.SeparableSpace (ProductRKHS H r) := by
  have := secondCountableTopology_productRKHS_of_assumption1 (r := r) H hA1; infer_instance

end Separability

/-! ### 2. Gram–Schmidt Projection Formula, SMOK Measurability, and Causal Expectations -/

section GramSchmidtAndCausal

/-- Rank-agnostic orthogonal projection identity onto the span of `v : Fin K → E`:
`(span ℝ (range v)).starProjection u = ∑ k, ⟪e_k, u⟫ • e_k` for `e = gramSchmidtNormed ℝ v`. -/
theorem starProjection_span_range_eq_sum_gramSchmidtNormed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (v : Fin K → E) (u : E) :
    let U : Submodule ℝ E := Submodule.span ℝ (Set.range v)
    have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
    U.starProjection u = ∑ k : Fin K, ⟪gramSchmidtNormed ℝ v k, u⟫_ℝ • gramSchmidtNormed ℝ v k := by
  intro U _ _; let e : Fin K → E := gramSchmidtNormed ℝ v
  have hspan_e : Submodule.span ℝ (Set.range e) = U := by
    dsimp [e, U]; rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  have hp_mem : (∑ k : Fin K, ⟪e k, u⟫_ℝ • e k) ∈ U := by
    rw [← hspan_e]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun w hw ↦ ?_
  rw [← hspan_e] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, rfl⟩; by_cases hj : e j = 0
      · rw [hj, inner_zero_right]
      · have horth := gramSchmidtNormed_orthonormal' (𝕜 := ℝ) v
        rw [inner_sub_left, sum_inner, Finset.sum_eq_single j]
        · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
            gramSchmidtNormed_unit_length' hj, one_pow, mul_one, real_inner_comm, sub_self]
        · intro k _ hkj; by_cases hk : e k = 0
          · dsimp only [e] at hk; rw [hk, inner_zero_left, zero_smul, inner_zero_left]
          · have h0 : ⟪e k, e j⟫_ℝ = 0 := horth.2
              (show (⟨k, hk⟩ : {i | e i ≠ 0}) ≠ ⟨j, hj⟩ from fun h ↦ hkj (congrArg Subtype.val h))
            rw [inner_smul_left, conj_trivial, h0, mul_zero]
        · exact fun h ↦ (h (Finset.mem_univ j)).elim
  | zero => rw [inner_zero_right]
  | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_right, hx, mul_zero]

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- Causal prefix invariance of `smokIterateSeq`: step $k$ depends only on $S_j$ for $j < k$. -/
theorem smokIterateSeq_congr_lt {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) {S₁ S₂ : Fin N → FullData X W}
    (k : Fin (N + 1)) (hS : ∀ j : Fin N, j.1 < k.1 → S₁ j = S₂ j) :
    smokIterateSeq H L lam η ε it₀ S₁ k = smokIterateSeq H L lam η ε it₀ S₂ k := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
      change smokIterateSeq H L lam η ε it₀ S₁ 0 = smokIterateSeq H L lam η ε it₀ S₂ 0
      rw [smokIterateSeq_zero, smokIterateSeq_zero]
  | succ m ih =>
      have hm' : m < N := Nat.lt_of_succ_lt_succ hm
      change smokIterateSeq H L lam η ε it₀ S₁ (⟨m, hm'⟩ : Fin N).succ =
        smokIterateSeq H L lam η ε it₀ S₂ (⟨m, hm'⟩ : Fin N).succ
      rw [smokIterateSeq_succ, smokIterateSeq_succ, hS ⟨m, hm'⟩ (Nat.lt_succ_self m)]
      exact congrArg (fun it ↦ smokStep H L lam (η ⟨m, hm'⟩) (ε ⟨m, hm'⟩) it (S₂ ⟨m, hm'⟩))
        (ih (Nat.lt_succ_of_lt hm') fun j hj ↦ hS j (Nat.lt_succ_of_lt hj))

/-- Causal prefix invariance of `smokIterate`: $\mathbf{u}^k(\mathcal{S})$ depends only on
$(S_0, \dots, S_{k-1})$. -/
theorem smokIterate_congr_lt {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) {S₁ S₂ : Fin N → FullData X W}
    (k : Fin (N + 1)) (hS : ∀ j : Fin N, j.1 < k.1 → S₁ j = S₂ j) :
    smokIterate H L lam η ε it₀ S₁ k = smokIterate H L lam η ε it₀ S₂ k := by
  rw [smokIterate_def, smokIterate_def, smokIterateSeq_congr_lt H L lam η ε it₀ k hS]

private lemma abs_loss_evalDecision_sub_zero_le {L : DecisionVec T r → FullData X W → ℝ}
    {κ C R : ℝ} (hκ : 0 ≤ κ) (hL2 : Assumption2 L C)
    (hk : ∀ t z, stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)
    {u : ProductRKHS H r} (hu : ‖u‖ ≤ R) (z : FullData X W) :
    |L (evalDecision H u z) z - L 0 z| ≤ κ * C * R := by
  have hC := ((assumption2_iff L C).mp hL2).1
  calc |L (evalDecision H u z) z - L 0 z|
      ≤ C * ‖evalDecision H u z - 0‖ := ((assumption2_iff L C).mp hL2).2 z _ 0
    _ ≤ C * (κ * R) := by
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left ((norm_evalDecision_le_of_kernel_sq_le H hκ
          (fun t ↦ hk t z) u).trans (mul_le_mul_of_nonneg_left hu hκ)) hC
    _ = κ * C * R := by ring

end GramSchmidtAndCausal

section SMOKMeasurabilityAndMarkov

private lemma measurable_of_finite_cover {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : ℕ} {A : Fin P → Set Ω} {f : Fin P → Ω → β} {g : Ω → β}
    (hA : ∀ p, MeasurableSet (A p)) (hcov : ∀ ω, ∃ p, ω ∈ A p)
    (hf : ∀ p, Measurable (f p)) (heq : ∀ p, ∀ ω ∈ A p, g ω = f p ω) : Measurable g := fun s hs ↦ by
  have hpre : g ⁻¹' s = ⋃ p : Fin P, A p ∩ f p ⁻¹' s := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hg ↦ let ⟨p, hp⟩ := hcov ω; ⟨p, hp, heq p ω hp ▸ hg⟩,
      fun ⟨p, hp, hfp⟩ ↦ (heq p ω hp).symm ▸ hfp⟩
  rw [hpre]; exact MeasurableSet.iUnion fun p ↦ (hA p).inter (hf p hs)
private lemma list_ofFn_eraseIdx {α : Type*} :
    ∀ {k : ℕ} (d : Fin (k + 1) → α) (j : Fin (k + 1)),
      (List.ofFn d).eraseIdx j.1 = List.ofFn (fun i : Fin k ↦ d (j.succAbove i))
  | 0, _, j => by rw [Fin.eq_zero j]; rfl
  | m + 1, d, j => Fin.cases (by simp) (fun j' ↦ by
      rw [List.ofFn_succ (f := d), Fin.val_succ, List.eraseIdx_cons_succ,
        list_ofFn_eraseIdx (fun i : Fin (m + 1) ↦ d i.succ) j',
        List.ofFn_succ (f := fun i : Fin (m + 1) ↦ d (j'.succ.succAbove i))]
      exact congrArg (d 0 :: ·)
        (congrArg List.ofFn (funext fun i ↦ congrArg d (Fin.succ_succAbove_succ j' i).symm))) j
private def appendOne {α : Type*} {m : ℕ} (d : Fin m → α) (z : α) (j : Fin (m + 1)) : α :=
  if h : j.1 < m then d ⟨j.1, h⟩ else z
private lemma list_ofFn_append_singleton {α : Type*} {m : ℕ} (d : Fin m → α) (z : α) :
    List.ofFn d ++ [z] = List.ofFn (appendOne d z) := by
  refine List.ext_getElem (by simp) fun i _ h₂ ↦ ?_; rw [List.getElem_ofFn]
  by_cases hi : i < m
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]; simp [appendOne, hi]
  · have him : i = m := by simp at h₂; omega
    subst him; rw [List.getElem_append_right (by simp)]; simp [appendOne]
private lemma measurable_appendOne {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m : ℕ} {d : Ω → Fin m → α} (hd : ∀ i, Measurable (fun ω ↦ d ω i))
    {z : Ω → α} (hz : Measurable z) (j : Fin (m + 1)) :
    Measurable (fun ω ↦ appendOne (d ω) (z ω) j) := by
  unfold appendOne; split_ifs with hj; exacts [hd ⟨j.1, hj⟩, hz]
private lemma measurable_select_fin {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {k : ℕ} {f : Fin (k + 1) → Ω → β} (hf : ∀ i, Measurable (f i))
    {idx : Ω → Fin (k + 1)} (hidx : Measurable idx) : Measurable (fun ω ↦ f (idx ω) ω) :=
  measurable_of_finite_cover (P := k + 1) (A := fun i ↦ {ω | idx ω = i}) (f := f)
    (fun i ↦ hidx (MeasurableSet.singleton i)) (fun ω ↦ ⟨idx ω, rfl⟩) hf
    (fun i ω hω ↦ by change idx ω = i at hω; rw [hω])
private lemma measurable_argminFin {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} {γ : Fin (k + 1) → Ω → ℝ}, (∀ i, Measurable (γ i)) →
      Measurable (fun ω ↦ argminFin (fun i ↦ γ i ω))
  | 0, γ, _ => by
      rw [show (fun ω ↦ argminFin (fun i ↦ γ i ω)) = fun _ ↦ (0 : Fin 1) from
        funext fun _ ↦ Fin.eq_zero _]; exact measurable_const
  | k + 1, γ, hγ => by
      let jRest : Ω → Fin (k + 1) := fun ω ↦ argminFin (fun i ↦ γ i.succ ω)
      have hjRest : Measurable jRest := measurable_argminFin (fun i ↦ hγ i.succ)
      rw [show (fun ω ↦ argminFin (fun i ↦ γ i ω)) =
          fun ω ↦ if γ 0 ω ≤ γ (jRest ω).succ ω then (0 : Fin (k + 2)) else (jRest ω).succ from
        funext fun ω ↦ argminFin_succ (fun i ↦ γ i ω)]
      exact Measurable.ite (measurableSet_le (hγ 0)
        (measurable_select_fin (fun i ↦ hγ i.succ) hjRest)) measurable_const
        ((measurable_of_countable (Fin.succ : Fin (k + 1) → Fin (k + 2))).comp hjRest)
private def IsPiecewiseMeasurableDict {Ω X : Type*} {T : ℕ} {W : Fin T → Type*}
    [MeasurableSpace Ω] [MeasurableSpace (FullData X W)] (D : Ω → List (FullData X W)) : Prop :=
  ∃ (P : ℕ) (A : Fin P → Set Ω) (len : Fin P → ℕ) (d : ∀ p : Fin P, Ω → Fin (len p) → FullData X W),
    (∀ p, MeasurableSet (A p)) ∧ (∀ ω, ∃ p, ω ∈ A p) ∧
    (∀ p j, Measurable (fun ω ↦ d p ω j)) ∧ (∀ p, ∀ ω ∈ A p, D ω = List.ofFn (d p ω))
private lemma IsPiecewiseMeasurableDict.of_ofFn {Ω X : Type*} {T : ℕ} {W : Fin T → Type*}
    [MeasurableSpace Ω] [MeasurableSpace (FullData X W)] {m : ℕ}
    {d : Ω → Fin m → FullData X W} (hd : ∀ j, Measurable (fun ω ↦ d ω j)) :
    IsPiecewiseMeasurableDict (fun ω ↦ List.ofFn (d ω)) :=
  ⟨1, fun _ ↦ Set.univ, fun _ ↦ m, fun _ ↦ d, fun _ ↦ MeasurableSet.univ,
    fun _ ↦ ⟨0, trivial⟩, fun _ ↦ hd, fun _ _ _ ↦ rfl⟩
private lemma IsPiecewiseMeasurableDict.of_finite_cover {Ω X : Type*} {T : ℕ} {W : Fin T → Type*}
    [MeasurableSpace Ω] [MeasurableSpace (FullData X W)]
    {K : ℕ} {B : Fin K → Set Ω} {D_piece : Fin K → Ω → List (FullData X W)}
    {D : Ω → List (FullData X W)} (hB : ∀ k, MeasurableSet (B k)) (hcov : ∀ ω, ∃ k, ω ∈ B k)
    (hpiece : ∀ k, IsPiecewiseMeasurableDict (D_piece k))
    (heq : ∀ k, ∀ ω ∈ B k, D ω = D_piece k ω) : IsPiecewiseMeasurableDict D := by
  choose P A len d hA hA_cov hd hD_eq using hpiece
  let Idx := Σ k : Fin K, Fin (P k)
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  refine ⟨Fintype.card Idx, fun q ↦ B (e q).1 ∩ A (e q).1 (e q).2,
    fun q ↦ len (e q).1 (e q).2, fun q ↦ d (e q).1 (e q).2,
    fun q ↦ (hB _).inter (hA _ _), fun ω ↦ ?_, fun q j ↦ hd _ _ j,
    fun q ω hω ↦ (heq _ ω hω.1).trans (hD_eq _ _ ω hω.2)⟩
  obtain ⟨k, hk⟩ := hcov ω; obtain ⟨p, hp⟩ := hA_cov k ω
  exact ⟨e.symm ⟨k, p⟩, by dsimp only; rw [e.apply_symm_apply]; exact ⟨hk, hp⟩⟩

section WithBorelProductRKHS

variable {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

private lemma continuous_productAtom_prefixDataProj
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    (t : Fin T) (i : Fin (r t)) :
    Continuous (fun z : FullData X W ↦ productAtom H r t i (prefixDataProj t z)) := by
  rw [show (fun z : FullData X W ↦ productAtom H r t i (prefixDataProj t z)) =
      fun z ↦ coordEmbed H r t i (RKHS.scalarKer (H t) (prefixDataProj t z)) from
    funext fun z ↦ productAtom_def H r t i (prefixDataProj t z)]
  exact (coordEmbed H r t i).continuous.comp
    ((continuous_scalarKer_of_continuous_stageKernel H t (hk t)).comp (continuous_prefixDataProj t))
omit [TopologicalSpace X] [∀ t, TopologicalSpace (W t)] in
private lemma dictListSpan_ofFn_eq_span_fin {m : ℕ} (d : Fin m → FullData X W) :
    dictListSpan (r := r) H (List.ofFn d) =
      Submodule.span ℝ (Set.range fun k : Fin (Fintype.card (Σ t : Fin T, Fin (r t) × Fin m)) ↦
        let p := (Fintype.equivFin (Σ t : Fin T, Fin (r t) × Fin m)).symm k
        productAtom H r p.1 p.2.1 (prefixDataProj p.1 (d p.2.2))) := by
  let e := Fintype.equivFin (Σ t : Fin T, Fin (r t) × Fin m)
  rw [dictListSpan_def, multistageSampleSubspace_def]; congr 1; ext w; simp only [Set.mem_range]
  constructor
  · rintro ⟨⟨t, i, j⟩, rfl⟩
    let p : Σ s : Fin T, Fin (r s) × Fin m := ⟨t, i, ⟨j.1, by simpa using j.2⟩⟩
    refine ⟨e p, ?_⟩
    change productAtom H r (e.symm (e p)).1 (e.symm (e p)).2.1
      (prefixDataProj (e.symm (e p)).1 (d (e.symm (e p)).2.2)) = _
    rw [e.symm_apply_apply]; simp [p]
  · rintro ⟨k, rfl⟩; let p := e.symm k
    exact ⟨⟨p.1, p.2.1, ⟨p.2.2.1, by simp [p.2.2.2]⟩⟩, by simp [p]; rfl⟩
omit [TopologicalSpace X] [∀ t, TopologicalSpace (W t)] in
private lemma kompDict_ite_congr {k : ℕ} (u_tilde : ProductRKHS H r) (ε : ℝ)
    (D₁ D₂ : List (FullData X W)) (hD : D₁ = D₂) (E : Fin (k + 1) → List (FullData X W))
    (γ₁ γ₂ : Fin (k + 1) → ℝ) (hγ : γ₁ = γ₂) (hE : ∀ j : Fin (k + 1), D₁.eraseIdx j.1 = E j) :
    (if γ₁ (argminFin γ₁) ≤ ε then kompDict H u_tilde ε (D₁.eraseIdx (argminFin γ₁).1) else D₁) =
      if γ₂ (argminFin γ₂) ≤ ε then kompDict H u_tilde ε (E (argminFin γ₂)) else D₂ := by
  subst hγ; subst hD; simp only [hE]
omit [TopologicalSpace X] [∀ t, TopologicalSpace (W t)] in
private lemma kompDict_ofFn_succ (u_tilde : ProductRKHS H r) (ε : ℝ) {k : ℕ}
    (f : Fin (k + 1) → FullData X W) :
    kompDict H u_tilde ε (List.ofFn f) =
      let γ : Fin (k + 1) → ℝ := fun j ↦
        ‖u_tilde - dictProj H (List.ofFn (fun i : Fin k ↦ f (j.succAbove i))) u_tilde‖
      let jStar := argminFin γ
      if γ jStar ≤ ε then kompDict H u_tilde ε (List.ofFn (fun i : Fin k ↦ f (jStar.succAbove i)))
      else List.ofFn f := by
  have hcons : ∀ (d₀ : FullData X W) (tl : List (FullData X W)), tl.length = k →
      d₀ :: tl = List.ofFn f → kompDict H u_tilde ε (List.ofFn f) =
        let γ : Fin (k + 1) → ℝ := fun j ↦
          ‖u_tilde - dictProj H (List.ofFn (fun i : Fin k ↦ f (j.succAbove i))) u_tilde‖
        let jStar := argminFin γ
        if γ jStar ≤ ε then kompDict H u_tilde ε (List.ofFn (fun i : Fin k ↦ f (jStar.succAbove i)))
        else List.ofFn f := by
    intro d₀ tl hlen hf; subst hlen; conv_lhs => rw [← hf, kompDict_cons]
    dsimp only
    exact kompDict_ite_congr H u_tilde ε (d₀ :: tl) (List.ofFn f) hf
      (fun j ↦ List.ofFn (fun i ↦ f (j.succAbove i)))
      (fun j ↦ ‖u_tilde - dictProj H ((d₀ :: tl).eraseIdx j.1) u_tilde‖)
      (fun j ↦ ‖u_tilde - dictProj H (List.ofFn (fun i ↦ f (j.succAbove i))) u_tilde‖)
      (funext fun j ↦ by rw [hf, list_ofFn_eraseIdx]) (fun j ↦ by rw [hf, list_ofFn_eraseIdx])
  exact hcons (f 0) (List.ofFn fun i : Fin k ↦ f i.succ) List.length_ofFn
    (List.ofFn_succ (f := f)).symm

variable [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
  [MeasurableSpace (ProductRKHS H r)] [BorelSpace (ProductRKHS H r)]
  [SecondCountableTopology (ProductRKHS H r)]

private lemma measurable_dictProj_ofFn {Ω : Type*} [MeasurableSpace Ω]
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    {m : ℕ} {d : Ω → Fin m → FullData X W} (hd : ∀ j, Measurable (fun ω ↦ d ω j))
    {u : Ω → ProductRKHS H r} (hu : Measurable u) :
    Measurable (fun ω ↦ dictProj H (List.ofFn (d ω)) (u ω)) := by
  let Idx := Σ t : Fin T, Fin (r t) × Fin m
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let v : Fin (Fintype.card Idx) → Ω → ProductRKHS H r := fun k ω ↦
    productAtom H r (e k).1 (e k).2.1 (prefixDataProj (e k).1 (d ω (e k).2.2))
  have hv : ∀ k, Measurable (v k) := fun k ↦
    (continuous_productAtom_prefixDataProj H hk (e k).1 (e k).2.1).measurable.comp (hd (e k).2.2)
  have hgs : ∀ k, Measurable (fun ω ↦ gramSchmidtNormed ℝ (fun i ↦ v i ω) k) :=
    fun k ↦ Measurable.gramSchmidtNormed (𝕜 := ℝ) hv k
  have heq : (fun ω ↦ dictProj H (List.ofFn (d ω)) (u ω)) = fun ω ↦ ∑ k : Fin (Fintype.card Idx),
      ⟪gramSchmidtNormed ℝ (fun i ↦ v i ω) k, u ω⟫_ℝ • gramSchmidtNormed ℝ (fun i ↦ v i ω) k :=
    funext fun ω ↦ by
      rw [dictProj_def]; have hsp := dictListSpan_ofFn_eq_span_fin (r := r) H (d ω)
      have hproj : (dictListSpan (r := r) H (List.ofFn (d ω))).starProjection (u ω) =
          (by let U := Submodule.span ℝ (Set.range fun k ↦ v k ω)
              have : FiniteDimensional ℝ U :=
                FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
              have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
              exact U.starProjection (u ω)) := by congr!
      rw [hproj]; exact starProjection_span_range_eq_sum_gramSchmidtNormed (fun k ↦ v k ω) (u ω)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ ((hgs k).inner (𝕜 := ℝ) hu).smul (hgs k)
private lemma measurable_dictProj_piecewise {Ω : Type*} [MeasurableSpace Ω]
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    {D : Ω → List (FullData X W)} (hD : IsPiecewiseMeasurableDict D)
    {u : Ω → ProductRKHS H r} (hu : Measurable u) :
    Measurable (fun ω ↦ dictProj H (D ω) (u ω)) := by
  obtain ⟨P, A, _, d, hA, hcov, hd, hDeq⟩ := hD
  exact measurable_of_finite_cover hA hcov (fun p ↦ measurable_dictProj_ofFn H hk (hd p) hu)
    (fun p ω hω ↦ by rw [hDeq p ω hω])
private lemma isPiecewiseMeasurableDict_kompDict_ofFn {Ω : Type*} [MeasurableSpace Ω]
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    {u_tilde : Ω → ProductRKHS H r} (hu : Measurable u_tilde) (ε : ℝ) :
    ∀ {m : ℕ} {d : Ω → Fin m → FullData X W}, (∀ j, Measurable (fun ω ↦ d ω j)) →
      IsPiecewiseMeasurableDict (fun ω ↦ kompDict H (u_tilde ω) ε (List.ofFn (d ω)))
  | 0, d, hd => by
      rw [show (fun ω ↦ kompDict H (u_tilde ω) ε (List.ofFn (d ω))) = fun ω ↦ List.ofFn (d ω) from
        funext fun _ ↦ by simp]; exact IsPiecewiseMeasurableDict.of_ofFn hd
  | k + 1, d, hd => by
      let γ : Fin (k + 1) → Ω → ℝ := fun j ω ↦
        ‖u_tilde ω - dictProj H (List.ofFn (fun i : Fin k ↦ d ω (j.succAbove i))) (u_tilde ω)‖
      have hγ : ∀ j, Measurable (γ j) := fun j ↦
        (continuous_norm.comp continuous_sub).measurable.comp
          (hu.prodMk (measurable_dictProj_ofFn H hk (fun i ↦ hd (j.succAbove i)) hu))
      let jStar : Ω → Fin (k + 1) := fun ω ↦ argminFin (fun j ↦ γ j ω)
      have hjStar : Measurable jStar := measurable_argminFin hγ
      have hγ_star : Measurable (fun ω ↦ γ (jStar ω) ω) := measurable_select_fin hγ hjStar
      let B : Fin (k + 2) → Set Ω := Fin.cases {ω | ¬ γ (jStar ω) ω ≤ ε}
        (fun j : Fin (k + 1) ↦ {ω | jStar ω = j ∧ γ j ω ≤ ε})
      let D_piece : Fin (k + 2) → Ω → List (FullData X W) := Fin.cases (fun ω ↦ List.ofFn (d ω))
        (fun j ω ↦ kompDict H (u_tilde ω) ε (List.ofFn (fun i : Fin k ↦ d ω (j.succAbove i))))
      refine IsPiecewiseMeasurableDict.of_finite_cover (B := B) (D_piece := D_piece) ?_ ?_ ?_ ?_
      · exact Fin.cases (measurableSet_le hγ_star measurable_const).compl fun j ↦
          (hjStar (MeasurableSet.singleton j)).inter (measurableSet_le (hγ j) measurable_const)
      · intro ω; by_cases hle : γ (jStar ω) ω ≤ ε
        · exact ⟨(jStar ω).succ, show jStar ω = jStar ω ∧ γ (jStar ω) ω ≤ ε from ⟨rfl, hle⟩⟩
        · exact ⟨0, show ¬ γ (jStar ω) ω ≤ ε from hle⟩
      · exact Fin.cases (IsPiecewiseMeasurableDict.of_ofFn hd) fun j ↦
          isPiecewiseMeasurableDict_kompDict_ofFn hk hu ε (fun i ↦ hd (j.succAbove i))
      · refine Fin.cases (fun ω hω ↦ ?_) (fun j ω hω ↦ ?_)
        · have hnot : ¬ γ (jStar ω) ω ≤ ε := hω
          rw [kompDict_ofFn_succ]; exact ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim
        · have hj : jStar ω = j ∧ γ j ω ≤ ε := hω; have hc : γ (jStar ω) ω ≤ ε := hj.1 ▸ hj.2
          rw [kompDict_ofFn_succ]; dsimp only; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hc).elim]
          change kompDict H (u_tilde ω) ε
            (List.ofFn (fun i : Fin k ↦ d ω ((jStar ω).succAbove i))) = _
          rw [hj.1]; simp [D_piece]
private lemma measurable_evalDecision_pair {Ω : Type*} [MeasurableSpace Ω]
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    {u : Ω → ProductRKHS H r} (hu : Measurable u) {z : Ω → FullData X W} (hz : Measurable z) :
    Measurable (fun ω ↦ evalDecision H (u ω) (z ω)) := by
  rw [show (fun ω ↦ evalDecision H (u ω) (z ω)) = fun ω ↦ WithLp.toLp 2 fun t ↦ WithLp.toLp 2
      fun i ↦ ⟪productAtom H r t i (prefixDataProj t (z ω)), u ω⟫_ℝ from
    funext fun ω ↦ PiLp.ext fun t ↦ PiLp.ext fun i ↦ by
      change evalDecision H (u ω) (z ω) t i = ⟪productAtom H r t i (prefixDataProj t (z ω)), u ω⟫_ℝ
      rw [evalDecision_apply, evalStage_apply, inner_productAtom_left]]
  exact (PiLp.continuous_toLp 2 (fun t ↦ EuclideanSpace ℝ (Fin (r t)))).measurable.comp
    (measurable_pi_iff.mpr fun t ↦ (PiLp.continuous_toLp 2 (fun _ : Fin (r t) ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦
        ((continuous_productAtom_prefixDataProj H hk t i).measurable.comp hz).inner (𝕜 := ℝ) hu))
private lemma measurable_lossFuncGrad {Ω : Type*} [MeasurableSpace Ω]
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    {L : DecisionVec T r → FullData X W → ℝ} (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    {u : Ω → ProductRKHS H r} (hu : Measurable u) {z : Ω → FullData X W} (hz : Measurable z) :
    Measurable (fun ω ↦ lossFuncGrad H L (z ω) (u ω)) := by
  have hgrad := (measurable_uncurry_gradient_of_assumptions hL3 hmeas).comp
    ((measurable_evalDecision_pair H hk hu hz).prodMk hz)
  rw [show (fun ω ↦ lossFuncGrad H L (z ω) (u ω)) = fun ω ↦ ∑ t : Fin T, ∑ i : Fin (r t),
      (gradient (fun v ↦ L v (z ω)) (evalDecision H (u ω) (z ω)) t i) •
        productAtom H r t i (prefixDataProj t (z ω)) from
    funext fun ω ↦ by
      rw [lossFuncGrad_def, fullGradAtom_def]
      exact Finset.sum_congr rfl fun t _ ↦ stageGradAtom_def H t _ _]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hproj : Continuous (fun v : DecisionVec T r ↦ v t i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (r t) ↦ ℝ) i).comp
      (PiLp.continuous_apply 2 (fun s ↦ EuclideanSpace ℝ (Fin (r s))) t)
  exact (hproj.measurable.comp hgrad).smul
    ((continuous_productAtom_prefixDataProj H hk t i).measurable.comp hz)
private lemma measurable_smokStep_and_dict {Ω : Type*} [MeasurableSpace Ω]
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    {L : DecisionVec T r → FullData X W → ℝ} (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam η ε : ℝ) {it : Ω → SMOKIterate X W H r}
    (hit_dict : IsPiecewiseMeasurableDict (fun ω ↦ (it ω).dict))
    (hit_u : Measurable (fun ω ↦ (it ω).u)) {z : Ω → FullData X W} (hz : Measurable z) :
    IsPiecewiseMeasurableDict (fun ω ↦ (smokStep H L lam η ε (it ω) (z ω)).dict) ∧
    Measurable (fun ω ↦ (smokStep H L lam η ε (it ω) (z ω)).u) := by
  let u_tilde : Ω → ProductRKHS H r := fun ω ↦ fsgdStep H L lam η (it ω).u (z ω)
  have hu_tilde : Measurable u_tilde := by
    rw [show u_tilde = fun ω ↦ (1 - η * lam) • (it ω).u - η • lossFuncGrad H L (z ω) (it ω).u from
      funext fun ω ↦ fsgdStep_def H L lam η (it ω).u (z ω)]
    exact continuous_sub.measurable.comp
      (((continuous_const_smul (1 - η * lam)).measurable.comp hit_u).prodMk
        ((continuous_const_smul η).measurable.comp
          (measurable_lossFuncGrad H hk hL3 hmeas hit_u hz)))
  obtain ⟨P, A, _, d, hA, hcov, hd, hDeq⟩ := hit_dict
  have hdict_next : IsPiecewiseMeasurableDict (fun ω ↦ (smokStep H L lam η ε (it ω) (z ω)).dict) :=
    IsPiecewiseMeasurableDict.of_finite_cover hA hcov
      (fun p ↦ isPiecewiseMeasurableDict_kompDict_ofFn H hk hu_tilde ε
        (d := fun ω ↦ appendOne (d p ω) (z ω)) (measurable_appendOne (hd p) hz))
      (fun p ω hω ↦ by
        have hdict : (it ω).dict = List.ofFn (d p ω) := hDeq p ω hω
        rw [smokStep_dict_eq_kompDict, hdict, list_ofFn_append_singleton])
  refine ⟨hdict_next, ?_⟩
  rw [show (fun ω ↦ (smokStep H L lam η ε (it ω) (z ω)).u) =
      fun ω ↦ dictProj H (smokStep H L lam η ε (it ω) (z ω)).dict (u_tilde ω) from
    funext fun ω ↦ by rw [smokStep_u_eq_komp, komp_def, smokStep_dict_eq_kompDict]]
  exact measurable_dictProj_piecewise H hk hdict_next hu_tilde

private lemma measurable_smokIterateSeq_borel
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    {N : ℕ} {L : DecisionVec T r → FullData X W → ℝ} (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam : ℝ) (η ε : Fin N → ℝ)
    (it₀ : SMOKIterate X W H r) (k : Fin (N + 1)) :
    IsPiecewiseMeasurableDict (fun S ↦ (smokIterateSeq H L lam η ε it₀ S k).dict) ∧
    Measurable (fun S : Fin N → FullData X W ↦ smokIterate H L lam η ε it₀ S k) := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
      change IsPiecewiseMeasurableDict (fun S ↦ (smokIterateSeq H L lam η ε it₀ S 0).dict) ∧
        Measurable (fun S : Fin N → FullData X W ↦ smokIterate H L lam η ε it₀ S 0)
      refine ⟨?_, ?_⟩
      · rw [show (fun S : Fin N → FullData X W ↦ (smokIterateSeq H L lam η ε it₀ S 0).dict) =
            fun _ ↦ List.ofFn it₀.dict.get from funext fun _ ↦ by
              rw [smokIterateSeq_zero, List.ofFn_get]]
        exact IsPiecewiseMeasurableDict.of_ofFn fun _ ↦ measurable_const
      · rw [show (fun S : Fin N → FullData X W ↦ smokIterate H L lam η ε it₀ S 0) =
            fun _ ↦ it₀.u from funext fun S ↦ smokIterate_zero H L lam η ε it₀ S]
        exact measurable_const
  | succ m ih =>
      have hm' : m < N := Nat.lt_of_succ_lt_succ hm
      obtain ⟨hd_prev, hu_prev⟩ := ih (Nat.lt_succ_of_lt hm')
      let n : Fin N := ⟨m, hm'⟩
      have hcast : (⟨m, Nat.lt_succ_of_lt hm'⟩ : Fin (N + 1)) = n.castSucc := rfl
      rw [hcast] at hd_prev hu_prev
      change IsPiecewiseMeasurableDict (fun S ↦ (smokIterateSeq H L lam η ε it₀ S n.succ).dict) ∧
        Measurable (fun S ↦ smokIterate H L lam η ε it₀ S n.succ)
      have hstep := measurable_smokStep_and_dict H hk hL3 hmeas lam (η n) (ε n)
        (it := fun S : Fin N → FullData X W ↦ smokIterateSeq H L lam η ε it₀ S n.castSucc)
        hd_prev (by simpa only [smokIterate_def] using hu_prev) (measurable_pi_apply n)
      exact ⟨by simpa only [smokIterateSeq_succ] using hstep.1,
        by simpa only [smokIterate_succ] using hstep.2⟩

private lemma measurable_regEmpiricalLoss_pair {Ω : Type*} [MeasurableSpace Ω]
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    {N : ℕ} {L : DecisionVec T r → FullData X W → ℝ} {C : ℝ} (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam : ℝ)
    {S : Ω → Fin N → FullData X W} (hS : ∀ n, Measurable (fun ω ↦ S ω n))
    {u : Ω → ProductRKHS H r} (hu : Measurable u) :
    Measurable (fun ω ↦ regEmpiricalLoss H L (S ω) lam (u ω)) := by
  simp_rw [regEmpiricalLoss_def]
  exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun n _ ↦
    (measurable_uncurry_loss_of_assumption2 hL2 hmeas).comp
      ((measurable_evalDecision_pair H hk hu (hS n)).prodMk (hS n)))).add
    (measurable_const.mul ((continuous_norm.pow 2).measurable.comp hu))

end WithBorelProductRKHS

section PublicTrajectoryAPI

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
  [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
  [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}
  {L : DecisionVec T r → FullData X W → ℝ}

omit [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)] in
private lemma withBorelRKHS (r : Fin T → ℕ) {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {κ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) {g : Ω → β}
    (hg : ∀ [MeasurableSpace (ProductRKHS H r)] [BorelSpace (ProductRKHS H r)]
      [SecondCountableTopology (ProductRKHS H r)],
      (∀ t, Continuous fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2) →
      Measurable g) : Measurable g := by
  let _ : MeasurableSpace (ProductRKHS H r) := borel (ProductRKHS H r)
  have _ : BorelSpace (ProductRKHS H r) := ⟨rfl⟩
  have _ : SecondCountableTopology (ProductRKHS H r) :=
    secondCountableTopology_productRKHS_of_assumption1 H hA1
  exact hg ((assumption1_iff (X := X) (W := W) H κ).mp hA1).2.1

omit [CompactSpace X] [∀ t, CompactSpace (W t)] in
/-- Continuity of `expectedLoss H L μ` on `ProductRKHS H r` under `Assumption1` and `Assumption2`.
-/
theorem continuous_expectedLoss {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ) :
    Continuous (expectedLoss H L μ) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (κ * C)) fun u₁ u₂ ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hκ ((assumption2_iff L C).mp hL2).1),
      dist_eq_norm]
    exact abs_expectedLoss_sub_le H hκ hk_cont hk_bdd hL2 hmeas hL0 u₁ u₂).continuous

omit [CompactSpace X] [∀ t, CompactSpace (W t)] in
/-- Continuity of `regExpectedLoss H L μ lam` on `ProductRKHS H r`. -/
theorem continuous_regExpectedLoss {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ) (lam : ℝ) :
    Continuous (regExpectedLoss H L μ lam) := by
  rw [show regExpectedLoss H L μ lam = fun u ↦ expectedLoss H L μ u + (lam / 2) * ‖u‖ ^ 2 from
    funext (regExpectedLoss_def H L μ lam)]
  exact (continuous_expectedLoss H hA1 hL2 hmeas hL0).add
    (continuous_const.mul (continuous_norm.pow 2))

omit [CompactSpace X] [∀ t, CompactSpace (W t)] in
/-- Integrability of $S \mapsto E^\lambda(\mathbf{v}(S))$ under $\mu^N$ for norm-bounded rules. -/
theorem integrable_regExpectedLoss_of_norm_le {N : ℕ} {μ : Measure (FullData X W)}
    [IsProbabilityMeasure μ] {κ C R : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hL2 : Assumption2 L C) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hL0 : Integrable (fun z ↦ L 0 z) μ) (lam : ℝ)
    {v : (Fin N → FullData X W) → ProductRKHS H r} (hv_norm : ∀ S, ‖v S‖ ≤ R)
    (hv_meas : Measurable (fun S ↦ regExpectedLoss H L μ lam (v S))) :
    Integrable (fun S ↦ regExpectedLoss H L μ lam (v S)) (Measure.pi fun _ : Fin N ↦ μ) := by
  have hR : 0 ≤ R := (norm_nonneg (v fun _ ↦ (nonempty_of_isProbabilityMeasure μ).some)).trans
    (hv_norm _)
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  refine Integrable.of_bound hv_meas.aestronglyMeasurable
    (|expectedLoss H L μ 0| + κ * C * R + |lam / 2| * R ^ 2) (ae_of_all _ fun S ↦ ?_)
  rw [Real.norm_eq_abs, regExpectedLoss_def]
  have hlip := abs_expectedLoss_sub_le H hκ hk_cont hk_bdd hL2 hmeas hL0 (v S) 0
  rw [sub_zero] at hlip
  have htri : |expectedLoss H L μ (v S)| ≤
      |expectedLoss H L μ 0| + |expectedLoss H L μ (v S) - expectedLoss H L μ 0| := by
    simpa [add_comm] using abs_add_le (expectedLoss H L μ 0)
      (expectedLoss H L μ (v S) - expectedLoss H L μ 0)
  have hmul := mul_le_mul_of_nonneg_left (hv_norm S)
    (mul_nonneg hκ ((assumption2_iff L C).mp hL2).1)
  have h2 : |(lam / 2) * ‖v S‖ ^ 2| ≤ |lam / 2| * R ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v S‖)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv_norm S) 2) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add (by linarith) h2)

/-- Measurability of any continuous observable $F(\mathbf{u}^k(\mathcal{S}))$ along SMOK. -/
theorem measurable_comp_smokIterate {N : ℕ} {κ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam : ℝ) (η ε : Fin N → ℝ)
    (it₀ : SMOKIterate X W H r) (k : Fin (N + 1)) {β : Type*} [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] {F : ProductRKHS H r → β} (hF : Continuous F) :
    Measurable (fun S : Fin N → FullData X W ↦ F (smokIterate H L lam η ε it₀ S k)) :=
  withBorelRKHS H r hA1 fun hk ↦
    hF.measurable.comp (measurable_smokIterateSeq_borel H hk hL3 hmeas lam η ε it₀ k).2

/-- Measurability of any continuous observable $F(\bar{\mathbf{u}}^N(\mathcal{S}))$. -/
theorem measurable_comp_smokAvgIterate {N : ℕ} {κ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam : ℝ) (η ε : Fin N → ℝ)
    (it₀ : SMOKIterate X W H r) {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {F : ProductRKHS H r → β} (hF : Continuous F) :
    Measurable (fun S : Fin N → FullData X W ↦ F (smokAvgIterate H L lam η ε it₀ S)) :=
  withBorelRKHS H r hA1 fun hk ↦ by
    simp_rw [smokAvgIterate_def]
    exact (hF.comp (continuous_const_smul (1 / ∑ n : Fin N, η n))).measurable.comp
      (Finset.measurable_sum Finset.univ fun n _ ↦ (continuous_const_smul (η n)).measurable.comp
        (measurable_smokIterateSeq_borel H hk hL3 hmeas lam η ε it₀ n.castSucc).2)

/-- Measurability of any continuous observable $F(\mathbf{u}^{N^*}(\mathcal{S}))$ of `smokPopMin`.
-/
theorem measurable_comp_smokPopMin {M : ℕ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hL0 : Integrable (fun z ↦ L 0 z) μ) (lam : ℝ) (η ε : Fin (M + 1) → ℝ)
    (it₀ : SMOKIterate X W H r) {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {F : ProductRKHS H r → β} (hF : Continuous F) :
    Measurable (fun S : Fin (M + 1) → FullData X W ↦ F (smokPopMin H L μ lam η ε it₀ S)) :=
  withBorelRKHS H r hA1 fun hk ↦ by
    let uSeq : Fin (M + 1) → (Fin (M + 1) → FullData X W) → ProductRKHS H r := fun n S ↦
      smokIterate H L lam η ε it₀ S n.castSucc
    have hu : ∀ n, Measurable (uSeq n) := fun n ↦
      (measurable_smokIterateSeq_borel H hk hL3 hmeas lam η ε it₀ n.castSucc).2
    have hγ : ∀ n, Measurable (fun S ↦ regExpectedLoss H L μ lam (uSeq n S)) := fun n ↦
      (continuous_regExpectedLoss H hA1 hL2 hmeas hL0 lam).measurable.comp (hu n)
    simp_rw [smokPopMin_def]
    exact hF.measurable.comp (measurable_select_fin hu (measurable_argminFin hγ))

private lemma measurable_comp_empArgmin {M : ℕ} {κ C : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam : ℝ) (η ε : Fin (M + 1) → ℝ)
    (it₀ : SMOKIterate X W H r) (idx : Fin (M + 1) → Fin (M + 2)) {β : Type*}
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] {F : ProductRKHS H r → β}
    (hF : Continuous F) :
    Measurable (fun S : Fin (M + 1) → FullData X W ↦
      let uSeq : Fin (M + 1) → ProductRKHS H r := fun n ↦ smokIterate H L lam η ε it₀ S (idx n)
      F (uSeq (argminFin (fun n ↦ regEmpiricalLoss H L S lam (uSeq n))))) :=
  withBorelRKHS H r hA1 fun hk ↦ by
    let uSeq : Fin (M + 1) → (Fin (M + 1) → FullData X W) → ProductRKHS H r := fun n S ↦
      smokIterate H L lam η ε it₀ S (idx n)
    have hu : ∀ n, Measurable (uSeq n) := fun n ↦
      (measurable_smokIterateSeq_borel H hk hL3 hmeas lam η ε it₀ (idx n)).2
    have hγ : ∀ n, Measurable (fun S ↦ regEmpiricalLoss H L S lam (uSeq n S)) := fun n ↦
      measurable_regEmpiricalLoss_pair H hk hL2 hmeas lam (fun m ↦ measurable_pi_apply m) (hu n)
    exact hF.measurable.comp (measurable_select_fin hu (measurable_argminFin hγ))

/-- Measurability of any continuous observable $F(\mathbf{u}^*_{\mathcal{S}})$ of
`smokEmpiricalMin`. -/
theorem measurable_comp_smokEmpiricalMin {M : ℕ} {κ C : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam : ℝ) (η ε : Fin (M + 1) → ℝ)
    (it₀ : SMOKIterate X W H r) {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {F : ProductRKHS H r → β} (hF : Continuous F) :
    Measurable (fun S : Fin (M + 1) → FullData X W ↦ F (smokEmpiricalMin H L lam η ε it₀ S)) := by
  simp_rw [smokEmpiricalMin_def]
  exact measurable_comp_empArgmin H hA1 hL2 hL3 hmeas lam η ε it₀ Fin.succ hF

/-- Measurability of any continuous observable of `smokEmpiricalMinPre`. -/
theorem measurable_comp_smokEmpiricalMinPre {M : ℕ} {κ C : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam : ℝ) (η ε : Fin (M + 1) → ℝ)
    (it₀ : SMOKIterate X W H r) {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {F : ProductRKHS H r → β} (hF : Continuous F) :
    Measurable
      (fun S : Fin (M + 1) → FullData X W ↦ F (smokEmpiricalMinPre H L lam η ε it₀ S)) := by
  simp_rw [smokEmpiricalMinPre_def]
  exact measurable_comp_empArgmin H hA1 hL2 hL3 hmeas lam η ε it₀ Fin.castSucc hF

/-- Measurability of the single-sample stochastic regularized loss along SMOK. -/
theorem measurable_regStochasticLoss_smokIterate {N : ℕ} {κ C : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam : ℝ) (η ε : Fin N → ℝ)
    (it₀ : SMOKIterate X W H r) (n : Fin N) :
    Measurable (fun S : Fin N → FullData X W ↦
      regStochasticLoss H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)) :=
  withBorelRKHS H r hA1 fun hk ↦ by
    have hu := (measurable_smokIterateSeq_borel H hk hL3 hmeas lam η ε it₀ n.castSucc).2
    have hz : Measurable (fun S : Fin N → FullData X W ↦ S n) := measurable_pi_apply n
    simp_rw [regStochasticLoss_def]
    exact ((measurable_uncurry_loss_of_assumption2 hL2 hmeas).comp
      ((measurable_evalDecision_pair H hk hu hz).prodMk hz)).add
      (measurable_const.mul ((continuous_norm.pow 2).measurable.comp hu))

/-- Integrability of $E^\lambda_n(\mathbf{u}^n(\mathcal{S}))$ under $\mu^N$. -/
theorem integrable_regStochasticLoss_smokIterate {N : ℕ} {μ : Measure (FullData X W)}
    [IsProbabilityMeasure μ] {κ C lam : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hL2 : Assumption2 L C) (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hL0 : Integrable (fun z ↦ L 0 z) μ) (hlam : 0 < lam) {η ε : Fin N → ℝ}
    (hη0 : ∀ m, 0 ≤ η m) (hη1 : ∀ m, η m * lam ≤ 1) {it₀ : SMOKIterate X W H r}
    (hit₀ : ‖it₀.u‖ ≤ κ * C / lam) (n : Fin N) :
    Integrable (fun S : Fin N → FullData X W ↦
      regStochasticLoss H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc))
      (Measure.pi fun _ : Fin N ↦ μ) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, hk_bdd⟩
  let R := κ * C / lam
  have hL0_S := (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ)
    n).integrable_comp_of_integrable hL0
  have hdiff : Integrable (fun S : Fin N → FullData X W ↦
      regStochasticLoss H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc) - L 0 (S n))
      (Measure.pi fun _ : Fin N ↦ μ) := by
    have hm := (measurable_regStochasticLoss_smokIterate H hA1 hL2 hL3 hmeas lam η ε
      it₀ n).sub ((hmeas 0).comp (measurable_pi_apply n))
    refine Integrable.of_bound hm.aestronglyMeasurable (κ * C * R + (lam / 2) * R ^ 2)
      (ae_of_all _ fun S ↦ ?_)
    have huR := lemma2b_iterate_norm_le (ε := ε) H hκ (fun t m ↦ hk_bdd t (S m)) hL2 hlam hη0 hη1
      hit₀ n.castSucc
    rw [Real.norm_eq_abs, regStochasticLoss_def, add_sub_right_comm]
    have h1 := abs_loss_evalDecision_sub_zero_le H hκ hL2 hk_bdd huR (S n)
    have h2 : |(lam / 2) * ‖smokIterate H L lam η ε it₀ S n.castSucc‖ ^ 2| ≤ (lam / 2) * R ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) huR 2) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  exact (hdiff.add hL0_S).congr (ae_of_all _ fun S ↦ sub_add_cancel _ _)

omit [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
  [OpensMeasurableSpace (FullData X W)] in
private lemma integral_causal_update_eq {N : ℕ} {μ : Measure (FullData X W)}
    [IsProbabilityMeasure μ] (n : Fin N) {G : (Fin N → FullData X W) → ℝ}
    (hG : Integrable G (Measure.pi fun _ : Fin N ↦ μ)) :
    (∫ S, G S ∂(Measure.pi fun _ : Fin N ↦ μ)) =
      ∫ S, (∫ z, G (Function.update S n z) ∂μ) ∂(Measure.pi fun _ : Fin N ↦ μ) := by
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin N ↦ μ) n
  have hmap : (∫ S, G S ∂(Measure.pi fun _ : Fin N ↦ μ)) =
      ∫ q, (G ∘ fun p : (Fin N → FullData X W) × FullData X W ↦ Function.update p.1 n p.2) q
        ∂((Measure.pi fun _ : Fin N ↦ μ).prod μ) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hG.aestronglyMeasurable)
  exact hmap.trans (integral_prod _ (hmp.integrable_comp_of_integrable hG))

/-- **Causal Fubini Identity for SMOK Stochastic Loss (Lemma 6 expectation step, line 993)**. -/
theorem integral_regStochasticLoss_sub_smokIterate_eq {N : ℕ} {μ : Measure (FullData X W)}
    [IsProbabilityMeasure μ] {κ C lam : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hL2 : Assumption2 L C) (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hL0 : Integrable (fun z ↦ L 0 z) μ) (hlam : 0 < lam) {η ε : Fin N → ℝ}
    (hη0 : ∀ m, 0 ≤ η m) (hη1 : ∀ m, η m * lam ≤ 1) {it₀ : SMOKIterate X W H r}
    (hit₀ : ‖it₀.u‖ ≤ κ * C / lam) (n : Fin N) (u : ProductRKHS H r) :
    (∫ S, (regStochasticLoss H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc) -
          regStochasticLoss H L (S n) lam u) ∂(Measure.pi fun _ : Fin N ↦ μ)) =
      ∫ S, (regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S n.castSucc) -
          regExpectedLoss H L μ lam u) ∂(Measure.pi fun _ : Fin N ↦ μ) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  have hz_stoc : ∀ w : ProductRKHS H r, Integrable (fun z ↦ regStochasticLoss H L z lam w) μ :=
    fun w ↦ by
      simp_rw [regStochasticLoss_def]
      exact (integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 w).add
        (integrable_const _)
  have hint_stoc_u : Integrable (fun S : Fin N → FullData X W ↦
      regStochasticLoss H L (S n) lam u) (Measure.pi fun _ : Fin N ↦ μ) :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) n).integrable_comp_of_integrable
      (hz_stoc u)
  have hint_G : Integrable (fun S : Fin N → FullData X W ↦
      regStochasticLoss H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc) -
        regStochasticLoss H L (S n) lam u) (Measure.pi fun _ : Fin N ↦ μ) :=
    (integrable_regStochasticLoss_smokIterate (ε := ε) H hA1 hL2 hL3 hmeas hL0 hlam hη0
      hη1 hit₀ n).sub hint_stoc_u
  rw [integral_causal_update_eq n hint_G]
  refine integral_congr_ae (ae_of_all _ fun S ↦ ?_)
  have hcongr : ∀ z : FullData X W,
      smokIterate H L lam η ε it₀ (Function.update S n z) n.castSucc =
        smokIterate H L lam η ε it₀ S n.castSucc := fun z ↦
    smokIterate_congr_lt H L lam η ε it₀ n.castSucc fun j hj ↦
      Function.update_of_ne (Fin.ne_of_lt hj) z S
  simp_rw [hcongr, Function.update_self]
  let u_n := smokIterate H L lam η ε it₀ S n.castSucc
  rw [integral_sub (hz_stoc u_n) (hz_stoc u),
    integral_regStochasticLoss_eq H L μ lam
      (integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 u_n),
    integral_regStochasticLoss_eq H L μ lam
      (integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 u)]

/-- Measurability of squared norm of stochastic gradient along SMOK. -/
theorem measurable_norm_regStochasticGrad_sq_smokIterate {N : ℕ} {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam : ℝ) (η ε : Fin N → ℝ)
    (it₀ : SMOKIterate X W H r) (n : Fin N) :
    Measurable (fun S : Fin N → FullData X W ↦
      ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2) :=
  withBorelRKHS H r hA1 fun hk ↦ by
    have hu := (measurable_smokIterateSeq_borel H hk hL3 hmeas lam η ε it₀ n.castSucc).2
    simp_rw [regStochasticGrad_def]
    exact ((continuous_norm.pow 2).comp continuous_add).measurable.comp
      ((measurable_lossFuncGrad H hk hL3 hmeas hu (measurable_pi_apply n)).prodMk
        ((continuous_const_smul lam).measurable.comp hu))

/-- Integrability of $\|\nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u}^n(S))\|_{\mathcal{H}}^2$ under
$\mu^N$. -/
theorem integrable_norm_regStochasticGrad_sq_smokIterate {N : ℕ} {μ : Measure (FullData X W)}
    [IsProbabilityMeasure μ] {κ C lam : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hL2 : Assumption2 L C) (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hlam : 0 < lam) {η ε : Fin N → ℝ} (hη0 : ∀ m, 0 ≤ η m) (hη1 : ∀ m, η m * lam ≤ 1)
    {it₀ : SMOKIterate X W H r} (hit₀ : ‖it₀.u‖ ≤ κ * C / lam) (n : Fin N) :
    Integrable (fun S : Fin N → FullData X W ↦
      ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, hk_bdd⟩
  refine Integrable.of_bound
    (measurable_norm_regStochasticGrad_sq_smokIterate H hA1 hL3 hmeas lam η ε
      it₀ n).aestronglyMeasurable (4 * κ ^ 2 * C ^ 2) (ae_of_all _ fun S ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_regStochasticGrad_sq_le H hκ (fun t ↦ hk_bdd t (S n)) hL2 hlam
    (lemma2b_iterate_norm_le H hκ (fun t m ↦ hk_bdd t (S m)) hL2 hlam hη0 hη1 hit₀ n.castSucc)

/-- **Expected Squared Stochastic Gradient Bound along SMOK (Lemma 3 + Lemma 6, line 996)**:
$\mathbb{E}_{\mathcal{S} \sim \mu^N}[\|\nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u}^n)\|^2]
\le 4 \kappa^2 C^2$. -/
theorem integral_norm_regStochasticGrad_sq_smokIterate_le {N : ℕ} {μ : Measure (FullData X W)}
    [IsProbabilityMeasure μ] {κ C lam : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hL2 : Assumption2 L C) (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hlam : 0 < lam) {η ε : Fin N → ℝ} (hη0 : ∀ m, 0 ≤ η m) (hη1 : ∀ m, η m * lam ≤ 1)
    {it₀ : SMOKIterate X W H r} (hit₀ : ‖it₀.u‖ ≤ κ * C / lam) (n : Fin N) :
    (∫ S, ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2
        ∂(Measure.pi fun _ : Fin N ↦ μ)) ≤ 4 * κ ^ 2 * C ^ 2 := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, hk_bdd⟩
  have hint := integrable_norm_regStochasticGrad_sq_smokIterate (μ := μ) (ε := ε) H hA1 hL2
    hL3 hmeas hlam hη0 hη1 hit₀ n
  exact (integral_mono hint (integrable_const _) fun S ↦
    norm_regStochasticGrad_sq_le H hκ (fun t ↦ hk_bdd t (S n)) hL2 hlam
      (lemma2b_iterate_norm_le H hκ (fun t m ↦ hk_bdd t (S m)) hL2 hlam hη0 hη1 hit₀
        n.castSucc)).trans_eq (by simp [Measure.real_def])

end PublicTrajectoryAPI

end SMOKMeasurabilityAndMarkov

/-! ### 3. RKHS-Ball Rademacher Generalization Bound (Maurer Vector Contraction) -/

section KhintchineAndContraction

private abbrev StageCoord (T : ℕ) (r : Fin T → ℕ) : Type := Σ t : Fin T, Fin (r t)

private lemma expect_fin_succ_units {k : ℕ} (F : (Fin (k + 1) → ℤˣ) → ℝ) :
    (𝔼 σ : Fin (k + 1) → ℤˣ, F σ) =
      (2 : ℝ)⁻¹ * ((𝔼 δ : Fin k → ℤˣ, F (Fin.cons (α := fun _ ↦ ℤˣ) 1 δ)) +
        (𝔼 δ : Fin k → ℤˣ, F (Fin.cons (α := fun _ ↦ ℤˣ) (-1) δ))) := by
  let e : ℤˣ × (Fin k → ℤˣ) ≃ (Fin (k + 1) → ℤˣ) := Fin.consEquiv (fun _ ↦ ℤˣ)
  rw [← Fintype.expect_equiv e (fun p ↦ F (e p)) F (fun _ ↦ rfl), ← Finset.univ_product_univ,
    Finset.expect_product, Finset.expect_eq_sum_div_card (s := (Finset.univ : Finset ℤˣ)),
    show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide),
    show ({1, -1} : Finset ℤˣ).card = 2 by decide]
  push_cast; simp only [e, Fin.consEquiv_apply]; ring

private lemma expect_rademacher_sq_and_pow_four_le :
    ∀ (m : ℕ) (y : Fin m → ℝ),
      (𝔼 σ : Fin m → ℤˣ, (∑ j : Fin m, ((σ j : ℤ) : ℝ) * y j) ^ 2) = ∑ j : Fin m, (y j) ^ 2 ∧
      (𝔼 σ : Fin m → ℤˣ, (∑ j : Fin m, ((σ j : ℤ) : ℝ) * y j) ^ 4) ≤
        3 * (∑ j : Fin m, (y j) ^ 2) ^ 2
  | 0, _ => by simp
  | k + 1, y => by
      obtain ⟨hsq, hpow4⟩ := expect_rademacher_sq_and_pow_four_le k (fun j ↦ y j.succ)
      let X : (Fin k → ℤˣ) → ℝ := fun δ ↦ ∑ j : Fin k, ((δ j : ℤ) : ℝ) * y j.succ
      have hsum_cons : ∀ (s : ℤˣ) (δ : Fin k → ℤˣ),
          (∑ j : Fin (k + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) s δ j : ℤ) : ℝ) * y j) =
            ((s : ℤ) : ℝ) * y 0 + X δ := fun s δ ↦ by rw [Fin.sum_univ_succ]; simp [X]
      constructor
      · rw [expect_fin_succ_units]
        simp_rw [hsum_cons, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul,
          neg_one_mul]
        rw [← Finset.expect_add_distrib, Finset.mul_expect,
          show (𝔼 δ : Fin k → ℤˣ, (2 : ℝ)⁻¹ * ((y 0 + X δ) ^ 2 + (-y 0 + X δ) ^ 2)) =
            𝔼 δ : Fin k → ℤˣ, ((y 0) ^ 2 + (X δ) ^ 2) from
            Finset.expect_congr rfl fun _ _ ↦ by ring,
          Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, hsq,
          Fin.sum_univ_succ]
      · rw [expect_fin_succ_units]
        simp_rw [hsum_cons, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul,
          neg_one_mul]
        rw [← Finset.expect_add_distrib, Finset.mul_expect,
          show (𝔼 δ : Fin k → ℤˣ, (2 : ℝ)⁻¹ * ((y 0 + X δ) ^ 4 + (-y 0 + X δ) ^ 4)) =
            𝔼 δ : Fin k → ℤˣ, ((X δ) ^ 4 + 6 * (y 0) ^ 2 * (X δ) ^ 2 + (y 0) ^ 4) from
            Finset.expect_congr rfl fun _ _ ↦ by ring,
          Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
          Finset.expect_const Finset.univ_nonempty, hsq, Fin.sum_univ_succ]
        nlinarith [hpow4, sq_nonneg ((y 0) ^ 2)]

private lemma norm_decisionVec_le_sqrt_three_mul_expect_abs {T : ℕ} {r : Fin T → ℕ}
    (v : DecisionVec T r) :
    ‖v‖ ≤ √3 * 𝔼 σ : StageCoord T r → ℤˣ,
      |∑ p : StageCoord T r, ((σ p : ℤ) : ℝ) * v p.1 p.2| := by
  let m := Fintype.card (StageCoord T r)
  let e : Fin m ≃ StageCoord T r := (Fintype.equivFin (StageCoord T r)).symm
  let y : Fin m → ℝ := fun j ↦ v (e j).1 (e j).2
  let Z : (StageCoord T r → ℤˣ) → ℝ := fun σ ↦ ∑ p : StageCoord T r, ((σ p : ℤ) : ℝ) * v p.1 p.2
  have hy_sq : ∑ j : Fin m, (y j) ^ 2 = ‖v‖ ^ 2 := by
    dsimp [y]; rw [e.sum_comp (fun p : StageCoord T r ↦ (v p.1 p.2) ^ 2), Fintype.sum_sigma,
      decisionVec_norm_sq]
  have hreindex : ∀ g : ℝ → ℝ, (𝔼 σ : StageCoord T r → ℤˣ, g (Z σ)) =
      𝔼 δ : Fin m → ℤˣ, g (∑ j : Fin m, ((δ j : ℤ) : ℝ) * y j) := fun g ↦
    Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun σ ↦ by
      congr 1; dsimp [Z, y]; rw [← e.sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  obtain ⟨hm2, hm4⟩ := expect_rademacher_sq_and_pow_four_le m y
  have hZ2 : (𝔼 σ : StageCoord T r → ℤˣ, (Z σ) ^ 2) = ‖v‖ ^ 2 := by
    rw [hreindex (fun x ↦ x ^ 2), hm2, hy_sq]
  have hZ4 : (𝔼 σ : StageCoord T r → ℤˣ, (Z σ) ^ 4) ≤ 3 * (‖v‖ ^ 2) ^ 2 := by
    rw [hreindex (fun x ↦ x ^ 4), ← hy_sq]; exact hm4
  rcases eq_or_lt_of_le (norm_nonneg v) with hB0 | hB_pos
  · rw [← hB0]; exact mul_nonneg (Real.sqrt_nonneg _) (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
  · let B := ‖v‖; let s : ℝ := 1 / (√3 * B)
    have hpt : ∀ σ : StageCoord T r → ℤˣ, 3 * s * (Z σ) ^ 2 - s ^ 3 * (Z σ) ^ 4 ≤ 2 * |Z σ| :=
      fun σ ↦ by
        have hpoly : 0 ≤ |Z σ| * (s * |Z σ| - 1) ^ 2 * (s * |Z σ| + 2) :=
          mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by dsimp [s]; positivity)
        have ha2 : |Z σ| ^ 2 = (Z σ) ^ 2 := sq_abs _
        have ha4 : |Z σ| ^ 4 = (Z σ) ^ 4 := by
          calc |Z σ| ^ 4 = (|Z σ| ^ 2) ^ 2 := by ring
            _ = (Z σ) ^ 4 := by rw [ha2]; ring
        have hexp : |Z σ| * (s * |Z σ| - 1) ^ 2 * (s * |Z σ| + 2) =
            s ^ 3 * |Z σ| ^ 4 - 3 * s * |Z σ| ^ 2 + 2 * |Z σ| := by ring
        rw [hexp, ha2, ha4] at hpoly; linarith
    have hexp_le := Finset.expect_le_expect (s := Finset.univ) fun σ _ ↦ hpt σ
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
      ← Finset.mul_expect, hZ2] at hexp_le
    have hlow : 3 * s * B ^ 2 - s ^ 3 * (3 * (B ^ 2) ^ 2) ≤ 2 * 𝔼 σ : StageCoord T r → ℤˣ, |Z σ| :=
      by nlinarith [mul_le_mul_of_nonneg_left hZ4 (show 0 ≤ s ^ 3 by dsimp [s]; positivity)]
    have hts : √3 * s * B = 1 := by
      dsimp [s, B]; field_simp [mul_ne_zero (by positivity : (√3 : ℝ) ≠ 0) hB_pos.ne']
    have hid : √3 * (3 * s * B ^ 2 - s ^ 3 * (3 * (B ^ 2) ^ 2)) = 2 * B := by
      calc √3 * (3 * s * B ^ 2 - s ^ 3 * (3 * (B ^ 2) ^ 2))
          = 3 * (√3 * s * B) * B - √3 ^ 2 * √3 * s ^ 3 * B ^ 4 := by
            rw [Real.sq_sqrt (by norm_num)]; ring
        _ = 3 * (√3 * s * B) * B - (√3 * s * B) ^ 3 * B := by ring
        _ = 2 * B := by rw [hts]; ring
    linarith [mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg 3)]

private lemma maurer_step_sup' {ι : Type*} {T : ℕ} {r : Fin T → ℕ} {F : Finset ι}
    (hF : F.Nonempty) (f : ι → ℝ) (a : ι → DecisionVec T r) (ψ : DecisionVec T r → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ v₁ v₂, |ψ v₁ - ψ v₂| ≤ C * ‖v₁ - v₂‖) :
    (2 : ℝ)⁻¹ * (F.sup' hF (fun u ↦ f u + ψ (a u)) + F.sup' hF (fun v ↦ f v - ψ (a v))) ≤
      𝔼 σ : StageCoord T r → ℤˣ,
        F.sup' hF (fun w ↦ f w + √3 * C * ∑ p : StageCoord T r, ((σ p : ℤ) : ℝ) * a w p.1 p.2) := by
  obtain ⟨u₁, hu₁, hsup₁⟩ := F.exists_mem_eq_sup' hF (fun u ↦ f u + ψ (a u))
  obtain ⟨u₂, hu₂, hsup₂⟩ := F.exists_mem_eq_sup' hF (fun v ↦ f v - ψ (a v))
  rw [hsup₁, hsup₂]
  let lin : (StageCoord T r → ℤˣ) → ι → ℝ := fun σ w ↦
    √3 * C * ∑ p : StageCoord T r, ((σ p : ℤ) : ℝ) * a w p.1 p.2
  have hdiff_le : ψ (a u₁) - ψ (a u₂) ≤ 𝔼 σ : StageCoord T r → ℤˣ, |lin σ u₁ - lin σ u₂| := by
    calc ψ (a u₁) - ψ (a u₂)
        ≤ C * ‖a u₁ - a u₂‖ := (le_abs_self _).trans (hψ (a u₁) (a u₂))
      _ ≤ C * (√3 * 𝔼 σ : StageCoord T r → ℤˣ,
            |∑ p : StageCoord T r, ((σ p : ℤ) : ℝ) * (a u₁ - a u₂) p.1 p.2|) :=
          mul_le_mul_of_nonneg_left (norm_decisionVec_le_sqrt_three_mul_expect_abs (a u₁ - a u₂)) hC
      _ = 𝔼 σ : StageCoord T r → ℤˣ, |lin σ u₁ - lin σ u₂| := by
          rw [← mul_assoc, mul_comm C √3, Finset.mul_expect]
          refine Finset.expect_congr rfl fun σ _ ↦ ?_
          rw [← abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC), ← abs_mul]
          congr 1; dsimp [lin]; rw [← mul_sub, ← Finset.sum_sub_distrib]
          exact congrArg (√3 * C * ·) (Finset.sum_congr rfl fun p _ ↦ by simp [mul_sub])
  have hpt_σ : ∀ σ : StageCoord T r → ℤˣ,
      (2 : ℝ)⁻¹ * (f u₁ + f u₂ + |lin σ u₁ - lin σ u₂|) ≤
        (2 : ℝ)⁻¹ * (F.sup' hF (fun w ↦ f w + lin σ w) +
          F.sup' hF (fun w ↦ f w + lin (-σ) w)) := fun σ ↦ by
    have hneg_lin : ∀ w, lin (-σ) w = -lin σ w := fun w ↦ by
      dsimp [lin]; simp [Finset.sum_neg_distrib, mul_neg]
    have h1 := Finset.le_sup' (fun w ↦ f w + lin σ w) hu₁
    have h2 : f u₂ - lin σ u₂ ≤ F.sup' hF (fun w ↦ f w + lin (-σ) w) := by
      simpa only [hneg_lin u₂, ← sub_eq_add_neg] using Finset.le_sup' (fun w ↦ f w + lin (-σ) w) hu₂
    have h3 := Finset.le_sup' (fun w ↦ f w + lin σ w) hu₂
    have h4 : f u₁ - lin σ u₁ ≤ F.sup' hF (fun w ↦ f w + lin (-σ) w) := by
      simpa only [hneg_lin u₁, ← sub_eq_add_neg] using Finset.le_sup' (fun w ↦ f w + lin (-σ) w) hu₁
    rcases le_total (lin σ u₂) (lin σ u₁) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
  have hexp_σ := Finset.expect_le_expect (s := Finset.univ) fun σ _ ↦ hpt_σ σ
  have hneg_sym : (𝔼 σ : StageCoord T r → ℤˣ, F.sup' hF (fun w ↦ f w + lin (-σ) w)) =
      𝔼 σ : StageCoord T r → ℤˣ, F.sup' hF (fun w ↦ f w + lin σ w) :=
    Fintype.expect_equiv (Equiv.neg (StageCoord T r → ℤˣ)) _ _ fun _ ↦ rfl
  rw [← Finset.mul_expect, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect, Finset.expect_add_distrib, hneg_sym] at hexp_σ
  linarith

private lemma maurer_vector_contraction_fin :
    ∀ (m : ℕ) {ι : Type*} {T : ℕ} {r : Fin T → ℕ} {F : Finset ι} (hF : F.Nonempty)
      (c : ι → ℝ) (a : Fin m → ι → DecisionVec T r) (φ : Fin m → DecisionVec T r → ℝ)
      {C : ℝ} (_hC : 0 ≤ C), (∀ j v₁ v₂, |φ j v₁ - φ j v₂| ≤ C * ‖v₁ - v₂‖) →
      (𝔼 ε : Fin m → ℤˣ, F.sup' hF fun u ↦ c u + ∑ j : Fin m, ((ε j : ℤ) : ℝ) * φ j (a j u)) ≤
        𝔼 τ : Fin m → StageCoord T r → ℤˣ, F.sup' hF fun u ↦
          c u + √3 * C * ∑ j : Fin m, ∑ p : StageCoord T r, ((τ j p : ℤ) : ℝ) * a j u p.1 p.2
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | k + 1, ι, T, r, F, hF, c, a, φ, C, hC, hφ => by
      rw [expect_fin_succ_units]
      let rem : (Fin k → ℤˣ) → ι → ℝ := fun δ u ↦
        ∑ j : Fin k, ((δ j : ℤ) : ℝ) * φ j.succ (a j.succ u)
      have hsplit : ∀ (s : ℤˣ) (δ : Fin k → ℤˣ),
          (F.sup' hF fun u ↦ c u + ∑ j : Fin (k + 1),
              ((Fin.cons (α := fun _ ↦ ℤˣ) s δ j : ℤ) : ℝ) * φ j (a j u)) =
            F.sup' hF fun u ↦ (c u + rem δ u) + ((s : ℤ) : ℝ) * φ 0 (a 0 u) := fun s δ ↦
        Finset.sup'_congr hF rfl fun u _ ↦ by rw [Fin.sum_univ_succ]; simp [rem]; ring
      simp_rw [hsplit, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul,
        neg_one_mul, ← sub_eq_add_neg]
      have hpair : (2 : ℝ)⁻¹ *
            ((𝔼 δ : Fin k → ℤˣ, F.sup' hF fun u ↦ (c u + rem δ u) + φ 0 (a 0 u)) +
              𝔼 δ : Fin k → ℤˣ, F.sup' hF fun u ↦ (c u + rem δ u) - φ 0 (a 0 u)) ≤
          𝔼 δ : Fin k → ℤˣ, 𝔼 σ : StageCoord T r → ℤˣ,
            F.sup' hF fun w ↦ (c w + rem δ w) +
              √3 * C * ∑ p : StageCoord T r, ((σ p : ℤ) : ℝ) * a 0 w p.1 p.2 := by
        rw [← Finset.expect_add_distrib, Finset.mul_expect]
        exact Finset.expect_le_expect fun δ _ ↦
          maurer_step_sup' hF (fun u ↦ c u + rem δ u) (a 0) (φ 0) hC (hφ 0)
      rw [Finset.expect_comm] at hpair
      have hih : (𝔼 σ : StageCoord T r → ℤˣ, 𝔼 δ : Fin k → ℤˣ,
            F.sup' hF fun w ↦ (c w + rem δ w) +
              √3 * C * ∑ p : StageCoord T r, ((σ p : ℤ) : ℝ) * a 0 w p.1 p.2) ≤
          𝔼 σ : StageCoord T r → ℤˣ, 𝔼 τ' : Fin k → StageCoord T r → ℤˣ,
            F.sup' hF fun w ↦
              (c w + √3 * C * ∑ p : StageCoord T r, ((σ p : ℤ) : ℝ) * a 0 w p.1 p.2) +
                √3 * C * ∑ j : Fin k, ∑ p : StageCoord T r,
                  ((τ' j p : ℤ) : ℝ) * a j.succ w p.1 p.2 :=
        Finset.expect_le_expect fun σ _ ↦ by
          rw [show (𝔼 δ : Fin k → ℤˣ, F.sup' hF fun w ↦ (c w + rem δ w) +
                √3 * C * ∑ p : StageCoord T r, ((σ p : ℤ) : ℝ) * a 0 w p.1 p.2) =
              𝔼 δ : Fin k → ℤˣ, F.sup' hF fun w ↦
                (c w + √3 * C * ∑ p : StageCoord T r, ((σ p : ℤ) : ℝ) * a 0 w p.1 p.2) + rem δ w
            from Finset.expect_congr rfl fun δ _ ↦ Finset.sup'_congr hF rfl fun w _ ↦ by ring]
          exact maurer_vector_contraction_fin k hF _ (fun j ↦ a j.succ) (fun j ↦ φ j.succ) hC
            (fun j ↦ hφ j.succ)
      let e : (StageCoord T r → ℤˣ) × (Fin k → StageCoord T r → ℤˣ) ≃
          (Fin (k + 1) → StageCoord T r → ℤˣ) := Fin.consEquiv (fun _ ↦ StageCoord T r → ℤˣ)
      refine (hpair.trans hih).trans_eq ?_
      rw [← Finset.expect_product', ← Fintype.expect_equiv e _ _ (fun _ ↦ rfl)]
      refine Finset.expect_congr rfl fun p _ ↦ Finset.sup'_congr hF rfl fun w _ ↦ ?_
      simp only [e, Fin.consEquiv_apply]; rw [Fin.sum_univ_succ]; simp; ring

end KhintchineAndContraction

section RKHSGeneralizationBound

/-- Explicit dimension-dependent Rademacher constant
$K_{\mathrm{rad}}(T, r) = 4 \sqrt{3} \sqrt{\sum_{t=1}^T r_t}$ governing the uniform RKHS-ball
generalization bound. -/
def rademacherConst (T : ℕ) (r : Fin T → ℕ) : ℝ := 4 * √3 * √(∑ t : Fin T, (r t : ℝ))

theorem rademacherConst_def (T : ℕ) (r : Fin T → ℕ) :
    rademacherConst T r = 4 * √3 * √(∑ t : Fin T, (r t : ℝ)) := by rw [rademacherConst]

theorem rademacherConst_nonneg (T : ℕ) (r : Fin T → ℕ) : 0 ≤ rademacherConst T r := by
  rw [rademacherConst_def]; positivity

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- Centered loss function class
$\mathcal{G}_R = \{ \mathbf{z} \mapsto L(\mathbf{u}(\mathbf{z}), \mathbf{z}) - L(0, \mathbf{z})
\mid \|\mathbf{u}\|_{\mathcal{H}} \le R \}$ over the closed RKHS ball of radius $R$. -/
def rkhsBallCenteredClass (L : DecisionVec T r → FullData X W → ℝ) (R : ℝ) :
    Set (FullData X W → ℝ) :=
  (fun (u : ProductRKHS H r) (z : FullData X W) ↦ L (evalDecision H u z) z - L 0 z) ''
    Metric.closedBall (0 : ProductRKHS H r) R

omit [∀ t, CompleteSpace (H t)] in
theorem rkhsBallCenteredClass_def (L : DecisionVec T r → FullData X W → ℝ) (R : ℝ) :
    rkhsBallCenteredClass H L R =
      (fun (u : ProductRKHS H r) (z : FullData X W) ↦ L (evalDecision H u z) z - L 0 z) ''
        Metric.closedBall (0 : ProductRKHS H r) R := by rw [rkhsBallCenteredClass]

private lemma expect_le_of_expect_sq_le {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) {B : ℝ} (hB : 0 ≤ B) (hsq : (𝔼 i : ι, (g i) ^ 2) ≤ B ^ 2) :
    (𝔼 i : ι, g i) ≤ B := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have h0 : ∀ i : ι, g i = 0 := fun i ↦ by
      by_contra hne
      have hpos : 0 < (g i) ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (hg i) (Ne.symm hne))
      have hexp_pos : 0 < 𝔼 j : ι, (g j) ^ 2 := by
        rw [Finset.expect_eq_sum_div_card]
        exact div_pos (Finset.sum_pos' (fun j _ ↦ sq_nonneg (g j)) ⟨i, Finset.mem_univ i, hpos⟩)
          (Nat.cast_pos.mpr Fintype.card_pos)
      linarith
    simp [h0]
  · have hexp := Finset.expect_le_expect (s := Finset.univ) fun i _ ↦
      (show 2 * B * g i ≤ (g i) ^ 2 + B ^ 2 by nlinarith [sq_nonneg (g i - B)])
    rw [← Finset.mul_expect, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty] at hexp
    nlinarith

private lemma empiricalRademacher_finset_rkhsBall_le {M : ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {κ C R : ℝ} (hκ : 0 ≤ κ) (hL2 : Assumption2 L C)
    (hR : 0 ≤ R) (S : Fin (M + 1) → FullData X W)
    (hk : ∀ t n, stageKernel H t (prefixDataProj t (S n)) (prefixDataProj t (S n)) ≤ κ ^ 2)
    {F : Finset (ProductRKHS H r)} (hF : F.Nonempty) (hF_norm : ∀ u ∈ F, ‖u‖ ≤ R) :
    empiricalRademacherComplexity
      ((fun (u : ProductRKHS H r) (z : FullData X W) ↦ L (evalDecision H u z) z - L 0 z) ''
        (F : Set (ProductRKHS H r))) S ≤
      √3 * √(∑ t : Fin T, (r t : ℝ)) * κ * C * R / √(M + 1 : ℝ) := by
  let Φ : ProductRKHS H r → FullData X W → ℝ := fun u z ↦ L (evalDecision H u z) z - L 0 z
  have hC : 0 ≤ C := ((assumption2_iff L C).mp hL2).1
  have hlip : ∀ n v₁ v₂, |(L v₁ (S n) - L 0 (S n)) - (L v₂ (S n) - L 0 (S n))| ≤ C * ‖v₁ - v₂‖ :=
    fun n v₁ v₂ ↦ by
      simpa only [sub_sub_sub_cancel_right] using ((assumption2_iff L C).mp hL2).2 (S n) v₁ v₂
  rw [empiricalRademacherComplexity_def, Fintype.card_fin]
  have hsup_eq : ∀ ε : Fin (M + 1) → ℤˣ,
      sSup ((fun f : FullData X W → ℝ ↦
          ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (M + 1), ((ε i : ℤ) : ℝ) * f (S i)) ''
            (Φ '' (F : Set (ProductRKHS H r)))) =
        ((M + 1 : ℕ) : ℝ)⁻¹ * F.sup' hF (fun u ↦
          0 + ∑ i : Fin (M + 1), ((ε i : ℤ) : ℝ) * Φ u (S i)) := fun ε ↦ by
    rw [Set.image_image, ← Finset.sup'_eq_csSup_image, Finset.mul₀_sup' (by positivity)]
    exact Finset.sup'_congr hF rfl fun u _ ↦ by simp [Φ]
  have hexp_eq : (let _ := Classical.decEq (Fin (M + 1))
      𝔼 ε : Fin (M + 1) → ℤˣ, sSup ((fun f : FullData X W → ℝ ↦
        ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (M + 1), ((ε i : ℤ) : ℝ) * f (S i)) ''
          (Φ '' (F : Set (ProductRKHS H r))))) =
      ((M + 1 : ℕ) : ℝ)⁻¹ * 𝔼 ε : Fin (M + 1) → ℤˣ, F.sup' hF (fun u ↦
        0 + ∑ i : Fin (M + 1), ((ε i : ℤ) : ℝ) * Φ u (S i)) := by
    let _ := Classical.decEq (Fin (M + 1))
    refine (Finset.expect_congr rfl fun ε _ ↦ hsup_eq ε).trans ?_; rw [← Finset.mul_expect]; congr!
  rw [hexp_eq]
  have hmc := maurer_vector_contraction_fin (M + 1) hF (fun _ ↦ (0 : ℝ))
    (fun n u ↦ evalDecision H u (S n)) (fun n v ↦ L v (S n) - L 0 (S n)) hC hlip
  let Idx := Fin (M + 1) × StageCoord T r
  let y : Idx → ProductRKHS H r := fun q ↦
    productAtom H r q.2.1 q.2.2 (prefixDataProj q.2.1 (S q.1))
  have hlin_bound : (𝔼 τ : Fin (M + 1) → StageCoord T r → ℤˣ, F.sup' hF fun u ↦
        0 + √3 * C * ∑ j : Fin (M + 1), ∑ p : StageCoord T r,
          ((τ j p : ℤ) : ℝ) * evalDecision H u (S j) p.1 p.2) ≤
      √3 * C * R * (√(M + 1 : ℝ) * √(∑ t : Fin T, (r t : ℝ)) * κ) := by
    let e : (Idx → ℤˣ) ≃ (Fin (M + 1) → StageCoord T r → ℤˣ) := Equiv.curry _ _ _
    rw [← Fintype.expect_equiv e _ _ (fun _ ↦ rfl)]
    have hpt_ω : ∀ ω : Idx → ℤˣ,
        (F.sup' hF fun u ↦ 0 + √3 * C * ∑ j : Fin (M + 1), ∑ p : StageCoord T r,
            ((e ω j p : ℤ) : ℝ) * evalDecision H u (S j) p.1 p.2) ≤
          √3 * C * R * ‖∑ q : Idx, ω q • y q‖ := fun ω ↦
      Finset.sup'_le hF _ fun u hu ↦ by
        have hinner : (∑ j : Fin (M + 1), ∑ p : StageCoord T r,
              ((e ω j p : ℤ) : ℝ) * evalDecision H u (S j) p.1 p.2) =
            ⟪∑ q : Idx, ω q • y q, u⟫_ℝ := by
          rw [sum_inner, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          have hsmul : ω (j, p) • y (j, p) = ((ω (j, p) : ℤ) : ℝ) • y (j, p) := by
            rcases Int.units_eq_one_or (ω (j, p)) with h1 | h1 <;> simp [h1]
          rw [hsmul, inner_smul_left, conj_trivial]
          change ((ω (j, p) : ℤ) : ℝ) * evalDecision H u (S j) p.1 p.2 =
            ((ω (j, p) : ℤ) : ℝ) * ⟪productAtom H r p.1 p.2 (prefixDataProj p.1 (S j)), u⟫_ℝ
          rw [inner_productAtom_left, evalDecision_apply, evalStage_apply]
        rw [zero_add, hinner]
        have hcs : ⟪∑ q : Idx, ω q • y q, u⟫_ℝ ≤ ‖∑ q : Idx, ω q • y q‖ * R :=
          (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hF_norm u hu) (norm_nonneg _)))
        linarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ √3 * C by positivity)]
    have hexp_ω : (𝔼 ω : Idx → ℤˣ, F.sup' hF fun u ↦ 0 + √3 * C * ∑ j : Fin (M + 1),
          ∑ p : StageCoord T r, ((e ω j p : ℤ) : ℝ) * evalDecision H u (S j) p.1 p.2) ≤
        (√3 * C * R) * 𝔼 ω : Idx → ℤˣ, ‖∑ q : Idx, ω q • y q‖ :=
      (Finset.expect_le_expect (s := Finset.univ) fun ω _ ↦ hpt_ω ω).trans_eq
        (by rw [← Finset.mul_expect])
    let B : ℝ := √(M + 1 : ℝ) * √(∑ t : Fin T, (r t : ℝ)) * κ
    have hsq_ω : (𝔼 ω : Idx → ℤˣ, ‖∑ q : Idx, ω q • y q‖ ^ 2) ≤ B ^ 2 := by
      rw [TauCeti.expect_norm_sum_units_smul_sq (𝕜 := ℝ), Fintype.sum_prod_type]
      calc ∑ n : Fin (M + 1), ∑ p : StageCoord T r, ‖y (n, p)‖ ^ 2
          ≤ ∑ _n : Fin (M + 1), ∑ _p : StageCoord T r, κ ^ 2 :=
            Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun p _ ↦ by
              dsimp [y]; rw [norm_productAtom_sq]; exact hk p.1 n
        _ = ((M + 1 : ℕ) : ℝ) * (∑ t : Fin T, (r t : ℝ)) * κ ^ 2 := by
            simp [Finset.sum_mul, mul_assoc]
        _ = B ^ 2 := by
            dsimp [B]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]; push_cast; ring
    exact hexp_ω.trans (mul_le_mul_of_nonneg_left
      (expect_le_of_expect_sq_le (fun _ ↦ norm_nonneg _) (by positivity) hsq_ω) (by positivity))
  have hM_pos : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hrt_pos : 0 < √(M + 1 : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqM : √(M + 1 : ℝ) * √(M + 1 : ℝ) = ((M + 1 : ℕ) : ℝ) := by
    push_cast; exact Real.mul_self_sqrt hM_pos.le
  calc ((M + 1 : ℕ) : ℝ)⁻¹ * (𝔼 ε : Fin (M + 1) → ℤˣ, F.sup' hF fun u ↦
        0 + ∑ i : Fin (M + 1), ((ε i : ℤ) : ℝ) * Φ u (S i))
      ≤ ((M + 1 : ℕ) : ℝ)⁻¹ * (√3 * C * R * (√(M + 1 : ℝ) * √(∑ t : Fin T, (r t : ℝ)) * κ)) :=
        mul_le_mul_of_nonneg_left (hmc.trans hlin_bound) (by positivity)
    _ = √3 * √(∑ t : Fin T, (r t : ℝ)) * κ * C * R / √(M + 1 : ℝ) := by
        rw [← hsqM]; field_simp [hrt_pos.ne']

variable [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)]
  [∀ t, CompactSpace (W t)] [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]

private lemma exists_countable_dense_rkhsBall {L : DecisionVec T r → FullData X W → ℝ} {κ C R : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hR : 0 ≤ R) :
    ∃ u_seq : ℕ → ProductRKHS H r, (∀ k, ‖u_seq k‖ ≤ R) ∧
      let 𝒢₀ := Set.range (fun k : ℕ ↦ fun z ↦ L (evalDecision H (u_seq k) z) z - L 0 z)
      𝒢₀ ⊆ rkhsBallCenteredClass H L R ∧ 𝒢₀.Countable ∧
      (∀ g ∈ rkhsBallCenteredClass H L R, Measurable g) ∧
      (∀ g ∈ rkhsBallCenteredClass H L R, ∀ z, |g z| ≤ κ * C * R) ∧
      (∀ g ∈ rkhsBallCenteredClass H L R, ∃ f_seq : ℕ → FullData X W → ℝ,
        (∀ k, f_seq k ∈ 𝒢₀) ∧ ∀ z, Tendsto (fun k ↦ f_seq k z) atTop (𝓝 (g z))) := by
  have _ : SecondCountableTopology (ProductRKHS H r) :=
    secondCountableTopology_productRKHS_of_assumption1 H hA1
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  rcases (assumption2_iff L C).mp hL2 with ⟨hC, hlip⟩
  let B_set := Metric.closedBall (0 : ProductRKHS H r) R
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense B_set
  have : Nonempty B_set := ⟨⟨0, Metric.mem_closedBall_self hR⟩⟩
  obtain ⟨d_seq, rfl⟩ := hD_cnt.exists_eq_range hD_dense.nonempty
  let u_seq : ℕ → ProductRKHS H r := fun k ↦ (d_seq k).1
  have hu_norm : ∀ k, ‖u_seq k‖ ≤ R := fun k ↦ by
    simpa only [B_set, Metric.mem_closedBall, dist_zero_right] using (d_seq k).2
  let Φ : ProductRKHS H r → FullData X W → ℝ := fun u z ↦ L (evalDecision H u z) z - L 0 z
  have hΦ_cont : ∀ z : FullData X W, Continuous (fun u ↦ Φ u z) := fun z ↦ by
    have hL_cont : Continuous (fun v : DecisionVec T r ↦ L v z) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun v₁ v₂ ↦ by
        rw [Real.dist_eq, Real.coe_toNNReal C hC, dist_eq_norm]; exact hlip z v₁ v₂).continuous
    rw [show (fun u ↦ Φ u z) = fun u ↦ L (evalDecisionCLM H z u) z - L 0 z from
      funext fun u ↦ by dsimp only [Φ]; rw [evalDecisionCLM_apply]]
    exact continuous_sub.comp
      ((hL_cont.comp (evalDecisionCLM H z).continuous).prodMk continuous_const)
  refine ⟨u_seq, hu_norm, ?_, Set.countable_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨u_seq k, by simp only [Metric.mem_closedBall, dist_zero_right, hu_norm k], rfl⟩
  · rintro _ ⟨u, _, rfl⟩
    exact ((measurable_uncurry_loss_of_assumption2 hL2 hmeas).comp
      ((continuous_evalDecision_of_continuous_stageKernel H hk_cont u).measurable.prodMk
        measurable_id)).sub (hmeas 0)
  · rintro _ ⟨u, hu, rfl⟩ z
    exact abs_loss_evalDecision_sub_zero_le H hκ hL2 hk_bdd
      (by simpa only [B_set, Metric.mem_closedBall, dist_zero_right] using hu) z
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨u, hu⟩)
    choose idx hidx using hw_mem
    refine ⟨fun k ↦ Φ (u_seq (idx k)), fun k ↦ ⟨idx k, rfl⟩, fun z ↦ ?_⟩
    have hulim : Tendsto (fun k ↦ u_seq (idx k)) atTop (𝓝 u) := by
      rw [show (fun k ↦ u_seq (idx k)) = fun k ↦ (w k).1 from
        funext fun k ↦ congrArg Subtype.val (hidx k)]
      exact continuous_subtype_val.continuousAt.tendsto.comp hw_lim
    exact (hΦ_cont z).continuousAt.tendsto.comp hulim

/-- Integrability of the uniform RKHS-ball empirical supremum discrepancy under $\mu^{M+1}$. -/
theorem integrable_rkhsBall_empiricalSupDiscrepancy {M : ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C R : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hR : 0 ≤ R) :
    Integrable (empiricalSupDiscrepancy μ (rkhsBallCenteredClass H L R))
      (Measure.pi fun _ : Fin (M + 1) ↦ μ) := by
  obtain ⟨u_seq, _, hsub, hcnt, hm, hbdd, hdense⟩ :=
    exists_countable_dense_rkhsBall H hA1 hL2 hmeas hR
  have hB : 0 ≤ κ * C * R := mul_nonneg
    (mul_nonneg ((assumption1_iff (X := X) (W := W) H κ).mp hA1).1 ((assumption2_iff L C).mp hL2).1)
    hR
  rw [show empiricalSupDiscrepancy μ (rkhsBallCenteredClass H L R) =
      empiricalSupDiscrepancy (κ := Fin (M + 1)) μ
        (Set.range fun k : ℕ ↦ fun z ↦ L (evalDecision H (u_seq k) z) z - L 0 z) from
    funext (empiricalSupDiscrepancy_eq_of_pointwiseDense μ hsub hm hbdd hdense)]
  exact integrable_empiricalSupDiscrepancy_of_bdd μ hcnt (fun f hf ↦ hm f (hsub hf)) hB
    (fun f hf ↦ hbdd f (hsub hf))

/-- **Uniform RKHS-Ball Rademacher Generalization Bound**: under `Assumption1 H κ` and
`Assumption2 L C`, for any radius $R \ge 0$ and sample size $M + 1 \ge 1$,
$\mathbb{E}_{\mathcal{S} \sim \mu^{M+1}}[\|\hat{P}_{\mathcal{S}} - \mu\|_{\mathcal{G}_R}] \le
K_{\mathrm{rad}}(T, r) \kappa C R / \sqrt{M + 1}$. -/
theorem integral_rkhsBall_empiricalSupDiscrepancy_le {M : ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C R : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hR : 0 ≤ R) :
    (∫ S : Fin (M + 1) → FullData X W,
        empiricalSupDiscrepancy μ (rkhsBallCenteredClass H L R) S
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      rademacherConst T r * κ * C * R / √(M + 1 : ℝ) := by
  obtain ⟨u_seq, hu_norm, hsub, hcnt, hm, hbdd, hdense⟩ :=
    exists_countable_dense_rkhsBall H hA1 hL2 hmeas hR
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, hk_bdd⟩
  have hB : 0 ≤ κ * C * R := mul_nonneg (mul_nonneg hκ ((assumption2_iff L C).mp hL2).1) hR
  let Φ : ProductRKHS H r → FullData X W → ℝ := fun u z ↦ L (evalDecision H u z) z - L 0 z
  let 𝒢₀ : Set (FullData X W → ℝ) := Set.range (fun k : ℕ ↦ Φ (u_seq k))
  have heq_disc : (∫ S, empiricalSupDiscrepancy μ (rkhsBallCenteredClass H L R) S
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) =
      ∫ S, empiricalSupDiscrepancy μ 𝒢₀ S ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ) :=
    congrArg (fun F ↦ ∫ S, F S ∂_)
      (funext (empiricalSupDiscrepancy_eq_of_pointwiseDense μ hsub hm hbdd hdense))
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin (M + 1)) μ hcnt
    (fun f hf ↦ hm f (hsub hf)) hB (fun f hf ↦ hbdd f (hsub hf))
  have heq_rad := (absPopulationRademacherComplexity_eq_of_pointwiseDense μ (Fin (M + 1))
    hsub hbdd hdense).symm
  have h0_mem : (0 : FullData X W → ℝ) ∈ rkhsBallCenteredClass H L R :=
    ⟨0, Metric.mem_closedBall_self hR, funext fun _ ↦ by simp⟩
  have hrad_pt : ∀ S : Fin (M + 1) → FullData X W, empiricalRademacherComplexity 𝒢₀ S ≤
      √3 * √(∑ t : Fin T, (r t : ℝ)) * κ * C * R / √(M + 1 : ℝ) := fun S ↦ by
    classical
    let radTerm : (Fin (M + 1) → ℤˣ) → (FullData X W → ℝ) → ℝ := fun ε f ↦
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (M + 1), ((ε i : ℤ) : ℝ) * f (S i)
    let F_m : ℕ → Finset (ProductRKHS H r) := fun m ↦ (Finset.range (m + 1)).image u_seq
    have hF_ne : ∀ m, (F_m m).Nonempty := fun _ ↦
      Finset.Nonempty.image Finset.nonempty_range_add_one u_seq
    have hstep_m : ∀ m : ℕ, empiricalRademacherComplexity (Φ '' (F_m m : Set _)) S ≤
        √3 * √(∑ t : Fin T, (r t : ℝ)) * κ * C * R / √(M + 1 : ℝ) := fun m ↦
      empiricalRademacher_finset_rkhsBall_le H hκ hL2 hR S (fun t n ↦ hk_bdd t (S n)) (hF_ne m)
        (fun _ hu ↦ by
          dsimp only [F_m] at hu; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; exact hu_norm k)
    have hrad_le_B : ∀ ε k, radTerm ε (Φ (u_seq k)) ≤ κ * C * R := fun ε k ↦ by
      dsimp [radTerm]; refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity)]
      calc ((M + 1 : ℕ) : ℝ)⁻¹ * |∑ i : Fin (M + 1), ((ε i : ℤ) : ℝ) * Φ (u_seq k) (S i)|
          ≤ ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ _i : Fin (M + 1), (κ * C * R) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ by
                rcases Int.units_eq_one_or (ε i) with h1 | h1 <;>
                  simp [h1, hbdd (Φ (u_seq k)) (hsub ⟨k, rfl⟩) (S i)])) (by positivity)
        _ = κ * C * R := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp
    have hsup_tend : ∀ ε : Fin (M + 1) → ℤˣ,
        Tendsto (fun m : ℕ ↦ sSup ((fun f ↦ radTerm ε f) '' (Φ '' (F_m m : Set _)))) atTop
          (𝓝 (sSup ((fun f ↦ radTerm ε f) '' 𝒢₀))) := fun ε ↦ by
      let g : ℕ → ℝ := fun k ↦ radTerm ε (Φ (u_seq k))
      have hbdd_k : BddAbove (Set.range g) := ⟨κ * C * R, by rintro _ ⟨k, rfl⟩; exact hrad_le_B ε k⟩
      have hbdd_m : BddAbove (Set.range fun m : ℕ ↦
          (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one g) :=
        ⟨κ * C * R, by rintro _ ⟨m, rfl⟩; exact Finset.sup'_le _ _ fun k _ ↦ hrad_le_B ε k⟩
      rw [show (fun m : ℕ ↦ sSup ((fun f ↦ radTerm ε f) '' (Φ '' (F_m m : Set _)))) =
          fun m ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one g from funext fun m ↦ by
        rw [Set.image_image, ← Finset.sup'_eq_csSup_image (F_m m) (hF_ne m), Finset.sup'_image]
        rfl]
      have hciSup_eq : (⨆ m : ℕ, (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one g) =
          sSup ((fun f ↦ radTerm ε f) '' 𝒢₀) := by
        have hrng : sSup ((fun f ↦ radTerm ε f) '' 𝒢₀) = ⨆ k : ℕ, g k := by
          dsimp [𝒢₀, g]; rw [← Set.range_comp, sSup_range]; rfl
        rw [hrng]
        exact le_antisymm (ciSup_le fun m ↦ Finset.sup'_le _ _ fun k _ ↦ le_ciSup hbdd_k k)
          (ciSup_le fun k ↦ le_ciSup_of_le hbdd_m k
            (Finset.le_sup' g (Finset.mem_range.mpr (Nat.lt_succ_self k))))
      rw [← hciSup_eq]
      exact tendsto_atTop_ciSup
        (fun _ _ hm12 ↦ Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hm12 1)) _)
        hbdd_m
    have htend : Tendsto (fun m : ℕ ↦ empiricalRademacherComplexity (Φ '' (F_m m : Set _)) S)
        atTop (𝓝 (empiricalRademacherComplexity 𝒢₀ S)) := by
      let _ := Classical.decEq (Fin (M + 1))
      simp_rw [empiricalRademacherComplexity_def, Fintype.card_fin, Finset.expect_eq_sum_div_card,
        div_eq_inv_mul]
      exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun ε _ ↦ hsup_tend ε)
    exact le_of_tendsto htend (Filter.Eventually.of_forall hstep_m)
  have habs_pt : ∀ S : Fin (M + 1) → FullData X W,
      absEmpiricalRademacherComplexity (rkhsBallCenteredClass H L R) S ≤
        2 * (√3 * √(∑ t : Fin T, (r t : ℝ)) * κ * C * R / √(M + 1 : ℝ)) := fun S ↦
    (absEmpiricalRademacherComplexity_le_two_mul_of_zero_mem h0_mem hbdd S).trans
      (by rw [empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense S]
          exact mul_le_mul_of_nonneg_left (hrad_pt S) zero_le_two)
  have hint_abs : Integrable (absEmpiricalRademacherComplexity (rkhsBallCenteredClass H L R))
      (Measure.pi fun _ : Fin (M + 1) ↦ μ) := by
    rw [show (absEmpiricalRademacherComplexity (κ := Fin (M + 1)) (rkhsBallCenteredClass H L R)) =
        absEmpiricalRademacherComplexity 𝒢₀ from
      funext (absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense)]
    exact integrable_absEmpiricalRademacherComplexity_of_bdd μ hcnt (fun f hf ↦ hm f (hsub hf)) hB
      (fun f hf ↦ hbdd f (hsub hf))
  have hpop_le : absPopulationRademacherComplexity (Fin (M + 1)) μ
        (rkhsBallCenteredClass H L R) ≤
      2 * (√3 * √(∑ t : Fin T, (r t : ℝ)) * κ * C * R / √(M + 1 : ℝ)) := by
    rw [absPopulationRademacherComplexity_def]
    exact (integral_mono hint_abs (integrable_const _) habs_pt).trans_eq
      (by simp [Measure.real_def])
  rw [heq_disc, rademacherConst_def]
  calc (∫ S, empiricalSupDiscrepancy μ 𝒢₀ S ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ))
      ≤ 2 * absPopulationRademacherComplexity (Fin (M + 1)) μ 𝒢₀ := hsym
    _ = 2 * absPopulationRademacherComplexity (Fin (M + 1)) μ (rkhsBallCenteredClass H L R) := by
        rw [heq_rad]
    _ ≤ 2 * (2 * (√3 * √(∑ t : Fin T, (r t : ℝ)) * κ * C * R / √(M + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpop_le zero_le_two
    _ = 4 * √3 * √(∑ t : Fin T, (r t : ℝ)) * κ * C * R / √(M + 1 : ℝ) := by ring

omit [CompactSpace X] [∀ t, CompactSpace (W t)] in
/-- Pointwise excess-risk comparison across the RKHS ball of radius $R$. -/
theorem regExpectedLoss_sub_le_regEmpiricalLoss_sub_add_two_mul_discrepancy {M : ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C R : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ) (lam : ℝ)
    (S : Fin (M + 1) → FullData X W) {u₁ u₂ : ProductRKHS H r} (hu₁ : ‖u₁‖ ≤ R) (hu₂ : ‖u₂‖ ≤ R) :
    regExpectedLoss H L μ lam u₁ - regExpectedLoss H L μ lam u₂ ≤
      (regEmpiricalLoss H L S lam u₁ - regEmpiricalLoss H L S lam u₂) +
        2 * empiricalSupDiscrepancy μ (rkhsBallCenteredClass H L R) S := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  let g_fn : ProductRKHS H r → FullData X W → ℝ := fun u z ↦ L (evalDecision H u z) z - L 0 z
  have hbdd_disc : BddAbove
      ((fun f ↦ |empiricalExpectation S f - ∫ z, f z ∂μ|) '' rkhsBallCenteredClass H L R) :=
    bddAbove_empiricalSupDiscrepancy_of_osc (ℱ := rkhsBallCenteredClass H L R) μ
      (fun f hf ↦ by
        rcases (rkhsBallCenteredClass_def H L R ▸ hf) with ⟨u, _, rfl⟩
        exact (integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 u).sub hL0)
      (B := 2 * (κ * C * R))
      (fun f hf a b ↦ by
        rcases (rkhsBallCenteredClass_def H L R ▸ hf) with ⟨u, hu, rfl⟩
        have huR : ‖u‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
        linarith [abs_sub (g_fn u a) (g_fn u b),
          abs_loss_evalDecision_sub_zero_le H hκ hL2 hk_bdd huR a,
          abs_loss_evalDecision_sub_zero_le H hκ hL2 hk_bdd huR b]) S
  have hdisc1 := abs_sub_le_empiricalSupDiscrepancy hbdd_disc
    (⟨u₁, by simpa only [Metric.mem_closedBall, dist_zero_right] using hu₁, rfl⟩ :
      g_fn u₁ ∈ rkhsBallCenteredClass H L R)
  have hdisc2 := abs_sub_le_empiricalSupDiscrepancy hbdd_disc
    (⟨u₂, by simpa only [Metric.mem_closedBall, dist_zero_right] using hu₂, rfl⟩ :
      g_fn u₂ ∈ rkhsBallCenteredClass H L R)
  have hint1 := integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 u₁
  have hint2 := integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 u₂
  have hpop_diff : expectedLoss H L μ u₁ - expectedLoss H L μ u₂ =
      (∫ z, g_fn u₁ z ∂μ) - (∫ z, g_fn u₂ z ∂μ) := by
    rw [expectedLoss_def, expectedLoss_def, integral_sub hint1 hL0, integral_sub hint2 hL0]; ring
  have hemp_diff :
      ((1 / ((M + 1 : ℕ) : ℝ)) * ∑ n : Fin (M + 1), L (evalDecision H u₁ (S n)) (S n)) -
        ((1 / ((M + 1 : ℕ) : ℝ)) * ∑ n : Fin (M + 1), L (evalDecision H u₂ (S n)) (S n)) =
      empiricalExpectation S (g_fn u₁) - empiricalExpectation S (g_fn u₂) := by
    rw [empiricalExpectation_def, empiricalExpectation_def, Fintype.card_fin]
    simp only [g_fn, Finset.sum_sub_distrib, one_div]; ring
  have hreg_cancel : (regExpectedLoss H L μ lam u₁ - regExpectedLoss H L μ lam u₂) -
        (regEmpiricalLoss H L S lam u₁ - regEmpiricalLoss H L S lam u₂) =
      ((∫ z, g_fn u₁ z ∂μ) - empiricalExpectation S (g_fn u₁)) +
        (empiricalExpectation S (g_fn u₂) - (∫ z, g_fn u₂ z ∂μ)) := by
    rw [regExpectedLoss_def, regExpectedLoss_def, regEmpiricalLoss_def, regEmpiricalLoss_def]
    linarith [hpop_diff, hemp_diff]
  rw [abs_sub_comm] at hdisc1
  linarith [(le_abs_self _).trans hdisc1, (le_abs_self _).trans hdisc2]

/-- Expected excess-risk transfer across the RKHS ball of radius $R$ with empirical shift at most
$B_{\mathrm{shift}}$. -/
theorem integral_regExpectedLoss_sub_le_of_emp_shift {M : ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C R : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (lam : ℝ) {u₁ u₂ : (Fin (M + 1) → FullData X W) → ProductRKHS H r}
    (hu₁_norm : ∀ S, ‖u₁ S‖ ≤ R) (hu₂_norm : ∀ S, ‖u₂ S‖ ≤ R)
    (hu₁_meas : Measurable (fun S ↦ regExpectedLoss H L μ lam (u₁ S)))
    (hu₂_meas : Measurable (fun S ↦ regExpectedLoss H L μ lam (u₂ S)))
    {B_shift : ℝ} (hshift : ∀ S, regEmpiricalLoss H L S lam (u₁ S) -
      regEmpiricalLoss H L S lam (u₂ S) ≤ B_shift) :
    (∫ S, (regExpectedLoss H L μ lam (u₁ S) - regExpectedLoss H L μ lam (u₂ S))
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      B_shift + 2 * rademacherConst T r * κ * C * R / √(M + 1 : ℝ) := by
  have hR : 0 ≤ R := (norm_nonneg (u₁ fun _ ↦ (nonempty_of_isProbabilityMeasure μ).some)).trans
    (hu₁_norm _)
  have hint_diff := (integrable_regExpectedLoss_of_norm_le H hA1 hL2 hmeas hL0 lam hu₁_norm
    hu₁_meas).sub (integrable_regExpectedLoss_of_norm_le H hA1 hL2 hmeas hL0 lam hu₂_norm hu₂_meas)
  have hint_disc := integrable_rkhsBall_empiricalSupDiscrepancy (M := M) (μ := μ) H hA1 hL2 hmeas hR
  have hmono : (∫ S, (regExpectedLoss H L μ lam (u₁ S) - regExpectedLoss H L μ lam (u₂ S))
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      ∫ S, (B_shift + 2 * empiricalSupDiscrepancy μ (rkhsBallCenteredClass H L R) S)
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ) :=
    integral_mono hint_diff ((integrable_const B_shift).add (hint_disc.const_mul 2)) fun S ↦ by
      linarith [regExpectedLoss_sub_le_regEmpiricalLoss_sub_add_two_mul_discrepancy
        H hA1 hL2 hmeas hL0 lam S (hu₁_norm S) (hu₂_norm S), hshift S]
  rw [integral_add (integrable_const B_shift) (hint_disc.const_mul 2), integral_const,
    integral_const_mul] at hmono
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hmono
  have hrad := mul_le_mul_of_nonneg_left
    (integral_rkhsBall_empiricalSupDiscrepancy_le (M := M) (μ := μ) H hA1 hL2 hmeas hR) zero_le_two
  exact hmono.trans (add_le_add_right (hrad.trans_eq (by ring)) B_shift)

/-- Two-function generalization bound when $E^\lambda_{\mathcal{S}}(\mathbf{u}_1(\mathcal{S})) \le
E^\lambda_{\mathcal{S}}(\mathbf{u}_2(\mathcal{S}))$ pointwise across samples. -/
theorem integral_regExpectedLoss_sub_le_of_regEmpiricalLoss_le {M : ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C R : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (lam : ℝ) {u₁ u₂ : (Fin (M + 1) → FullData X W) → ProductRKHS H r}
    (hu₁_norm : ∀ S, ‖u₁ S‖ ≤ R) (hu₂_norm : ∀ S, ‖u₂ S‖ ≤ R)
    (hu₁_meas : Measurable (fun S ↦ regExpectedLoss H L μ lam (u₁ S)))
    (hu₂_meas : Measurable (fun S ↦ regExpectedLoss H L μ lam (u₂ S)))
    (hemp : ∀ S, regEmpiricalLoss H L S lam (u₁ S) ≤ regEmpiricalLoss H L S lam (u₂ S)) :
    (∫ S, (regExpectedLoss H L μ lam (u₁ S) - regExpectedLoss H L μ lam (u₂ S))
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      2 * rademacherConst T r * κ * C * R / √(M + 1 : ℝ) := by
  linarith [integral_regExpectedLoss_sub_le_of_emp_shift H hA1 hL2 hmeas hL0 lam hu₁_norm hu₂_norm
    hu₁_meas hu₂_meas (B_shift := 0) (fun S ↦ sub_nonpos.mpr (hemp S))]

end RKHSGeneralizationBound

end Papers.arxiv_2303_06515
