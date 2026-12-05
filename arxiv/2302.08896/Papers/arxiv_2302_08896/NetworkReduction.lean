module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohan Wang, Zhiyong Sun, "Modelling and
   Kron reduction of power flow networks in directed graphs", arXiv:2302.08896 (v1),
   https://arxiv.org/abs/2302.08896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08896.Defs
public import Papers.arxiv_2302_08896.GraphRealization

import Papers.arxiv_2302_08896.LaplacianProperties

/-!
# Kron Reduction and Input-Output Behavior of Power Flow Networks

Formalization of Section 5 of Wang and Sun
(`arXiv:2302.08896v1`) under standard Lean axioms:

1. **Gaussian elimination (Section 5.1, eqs. `(22)`–`(23)`)**:
   `reducedPowerExtraction_eq_schurComplement_mulVec` and `existsUnique_elimAngles_of_pow`.
2. **Kron-reduced network (Definition 7, eq. `(24)`)**:
   `kronReducedDigraph` and `kronReducedDigraph_weightedLaplacian_eq`.
3. **Existence for DAG, sink-reachable, and QSC networks (repaired Lemma 5.2 and Lemma 5.3)**:
   `exists_sink_reachable_of_acyclic`, `exists_kronReduction_of_sink_reachable`,
   `exists_kronReduction_of_acyclic`, `exists_kronReduction_of_qsc_sink_reachable`, and
   `exists_kronReduction_of_qsc_acyclic`.
4. **Input-output characterization (Theorem 5.4, eq. `(26)`)**:
   `lossless_dc_power_flow_io`, `lossless_dc_power_flow_io_of_acyclic`, and the three-bus
   witness `ieee3_acyclic_qsc_kronReduction_witness`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.08896v1`):
  - Section 5.1, eqs. `(22)`–`(23)`:
    `reducedPowerExtraction_eq_schurComplement_mulVec`, `existsUnique_elimAngles_of_pow`.
  - Section 5.2, Definition 7 (`\label{Def_Kronreduction}`, eq. `(24)`):
    `kronReducedDigraph`, `kronReducedDigraph_weightedLaplacian_eq`.
  - Section 5.2, Lemma 5.2 (repaired): `exists_kronReduction_of_qsc_sink_reachable`,
    `exists_kronReduction_of_qsc_acyclic`.
  - Section 5.2, Lemma 5.3 (`\label{lemmageneralizedPF,lemma-kron-tree}`, repaired):
    `exists_sink_reachable_of_acyclic`, `exists_kronReduction_of_sink_reachable`,
    `exists_kronReduction_of_acyclic`.
  - Section 5.3, Theorem 5.4 (`\label{theorem-IO-of-lossless-PF,reduced-power-expression}`,
    eq. `(26)`): `lossless_dc_power_flow_io`, `lossless_dc_power_flow_io_of_acyclic`.
  - Section 5.2, Fig. `\ref{IEEE3}`: `ieee3_acyclic_qsc_kronReduction_witness`.

## Formalization Notes

- Lemma 5.2, Lemma 5.3, and Theorem 5.4(2) in `arXiv:2302.08896v1` require every eliminated
  vertex to reach a sink (automatic for finite DAGs) and require retaining a root vertex to
  preserve quasi-strong connectivity; see `README.md#formalization-notes`.
-/

public section

open scoped Matrix
open Finset Relation

namespace Papers.arxiv_2302_08896

/-! ### 1. Gaussian elimination and reduced power-flow equations (Section 5.1) -/

section GaussianElimination

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_split_finset (α : Finset V) (f : V → ℝ) :
    ∑ v : V, f v = (∑ i : α, f i.1) + ∑ j : {v : V // v ∉ α}, f j.1 := by
  rw [← Finset.sum_add_sum_compl α f, ← Finset.sum_coe_sort α f,
    Finset.sum_subtype (αᶜ) (fun _ ↦ Finset.mem_compl) f]

private lemma mulVec_retained_eq (L : Matrix V V ℝ) (α : Finset V) (θ : V → ℝ) :
    (fun i : α ↦ (L *ᵥ θ) i.1) =
      retainedBlock L α *ᵥ (fun i : α ↦ θ i.1) +
        retainedElimBlock L α *ᵥ (fun j : {v : V // v ∉ α} ↦ θ j.1) := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, retainedBlock_def,
    retainedElimBlock_def, Matrix.submatrix_apply]
  exact sum_split_finset α (fun v ↦ L i.1 v * θ v)

private lemma mulVec_elim_eq (L : Matrix V V ℝ) (α : Finset V) (θ : V → ℝ) :
    (fun j : {v : V // v ∉ α} ↦ (L *ᵥ θ) j.1) =
      elimRetainedBlock L α *ᵥ (fun i : α ↦ θ i.1) +
        eliminatedBlock L α *ᵥ (fun j : {v : V // v ∉ α} ↦ θ j.1) := by
  ext j
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, elimRetainedBlock_def,
    eliminatedBlock_def, Matrix.submatrix_apply]
  exact sum_split_finset α (fun v ↦ L j.1 v * θ v)

/-- Gaussian elimination of the eliminated block `L[αᶜ, αᶜ]` from `L *ᵥ θ = P` yields the
reduced power-flow equation `P_{v,α} + L_ac *ᵥ P_{v,αᶜ} = L_red *ᵥ θ_α` (`Section 5.1`,
eqs. `(22)`–`(23)`). -/
theorem reducedPowerExtraction_eq_schurComplement_mulVec
    (L : Matrix V V ℝ) (α : Finset V) (P θ : V → ℝ)
    (hunit : IsUnit (eliminatedBlock L α)) (hpow : L *ᵥ θ = P) :
    reducedPowerExtraction L α P = schurComplementOf L α *ᵥ (fun i : α ↦ θ i.1) := by
  have hPα : (fun i : α ↦ P i.1) =
      retainedBlock L α *ᵥ (fun i : α ↦ θ i.1) +
        retainedElimBlock L α *ᵥ (fun j : {v : V // v ∉ α} ↦ θ j.1) := by
    rw [← hpow]
    exact mulVec_retained_eq L α θ
  have hPc : (fun j : {v : V // v ∉ α} ↦ P j.1) =
      elimRetainedBlock L α *ᵥ (fun i : α ↦ θ i.1) +
        eliminatedBlock L α *ᵥ (fun j : {v : V // v ∉ α} ↦ θ j.1) := by
    rw [← hpow]
    exact mulVec_elim_eq L α θ
  have hdet : IsUnit (eliminatedBlock L α).det :=
    (eliminatedBlock L α).isUnit_iff_isUnit_det.mp hunit
  rw [reducedPowerExtraction_def, accompanyingMatrix_def, schurComplementOf_def,
    hPα, hPc, Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.sub_mulVec]
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  abel

/-- Direct specialization of `reducedPowerExtraction_eq_schurComplement_mulVec` to `P = L *ᵥ θ`. -/
theorem reducedPowerExtraction_mulVec_eq_schurComplement
    (L : Matrix V V ℝ) (α : Finset V) (hunit : IsUnit (eliminatedBlock L α))
    (θ : V → ℝ) :
    reducedPowerExtraction L α (L *ᵥ θ) =
      schurComplementOf L α *ᵥ (fun i : α ↦ θ i.1) :=
  reducedPowerExtraction_eq_schurComplement_mulVec L α (L *ᵥ θ) θ hunit rfl

/-- When `eliminatedBlock L α` is invertible, any prescribed retained angles `θ_α : α → ℝ` and
eliminated active power extractions `P_elim : {v : V // v ∉ α} → ℝ` uniquely determine the full
angle vector `θ : V → ℝ`, and `reducedPowerExtraction L α (L *ᵥ θ) = schurComplementOf L α *ᵥ θ_α`
(`Section 5.1`, eqs. `(22)`–`(23)`). -/
theorem existsUnique_elimAngles_of_pow
    (L : Matrix V V ℝ) (α : Finset V) (hunit : IsUnit (eliminatedBlock L α))
    (θ_α : α → ℝ) (P_elim : {v : V // v ∉ α} → ℝ) :
    (∃! θ : V → ℝ,
      (∀ i : α, θ i.1 = θ_α i) ∧
        ∀ j : {v : V // v ∉ α}, (L *ᵥ θ) j.1 = P_elim j) ∧
      ∀ θ : V → ℝ,
        (∀ i : α, θ i.1 = θ_α i) →
        (∀ j : {v : V // v ∉ α}, (L *ᵥ θ) j.1 = P_elim j) →
        reducedPowerExtraction L α (L *ᵥ θ) = schurComplementOf L α *ᵥ θ_α := by
  refine ⟨?_, fun θ hθ _ ↦ ?_⟩
  · let θ_c : {v : V // v ∉ α} → ℝ :=
      (eliminatedBlock L α)⁻¹ *ᵥ (P_elim - elimRetainedBlock L α *ᵥ θ_α)
    let θ : V → ℝ := fun v ↦ if hv : v ∈ α then θ_α ⟨v, hv⟩ else θ_c ⟨v, hv⟩
    have hθ_α : (fun i : α ↦ θ i.1) = θ_α := by
      ext i
      simp [θ, i.2]
    have hθ_c : (fun j : {v : V // v ∉ α} ↦ θ j.1) = θ_c := by
      ext j
      simp [θ, j.2]
    have hdet : IsUnit (eliminatedBlock L α).det :=
      (eliminatedBlock L α).isUnit_iff_isUnit_det.mp hunit
    have hMc : eliminatedBlock L α *ᵥ θ_c = P_elim - elimRetainedBlock L α *ᵥ θ_α := by
      dsimp only [θ_c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    refine ⟨θ, ⟨fun i ↦ congrFun hθ_α i, fun j ↦ ?_⟩, fun θ' ⟨hθ'α, hθ'P⟩ ↦ ?_⟩
    · have hblock := congrFun (mulVec_elim_eq L α θ) j
      rw [hθ_α, hθ_c, hMc] at hblock
      simpa using hblock
    · have hθ'_α_eq : (fun i : α ↦ θ' i.1) = θ_α := funext hθ'α
      have hdiff : eliminatedBlock L α *ᵥ (fun j : {v : V // v ∉ α} ↦ θ' j.1) =
          eliminatedBlock L α *ᵥ θ_c := by
        have hLθ' : (fun j : {v : V // v ∉ α} ↦ (L *ᵥ θ') j.1) = P_elim := funext hθ'P
        have hblock' := mulVec_elim_eq L α θ'
        rw [hLθ', hθ'_α_eq] at hblock'
        rw [hMc]
        exact eq_sub_of_add_eq' hblock'.symm
      have hinj := (Matrix.mulVec_injective_iff_isUnit.mpr hunit) hdiff
      ext v
      by_cases hv : v ∈ α
      · simpa [θ, hv] using hθ'α ⟨v, hv⟩
      · simpa [θ, hv] using congrFun hinj ⟨v, hv⟩
  · have hθ_eq : (fun i : α ↦ θ i.1) = θ_α := funext hθ
    rw [reducedPowerExtraction_mulVec_eq_schurComplement L α hunit θ, hθ_eq]

end GaussianElimination

/-! ### 2. Kron-reduced weighted directed graph (Definition 7) -/

section KronReducedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Kron-reduced directed power flow network** `G_red` on retained vertices `α`
(`Definition 7`, eq. `(24)`), defined as the directed graph realization
of `schurComplementOf G.weightedLaplacian α`. -/
noncomputable def kronReducedDigraph (G : FiniteWeightedDigraph V) (α : Finset V) :
    FiniteWeightedDigraph α :=
  realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)

/-- Definitional unfolding of `kronReducedDigraph`. -/
lemma kronReducedDigraph_def (G : FiniteWeightedDigraph V) (α : Finset V) :
    kronReducedDigraph G α =
      realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α) := by
  unfold kronReducedDigraph; rfl

/-- Adjacency characterization for `(kronReducedDigraph G α).digraph`. -/
@[simp, grind =]
theorem kronReducedDigraph_adj (G : FiniteWeightedDigraph V) (α : Finset V) (i j : α) :
    (kronReducedDigraph G α).digraph.Adj i j ↔
      i ≠ j ∧ schurComplementOf G.weightedLaplacian α i j < 0 := by
  rw [kronReducedDigraph_def, realizedWeightedDigraph_adj]

/-- Whenever `eliminatedBlock G.weightedLaplacian α` is invertible, the weighted Laplacian of
`kronReducedDigraph G α` equals `schurComplementOf G.weightedLaplacian α` (`Definition 7`,
eq. `(24)`). -/
theorem kronReducedDigraph_weightedLaplacian_eq
    (G : FiniteWeightedDigraph V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α)) :
    (kronReducedDigraph G α).weightedLaplacian = schurComplementOf G.weightedLaplacian α := by
  rw [kronReducedDigraph_def]
  exact (schurComplementOf_weightedLaplacian_isLaplacian G α hunit).2.2.2

end KronReducedDigraph

/-! ### 3. Existence of Kron reduction for DAG, sink-reachable, and QSC networks -/

section ExistenceResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a finite acyclic directed graph (no nontrivial directed cycle), every vertex `u` has a
directed path to at least one sink vertex (`Lemma 5.3`). -/
theorem exists_sink_reachable_of_acyclic (G : FiniteWeightedDigraph V)
    (hacyc : ∀ u v : V, G.digraph.Adj u v → ¬ ReflTransGen G.digraph.Adj v u) (u : V) :
    ∃ s : V, isSink G.digraph s ∧ ReflTransGen G.digraph.Adj u s := by
  classical
  let reachSet : V → Finset V := fun x ↦ Finset.univ.filter (ReflTransGen G.digraph.Adj x)
  have hmain : ∀ (n : ℕ) (x : V), (reachSet x).card = n →
      ∃ s : V, isSink G.digraph s ∧ ReflTransGen G.digraph.Adj x s := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx
      by_cases hs : isSink G.digraph x
      · exact ⟨x, hs, ReflTransGen.refl⟩
      · rw [isSink_iff] at hs
        push Not at hs
        obtain ⟨y, hxy⟩ := hs
        have hsub : reachSet y ⊂ reachSet x := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ReflTransGen.refl⟩, ?_⟩
            intro hmem
            exact hacyc x y hxy (Finset.mem_filter.mp hmem).2
          · intro w hw
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ w, ReflTransGen.head hxy (Finset.mem_filter.mp hw).2⟩
        have hlt : (reachSet y).card < n := hx ▸ Finset.card_lt_card hsub
        obtain ⟨s, hs_sink, hys⟩ := ih (reachSet y).card hlt y rfl
        exact ⟨s, hs_sink, ReflTransGen.head hxy hys⟩
  exact hmain (reachSet u).card u rfl

/-- **Existence of Kron reduction (repaired Lemma 5.3)**: if `α` is a valid retained set containing
all boundary vertices `Vb`, `Vb` contains all sinks, and every eliminated vertex reaches a sink,
then `eliminatedBlock G.weightedLaplacian α` is invertible and
`(kronReducedDigraph G α).weightedLaplacian = schurComplementOf G.weightedLaplacian α`. -/
theorem exists_kronReduction_of_sink_reachable
    (G : FiniteWeightedDigraph V) (Vb α : Finset V)
    (hvalid : IsValidRetainedSet Vb α)
    (hsink_Vb : ∀ s : V, isSink G.digraph s → s ∈ Vb)
    (hsink_reach : ∀ u ∉ α, ∃ s : V, isSink G.digraph s ∧ ReflTransGen G.digraph.Adj u s) :
    IsUnit (eliminatedBlock G.weightedLaplacian α) ∧
      (kronReducedDigraph G α).weightedLaplacian = schurComplementOf G.weightedLaplacian α := by
  rw [isValidRetainedSet_def] at hvalid
  obtain ⟨hVb_sub, hα2, hαu⟩ := hvalid
  have hunit : IsUnit (eliminatedBlock G.weightedLaplacian α) :=
    (isUnit_eliminatedBlock_iff_sink_subset_of_sink_reachable G hα2 hαu hsink_reach).mpr
      fun s hs ↦ hVb_sub (hsink_Vb s hs)
  exact ⟨hunit, kronReducedDigraph_weightedLaplacian_eq G α hunit⟩

/-- **Existence of Kron reduction for DAG power flow networks (Lemma 5.3)**: for an acyclic weighted
directed graph with all sinks in `Vb` and valid retained set `α`, Kron reduction always exists and
realizes the Schur complement. -/
theorem exists_kronReduction_of_acyclic
    (G : FiniteWeightedDigraph V) (Vb α : Finset V)
    (hacyc : ∀ u v : V, G.digraph.Adj u v → ¬ ReflTransGen G.digraph.Adj v u)
    (hvalid : IsValidRetainedSet Vb α)
    (hsink_Vb : ∀ s : V, isSink G.digraph s → s ∈ Vb) :
    IsUnit (eliminatedBlock G.weightedLaplacian α) ∧
      (kronReducedDigraph G α).weightedLaplacian = schurComplementOf G.weightedLaplacian α :=
  exists_kronReduction_of_sink_reachable G Vb α hvalid hsink_Vb
    fun u _ ↦ exists_sink_reachable_of_acyclic G hacyc u

/-- **Existence and connectivity preservation for QSC networks (repaired Lemma 5.2)**: if
`G.digraph` is quasi-strongly connected with a retained root `r ∈ α`, all sinks lie in `Vb`,
`IsValidRetainedSet Vb α` holds, and every eliminated vertex reaches a sink, then Kron reduction
exists, realizes `schurComplementOf G.weightedLaplacian α`, and preserves quasi-strong
connectivity. -/
theorem exists_kronReduction_of_qsc_sink_reachable
    (G : FiniteWeightedDigraph V) (Vb α : Finset V)
    (hroot : ∃ r ∈ α, ∀ v : V, ReflTransGen G.digraph.Adj r v)
    (hvalid : IsValidRetainedSet Vb α)
    (hsink_Vb : ∀ s : V, isSink G.digraph s → s ∈ Vb)
    (hsink_reach : ∀ u ∉ α, ∃ s : V, isSink G.digraph s ∧ ReflTransGen G.digraph.Adj u s) :
    IsUnit (eliminatedBlock G.weightedLaplacian α) ∧
      (kronReducedDigraph G α).weightedLaplacian = schurComplementOf G.weightedLaplacian α ∧
      (kronReducedDigraph G α).digraph.IsQuasiStronglyConnected := by
  obtain ⟨hunit, hlap⟩ :=
    exists_kronReduction_of_sink_reachable G Vb α hvalid hsink_Vb hsink_reach
  obtain ⟨r, hrα, hr⟩ := hroot
  have hred_qsc :=
    (quasiStronglyConnected_schurComplement G α hunit ⟨⟨r, hrα⟩, hr⟩).1
  rw [← kronReducedDigraph_def] at hred_qsc
  exact ⟨hunit, hlap, hred_qsc⟩

/-- For an acyclic quasi-strongly-connected graph, any root is automatically a source vertex;
retaining all sources and sinks in `Vb` therefore guarantees both existence of Kron reduction and
quasi-strong connectivity of `kronReducedDigraph G α`. -/
theorem exists_kronReduction_of_qsc_acyclic
    (G : FiniteWeightedDigraph V) (Vb α : Finset V)
    (hqsc : G.digraph.IsQuasiStronglyConnected)
    (hacyc : ∀ u v : V, G.digraph.Adj u v → ¬ ReflTransGen G.digraph.Adj v u)
    (hvalid : IsValidRetainedSet Vb α)
    (hsrc_Vb : ∀ s : V, isSource G.digraph s → s ∈ Vb)
    (hsink_Vb : ∀ s : V, isSink G.digraph s → s ∈ Vb) :
    IsUnit (eliminatedBlock G.weightedLaplacian α) ∧
      (kronReducedDigraph G α).weightedLaplacian = schurComplementOf G.weightedLaplacian α ∧
      (kronReducedDigraph G α).digraph.IsQuasiStronglyConnected := by
  have hvalid' := (isValidRetainedSet_def Vb α).mp hvalid
  obtain ⟨r, hr⟩ := (Digraph.isQuasiStronglyConnected_iff).mp hqsc
  have hr_src : isSource G.digraph r := by
    rw [isSource_iff]
    intro u hur
    exact hacyc u r hur (hr u)
  exact exists_kronReduction_of_qsc_sink_reachable G Vb α
    ⟨r, hvalid'.1 (hsrc_Vb r hr_src), hr⟩ hvalid hsink_Vb
    fun u _ ↦ exists_sink_reachable_of_acyclic G hacyc u

end ExistenceResults

/-! ### 4. Input-output behaviors of lossless DC power flow networks (Theorem 5.4) -/

section Theorem54

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma matrix_eq_of_mulVec_eq {α : Type*} [Fintype α]
    {M₁ M₂ : Matrix α α ℝ} (h : ∀ v : α → ℝ, M₁ *ᵥ v = M₂ *ᵥ v) : M₁ = M₂ := by
  classical
  ext i j
  have hv := congrFun (h (Pi.single j (1 : ℝ))) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv

/-- **Input-output behaviors of lossless DC power flow networks (Theorem 5.4, eq. `(26)`)**:
under valid retained partition `Vb ⊆ α` capturing all sinks (`∀ s, isSink G.digraph s → s ∈ Vb`)
with sink-reachability from `αᶜ`:
1. `G.weightedLaplacian` acts as the DC power-angle map `H_o *ᵥ (B *ᵥ (Hᵀ *ᵥ θ))`;
2. `eliminatedBlock G.weightedLaplacian α` is invertible, and `schurComplementOf G.weightedLaplacian
   α` is the unique matrix `M` satisfying `reducedPowerExtraction G.weightedLaplacian α
   (G.weightedLaplacian *ᵥ θ) = M *ᵥ (fun i : α ↦ θ i.1)` for all `θ : V → ℝ`;
3. `G_red := kronReducedDigraph G α` has weighted Laplacian equal to
   `schurComplementOf G.weightedLaplacian α` and satisfies `G_red.weightedLaplacian *ᵥ
   (fun i : α ↦ θ i.1) = reducedPowerExtraction G.weightedLaplacian α (G.weightedLaplacian *ᵥ θ)`
   for every `θ : V → ℝ`. -/
theorem lossless_dc_power_flow_io
    (G : FiniteWeightedDigraph V) (Vb α : Finset V)
    (hvalid : IsValidRetainedSet Vb α)
    (hsink_Vb : ∀ s : V, isSink G.digraph s → s ∈ Vb)
    (hsink_reach : ∀ u ∉ α, ∃ s : V, isSink G.digraph s ∧ ReflTransGen G.digraph.Adj u s) :
    (∀ θ : V → ℝ,
      G.weightedLaplacian *ᵥ θ =
        G.outIncidenceMatrix *ᵥ (G.weightDiagonal *ᵥ (G.incidenceMatrixᵀ *ᵥ θ))) ∧
      (IsUnit (eliminatedBlock G.weightedLaplacian α) ∧
        (∀ θ : V → ℝ,
          reducedPowerExtraction G.weightedLaplacian α (G.weightedLaplacian *ᵥ θ) =
            schurComplementOf G.weightedLaplacian α *ᵥ (fun i : α ↦ θ i.1)) ∧
        ∀ M : Matrix α α ℝ,
          (∀ θ : V → ℝ,
            reducedPowerExtraction G.weightedLaplacian α (G.weightedLaplacian *ᵥ θ) =
              M *ᵥ (fun i : α ↦ θ i.1)) →
          M = schurComplementOf G.weightedLaplacian α) ∧
      ((kronReducedDigraph G α).weightedLaplacian = schurComplementOf G.weightedLaplacian α ∧
        ∀ θ : V → ℝ,
          (kronReducedDigraph G α).weightedLaplacian *ᵥ (fun i : α ↦ θ i.1) =
            reducedPowerExtraction G.weightedLaplacian α (G.weightedLaplacian *ᵥ θ)) := by
  obtain ⟨hunit, hlap⟩ :=
    exists_kronReduction_of_sink_reachable G Vb α hvalid hsink_Vb hsink_reach
  have hred : ∀ θ : V → ℝ,
      reducedPowerExtraction G.weightedLaplacian α (G.weightedLaplacian *ᵥ θ) =
        schurComplementOf G.weightedLaplacian α *ᵥ (fun i : α ↦ θ i.1) :=
    reducedPowerExtraction_mulVec_eq_schurComplement G.weightedLaplacian α hunit
  refine ⟨weightedLaplacian_mulVec_eq_power_law G, ⟨hunit, hred, fun M hM ↦ ?_⟩,
    hlap, fun θ ↦ ?_⟩
  · refine matrix_eq_of_mulVec_eq fun θ_α ↦ ?_
    let θ : V → ℝ := fun v ↦ if hv : v ∈ α then θ_α ⟨v, hv⟩ else 0
    have hθ_α : (fun i : α ↦ θ i.1) = θ_α := by
      ext i
      simp [θ, i.2]
    have hMθ := hM θ
    have hSθ := hred θ
    rw [hθ_α] at hMθ hSθ
    rw [← hMθ, hSθ]
  · rw [hlap, hred θ]

/-- Specialization of `lossless_dc_power_flow_io` (`Theorem 5.4`) to acyclic lossless DC power flow
networks with `sinkSet G.digraph ⊆ Vb`, where sink reachability holds automatically. -/
theorem lossless_dc_power_flow_io_of_acyclic
    (G : FiniteWeightedDigraph V) (Vb α : Finset V)
    (hacyc : ∀ u v : V, G.digraph.Adj u v → ¬ ReflTransGen G.digraph.Adj v u)
    (hvalid : IsValidRetainedSet Vb α)
    (hsink_Vb : ∀ s : V, isSink G.digraph s → s ∈ Vb) :
    (∀ θ : V → ℝ,
      G.weightedLaplacian *ᵥ θ =
        G.outIncidenceMatrix *ᵥ (G.weightDiagonal *ᵥ (G.incidenceMatrixᵀ *ᵥ θ))) ∧
      (IsUnit (eliminatedBlock G.weightedLaplacian α) ∧
        (∀ θ : V → ℝ,
          reducedPowerExtraction G.weightedLaplacian α (G.weightedLaplacian *ᵥ θ) =
            schurComplementOf G.weightedLaplacian α *ᵥ (fun i : α ↦ θ i.1)) ∧
        ∀ M : Matrix α α ℝ,
          (∀ θ : V → ℝ,
            reducedPowerExtraction G.weightedLaplacian α (G.weightedLaplacian *ᵥ θ) =
              M *ᵥ (fun i : α ↦ θ i.1)) →
          M = schurComplementOf G.weightedLaplacian α) ∧
      ((kronReducedDigraph G α).weightedLaplacian = schurComplementOf G.weightedLaplacian α ∧
        ∀ θ : V → ℝ,
          (kronReducedDigraph G α).weightedLaplacian *ᵥ (fun i : α ↦ θ i.1) =
            reducedPowerExtraction G.weightedLaplacian α (G.weightedLaplacian *ᵥ θ)) :=
  lossless_dc_power_flow_io G Vb α hvalid hsink_Vb
    fun u _ ↦ exists_sink_reachable_of_acyclic G hacyc u

end Theorem54

/-! ### 5. Non-vacuity witness on a three-bus directed network (Fig. \ref{IEEE3}) -/

section Witness

/-- Concrete 3-bus acyclic and quasi-strongly-connected directed power flow network modeled on
`Fig. \ref{IEEE3}` (edges `0 → 1`, `0 → 2`, `2 → 1` with unit weights, retaining `Vb = α = {0, 1}`
and eliminating bus `2`): simultaneously satisfies all hypotheses of Lemma 5.2, Lemma 5.3, and
Theorem 5.4, with Kron-reduced weighted Laplacian entries `(0, 1) ↦ -2` and `(1, 0) ↦ 0`. -/
theorem ieee3_acyclic_qsc_kronReduction_witness :
    ∃ (G : FiniteWeightedDigraph (Fin 3)) (Vb α : Finset (Fin 3)),
      G.digraph.IsQuasiStronglyConnected ∧
      (∀ u v : Fin 3, G.digraph.Adj u v → ¬ ReflTransGen G.digraph.Adj v u) ∧
      IsValidRetainedSet Vb α ∧
      (∀ s : Fin 3, isSource G.digraph s → s ∈ Vb) ∧
      (∀ s : Fin 3, isSink G.digraph s → s ∈ Vb) ∧
      IsUnit (eliminatedBlock G.weightedLaplacian α) ∧
      (kronReducedDigraph G α).digraph.IsQuasiStronglyConnected ∧
      ∀ h0 : (0 : Fin 3) ∈ α, ∀ h1 : (1 : Fin 3) ∈ α,
        (kronReducedDigraph G α).weightedLaplacian ⟨0, h0⟩ ⟨1, h1⟩ = -2 ∧
        (kronReducedDigraph G α).weightedLaplacian ⟨1, h1⟩ ⟨0, h0⟩ = 0 := by
  let D : Digraph (Fin 3) :=
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩
  let G : FiniteWeightedDigraph (Fin 3) :=
    { digraph := D
      decAdj := fun u v ↦ inferInstanceAs
        (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))
      loopless := fun u h ↦ by fin_cases u <;> simp [D] at h
      weight := fun _ ↦ 1
      weight_pos := fun _ ↦ zero_lt_one }
  let Vb : Finset (Fin 3) := {0, 1}
  have hqsc : G.digraph.IsQuasiStronglyConnected := by
    rw [Digraph.isQuasiStronglyConnected_iff]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact ReflTransGen.refl
    · exact ReflTransGen.single (by simp [G, D])
    · exact ReflTransGen.single (by simp [G, D])
  have hacyc : ∀ u v : Fin 3, G.digraph.Adj u v → ¬ ReflTransGen G.digraph.Adj v u := by
    let rank : Fin 3 → ℕ := ![0, 2, 1]
    have hstep : ∀ a b : Fin 3, G.digraph.Adj a b → rank a < rank b := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [G, D, rank] at hab ⊢
    have hmono : ∀ a b : Fin 3, ReflTransGen G.digraph.Adj a b → rank a ≤ rank b := by
      intro a b h
      induction h with
      | refl => exact le_rfl
      | @tail x y _ hxy ih => exact ih.trans (hstep x y hxy).le
    intro u v huv hvu
    have hlt := hstep u v huv
    have hle := hmono v u hvu
    omega
  have hvalid : IsValidRetainedSet Vb Vb := by
    rw [isValidRetainedSet_def]
    refine ⟨Finset.Subset.rfl, by decide, fun heq ↦ ?_⟩
    have h2 : (2 : Fin 3) ∈ Vb := heq ▸ Finset.mem_univ (2 : Fin 3)
    simp [Vb] at h2
  have hsrc : ∀ s : Fin 3, isSource G.digraph s → s ∈ Vb := by
    intro s hs; rw [isSource_iff] at hs
    fin_cases s
    · simp [Vb]
    · exact False.elim (hs 0 (by simp [G, D]))
    · exact False.elim (hs 0 (by simp [G, D]))
  have hsink : ∀ s : Fin 3, isSink G.digraph s → s ∈ Vb := by
    intro s hs; rw [isSink_iff] at hs
    fin_cases s
    · exact False.elim (hs 1 (by simp [G, D]))
    · simp [Vb]
    · exact False.elim (hs 1 (by simp [G, D]))
  obtain ⟨hunit, hlap, hqsc_red⟩ :=
    exists_kronReduction_of_qsc_acyclic G Vb Vb hqsc hacyc hvalid hsrc hsink
  refine ⟨G, Vb, Vb, hqsc, hacyc, hvalid, hsrc, hsink, hunit, hqsc_red, fun h0 h1 ↦ ?_⟩
  let p2 : {v : Fin 3 // v ∉ Vb} := ⟨2, by simp [Vb]⟩
  have hp_uniq : ∀ q : {v : Fin 3 // v ∉ Vb}, q = p2 := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
    fin_cases v
    all_goals first | (simp [Vb] at hv; done) | rfl
  have hL22 : eliminatedBlock G.weightedLaplacian Vb p2 p2 = 1 := by
    rw [eliminatedBlock_def, Matrix.submatrix_apply, weightedLaplacian_apply_diag,
      Matrix.outWeight_def]
    simp [G, D, p2]
  have hinv : (eliminatedBlock G.weightedLaplacian Vb)⁻¹ = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext q r
    rw [hp_uniq q, hp_uniq r, Matrix.mul_apply,
      Fintype.sum_eq_single p2 (fun s hs ↦ (hs (hp_uniq s)).elim),
      Matrix.one_apply_eq, Matrix.of_apply, hL22, mul_one]
  have hsc_entry : ∀ i j : Vb, schurComplementOf G.weightedLaplacian Vb i j =
      G.weightedLaplacian i.1 j.1 - G.weightedLaplacian i.1 2 * G.weightedLaplacian 2 j.1 :=
    fun i j ↦ by
      rw [schurComplementOf_def, Matrix.sub_apply, retainedBlock_def, Matrix.submatrix_apply,
        hinv, Matrix.mul_apply, Fintype.sum_eq_single p2 (fun s hs ↦ (hs (hp_uniq s)).elim),
        Matrix.mul_apply, Fintype.sum_eq_single p2 (fun s hs ↦ (hs (hp_uniq s)).elim),
        retainedElimBlock_def, elimRetainedBlock_def, Matrix.submatrix_apply,
        Matrix.submatrix_apply, Matrix.of_apply, mul_one]
  have hL01 : G.weightedLaplacian 0 1 = -1 := by
    rw [weightedLaplacian_apply_of_ne G (by decide)]; simp [G, D]
  have hL02 : G.weightedLaplacian 0 2 = -1 := by
    rw [weightedLaplacian_apply_of_ne G (by decide)]; simp [G, D]
  have hL21 : G.weightedLaplacian 2 1 = -1 := by
    rw [weightedLaplacian_apply_of_ne G (by decide)]; simp [G, D]
  have hL10 : G.weightedLaplacian 1 0 = 0 := by
    rw [weightedLaplacian_apply_of_ne G (by decide)]; simp [G, D]
  have hL12 : G.weightedLaplacian 1 2 = 0 := by
    rw [weightedLaplacian_apply_of_ne G (by decide)]; simp [G, D]
  rw [hlap, hsc_entry ⟨0, h0⟩ ⟨1, h1⟩, hsc_entry ⟨1, h1⟩ ⟨0, h0⟩]
  dsimp only
  rw [hL01, hL02, hL21, hL10, hL12]
  exact ⟨by norm_num, by ring⟩

end Witness

end Papers.arxiv_2302_08896
