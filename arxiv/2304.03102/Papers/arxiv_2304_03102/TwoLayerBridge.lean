module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03102.TwoLayerEvents

/-!
# Relation Between First- and Second-Layer Conditional Measures

Exact factorization relating ratios of conditional probabilities of the second-layer measure
`secondLayerMeasure` on `0'-1'` shells to the constrained first-layer measure
`constrainedFirstLayerMeasure` under standard Lean axioms.

## Main declarations

- `relation_first_second_layer`: exact ratio identity relating second-layer conditional
  probabilities on `0'_{B_{R+1} \ B_2} 1'_{B_{R+2} \ B_{R+1}}` to the constrained first-layer
  measure on `B_{R+1}`.
- `relation_first_second_layer_twoShell`: two-shell variant with `1'` on `B_{R+3} \ B_{R+1}`.

## Source correspondence

Formalizes Lemma 1 (`lemma: relation between first and second layer measure`) and its two-shell
variant from Section 3 (`sec: Two-layer representation`) of
`main.tex` (`arXiv:2304.03102`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

section RelationFirstSecondLayer

variable {V : Type*} {G : SimpleGraph V}

/-- Outer-shell predicate characterizing `removeIsolated G σ` equal to `true` on
`B_s \ B_{R+1}`. -/
private def outerShellPred (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R s : ℕ)
    (σ : V → Bool) : Prop :=
  ∀ w ∈ hG.ballFinset ρ s, w ∉ hG.ballFinset ρ (R + 1) →
    σ w = true ∧ ∃ u, G.Adj w u ∧ u ∉ hG.ballFinset ρ (R + 1) ∧ σ u = true

/-- Toggle the spin at root `ρ` while leaving all other vertices unchanged. -/
private noncomputable def flipRoot (ρ : V) (σ : V → Bool) : V → Bool := by
  classical exact fun x ↦ if x = ρ then !(σ ρ) else σ x

private lemma flipRoot_self (ρ : V) (σ : V → Bool) : flipRoot ρ σ ρ = !(σ ρ) := by
  classical simp [flipRoot]

private lemma flipRoot_ne {ρ x : V} (hx : x ≠ ρ) (σ : V → Bool) :
    flipRoot ρ σ x = σ x := by
  classical simp [flipRoot, hx]

private lemma preimage_zero_inter_shell_iff (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    {R s : ℕ} (hR : 1 ≤ R) (hs : R + 2 ≤ s) (σ : V → Bool) :
    removeIsolatedMap G σ ∈
        twoBallEvent hG ρ (fun _ ↦ false) ∩ zeroOneShellEvent hG ρ (R + 1) s ↔
      σ ∈ constrainedFirstLayerEvent hG ρ (R + 1) ∧ outerShellPred hG ρ R s σ := by
  classical
  constructor
  · rintro ⟨h2, hsh⟩
    rw [mem_twoBallEvent_iff] at h2
    rw [mem_zeroOneShellEvent_iff] at hsh
    obtain ⟨hs1, hs2⟩ := hsh
    have hballR : ∀ x ∈ hG.ballFinset ρ (R + 1), removeIsolated G σ x = false := fun x hx ↦ by
      rw [← coe_removeIsolatedMap G σ]
      by_cases hx2 : x ∈ hG.ballFinset ρ 2
      · exact h2 x hx2
      · exact hs1 x hx hx2
    rw [mem_constrainedFirstLayerEvent_iff]
    refine ⟨fun x hx ↦ ?_, fun w hw hwnot ↦ ?_⟩
    · rw [← hballR x hx]
      refine removeIsolated_depends_on_closedNeighbor G fun y hy ↦ ?_
      by_cases hyR : y ∈ hG.ballFinset ρ (R + 1)
      · simp [hyR]
      · have hy_ne : y ≠ x := fun heq ↦ hyR (heq ▸ hx)
        have hadj := (G.mem_neighborFinset x y).mp ((Finset.mem_insert.mp hy).resolve_left hy_ne)
        have hlen := vertexLength_adj_le hG (ρ := ρ) hadj
        have hx_dist := hG.mem_ballFinset_iff.mp hx
        have hTy := hs2 y (hG.mem_ballFinset_iff.mpr (by omega)) hyR
        rw [coe_removeIsolatedMap, removeIsolated_apply_eq_true] at hTy; simp [hyR, hTy.1]
    · have hTw := hs2 w hw hwnot
      rw [coe_removeIsolatedMap, removeIsolated_apply_eq_true] at hTw
      obtain ⟨hw_true, u, hadj, hu_true⟩ := hTw
      refine ⟨hw_true, u, hadj, fun huR ↦ ?_, hu_true⟩
      have hTu : removeIsolated G σ u = true :=
        (removeIsolated_apply_eq_true G σ u).mpr ⟨hu_true, w, hadj.symm, hw_true⟩
      exact absurd (hballR u huR) (by simp [hTu])
  · rintro ⟨hfl, hout⟩
    rw [mem_constrainedFirstLayerEvent_iff] at hfl
    have hballR : ∀ x ∈ hG.ballFinset ρ (R + 1), removeIsolated G σ x = false := fun x hx ↦ by
      rw [← hfl x hx]
      refine removeIsolated_depends_on_closedNeighbor G fun y hy ↦ ?_
      by_cases hyR : y ∈ hG.ballFinset ρ (R + 1)
      · simp [hyR]
      · have hy_ne : y ≠ x := fun heq ↦ hyR (heq ▸ hx)
        have hadj := (G.mem_neighborFinset x y).mp ((Finset.mem_insert.mp hy).resolve_left hy_ne)
        have hlen := vertexLength_adj_le hG (ρ := ρ) hadj
        have hx_dist := hG.mem_ballFinset_iff.mp hx
        have hTy := (hout y (hG.mem_ballFinset_iff.mpr (by omega)) hyR).1
        simp [hyR, hTy]
    rw [Set.mem_inter_iff, mem_twoBallEvent_iff, mem_zeroOneShellEvent_iff]
    simp only [coe_removeIsolatedMap]
    refine ⟨fun x hx2 ↦ hballR x (by rw [hG.mem_ballFinset_iff] at hx2 ⊢; omega),
      ⟨fun x hx _ ↦ hballR x hx, fun w hw hwnot ↦ ?_⟩⟩
    obtain ⟨hw_true, u, hadj, _, hu_true⟩ := hout w hw hwnot
    exact (removeIsolated_apply_eq_true G σ w).mpr ⟨hw_true, u, hadj, hu_true⟩

private lemma removeIsolated_flipRoot_eq_of_not_ball2 (hG : G.IsTree) [G.LocallyFinite]
    {ρ x : V} (hx2 : x ∉ hG.ballFinset ρ 2) (σ : V → Bool) :
    removeIsolated G (flipRoot ρ σ) x = removeIsolated G σ x := by
  classical
  refine removeIsolated_depends_on_closedNeighbor G fun y hy ↦ ?_
  have hx_gt : 2 < G.dist ρ x := by
    rw [hG.mem_ballFinset_iff, SimpleGraph.vertexLength_def] at hx2; omega
  have hy_ne : y ≠ ρ := by
    intro hyρ
    rcases Finset.mem_insert.mp hy with hy_eq | hy_adj
    · rw [hy_eq] at hyρ; rw [hyρ, SimpleGraph.dist_self] at hx_gt; omega
    · have hd := SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x y).mp hy_adj).symm
      rw [hyρ] at hd; omega
  exact flipRoot_ne hy_ne σ

private lemma preimage_omegaStar_inter_shell_iff (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (hdeg : ∀ x, 2 ≤ G.degree x) {R s : ℕ} (hR : 1 ≤ R) (σ : V → Bool) :
    removeIsolatedMap G σ ∈
        twoBallEvent hG ρ (omegaStar G ρ) ∩ zeroOneShellEvent hG ρ (R + 1) s ↔
      σ ρ = true ∧
      (∀ x ∈ hG.ballFinset ρ 2, flipRoot ρ σ x = groundState0 G ρ x) ∧
      removeIsolatedMap G (flipRoot ρ σ) ∈
        twoBallEvent hG ρ (fun _ ↦ false) ∩ zeroOneShellEvent hG ρ (R + 1) s := by
  classical
  constructor
  · rintro ⟨hstar, hsh⟩
    rw [mem_twoBallEvent_iff] at hstar
    rw [mem_zeroOneShellEvent_iff] at hsh
    obtain ⟨hs1, hs2⟩ := hsh
    have hρ2 : ρ ∈ hG.ballFinset ρ 2 := by rw [hG.mem_ballFinset_iff]; simp
    have hρ_true : σ ρ = true := by
      have hT := hstar ρ hρ2
      rw [coe_removeIsolatedMap, omegaStar_root, removeIsolated_apply_eq_true] at hT; exact hT.1
    have hb2 : ∀ x ∈ hG.ballFinset ρ 2, flipRoot ρ σ x = groundState0 G ρ x := fun x hx ↦ by
      have hx_dist : G.dist ρ x ≤ 2 := hG.mem_ballFinset_iff.mp hx
      rcases Nat.lt_or_eq_of_le hx_dist with hlt | heq2
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt1 | heq1
        · have hx0 : G.vertexLength ρ x = 0 := by rw [SimpleGraph.vertexLength_def]; omega
          have hxρ := hG.vertexLength_eq_zero_iff.mp hx0
          subst hxρ; simp [flipRoot_self, hρ_true]
        · have hx_ne : x ≠ ρ := by rintro rfl; simp at heq1
          have hT := hstar x hx
          have hos : omegaStar G ρ x = true := (omegaStar_apply_eq_true G ρ x).mpr (by omega)
          rw [coe_removeIsolatedMap, hos, removeIsolated_apply_eq_true] at hT
          rw [flipRoot_ne hx_ne, hT.1, eq_comm, groundState0_apply_eq_true, heq1]; decide
      · have hx_ne : x ≠ ρ := by rintro rfl; simp at heq2
        let y := hG.treeParent ρ x
        have hy_child := hG.isChild_treeParent hx_ne
        have hy_dist : G.dist ρ y = 1 := by
          have hlen := hy_child.vertexLength_eq
          simp only [SimpleGraph.vertexLength_def] at hlen; dsimp only [y]; omega
        have hy2 : y ∈ hG.ballFinset ρ 2 := by
          rw [hG.mem_ballFinset_iff, SimpleGraph.vertexLength_def]; omega
        have hy_true : σ y = true := by
          have hTy := hstar y hy2
          have hos : omegaStar G ρ y = true := (omegaStar_apply_eq_true G ρ y).mpr (by omega)
          rw [coe_removeIsolatedMap, hos, removeIsolated_apply_eq_true] at hTy; exact hTy.1
        have hTx := hstar x hx
        have hosx : omegaStar G ρ x = false := (omegaStar_apply_eq_false G ρ x).mpr (by omega)
        rw [coe_removeIsolatedMap, hosx, removeIsolated_apply_eq_false] at hTx
        have hx_false : σ x = false := hTx.elim id fun hall ↦
          absurd (hall y hy_child.adj.symm) (by simp [hy_true])
        rw [flipRoot_ne hx_ne, hx_false, eq_comm, groundState0_apply_eq_false, heq2]; decide
    refine ⟨hρ_true, hb2, ?_⟩
    rw [Set.mem_inter_iff, mem_twoBallEvent_iff, mem_zeroOneShellEvent_iff]
    refine ⟨fun x hx ↦ ?_, ⟨fun x hxR hx2 ↦ ?_, fun w hw hwnot ↦ ?_⟩⟩
    · rw [coe_removeIsolatedMap, removeIsolated_apply_eq_false]
      have hx_dist : G.dist ρ x ≤ 2 := hG.mem_ballFinset_iff.mp hx
      rcases Nat.lt_or_eq_of_le hx_dist with hlt | heq2
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt1 | heq1
        · have hx0 : G.vertexLength ρ x = 0 := by rw [SimpleGraph.vertexLength_def]; omega
          exact Or.inl (by rw [hG.vertexLength_eq_zero_iff.mp hx0, flipRoot_self, hρ_true]; rfl)
        · refine Or.inr fun y hadj ↦ ?_
          rcases adj_dist_cases hG (ρ := ρ) hadj with hy_eq | hx_eq
          · have hy_dist : G.dist ρ y = 2 := by omega
            have hy2 : y ∈ hG.ballFinset ρ 2 := by
              rw [hG.mem_ballFinset_iff, SimpleGraph.vertexLength_def]; omega
            rw [hb2 y hy2, groundState0_apply_eq_false, hy_dist]; decide
          · have hy0 : G.vertexLength ρ y = 0 := by rw [SimpleGraph.vertexLength_def]; omega
            rw [hG.vertexLength_eq_zero_iff.mp hy0, flipRoot_self, hρ_true]; rfl
      · exact Or.inl (by rw [hb2 x hx, groundState0_apply_eq_false, heq2]; decide)
    · rw [coe_removeIsolatedMap, removeIsolated_flipRoot_eq_of_not_ball2 hG hx2,
        ← coe_removeIsolatedMap]; exact hs1 x hxR hx2
    · have hw2 : w ∉ hG.ballFinset ρ 2 := fun hw2 ↦ hwnot (by
        rw [hG.mem_ballFinset_iff] at hw2 ⊢; omega)
      rw [coe_removeIsolatedMap, removeIsolated_flipRoot_eq_of_not_ball2 hG hw2,
        ← coe_removeIsolatedMap]; exact hs2 w hw hwnot
  · rintro ⟨hρ_true, hb2, h0⟩
    rw [Set.mem_inter_iff, mem_twoBallEvent_iff, mem_zeroOneShellEvent_iff] at h0
    obtain ⟨_, hs1, hs2⟩ := h0
    rw [Set.mem_inter_iff, mem_twoBallEvent_iff, mem_zeroOneShellEvent_iff]
    refine ⟨fun x hx ↦ ?_, ⟨fun x hxR hx2 ↦ ?_, fun w hw hwnot ↦ ?_⟩⟩
    · have hball_star : ∀ y ∈ hG.ballFinset ρ 2, σ y = omegaStar G ρ y := fun y hy ↦ by
        rcases eq_or_ne y ρ with rfl | hy_ne
        · simpa using hρ_true
        · have hy_dist : G.dist ρ y ≤ 2 := hG.mem_ballFinset_iff.mp hy
          have hgs := hb2 y hy; rw [flipRoot_ne hy_ne] at hgs; rw [hgs]
          rcases Nat.lt_or_eq_of_le hy_dist with hlt | heq2
          · have hdist1 : G.dist ρ y = 1 := by
              have hpos := hG.connected.pos_dist_of_ne hy_ne.symm; omega
            exact ((groundState0_apply_eq_true G ρ y).mpr (by rw [hdist1]; decide)).trans
              ((omegaStar_apply_eq_true G ρ y).mpr (by omega)).symm
          · exact ((groundState0_apply_eq_false G ρ y).mpr (by rw [heq2]; decide)).trans
              ((omegaStar_apply_eq_false G ρ y).mpr (by omega)).symm
      rw [coe_removeIsolatedMap]
      exact removeIsolated_ball2_eq_of_eq hG hdeg (Or.inl rfl) hball_star x hx
    · rw [coe_removeIsolatedMap, ← removeIsolated_flipRoot_eq_of_not_ball2 hG hx2,
        ← coe_removeIsolatedMap]; exact hs1 x hxR hx2
    · have hw2 : w ∉ hG.ballFinset ρ 2 := fun hw2 ↦ hwnot (by
        rw [hG.mem_ballFinset_iff] at hw2 ⊢; omega)
      rw [coe_removeIsolatedMap, ← removeIsolated_flipRoot_eq_of_not_ball2 hG hw2,
        ← coe_removeIsolatedMap]; exact hs2 w hw hwnot

private lemma outerShellPred_depends_on_shell (hG : G.IsTree) [G.LocallyFinite] {ρ : V}
    {R s : ℕ} {σ₁ σ₂ : V → Bool}
    (h : ∀ x ∈ hG.ballFinset ρ (s + 1), x ∉ hG.ballFinset ρ (R + 1) → σ₁ x = σ₂ x) :
    outerShellPred hG ρ R s σ₁ ↔ outerShellPred hG ρ R s σ₂ := by
  have himp : ∀ {τ₁ τ₂ : V → Bool},
      (∀ x ∈ hG.ballFinset ρ (s + 1), x ∉ hG.ballFinset ρ (R + 1) → τ₁ x = τ₂ x) →
      outerShellPred hG ρ R s τ₁ → outerShellPred hG ρ R s τ₂ := fun heq hout w hw hwnot ↦ by
    obtain ⟨hw1, u, hadj, hunot, hu1⟩ := hout w hw hwnot
    have hws1 : w ∈ hG.ballFinset ρ (s + 1) := by rw [hG.mem_ballFinset_iff] at hw ⊢; omega
    have hus1 : u ∈ hG.ballFinset ρ (s + 1) := neighbor_ballFinset_succ hG hw (Or.inr hadj)
    exact ⟨heq w hws1 hwnot ▸ hw1, u, hadj, hunot, heq u hus1 hunot ▸ hu1⟩
  exact ⟨himp h, himp fun x hx1 hx2 ↦ (h x hx1 hx2).symm⟩

private lemma relation_first_second_layer_of_ge (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (hdeg : ∀ x, 2 ≤ G.degree x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {R s : ℕ}
    (hR : 1 ≤ R) (hs : R + 2 ≤ s) :
    ((secondLayerMeasure G p).real
        (twoBallEvent hG ρ (omegaStar G ρ) ∩ zeroOneShellEvent hG ρ (R + 1) s) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (R + 1) s)) /
    ((secondLayerMeasure G p).real
        (twoBallEvent hG ρ (fun _ ↦ false) ∩ zeroOneShellEvent hG ρ (R + 1) s) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (R + 1) s)) =
    (p / (1 - p)) *
      (constrainedFirstLayerMeasure hG ρ p (R + 1)).real
        {ω | ∀ x ∈ hG.ballFinset ρ 2, ω x = groundState0 G ρ x} := by
  classical
  have hden_pos : 0 < (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (R + 1) s) :=
    secondLayerMeasure_zeroOneShellEvent_pos hG ρ hdeg hp (by omega) (by omega)
  rw [div_div_div_cancel_right₀ hden_pos.ne']
  have hp_cc := Set.Ioo_subset_Icc_self hp
  rw [secondLayerMeasure_real_apply G p
      ((measurableSet_twoBallEvent hG ρ _).inter (measurableSet_zeroOneShellEvent hG ρ _ _)),
    secondLayerMeasure_real_apply G p
      ((measurableSet_twoBallEvent hG ρ _).inter (measurableSet_zeroOneShellEvent hG ρ _ _))]
  let B := hG.ballFinset ρ (s + 1)
  let B₁ := hG.ballFinset ρ (R + 1)
  let B₂ := B \ B₁
  have hB₁B : B₁ ⊆ B := fun x hx ↦ by rw [hG.mem_ballFinset_iff] at hx ⊢; omega
  have hdisj : Disjoint B₁ B₂ := Finset.disjoint_sdiff
  have hunion : B₁ ∪ B₂ = B := Finset.union_sdiff_of_subset hB₁B
  have hρB₁ : ρ ∈ B₁ := by rw [hG.mem_ballFinset_iff]; simp
  have hB₂B : B₂ ⊆ B := Finset.sdiff_subset
  let ext₁ (ω₁ : B₁ → Bool) : V → Bool := constrainedExtend hG ρ (R + 1) B₁ ω₁
  let extB (ω : B → Bool) : V → Bool := constrainedExtend hG ρ (s + 1) B ω
  let e : (B → Bool) ≃ (B₁ → Bool) × (B₂ → Bool) :=
    { toFun := fun ω ↦ (fun x ↦ ω ⟨x.1, hB₁B x.2⟩, fun x ↦ ω ⟨x.1, hB₂B x.2⟩)
      invFun := fun q x ↦
        if hx : x.1 ∈ B₁ then q.1 ⟨x.1, hx⟩
        else q.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      left_inv := fun ω ↦ by ext x; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨q₁, q₂⟩ ↦ by
        ext x <;> [simp [x.2]; simp [(Finset.mem_sdiff.mp x.2).2]] }
  let A_fl : Set (B₁ → Bool) := {ω₁ | ∀ x ∈ B₁, removeIsolated G (ext₁ ω₁) x = false}
  let A_gs : Set (B₁ → Bool) := {ω₁ | ∀ x ∈ hG.ballFinset ρ 2, ext₁ ω₁ x = groundState0 G ρ x}
  let A_out : Set (B₂ → Bool) :=
    {ω₂ | outerShellPred hG ρ R s (fun x ↦ if hx : x ∈ B₂ then ω₂ ⟨x, hx⟩ else false)}
  have hpre_zero : removeIsolatedMap G ⁻¹'
      (twoBallEvent hG ρ (fun _ ↦ false) ∩ zeroOneShellEvent hG ρ (R + 1) s) =
      B.restrict ⁻¹' {ω : B → Bool | (e ω).1 ∈ A_fl ∧ (e ω).2 ∈ A_out} := by
    ext σ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, Equiv.coe_fn_mk]
    rw [preimage_zero_inter_shell_iff hG ρ hR hs σ]
    refine and_congr ?_ ?_
    · rw [mem_constrainedFirstLayerEvent_iff]
      have hsp : ProbabilityTheory.spliceConfig B₁ σ (fun _ ↦ true) =
          ext₁ (fun y : B₁ ↦ B.restrict σ ⟨y.1, hB₁B y.2⟩) := by
        ext z; dsimp only [ext₁]
        by_cases hz : z ∈ B₁
        · rw [ProbabilityTheory.spliceConfig_of_mem hz, constrainedExtend_of_mem hG _ hz]; rfl
        · rw [ProbabilityTheory.spliceConfig_of_notMem hz,
            constrainedExtend_of_notMem_notMem hG _ hz hz]
      rw [hsp]; rfl
    · refine outerShellPred_depends_on_shell hG fun x hxB hxB₁ ↦ ?_
      have hx2 : x ∈ B₂ := Finset.mem_sdiff.mpr ⟨hxB, hxB₁⟩
      change σ x = if hx : x ∈ B₂ then σ x else false; simp [hx2]
  let flipB₁ (ω₁ : B₁ → Bool) : B₁ → Bool :=
    fun x ↦ if x.1 = ρ then !(ω₁ ⟨ρ, hρB₁⟩) else ω₁ x
  have hpre_star : removeIsolatedMap G ⁻¹'
      (twoBallEvent hG ρ (omegaStar G ρ) ∩ zeroOneShellEvent hG ρ (R + 1) s) =
      B.restrict ⁻¹' {ω : B → Bool | ω ⟨ρ, hB₁B hρB₁⟩ = true ∧
        flipB₁ (e ω).1 ∈ A_fl ∧ flipB₁ (e ω).1 ∈ A_gs ∧ (e ω).2 ∈ A_out} := by
    ext σ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, Equiv.coe_fn_mk]
    rw [preimage_omegaStar_inter_shell_iff hG ρ hdeg hR σ,
      preimage_zero_inter_shell_iff hG ρ hR hs (flipRoot ρ σ)]
    have hfl_iff : flipRoot ρ σ ∈ constrainedFirstLayerEvent hG ρ (R + 1) ↔
        flipB₁ (fun x : B₁ ↦ B.restrict σ ⟨x.1, hB₁B x.2⟩) ∈ A_fl := by
      rw [mem_constrainedFirstLayerEvent_iff]
      have hsp : ProbabilityTheory.spliceConfig B₁ (flipRoot ρ σ) (fun _ ↦ true) =
          ext₁ (flipB₁ (fun y : B₁ ↦ B.restrict σ ⟨y.1, hB₁B y.2⟩)) := by
        ext z; dsimp only [ext₁]
        by_cases hz : z ∈ B₁
        · rw [ProbabilityTheory.spliceConfig_of_mem hz, constrainedExtend_of_mem hG _ hz]
          by_cases hzρ : z = ρ
          · subst hzρ; simp [flipRoot_self, flipB₁]
          · simp [flipRoot_ne hzρ, flipB₁, hzρ]
        · rw [ProbabilityTheory.spliceConfig_of_notMem hz,
            constrainedExtend_of_notMem_notMem hG _ hz hz]
      rw [hsp]; rfl
    have hgs_iff : (∀ x ∈ hG.ballFinset ρ 2, flipRoot ρ σ x = groundState0 G ρ x) ↔
        flipB₁ (fun x : B₁ ↦ B.restrict σ ⟨x.1, hB₁B x.2⟩) ∈ A_gs := by
      refine forall₂_congr fun x hx2 ↦ ?_
      have hx1 : x ∈ B₁ := by rw [hG.mem_ballFinset_iff] at hx2 ⊢; omega
      change (flipRoot ρ σ x = groundState0 G ρ x) ↔
        (ext₁ (flipB₁ (fun y : B₁ ↦ σ y.1)) x = groundState0 G ρ x)
      by_cases hxρ : x = ρ
      · subst hxρ; simp [flipRoot_self, flipB₁, ext₁, hx1]
      · simp [flipRoot_ne hxρ, flipB₁, hxρ, ext₁, hx1]
    have hout_iff : outerShellPred hG ρ R s (flipRoot ρ σ) ↔
        (fun x : B₂ ↦ B.restrict σ ⟨x.1, hB₂B x.2⟩) ∈ A_out := by
      refine outerShellPred_depends_on_shell hG fun x hxB hxB₁ ↦ ?_
      have hxρ : x ≠ ρ := fun heq ↦ hxB₁ (by subst heq; exact hρB₁)
      have hx2 : x ∈ B₂ := Finset.mem_sdiff.mpr ⟨hxB, hxB₁⟩
      change flipRoot ρ σ x = if hx : x ∈ B₂ then σ x else false
      simp [flipRoot_ne hxρ, hx2]
    rw [hfl_iff, hgs_iff, hout_iff]; tauto
  rw [hpre_star, hpre_zero,
    bernoulliField_real_preimage_restrict hG ρ hp_cc (s + 1),
    bernoulliField_real_preimage_restrict hG ρ hp_cc (s + 1)]
  let W₁ (ω₁ : B₁ → Bool) : ℝ := bernoulliWeight p B₁ (ext₁ ω₁)
  let W₂ (ω₂ : B₂ → Bool) : ℝ :=
    bernoulliWeight p B₂ (fun x ↦ if hx : x ∈ B₂ then ω₂ ⟨x, hx⟩ else false)
  have hW_split : ∀ ω : B → Bool,
      bernoulliWeight p B (extB ω) = W₁ (e ω).1 * W₂ (e ω).2 := fun ω ↦ by
    have hbu := bernoulliWeight_union p hdisj (extB ω)
    rw [hunion] at hbu; rw [hbu]; congr 1
    · refine bernoulliWeight_congr p fun x hx ↦ ?_; simp [extB, ext₁, hx, hB₁B hx, e]
    · refine bernoulliWeight_congr p fun x hx ↦ ?_
      change extB ω x = if hx' : x ∈ B₂ then (e ω).2 ⟨x, hx'⟩ else false
      simp [extB, hx, hB₂B hx, e]
  let S_out : ℝ := ∑ ω₂ : B₂ → Bool, A_out.indicator W₂ ω₂
  have hS_out_pos : 0 < S_out := by
    let ω₂₀ : B₂ → Bool := fun x ↦ decide (x.1 ∈ hG.ballFinset ρ (s + 1) ∧ x.1 ∉ B₁)
    have hω₂₀ : ω₂₀ ∈ A_out := fun w hw hwnot ↦ by
      have hws1 : w ∈ hG.ballFinset ρ (s + 1) := by rw [hG.mem_ballFinset_iff] at hw ⊢; omega
      have hwB₂ : w ∈ B₂ := Finset.mem_sdiff.mpr ⟨hws1, hwnot⟩
      obtain ⟨c, hadj, hclen⟩ := exists_child_of_not_ballFinset_ge_one hG hdeg (by omega) hwnot
      have hcs1 : c ∈ hG.ballFinset ρ (s + 1) := by rw [hG.mem_ballFinset_iff] at hw ⊢; omega
      have hcB₁ : c ∉ B₁ := by rw [hG.mem_ballFinset_iff] at hwnot ⊢; omega
      have hcB₂ : c ∈ B₂ := Finset.mem_sdiff.mpr ⟨hcs1, hcB₁⟩
      have hw_true : ω₂₀ ⟨w, hwB₂⟩ = true := decide_eq_true ⟨hws1, hwnot⟩
      have hc_true : ω₂₀ ⟨c, hcB₂⟩ = true := decide_eq_true ⟨hcs1, hcB₁⟩
      exact ⟨by simp [hwB₂, hw_true], c, hadj, hcB₁, by simp [hcB₂, hc_true]⟩
    have hterm : 0 < A_out.indicator W₂ ω₂₀ := by
      rw [Set.indicator_of_mem hω₂₀]; exact bernoulliWeight_pos hp B₂ _
    refine lt_of_lt_of_le hterm (Finset.single_le_sum (fun ω₂ _ ↦ ?_) (Finset.mem_univ ω₂₀))
    exact Set.indicator_nonneg (fun _ _ ↦ bernoulliWeight_nonneg hp_cc B₂ _) _
  let S_fl : ℝ := ∑ ω₁ : B₁ → Bool, A_fl.indicator W₁ ω₁
  let S_gs : ℝ := ∑ ω₁ : B₁ → Bool, (A_gs ∩ A_fl).indicator W₁ ω₁
  have hzero_eq : (∑ ω : B → Bool, {ω : B → Bool | (e ω).1 ∈ A_fl ∧ (e ω).2 ∈ A_out}.indicator
      (fun ω ↦ bernoulliWeight p B (extB ω)) ω) = S_fl * S_out := by
    rw [← Equiv.sum_comp e.symm]
    simp_rw [hW_split, Fintype.sum_prod_type, Set.indicator_apply, Set.mem_ofPred_eq,
      e.apply_symm_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
    by_cases h1 : ω₁ ∈ A_fl <;> by_cases h2 : ω₂ ∈ A_out <;> simp [h1, h2]
  have hW₁_flip : ∀ ω₁ : B₁ → Bool, ω₁ ⟨ρ, hρB₁⟩ = false →
      W₁ (flipB₁ ω₁) = (p / (1 - p)) * W₁ ω₁ := by
    intro ω₁ hωρ
    have hp1 : 1 - p ≠ 0 := by linarith [hp.2]
    let B₁' := B₁.erase ρ
    have hB₁_eq : B₁ = insert ρ B₁' := (Finset.insert_erase hρB₁).symm
    have hρnot : ρ ∉ B₁' := Finset.notMem_erase ρ B₁
    have hprod_eq : (∏ x ∈ B₁', if ext₁ (flipB₁ ω₁) x then p else 1 - p) =
        ∏ x ∈ B₁', if ext₁ ω₁ x then p else 1 - p := Finset.prod_congr rfl fun x hx ↦ by
      have hxρ := (Finset.mem_erase.mp hx).1; have hx1 := (Finset.mem_erase.mp hx).2
      rw [show ext₁ (flipB₁ ω₁) x = ext₁ ω₁ x by dsimp [ext₁]; simp [hx1, flipB₁, hxρ]]
    simp only [W₁, bernoulliWeight_def]
    rw [hB₁_eq, Finset.prod_insert hρnot, Finset.prod_insert hρnot]
    have h1 : ext₁ (flipB₁ ω₁) ρ = true := by
      dsimp [ext₁]; rw [constrainedExtend_of_mem hG _ hρB₁]; simp [flipB₁, hωρ]
    have h2 : ext₁ ω₁ ρ = false := by
      dsimp [ext₁]; rw [constrainedExtend_of_mem hG _ hρB₁]; exact hωρ
    rw [h1, h2, hprod_eq]; simp only [↓reduceIte, Bool.false_eq_true]; field_simp [hp1]
  have hstar_eq : (∑ ω : B → Bool, {ω : B → Bool | ω ⟨ρ, hB₁B hρB₁⟩ = true ∧
      flipB₁ (e ω).1 ∈ A_fl ∧ flipB₁ (e ω).1 ∈ A_gs ∧ (e ω).2 ∈ A_out}.indicator
      (fun ω ↦ bernoulliWeight p B (extB ω)) ω) = ((p / (1 - p)) * S_gs) * S_out := by
    rw [← Equiv.sum_comp e.symm]; simp_rw [hW_split, Fintype.sum_prod_type]
    have hflip_inv : ∀ ω₁, flipB₁ (flipB₁ ω₁) = ω₁ := fun ω₁ ↦ by
      ext x; by_cases hx : x.1 = ρ
      · have h : x = ⟨ρ, hρB₁⟩ := Subtype.ext hx; subst h; simp [flipB₁]
      · simp [flipB₁, hx]
    let eFlip : (B₁ → Bool) ≃ (B₁ → Bool) := ⟨flipB₁, flipB₁, hflip_inv, hflip_inv⟩
    rw [← Equiv.sum_comp eFlip]
    have hterm : ∀ (ω₁ : B₁ → Bool) (ω₂ : B₂ → Bool),
        {ω : B → Bool | ω ⟨ρ, hB₁B hρB₁⟩ = true ∧ flipB₁ (e ω).1 ∈ A_fl ∧
          flipB₁ (e ω).1 ∈ A_gs ∧ (e ω).2 ∈ A_out}.indicator
          (fun ω ↦ W₁ (e ω).1 * W₂ (e ω).2) (e.symm (eFlip ω₁, ω₂)) =
        ((p / (1 - p)) * (A_gs ∩ A_fl).indicator W₁ ω₁) * A_out.indicator W₂ ω₂ := by
      intro ω₁ ω₂
      have he1 : (e (e.symm (eFlip ω₁, ω₂))).1 = flipB₁ ω₁ :=
        congrArg Prod.fst (e.apply_symm_apply (eFlip ω₁, ω₂))
      have he2 : (e (e.symm (eFlip ω₁, ω₂))).2 = ω₂ :=
        congrArg Prod.snd (e.apply_symm_apply (eFlip ω₁, ω₂))
      have hcoord : (e.symm (eFlip ω₁, ω₂)) ⟨ρ, hB₁B hρB₁⟩ = !(ω₁ ⟨ρ, hρB₁⟩) := by
        simp [e, hρB₁, eFlip, flipB₁]
      have hflip2 := hflip_inv ω₁
      by_cases hcond : ω₁ ∈ A_gs ∩ A_fl
      · have hωρ : ω₁ ⟨ρ, hρB₁⟩ = false := by
          have hgs := hcond.1 ρ (by rw [hG.mem_ballFinset_iff]; simp)
          dsimp [ext₁] at hgs; rwa [constrainedExtend_of_mem hG _ hρB₁, groundState0_root] at hgs
        by_cases h2 : ω₂ ∈ A_out
        · have hmem : e.symm (eFlip ω₁, ω₂) ∈ {ω : B → Bool | ω ⟨ρ, hB₁B hρB₁⟩ = true ∧
              flipB₁ (e ω).1 ∈ A_fl ∧ flipB₁ (e ω).1 ∈ A_gs ∧ (e ω).2 ∈ A_out} := by
            simp only [Set.mem_ofPred_eq, hcoord, he1, he2, hflip2, hωρ, Bool.not_false]
            exact ⟨trivial, hcond.2, hcond.1, h2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hcond, Set.indicator_of_mem h2,
            he1, he2, hW₁_flip ω₁ hωρ]
        · rw [Set.indicator_of_notMem (by
              simp only [Set.mem_ofPred_eq, he2]; exact fun h ↦ h2 h.2.2.2),
            Set.indicator_of_notMem h2]; ring
      · rw [Set.indicator_of_notMem (by
            simp only [Set.mem_ofPred_eq, he1, hflip2]; exact fun h ↦ hcond ⟨h.2.2.1, h.2.1⟩),
          Set.indicator_of_notMem hcond]; ring
    simp_rw [hterm, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    simp [S_gs, S_out]
  rw [hstar_eq, hzero_eq, mul_div_mul_right _ _ hS_out_pos.ne']
  have hfl_meas : (constrainedFirstLayerMeasure hG ρ p (R + 1)).real
      {ω | ∀ x ∈ hG.ballFinset ρ 2, ω x = groundState0 G ρ x} = S_gs / S_fl := by
    have hpre_gs : {ω : V → Bool | ∀ x ∈ hG.ballFinset ρ 2, ω x = groundState0 G ρ x} =
        B₁.restrict ⁻¹' A_gs := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, A_gs]
      refine forall₂_congr fun x hx2 ↦ ?_
      have hx1 : x ∈ B₁ := by rw [hG.mem_ballFinset_iff] at hx2 ⊢; omega
      change (ω x = groundState0 G ρ x) ↔ (ext₁ (B₁.restrict ω) x = groundState0 G ρ x)
      dsimp [ext₁]; rw [constrainedExtend_of_mem hG _ hx1]; rfl
    rw [hpre_gs, constrainedFirstLayerMeasure_real_preimage_restrict hG ρ hp (R + 1) A_gs]
    congr 1; rw [constrainedPartition_def]
  rw [hfl_meas, mul_div_assoc']

/-- Exact ratio identity relating second-layer conditional probabilities on the shell event
`0'_{B_{R+1} \ B_2} 1'_{B_{R+2} \ B_{R+1}}` to the constrained first-layer measure on `B_{R+1}`. -/
theorem relation_first_second_layer (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (hdeg : ∀ x, 2 ≤ G.degree x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {R : ℕ}
    (hR : 1 ≤ R) :
    ((secondLayerMeasure G p).real
        (twoBallEvent hG ρ (omegaStar G ρ) ∩ zeroOneShellEvent hG ρ (R + 1) (R + 2)) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (R + 1) (R + 2))) /
    ((secondLayerMeasure G p).real
        (twoBallEvent hG ρ (fun _ ↦ false) ∩ zeroOneShellEvent hG ρ (R + 1) (R + 2)) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (R + 1) (R + 2))) =
    (p / (1 - p)) *
      (constrainedFirstLayerMeasure hG ρ p (R + 1)).real
        {ω | ∀ x ∈ hG.ballFinset ρ 2, ω x = groundState0 G ρ x} :=
  relation_first_second_layer_of_ge hG ρ hdeg hp hR le_rfl

/-- Exact ratio identity relating second-layer conditional probabilities on the two-shell event
`0'_{B_{R+1} \ B_2} 1'_{B_{R+3} \ B_{R+1}}` to the constrained first-layer measure on `B_{R+1}`. -/
theorem relation_first_second_layer_twoShell (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (hdeg : ∀ x, 2 ≤ G.degree x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {R : ℕ}
    (hR : 1 ≤ R) :
    ((secondLayerMeasure G p).real
        (twoBallEvent hG ρ (omegaStar G ρ) ∩ zeroOneShellEvent hG ρ (R + 1) (R + 3)) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (R + 1) (R + 3))) /
    ((secondLayerMeasure G p).real
        (twoBallEvent hG ρ (fun _ ↦ false) ∩ zeroOneShellEvent hG ρ (R + 1) (R + 3)) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (R + 1) (R + 3))) =
    (p / (1 - p)) *
      (constrainedFirstLayerMeasure hG ρ p (R + 1)).real
        {ω | ∀ x ∈ hG.ballFinset ρ 2, ω x = groundState0 G ρ x} :=
  relation_first_second_layer_of_ge hG ρ hdeg hp hR (by omega)

end RelationFirstSecondLayer

end Papers.arxiv_2304_03102
