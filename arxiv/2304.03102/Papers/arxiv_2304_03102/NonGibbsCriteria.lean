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

public import Papers.arxiv_2304_03102.TwoLayerBridge

/-!
# Extremal Specification Bounds and Non-Gibbsianness Reduction

Extremal specification bounds `aR` and `bR`, DLR conditional-probability sandwiches, the uniform
strictly positive lower bound `bR_ge_const`, quasilocal ratio convergence `aR / bR → 1`, and the
conditional non-Gibbsianness criterion `not_isQuasilocallyGibbsOn_of_firstLayer_bound` under
standard Lean axioms.

## Main declarations

- `aR`, `bR`, `aR_def`, `bR_def`: lower and upper extremal specification probabilities over
  `zeroBandEvent hG ρ R`.
- `aR_le_cond_le_bR_zeroOneShell`, `ineq_aR_le_cond`, `cond_le_bR`: DLR extremal sandwich bounds
  on `0'-1'` shells.
- `bR_ge_const`: uniform strictly positive lower bound on `bR` independent of `R` and `γ`.
- `isCofinalExhaustion_ballFinset_two_mul`, `tendsto_aR_div_bR_eq_one`: cofinality of even balls
  and quasilocal convergence `a_R / b_R → 1`.
- `not_isQuasilocallyGibbsOn_of_firstLayer_bound`: non-Gibbsianness of `secondLayerMeasure G p`
  implied by uniform first-layer disagreement bounds on `B_2(ρ)`.

## Source correspondence

Formalizes the extremal specification estimates and non-Gibbsianness reduction in Section 3
(`sec: Two-layer representation`, Theorem 1(b) conditional on Proposition 1) and the uniform
positive lower bound in Appendix Remark 2 (`rk: boundedfrombelow`) of
`main.tex` (`arXiv:2304.03102`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

section ExtremalBounds

variable {V : Type*} {G : SimpleGraph V}

/-- Lower extremal specification probability `a_R(η')` over configurations matching `0'` on
`B_{2R} \ B_2`. -/
noncomputable def aR (γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G))
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) (η' : V → Bool) : ℝ :=
  sInf ((fun ξ' ↦ (γ (hG.ballFinset ρ 2) ξ').real (twoBallEvent hG ρ η')) ''
    zeroBandEvent hG ρ R)

/-- Definitional unfolding of `aR`. -/
theorem aR_def (γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G))
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) (η' : V → Bool) :
    aR γ hG ρ R η' =
      sInf ((fun ξ' ↦ (γ (hG.ballFinset ρ 2) ξ').real (twoBallEvent hG ρ η')) ''
        zeroBandEvent hG ρ R) := by rfl

/-- Upper extremal specification probability `b_R(η')` over configurations matching `0'` on
`B_{2R} \ B_2`. -/
noncomputable def bR (γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G))
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) (η' : V → Bool) : ℝ :=
  sSup ((fun ξ' ↦ (γ (hG.ballFinset ρ 2) ξ').real (twoBallEvent hG ρ η')) ''
    zeroBandEvent hG ρ R)

/-- Definitional unfolding of `bR`. -/
theorem bR_def (γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G))
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) (η' : V → Bool) :
    bR γ hG ρ R η' =
      sSup ((fun ξ' ↦ (γ (hG.ballFinset ρ 2) ξ').real (twoBallEvent hG ρ η')) ''
        zeroBandEvent hG ρ R) := by rfl

private lemma aR_nonneg (γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G))
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) (η' : V → Bool) :
    0 ≤ aR γ hG ρ R η' := by
  rw [aR_def]; exact Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg)

private lemma aR_le_bR (γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G))
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) [IsMarkovKernel (γ (hG.ballFinset ρ 2))]
    (R : ℕ) (η' : V → Bool) : aR γ hG ρ R η' ≤ bR γ hG ρ R η' := by
  rw [aR_def, bR_def]
  obtain ⟨ξ₀, hξ₀⟩ := zeroBandEvent_nonempty hG ρ R
  have hbddB : BddBelow ((fun ξ' ↦ (γ (hG.ballFinset ρ 2) ξ').real
      (twoBallEvent hG ρ η')) '' zeroBandEvent hG ρ R) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
  have hbddA : BddAbove ((fun ξ' ↦ (γ (hG.ballFinset ρ 2) ξ').real
      (twoBallEvent hG ρ η')) '' zeroBandEvent hG ρ R) :=
    ⟨1, by
      rintro _ ⟨ξ', _, rfl⟩
      simpa [measureReal_def] using
        ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := γ (hG.ballFinset ρ 2) ξ'))⟩
  exact (csInf_le hbddB ⟨ξ₀, hξ₀, rfl⟩).trans (le_csSup hbddA ⟨ξ₀, hξ₀, rfl⟩)

/-- General DLR extremal sandwich `a_R ≤ μ'(A | S_{r,s}) ≤ b_R` for any `0'-1'` shell with
`max 2 (2 * R) ≤ r < s`. -/
theorem aR_le_cond_le_bR_zeroOneShell
    (γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G))
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) [IsMarkovKernel (γ (hG.ballFinset ρ 2))]
    (hdeg : ∀ x, 2 ≤ G.degree x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hdlr : IsVolDLRCompatibleOn (secondLayerSpace G) γ (secondLayerMeasure G p))
    {R r s : ℕ} (hRr : 2 * R ≤ r) (hr : 2 ≤ r) (hrs : r < s) (η' : V → Bool) :
    aR γ hG ρ R η' ≤
      (secondLayerMeasure G p).real (twoBallEvent hG ρ η' ∩ zeroOneShellEvent hG ρ r s) /
        (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ r s) ∧
      (secondLayerMeasure G p).real (twoBallEvent hG ρ η' ∩ zeroOneShellEvent hG ρ r s) /
        (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ r s) ≤
      bR γ hG ρ R η' := by
  have hA := measurableSet_twoBallEvent hG ρ η'
  have hB := measurableSet_cylinderEventsOn_compl_zeroOneShellEvent hG ρ hr s
  have hB_pos := secondLayerMeasure_zeroOneShellEvent_pos hG ρ hdeg hp (by omega) hrs
  have ⟨hlow, hupp⟩ := hdlr.sInf_le_cond_le_sSup hA hB hB_pos
  have hsub := zeroOneShellEvent_subset_zeroBandEvent hG ρ hRr (s := s)
  have hne : (zeroOneShellEvent hG ρ r s).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hB_pos
    exact lt_irrefl 0 hB_pos
  have hbddB : BddBelow ((fun ξ' ↦ (γ (hG.ballFinset ρ 2) ξ').real
      (twoBallEvent hG ρ η')) '' zeroBandEvent hG ρ R) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
  have hbddA : BddAbove ((fun ξ' ↦ (γ (hG.ballFinset ρ 2) ξ').real
      (twoBallEvent hG ρ η')) '' zeroBandEvent hG ρ R) :=
    ⟨1, by
      rintro _ ⟨ξ', _, rfl⟩
      simpa [measureReal_def] using
        ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := γ (hG.ballFinset ρ 2) ξ'))⟩
  have him_sub := Set.image_mono (f := fun ξ' ↦ (γ (hG.ballFinset ρ 2) ξ').real
    (twoBallEvent hG ρ η')) hsub
  rw [aR_def, bR_def]
  exact ⟨(csInf_le_csInf hbddB (hne.image _) him_sub).trans hlow,
    hupp.trans (csSup_le_csSup hbddA (hne.image _) him_sub)⟩

/-- Lower DLR bound `a_R(η') ≤ μ'_p(η'_{B_2} | 0'_{B_{2R+1}\B_2} 1'_{B_{2R+2}\B_{2R+1}})`. -/
theorem ineq_aR_le_cond (γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G))
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) [IsMarkovKernel (γ (hG.ballFinset ρ 2))]
    (hdeg : ∀ x, 2 ≤ G.degree x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hdlr : IsVolDLRCompatibleOn (secondLayerSpace G) γ (secondLayerMeasure G p))
    {R : ℕ} (hR : 1 ≤ R) (η' : V → Bool) :
    aR γ hG ρ R η' ≤
      (secondLayerMeasure G p).real
          (twoBallEvent hG ρ η' ∩ zeroOneShellEvent hG ρ (2 * R + 1) (2 * R + 2)) /
        (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (2 * R + 1) (2 * R + 2)) :=
  (aR_le_cond_le_bR_zeroOneShell γ hG ρ hdeg hp hdlr (by omega) (by omega) (by omega) η').1

/-- Upper DLR bound `μ'_p(η'_{B_2} | 0'_{B_{2R}\B_2} 1'_{B_{2R+2}\B_{2R}}) ≤ b_R(η')`. -/
theorem cond_le_bR (γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G))
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) [IsMarkovKernel (γ (hG.ballFinset ρ 2))]
    (hdeg : ∀ x, 2 ≤ G.degree x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hdlr : IsVolDLRCompatibleOn (secondLayerSpace G) γ (secondLayerMeasure G p))
    {R : ℕ} (hR : 1 ≤ R) (η' : V → Bool) :
    (secondLayerMeasure G p).real
        (twoBallEvent hG ρ η' ∩ zeroOneShellEvent hG ρ (2 * R) (2 * R + 2)) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (2 * R) (2 * R + 2)) ≤
    bR γ hG ρ R η' :=
  (aR_le_cond_le_bR_zeroOneShell γ hG ρ hdeg hp hdlr le_rfl (by omega) (by omega) η').2

/-- For `η' ∈ {omegaStar G ρ, 0}`, the upper extremal specification probability `b_R(η')` is
bounded below by a strictly positive constant independent of `R ≥ 2` and the compatible
specification `γ`. -/
theorem bR_ge_const (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (hdeg : ∀ x, 2 ≤ G.degree x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∀ (γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G))
      [IsMarkovKernel (γ (hG.ballFinset ρ 2))],
      IsVolDLRCompatibleOn (secondLayerSpace G) γ (secondLayerMeasure G p) →
      ∀ (η' : V → Bool), (η' = omegaStar G ρ ∨ η' = fun _ ↦ false) →
      ∀ R : ℕ, 2 ≤ R → c ≤ bR γ hG ρ R η' := by
  classical
  let B2 := hG.ballFinset ρ 2
  let w_min := min (bernoulliWeight p B2 (omegaStar G ρ)) (bernoulliWeight p B2 (fun _ ↦ false))
  have hw_min_pos : 0 < w_min :=
    lt_min (bernoulliWeight_pos hp B2 _) (bernoulliWeight_pos hp B2 _)
  let c : ℝ := 1 / (1 + 1 / w_min)
  refine ⟨c, by positivity, fun γ _ hdlr η' hη' R hR ↦ ?_⟩
  let A := twoBallEvent hG ρ η'
  let B' := zeroOneShellEvent hG ρ (2 * R) (2 * R + 2)
  have hcond := cond_le_bR γ hG ρ hdeg hp hdlr (by omega : 1 ≤ R) η'
  have hden_pos := secondLayerMeasure_twoBall_inter_zeroOneShell_pos hG ρ hdeg hp
    (by omega : 2 ≤ 2 * R) (by omega : 2 * R < 2 * R + 2) hη'
  have hA_meas := measurableSet_twoBallEvent hG ρ η'
  have hB'_meas := measurableSet_zeroOneShellEvent hG ρ (2 * R) (2 * R + 2)
  have hp_cc := Set.Ioo_subset_Icc_self hp
  have hsplit : (secondLayerMeasure G p).real B' =
      (secondLayerMeasure G p).real (A ∩ B') + (secondLayerMeasure G p).real (Aᶜ ∩ B') := by
    have hm := measure_inter_add_sdiff (μ := secondLayerMeasure G p) B' hA_meas
    rw [Set.inter_comm B' A, Set.sdiff_eq_compl_inter] at hm
    have hto := congrArg ENNReal.toReal hm
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), eq_comm] at hto
  let B_all := hG.ballFinset ρ (2 * R + 2)
  let B_mid := hG.ballFinset ρ (2 * R) \ B2
  let B_out := B_all \ hG.ballFinset ρ (2 * R)
  have hB2_sub : B2 ⊆ hG.ballFinset ρ (2 * R) := fun x hx ↦ by
    rw [hG.mem_ballFinset_iff] at hx ⊢; omega
  have hB2R_sub : hG.ballFinset ρ (2 * R) ⊆ B_all := fun x hx ↦ by
    rw [hG.mem_ballFinset_iff] at hx ⊢; omega
  have hdisj12 : Disjoint B2 B_mid := Finset.disjoint_sdiff
  have hunion12 : B2 ∪ B_mid = hG.ballFinset ρ (2 * R) := Finset.union_sdiff_of_subset hB2_sub
  have hdisj_all : Disjoint (B2 ∪ B_mid) B_out := by rw [hunion12]; exact Finset.disjoint_sdiff
  have hunion_all : B2 ∪ B_mid ∪ B_out = B_all := by
    rw [hunion12]; exact Finset.union_sdiff_of_subset hB2R_sub
  have hB2_all := hB2_sub.trans hB2R_sub
  have hBmid_all : B_mid ⊆ B_all := Finset.sdiff_subset.trans hB2R_sub
  have hBout_all : B_out ⊆ B_all := Finset.sdiff_subset
  let e : (B_all → Bool) ≃ (B2 → Bool) × (B_mid → Bool) × (B_out → Bool) :=
    { toFun := fun ω ↦ (fun x ↦ ω ⟨x.1, hB2_all x.2⟩,
        fun x ↦ ω ⟨x.1, hBmid_all x.2⟩, fun x ↦ ω ⟨x.1, hBout_all x.2⟩)
      invFun := fun q x ↦
        if h1 : x.1 ∈ B2 then q.1 ⟨x.1, h1⟩
        else if h2 : x.1 ∈ B_mid then q.2.1 ⟨x.1, h2⟩
        else q.2.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, fun h2R ↦
          h2 (Finset.mem_sdiff.mpr ⟨h2R, h1⟩)⟩⟩
      left_inv := fun ω ↦ by ext x; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨q₁, q₂, q₃⟩ ↦ by
        ext x <;> [simp [x.2]; simp [(Finset.mem_sdiff.mp x.2).2]; (
          have hx2R : x.1 ∉ hG.ballFinset ρ (2 * R) := (Finset.mem_sdiff.mp x.2).2
          have hx2 : x.1 ∉ B2 := fun h ↦ hx2R (hB2_sub h)
          have hxmid : x.1 ∉ B_mid := fun h ↦ hx2R (Finset.mem_sdiff.mp h).1
          simp [hx2, hxmid])] }
  let ext (ω₁ : B2 → Bool) (ω₂ : B_mid → Bool) : V → Bool := fun x ↦
    if hx1 : x ∈ B2 then ω₁ ⟨x, hx1⟩ else if hx2 : x ∈ B_mid then ω₂ ⟨x, hx2⟩ else true
  have hshell_out_iff : ∀ σ : V → Bool,
      (∀ w ∈ B_out, removeIsolated G σ w = true) ↔ ∀ w ∈ B_out, σ w = true := fun σ ↦ by
    refine ⟨fun h w hw ↦ ((removeIsolated_apply_eq_true G σ w).mp (h w hw)).1, fun h w hw ↦ ?_⟩
    obtain ⟨hw_all, hw_not⟩ := Finset.mem_sdiff.mp hw
    have hw_gt : 2 * R < G.vertexLength ρ w := by rw [hG.mem_ballFinset_iff] at hw_not; omega
    have hw_le : G.vertexLength ρ w ≤ 2 * R + 2 := hG.mem_ballFinset_iff.mp hw_all
    have hw_ne : w ≠ ρ := by rintro rfl; simp at hw_gt
    rw [removeIsolated_apply_eq_true]; refine ⟨h w hw, ?_⟩
    rcases Nat.lt_or_eq_of_le hw_le with hlt | heq
    · obtain ⟨u, hadj, hulen⟩ := exists_child_of_not_ballFinset_ge_one hG hdeg (by omega) hw_not
      exact ⟨u, hadj, h u (Finset.mem_sdiff.mpr
        ⟨by rw [hG.mem_ballFinset_iff]; omega, by rw [hG.mem_ballFinset_iff]; omega⟩)⟩
    · let v := hG.treeParent ρ w
      have hv_child := hG.isChild_treeParent hw_ne; have hlen := hv_child.vertexLength_eq
      exact ⟨v, hv_child.adj.symm, h v (Finset.mem_sdiff.mpr ⟨by
        rw [hG.mem_ballFinset_iff]; dsimp [v]; omega,
        by rw [hG.mem_ballFinset_iff]; dsimp [v]; omega⟩)⟩
  let P_ball (ω₁ : B2 → Bool) (ω₂ : B_mid → Bool) : Prop :=
    ∀ x ∈ B2, removeIsolated G (ext ω₁ ω₂) x = η' x
  let P_mid (ω₁ : B2 → Bool) (ω₂ : B_mid → Bool) : Prop :=
    ∀ x ∈ B_mid, removeIsolated G (ext ω₁ ω₂) x = false
  have hT_restrict_eq : ∀ (σ : V → Bool), (∀ w ∈ B_out, σ w = true) →
      ∀ x ∈ hG.ballFinset ρ (2 * R),
        removeIsolated G σ x = removeIsolated G (ext (e (B_all.restrict σ)).1
          (e (B_all.restrict σ)).2.1) x := fun σ hout x hx ↦
    removeIsolated_depends_on_closedNeighbor G fun y hy ↦ by
      have hy_all : y ∈ B_all := by
        have h1 := neighbor_ballFinset_succ hG hx (by
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Or.inl rfl
          · exact Or.inr ((G.mem_neighborFinset x y).mp hy'))
        rw [hG.mem_ballFinset_iff] at h1 ⊢; omega
      by_cases hy1 : y ∈ B2
      · change σ y = ext _ _ y; simp [ext, hy1, e]
      · by_cases hy2 : y ∈ B_mid
        · change σ y = ext _ _ y; simp [ext, hy1, hy2, e]
        · have hy_out : y ∈ B_out := Finset.mem_sdiff.mpr
            ⟨hy_all, fun h2R ↦ hy2 (Finset.mem_sdiff.mpr ⟨h2R, hy1⟩)⟩
          simpa [ext, hy1, hy2] using hout y hy_out
  have hpre_B' : removeIsolatedMap G ⁻¹' B' = B_all.restrict ⁻¹' {ω : B_all → Bool |
      P_mid (e ω).1 (e ω).2.1 ∧ ∀ w : B_out, (e ω).2.2 w = true} := by
    ext σ; simp only [Set.mem_preimage, mem_zeroOneShellEvent_iff, coe_removeIsolatedMap,
      Set.mem_ofPred_eq, B']
    have hiff : (∀ w ∈ B_all, w ∉ hG.ballFinset ρ (2 * R) → removeIsolated G σ w = true) ↔
        ∀ w ∈ B_out, removeIsolated G σ w = true :=
      ⟨fun h w hw ↦ h w (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hw).2,
       fun h w hw1 hw2 ↦ h w (Finset.mem_sdiff.mpr ⟨hw1, hw2⟩)⟩
    have hσ_out := hiff.trans (hshell_out_iff σ)
    have hsub_iff : (∀ w ∈ B_out, σ w = true) ↔
        ∀ w : B_out, (e (B_all.restrict σ)).2.2 w = true :=
      ⟨fun h w ↦ h w.1 w.2, fun h w hw ↦ h ⟨w, hw⟩⟩
    constructor
    · rintro ⟨hmid, hout⟩; have hout' := hσ_out.mp hout
      refine ⟨fun x hx ↦ ?_, hsub_iff.mp hout'⟩
      have hx_mem := Finset.mem_sdiff.mp hx
      rw [← hT_restrict_eq σ hout' x hx_mem.1]; exact hmid x hx_mem.1 hx_mem.2
    · rintro ⟨hmid, hout'⟩; have houtσ := hsub_iff.mpr hout'
      refine ⟨fun x hx hx2 ↦ ?_, hσ_out.mpr houtσ⟩
      rw [hT_restrict_eq σ houtσ x hx]; exact hmid x (Finset.mem_sdiff.mpr ⟨hx, hx2⟩)
  have hpre_den : removeIsolatedMap G ⁻¹' (A ∩ B') = B_all.restrict ⁻¹' {ω : B_all → Bool |
      P_ball (e ω).1 (e ω).2.1 ∧ P_mid (e ω).1 (e ω).2.1 ∧
        ∀ w : B_out, (e ω).2.2 w = true} := by
    ext σ; have hB' := congrArg (σ ∈ ·) hpre_B'
    simp only [Set.mem_inter_iff, Set.mem_preimage, mem_twoBallEvent_iff, coe_removeIsolatedMap,
      Set.mem_ofPred_eq, A] at hB' ⊢
    constructor
    · rintro ⟨hA, hB'm⟩; obtain ⟨hmid, hout⟩ := hB'.mp hB'm
      refine ⟨fun x hx ↦ ?_, hmid, hout⟩
      rw [← hT_restrict_eq σ (fun w hw ↦ hout ⟨w, hw⟩) x (hB2_sub hx)]; exact hA x hx
    · rintro ⟨hball, hmid, hout⟩
      refine ⟨fun x hx ↦ ?_, hB'.mpr ⟨hmid, hout⟩⟩
      rw [hT_restrict_eq σ (fun w hw ↦ hout ⟨w, hw⟩) x (hB2_sub hx)]; exact hball x hx
  have hpre_num : removeIsolatedMap G ⁻¹' (Aᶜ ∩ B') = B_all.restrict ⁻¹' {ω : B_all → Bool |
      ¬ P_ball (e ω).1 (e ω).2.1 ∧ P_mid (e ω).1 (e ω).2.1 ∧
        ∀ w : B_out, (e ω).2.2 w = true} := by
    ext σ; have hAB' := congrArg (σ ∈ ·) hpre_den; have hB' := congrArg (σ ∈ ·) hpre_B'
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage] at hAB' hB' ⊢
    simp only [Set.mem_ofPred_eq] at hAB' hB' ⊢; tauto
  have hden_rw : (secondLayerMeasure G p).real (A ∩ B') =
      ∑ ω : B_all → Bool, {ω : B_all → Bool | P_ball (e ω).1 (e ω).2.1 ∧
        P_mid (e ω).1 (e ω).2.1 ∧ ∀ w : B_out, (e ω).2.2 w = true}.indicator
        (fun ω ↦ bernoulliWeight p B_all (constrainedExtend hG ρ (2 * R + 2) B_all ω)) ω := by
    rw [secondLayerMeasure_real_apply G p (hA_meas.inter hB'_meas), hpre_den,
      bernoulliField_real_preimage_restrict hG ρ hp_cc (2 * R + 2)]
  have hnum_rw : (secondLayerMeasure G p).real (Aᶜ ∩ B') =
      ∑ ω : B_all → Bool, {ω : B_all → Bool | ¬ P_ball (e ω).1 (e ω).2.1 ∧
        P_mid (e ω).1 (e ω).2.1 ∧ ∀ w : B_out, (e ω).2.2 w = true}.indicator
        (fun ω ↦ bernoulliWeight p B_all (constrainedExtend hG ρ (2 * R + 2) B_all ω)) ω := by
    rw [secondLayerMeasure_real_apply G p (hA_meas.compl.inter hB'_meas), hpre_num,
      bernoulliField_real_preimage_restrict hG ρ hp_cc (2 * R + 2)]
  let W₁ (ω₁ : B2 → Bool) : ℝ :=
    bernoulliWeight p B2 (fun x ↦ if hx : x ∈ B2 then ω₁ ⟨x, hx⟩ else false)
  let W₂ (ω₂ : B_mid → Bool) : ℝ :=
    bernoulliWeight p B_mid (fun x ↦ if hx : x ∈ B_mid then ω₂ ⟨x, hx⟩ else false)
  let W₃ (ω₃ : B_out → Bool) : ℝ :=
    bernoulliWeight p B_out (fun x ↦ if hx : x ∈ B_out then ω₃ ⟨x, hx⟩ else false)
  have hW_split : ∀ ω : B_all → Bool,
      bernoulliWeight p B_all (constrainedExtend hG ρ (2 * R + 2) B_all ω) =
        W₁ (e ω).1 * W₂ (e ω).2.1 * W₃ (e ω).2.2 := fun ω ↦ by
    have hbu1 := bernoulliWeight_union p hdisj_all (constrainedExtend hG ρ (2 * R + 2) B_all ω)
    rw [hunion_all] at hbu1
    rw [hbu1, bernoulliWeight_union p hdisj12 _]; congr 1
    · congr 1
      · refine bernoulliWeight_congr p fun x hx ↦ ?_
        rw [constrainedExtend_of_mem hG ω (hB2_all hx)]; simp [hx, e]
      · refine bernoulliWeight_congr p fun x hx ↦ ?_
        rw [constrainedExtend_of_mem hG ω (hBmid_all hx)]; simp [hx, e]
    · refine bernoulliWeight_congr p fun x hx ↦ ?_
      rw [constrainedExtend_of_mem hG ω (hBout_all hx)]; simp [hx, e]
  let P_out_val : ℝ := W₃ (fun _ ↦ true)
  have hP_out_pos : 0 < P_out_val := bernoulliWeight_pos hp B_out _
  have hfactor : ∀ (Q : (B2 → Bool) → (B_mid → Bool) → Prop) [∀ ω₁ ω₂, Decidable (Q ω₁ ω₂)],
      (∑ ω : B_all → Bool, {ω : B_all → Bool |
        Q (e ω).1 (e ω).2.1 ∧ P_mid (e ω).1 (e ω).2.1 ∧
          ∀ w : B_out, (e ω).2.2 w = true}.indicator
        (fun ω ↦ bernoulliWeight p B_all (constrainedExtend hG ρ (2 * R + 2) B_all ω)) ω) =
      (∑ ω₁ : B2 → Bool, W₁ ω₁ *
        ∑ ω₂ : B_mid → Bool, if Q ω₁ ω₂ ∧ P_mid ω₁ ω₂ then W₂ ω₂ else 0) * P_out_val := by
    intro Q _; rw [← Equiv.sum_comp e.symm]
    simp_rw [hW_split, Set.indicator_apply, Set.mem_ofPred_eq, e.apply_symm_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
    by_cases h1 : Q ω₁ ω₂ <;> by_cases h2 : P_mid ω₁ ω₂
    · simp only [h1, h2, true_and, ↓reduceIte]; rw [Finset.sum_eq_single (fun _ ↦ true)]
      · simp [P_out_val, mul_assoc]
      · intro ω₃ _ hne; split_ifs with h
        · exact absurd (funext h) hne
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    all_goals simp [h1, h2]
  have hden_factor := hfactor P_ball
  have hnum_factor := hfactor (fun ω₁ ω₂ ↦ ¬ P_ball ω₁ ω₂)
  let S_den : ℝ := ∑ ω₁ : B2 → Bool, W₁ ω₁ *
    ∑ ω₂ : B_mid → Bool, if P_ball ω₁ ω₂ ∧ P_mid ω₁ ω₂ then W₂ ω₂ else 0
  let S_num : ℝ := ∑ ω₁ : B2 → Bool, W₁ ω₁ *
    ∑ ω₂ : B_mid → Bool, if ¬ P_ball ω₁ ω₂ ∧ P_mid ω₁ ω₂ then W₂ ω₂ else 0
  have hS_den_pos : 0 < S_den := by
    rw [hden_rw, hden_factor] at hden_pos; exact pos_of_mul_pos_left hden_pos hP_out_pos.le
  let ω₁_hat : B2 → Bool := fun x ↦ η' x.1
  have hhat_ball : ∀ ω₂ : B_mid → Bool, P_ball ω₁_hat ω₂ := fun ω₂ ↦
    removeIsolated_ball2_eq_of_eq hG hdeg hη' fun x hx ↦ by
      have h1 : x ∈ B2 := hx; simp [ext, h1, ω₁_hat]
  have hmid_mono : ∀ (ω₁ : B2 → Bool) (ω₂ : B_mid → Bool),
      P_mid ω₁ ω₂ → P_mid ω₁_hat ω₂ := fun ω₁ ω₂ hmid x hx ↦ by
    have hnot := hmid x hx; rw [removeIsolated_apply_eq_false] at hnot ⊢
    have himpl : ∀ y ∈ insert x (G.neighborFinset x),
        ext ω₁_hat ω₂ y = true → ext ω₁ ω₂ y = true := fun y hy hy_true ↦ by
      by_cases hy2 : y ∈ B2
      · have hx_gt : 2 < G.vertexLength ρ x := by
          have hxnot2 := (Finset.mem_sdiff.mp hx).2; rw [hG.mem_ballFinset_iff] at hxnot2; omega
        have hy_ne_x : y ≠ x := fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ hy2)
        have hadj := (G.mem_neighborFinset x y).mp
          ((Finset.mem_insert.mp hy).resolve_left hy_ne_x)
        have hlen := vertexLength_adj_le hG (ρ := ρ) hadj.symm
        have hy_dist : G.vertexLength ρ y ≤ 2 := hG.mem_ballFinset_iff.mp hy2
        have hy_eq2 : G.dist ρ y = 2 := by rw [← SimpleGraph.vertexLength_def]; omega
        have hy_false : η' y = false := by rcases hη' with rfl | rfl <;> simp [hy_eq2]
        simp [ext, hy2, ω₁_hat, hy_false] at hy_true
      · simpa [ext, hy2] using hy_true
    rcases hnot with hxf | hall
    · exact Or.inl (Bool.eq_false_iff.mpr fun h ↦ by
        simpa [hxf] using himpl x (Finset.mem_insert_self _ _) h)
    · exact Or.inr fun y hadj ↦ Bool.eq_false_iff.mpr fun h ↦ by
        simpa [hall y hadj] using
          himpl y (Finset.mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hadj)) h
  let D : ℝ := ∑ ω₂ : B_mid → Bool, if P_mid ω₁_hat ω₂ then W₂ ω₂ else 0
  have hD_pos : 0 < D := by
    let ω₂₀ : B_mid → Bool := fun _ ↦ false
    have hω₂₀ : P_mid ω₁_hat ω₂₀ := fun x hx ↦ by
      have hxnot2 : x ∉ B2 := (Finset.mem_sdiff.mp hx).2
      rw [removeIsolated_apply_eq_false]; exact Or.inl (by simp [ext, hxnot2, hx, ω₂₀])
    have hterm : 0 < (if P_mid ω₁_hat ω₂₀ then W₂ ω₂₀ else 0) := by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hω₂₀ h]; exact bernoulliWeight_pos hp B_mid _
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (s := Finset.univ)
      (f := fun ω₂ : B_mid → Bool ↦ if P_mid ω₁_hat ω₂ then W₂ ω₂ else 0)
      (fun ω₂ _ ↦ by split_ifs <;> [exact bernoulliWeight_nonneg hp_cc B_mid _; exact le_rfl])
      (Finset.mem_univ ω₂₀))
  have hW₁_pos : 0 < W₁ ω₁_hat := bernoulliWeight_pos hp B2 _
  have hS_den_lb : W₁ ω₁_hat * D ≤ S_den := by
    refine le_trans ?_ (Finset.single_le_sum (fun ω₁ _ ↦ mul_nonneg
      (bernoulliWeight_nonneg hp_cc B2 _) (Finset.sum_nonneg fun ω₂ _ ↦ by
        split_ifs <;> [exact bernoulliWeight_nonneg hp_cc B_mid _; exact le_rfl]))
      (Finset.mem_univ ω₁_hat))
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω₂ _ ↦ ?_)
      (bernoulliWeight_nonneg hp_cc B2 _)
    simp only [hhat_ball ω₂, true_and, le_refl]
  have hS_num_ub : S_num ≤ D := by
    have hle1 : S_num ≤ ∑ ω₁ : B2 → Bool, W₁ ω₁ * D := by
      refine Finset.sum_le_sum fun ω₁ _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun ω₂ _ ↦ ?_) (bernoulliWeight_nonneg hp_cc B2 _)
      by_cases h12 : ¬ P_ball ω₁ ω₂ ∧ P_mid ω₁ ω₂
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h,
          ite_eq_left_iff.mpr fun h ↦ absurd (hmid_mono ω₁ ω₂ h12.2) h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12]
        split_ifs <;> [exact bernoulliWeight_nonneg hp_cc B_mid _; exact le_rfl]
    rwa [← Finset.sum_mul, sum_bernoulliWeight_eq_one p B2 (fun _ ↦ false), one_mul] at hle1
  have hW₁_ge : w_min ≤ W₁ ω₁_hat := by
    rw [show W₁ ω₁_hat = bernoulliWeight p B2 η' from
      bernoulliWeight_congr p fun x hx ↦ by simp [ω₁_hat, hx]]
    rcases hη' with rfl | rfl <;> [exact min_le_left _ _; exact min_le_right _ _]
  have hratio_le : (secondLayerMeasure G p).real (Aᶜ ∩ B') /
      (secondLayerMeasure G p).real (A ∩ B') ≤ 1 / w_min := by
    rw [hnum_rw, hden_rw, hnum_factor, hden_factor, mul_div_mul_right _ _ hP_out_pos.ne']
    have hdiv1 : S_num / S_den ≤ D / (W₁ ω₁_hat * D) :=
      div_le_div₀ (by positivity) hS_num_ub (mul_pos hW₁_pos hD_pos) hS_den_lb
    have hdiv2 : D / (W₁ ω₁_hat * D) = 1 / W₁ ω₁_hat := by field_simp [hW₁_pos.ne', hD_pos.ne']
    exact hdiv1.trans (hdiv2 ▸ one_div_le_one_div_of_le hw_min_pos hW₁_ge)
  have hsum_pos : 0 < (secondLayerMeasure G p).real (A ∩ B') +
      (secondLayerMeasure G p).real (Aᶜ ∩ B') :=
    add_pos_of_pos_of_nonneg hden_pos measureReal_nonneg
  have hc_le_cond : c ≤ (secondLayerMeasure G p).real (A ∩ B') /
      (secondLayerMeasure G p).real B' := by
    rw [hsplit, show (secondLayerMeasure G p).real (A ∩ B') /
        ((secondLayerMeasure G p).real (A ∩ B') + (secondLayerMeasure G p).real (Aᶜ ∩ B')) =
        1 / (1 + (secondLayerMeasure G p).real (Aᶜ ∩ B') /
          (secondLayerMeasure G p).real (A ∩ B')) by
      rw [div_eq_div_iff hsum_pos.ne' (by positivity), one_mul, mul_add, mul_one,
        mul_div_cancel₀ _ hden_pos.ne']]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hc_le_cond.trans hcond

end ExtremalBounds

section QuasilocalLimitAndNonGibbs

variable {V : Type*} {G : SimpleGraph V}

/-- The ball sequence `n ↦ B_{2n}(ρ)` is a cofinal exhaustion of `V`. -/
theorem isCofinalExhaustion_ballFinset_two_mul (hG : G.IsTree) [G.LocallyFinite] (ρ : V) :
    IsCofinalExhaustion (fun n : ℕ ↦ hG.ballFinset ρ (2 * n)) := by
  rw [isCofinalExhaustion_iff]
  refine ⟨fun m n hmn x hx ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · rw [hG.mem_ballFinset_iff] at hx ⊢; omega
  · refine Set.mem_iUnion.mpr ⟨G.vertexLength ρ x, Finset.mem_coe.mpr ?_⟩
    rw [hG.mem_ballFinset_iff]; omega

private lemma spliceConfig_ballFinset_two_mem_secondLayerSpace (hG : G.IsTree) [G.LocallyFinite]
    {ρ : V} {R : ℕ} (hR : 2 ≤ R) {ζ η : secondLayerSpace G}
    (hζ : ζ ∈ zeroBandEvent hG ρ R) (hη : η ∈ zeroBandEvent hG ρ R) :
    ProbabilityTheory.spliceConfig (hG.ballFinset ρ 2) η.1 ζ.1 ∈ secondLayerSpace G := by
  rw [mem_secondLayerSpace_iff]; intro x hx
  by_cases hx2 : x ∈ hG.ballFinset ρ 2
  · rw [ProbabilityTheory.spliceConfig_of_mem hx2] at hx
    obtain ⟨y, hadj, hy⟩ := (mem_secondLayerSpace_iff).mp η.2 x hx
    have hy2 : y ∈ hG.ballFinset ρ 2 := by
      by_contra hynot
      have hy_dist : G.vertexLength ρ y ≤ 2 * R := by
        have hx_dist := hG.mem_ballFinset_iff.mp hx2
        have hlen := vertexLength_adj_le hG (ρ := ρ) hadj; omega
      have hfalse := (mem_zeroBandEvent_iff hG).mp hη y (hG.mem_ballFinset_iff.mpr hy_dist) hynot
      simp [hfalse] at hy
    exact ⟨y, hadj, by simpa [ProbabilityTheory.spliceConfig_of_mem hy2] using hy⟩
  · rw [ProbabilityTheory.spliceConfig_of_notMem hx2] at hx
    obtain ⟨y, hadj, hy⟩ := (mem_secondLayerSpace_iff).mp ζ.2 x hx
    have hynot2 : y ∉ hG.ballFinset ρ 2 := by
      intro hy2
      have hx_dist : G.vertexLength ρ x ≤ 2 * R := by
        have hy_dist := hG.mem_ballFinset_iff.mp hy2
        have hlen := vertexLength_adj_le hG (ρ := ρ) hadj.symm; omega
      have hfalse := (mem_zeroBandEvent_iff hG).mp hζ x (hG.mem_ballFinset_iff.mpr hx_dist) hx2
      simp [hfalse] at hx
    exact ⟨y, hadj, by simpa [ProbabilityTheory.spliceConfig_of_notMem hynot2] using hy⟩

/-- Under a quasilocal Georgii specification compatible with `μ'_p`, the extremal ratio
`a_R(η') / b_R(η')` converges to `1` for `η' ∈ {omegaStar G ρ, 0}`. -/
theorem tendsto_aR_div_bR_eq_one (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (hdeg : ∀ x, 2 ≤ G.degree x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {γ : Finset V → Kernel (secondLayerSpace G) (secondLayerSpace G)}
    (hspec : IsSpecificationOn (secondLayerSpace G) γ)
    (hql : IsQuasilocalVolKernelOn (secondLayerSpace G) γ)
    (hdlr : IsVolDLRCompatibleOn (secondLayerSpace G) γ (secondLayerMeasure G p))
    {η' : V → Bool} (hη' : η' = omegaStar G ρ ∨ η' = fun _ ↦ false) :
    Tendsto (fun R ↦ aR γ hG ρ R η' / bR γ hG ρ R η') atTop (𝓝 1) := by
  have : ∀ Λ, IsMarkovKernel (γ Λ) := hspec.isMarkovKernel
  obtain ⟨c, hc_pos, hc_le⟩ := bR_ge_const hG ρ hdeg hp
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let A := twoBallEvent hG ρ η'
  let f : secondLayerSpace G → ℝ := A.indicator 1
  have hA_cyl := measurableSet_cylinderEventsOn_twoBallEvent hG ρ η'
  have hA_meas := measurableSet_twoBallEvent hG ρ η'
  have hf_cyl : Measurable[cylinderEventsOn (secondLayerSpace G) (hG.ballFinset ρ 2 : Set V)] f :=
    measurable_const.indicator hA_cyl
  have hf_bdd : ∃ M, ∀ ω, |f ω| ≤ M := ⟨1, fun ω ↦ by by_cases h : ω ∈ A <;> simp [f, h]⟩
  let δ := ε * c / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := (isQuasilocalVolKernelOn_iff.mp hql) (hG.ballFinset ρ 2) (hG.ballFinset ρ 2) f
    hf_cyl hf_bdd (fun n ↦ hG.ballFinset ρ (2 * n))
    (isCofinalExhaustion_ballFinset_two_mul hG ρ) δ hδ
  refine ⟨max N 2, fun R hR ↦ ?_⟩
  have hRN : N ≤ R := le_trans (le_max_left _ _) hR
  have hR2 : 2 ≤ R := le_trans (le_max_right _ _) hR
  have hc_bR : c ≤ bR γ hG ρ R η' := hc_le γ hdlr η' hη' R hR2
  have ha_le_b := aR_le_bR γ hG ρ R η'
  have hosc : ∀ ζ ∈ zeroBandEvent hG ρ R, ∀ η ∈ zeroBandEvent hG ρ R,
      (γ (hG.ballFinset ρ 2) ζ).real A ≤ (γ (hG.ballFinset ρ 2) η).real A + δ := by
    intro ζ hζ η hη
    let ζ' : secondLayerSpace G := ⟨ProbabilityTheory.spliceConfig (hG.ballFinset ρ 2) η.1 ζ.1,
      spliceConfig_ballFinset_two_mem_secondLayerSpace hG hR2 hζ hη⟩
    have hcomp : γ (hG.ballFinset ρ 2) ζ' = γ (hG.ballFinset ρ 2) ζ :=
      hspec.isExteriorMeasurable.eq_of_eq_compl fun k hk ↦
        ProbabilityTheory.spliceConfig_of_notMem hk
    have heq2R : ∀ k ∈ hG.ballFinset ρ (2 * R), ζ'.1 k = η.1 k := fun k hk ↦ by
      change ProbabilityTheory.spliceConfig (hG.ballFinset ρ 2) η.1 ζ.1 k = η.1 k
      by_cases hk2 : k ∈ hG.ballFinset ρ 2
      · exact ProbabilityTheory.spliceConfig_of_mem hk2
      · rw [ProbabilityTheory.spliceConfig_of_notMem hk2,
          (mem_zeroBandEvent_iff hG).mp hζ k hk hk2,
          (mem_zeroBandEvent_iff hG).mp hη k hk hk2]
    have hdiff := hN R hRN ζ' η heq2R
    dsimp only [f] at hdiff
    rw [integral_indicator_one hA_meas, integral_indicator_one hA_meas, hcomp] at hdiff
    linarith [(abs_sub_le_iff.mp hdiff).1]
  have hne := zeroBandEvent_nonempty hG ρ R
  have hb_le_eta : ∀ η ∈ zeroBandEvent hG ρ R,
      bR γ hG ρ R η' - δ ≤ (γ (hG.ballFinset ρ 2) η).real A := fun η hη ↦ by
    have hs : bR γ hG ρ R η' ≤ (γ (hG.ballFinset ρ 2) η).real A + δ := by
      rw [bR_def]
      exact Real.sSup_le (fun _ ⟨ζ, hζ, hr⟩ ↦ hr ▸ hosc ζ hζ η hη)
        (add_nonneg measureReal_nonneg hδ.le)
    linarith
  have hba_le : bR γ hG ρ R η' - aR γ hG ρ R η' ≤ δ := by
    have hinf : bR γ hG ρ R η' - δ ≤ aR γ hG ρ R η' := by
      rw [aR_def]
      exact le_csInf (Set.Nonempty.image _ hne) fun _ ⟨η, hη, hr⟩ ↦ hr ▸ hb_le_eta η hη
    linarith
  have hb_pos : 0 < bR γ hG ρ R η' := lt_of_lt_of_le hc_pos hc_bR
  rw [Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one hb_pos).mpr ha_le_b)),
    show 1 - aR γ hG ρ R η' / bR γ hG ρ R η' =
      (bR γ hG ρ R η' - aR γ hG ρ R η') / bR γ hG ρ R η' by field_simp [hb_pos.ne']]
  calc (bR γ hG ρ R η' - aR γ hG ρ R η') / bR γ hG ρ R η'
    _ ≤ δ / c := div_le_div₀ hδ.le hba_le hc_pos hc_bR
    _ = ε / 2 := by dsimp [δ]; field_simp [hc_pos.ne']
    _ < ε := half_lt_self hε

/-- Uniform first-layer disagreement bounds on `B_2(ρ)` along even and odd boundary radii rule
out any quasilocal Georgii specification for `secondLayerMeasure G p`. -/
theorem not_isQuasilocallyGibbsOn_of_firstLayer_bound (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (hdeg : ∀ x, 2 ≤ G.degree x) {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hε_nonneg : 0 ≤ ε) (hε_lt : ((hG.ballFinset ρ 2).card + 1 : ℝ) * ε < 1)
    (h0 : ∀ R ≥ 2, ∀ x ∈ hG.ballFinset ρ 2,
      (constrainedFirstLayerMeasure hG ρ p (2 * R)).real
        {ω | ω x ≠ groundState0 G ρ x} ≤ ε)
    (h1 : ∀ R ≥ 2, ∀ x ∈ hG.ballFinset ρ 2,
      (constrainedFirstLayerMeasure hG ρ p (2 * R + 1)).real
        {ω | ω x ≠ groundState1 G ρ x} ≤ ε) :
    ¬ IsQuasilocallyGibbsOn (secondLayerSpace G) (secondLayerMeasure G p) := by
  intro hGibbs
  obtain ⟨γ, hspec, hql, hdlr⟩ := isQuasilocallyGibbsOn_iff.mp hGibbs
  have : ∀ Λ, IsMarkovKernel (γ Λ) := hspec.isMarkovKernel
  obtain ⟨c, hc_pos, hc_le⟩ := bR_ge_const hG ρ hdeg hp
  let E0 : Set (V → Bool) := {ω | ∀ x ∈ hG.ballFinset ρ 2, ω x = groundState0 G ρ x}
  have hE0_meas : MeasurableSet E0 := by
    rw [show E0 = ⋂ x ∈ hG.ballFinset ρ 2, {ω : V → Bool | ω x = groundState0 G ρ x} from by
      ext ω; simp [E0]]
    exact Finset.measurableSet_biInter _ fun x _ ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply x)
  have hρ2 : ρ ∈ hG.ballFinset ρ 2 := by rw [hG.mem_ballFinset_iff]; simp
  have hp_ratio_pos : 0 < p / (1 - p) := div_pos hp.1 (sub_pos.mpr hp.2)
  have hdenom_pos : 0 < 1 - (hG.ballFinset ρ 2).card * ε := by linarith
  have hratio_bound : ∀ R ≥ 2,
      (aR γ hG ρ R (omegaStar G ρ) / bR γ hG ρ R (omegaStar G ρ)) *
        (aR γ hG ρ R (fun _ ↦ false) / bR γ hG ρ R (fun _ ↦ false)) ≤
      ε / (1 - (hG.ballFinset ρ 2).card * ε) := by
    intro R hR
    have : IsProbabilityMeasure (constrainedFirstLayerMeasure hG ρ p (2 * R)) :=
      isProbabilityMeasure_constrainedFirstLayerMeasure hG ρ hp (2 * R)
    have : IsProbabilityMeasure (constrainedFirstLayerMeasure hG ρ p (2 * R + 1)) :=
      isProbabilityMeasure_constrainedFirstLayerMeasure hG ρ hp (2 * R + 1)
    have hE0_ge : 1 - (hG.ballFinset ρ 2).card * ε ≤
        (constrainedFirstLayerMeasure hG ρ p (2 * R)).real E0 := by
      have hcompl_eq : E0ᶜ = ⋃ x ∈ hG.ballFinset ρ 2, {ω : V → Bool | ω x ≠ groundState0 G ρ x} :=
        by ext ω; simp [E0]
      have hunion : (constrainedFirstLayerMeasure hG ρ p (2 * R)).real E0ᶜ ≤
          ∑ x ∈ hG.ballFinset ρ 2,
            (constrainedFirstLayerMeasure hG ρ p (2 * R)).real
              {ω | ω x ≠ groundState0 G ρ x} := by
        rw [hcompl_eq]
        have hm := measure_biUnion_finset_le (μ := constrainedFirstLayerMeasure hG ρ p (2 * R))
          (hG.ballFinset ρ 2) (fun x ↦ {ω : V → Bool | ω x ≠ groundState0 G ρ x})
        have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm
        rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hto
      have hsum_le : ∑ x ∈ hG.ballFinset ρ 2,
          (constrainedFirstLayerMeasure hG ρ p (2 * R)).real {ω | ω x ≠ groundState0 G ρ x} ≤
          (hG.ballFinset ρ 2).card * ε :=
        (Finset.sum_le_sum fun x hx ↦ h0 R hR x hx).trans_eq (by simp [nsmul_eq_mul])
      rw [measureReal_compl hE0_meas, probReal_univ] at hunion
      linarith
    have hE0_le : (constrainedFirstLayerMeasure hG ρ p (2 * R + 1)).real E0 ≤ ε := by
      have hsub : E0 ⊆ {ω : V → Bool | ω ρ ≠ groundState1 G ρ ρ} := fun ω hω h1eq ↦ by
        have h0eq := hω ρ hρ2
        simp only [groundState0_root, groundState1_root] at h0eq h1eq
        exact Bool.false_ne_true (h0eq.symm.trans h1eq)
      exact (measureReal_mono hsub).trans (h1 R hR ρ hρ2)
    have hrel_odd := relation_first_second_layer hG ρ hdeg hp (by omega : 1 ≤ 2 * R)
    have hrel_even := relation_first_second_layer_twoShell hG ρ hdeg hp (by omega : 1 ≤ 2 * R - 1)
    have h2R1 : (2 * R - 1) + 1 = 2 * R := by omega
    have h2R3 : (2 * R - 1) + 3 = 2 * R + 2 := by omega
    rw [h2R1, h2R3] at hrel_even
    let C_odd_star := (secondLayerMeasure G p).real
      (twoBallEvent hG ρ (omegaStar G ρ) ∩ zeroOneShellEvent hG ρ (2 * R + 1) (2 * R + 2)) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (2 * R + 1) (2 * R + 2))
    let C_odd_zero := (secondLayerMeasure G p).real
      (twoBallEvent hG ρ (fun _ ↦ false) ∩ zeroOneShellEvent hG ρ (2 * R + 1) (2 * R + 2)) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (2 * R + 1) (2 * R + 2))
    let C_even_star := (secondLayerMeasure G p).real
      (twoBallEvent hG ρ (omegaStar G ρ) ∩ zeroOneShellEvent hG ρ (2 * R) (2 * R + 2)) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (2 * R) (2 * R + 2))
    let C_even_zero := (secondLayerMeasure G p).real
      (twoBallEvent hG ρ (fun _ ↦ false) ∩ zeroOneShellEvent hG ρ (2 * R) (2 * R + 2)) /
      (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ (2 * R) (2 * R + 2))
    have hC_odd_zero_pos : 0 < C_odd_zero := div_pos
      (secondLayerMeasure_twoBall_inter_zeroOneShell_pos hG ρ hdeg hp (by omega) (by omega)
        (Or.inr rfl))
      (secondLayerMeasure_zeroOneShellEvent_pos hG ρ hdeg hp (by omega) (by omega))
    have hC_even_zero_pos : 0 < C_even_zero := div_pos
      (secondLayerMeasure_twoBall_inter_zeroOneShell_pos hG ρ hdeg hp (by omega) (by omega)
        (Or.inr rfl))
      (secondLayerMeasure_zeroOneShellEvent_pos hG ρ hdeg hp (by omega) (by omega))
    have ha_star_le := ineq_aR_le_cond γ hG ρ hdeg hp hdlr (by omega : 1 ≤ R) (omegaStar G ρ)
    have hC_odd_zero_le := (aR_le_cond_le_bR_zeroOneShell γ hG ρ hdeg hp hdlr (R := R)
      (r := 2 * R + 1) (s := 2 * R + 2) (by omega) (by omega) (by omega) (fun _ ↦ false)).2
    have hC_even_star_le := cond_le_bR γ hG ρ hdeg hp hdlr (by omega : 1 ≤ R) (omegaStar G ρ)
    have ha_zero_le := (aR_le_cond_le_bR_zeroOneShell γ hG ρ hdeg hp hdlr (R := R)
      (r := 2 * R) (s := 2 * R + 2) le_rfl (by omega) (by omega) (fun _ ↦ false)).1
    have hodd_ineq : aR γ hG ρ R (omegaStar G ρ) ≤
        (p / (1 - p)) * ε * bR γ hG ρ R (fun _ ↦ false) := by
      have h1 : C_odd_star / C_odd_zero ≤ (p / (1 - p)) * ε := by
        rw [show C_odd_star / C_odd_zero = (p / (1 - p)) *
            (constrainedFirstLayerMeasure hG ρ p (2 * R + 1)).real E0 from hrel_odd]
        exact mul_le_mul_of_nonneg_left hE0_le hp_ratio_pos.le
      exact ha_star_le.trans (((div_le_iff₀ hC_odd_zero_pos).mp h1).trans
        (mul_le_mul_of_nonneg_left hC_odd_zero_le (mul_nonneg hp_ratio_pos.le hε_nonneg)))
    have heven_ineq : (p / (1 - p)) * (1 - (hG.ballFinset ρ 2).card * ε) *
        aR γ hG ρ R (fun _ ↦ false) ≤ bR γ hG ρ R (omegaStar G ρ) := by
      have h1 : (p / (1 - p)) * (1 - (hG.ballFinset ρ 2).card * ε) ≤
          C_even_star / C_even_zero := by
        rw [show C_even_star / C_even_zero = (p / (1 - p)) *
            (constrainedFirstLayerMeasure hG ρ p (2 * R)).real E0 from hrel_even]
        exact mul_le_mul_of_nonneg_left hE0_ge hp_ratio_pos.le
      have hmul_zero := mul_le_mul_of_nonneg_left ha_zero_le
        (mul_nonneg hp_ratio_pos.le hdenom_pos.le)
      exact hmul_zero.trans (((le_div_iff₀ hC_even_zero_pos).mp h1).trans hC_even_star_le)
    have hmul := mul_le_mul hodd_ineq heven_ineq
      (mul_nonneg (mul_nonneg hp_ratio_pos.le hdenom_pos.le) (aR_nonneg _ _ _ _ _))
      (mul_nonneg (mul_nonneg hp_ratio_pos.le hε_nonneg)
        ((hc_pos.le).trans (hc_le γ hdlr (fun _ ↦ false) (Or.inr rfl) R hR)))
    have hb_star_pos : 0 < bR γ hG ρ R (omegaStar G ρ) :=
      lt_of_lt_of_le hc_pos (hc_le γ hdlr (omegaStar G ρ) (Or.inl rfl) R hR)
    have hb_zero_pos : 0 < bR γ hG ρ R (fun _ ↦ false) :=
      lt_of_lt_of_le hc_pos (hc_le γ hdlr (fun _ ↦ false) (Or.inr rfl) R hR)
    have hcancel : (p / (1 - p)) * ((1 - (hG.ballFinset ρ 2).card * ε) *
        (aR γ hG ρ R (omegaStar G ρ) * aR γ hG ρ R (fun _ ↦ false))) ≤
        (p / (1 - p)) * (ε * (bR γ hG ρ R (omegaStar G ρ) * bR γ hG ρ R (fun _ ↦ false))) := by
      linarith
    have hcancel2 := le_of_mul_le_mul_left hcancel hp_ratio_pos
    rw [div_mul_div_comm]
    refine (div_le_iff₀ (mul_pos hb_star_pos hb_zero_pos)).mpr ?_
    rw [div_mul_eq_mul_div]
    refine (le_div_iff₀ hdenom_pos).mpr ?_
    linarith
  have ht_star := tendsto_aR_div_bR_eq_one hG ρ hdeg hp hspec hql hdlr (Or.inl rfl)
  have ht_zero := tendsto_aR_div_bR_eq_one hG ρ hdeg hp hspec hql hdlr (Or.inr rfl)
  have ht_prod : Tendsto (fun R ↦ (aR γ hG ρ R (omegaStar G ρ) / bR γ hG ρ R (omegaStar G ρ)) *
      (aR γ hG ρ R (fun _ ↦ false) / bR γ hG ρ R (fun _ ↦ false))) atTop (𝓝 (1 * 1)) :=
    ht_star.mul ht_zero
  rw [mul_one] at ht_prod
  have hlim_le : (1 : ℝ) ≤ ε / (1 - (hG.ballFinset ρ 2).card * ε) :=
    le_of_tendsto ht_prod (eventually_atTop.mpr ⟨2, hratio_bound⟩)
  have heps_ge := (le_div_iff₀ hdenom_pos).mp hlim_le
  linarith

end QuasilocalLimitAndNonGibbs

end Papers.arxiv_2304_03102
