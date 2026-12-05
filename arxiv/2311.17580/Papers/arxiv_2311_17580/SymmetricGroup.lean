module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311.17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2311_17580/README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2311_17580.LinearGroupBound
public import Papers.arxiv_2311_17580.ScalingEntropy

import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Scaling Entropy Growth Gap for the Infinite Symmetric Group

This module proves that the finitary symmetric group $S_\infty$ of finitely supported permutations
of a countably infinite set has a scaling entropy growth gap. Along the Følner sequence
$\lambda = \{S_{m_{p^{k+1}}}\}_{k \in \mathbb{N}}$ in `Equiv.Perm.finitary ℕ` with
$m_{p^{k+1}} = \lvert \mathrm{SL}(2, \mathbb{F}_{p^{k+1}}) \rvert$ for any odd prime $p$, every
essentially free probability-measure-preserving action $\alpha$ on a standard Borel probability
space satisfies the double-logarithmic scaling entropy lower bound
$\mathcal{H}(\alpha, \lambda) \succsim \log \log \lvert S_{m_{p^{k+1}}} \rvert$.

## Main declarations

- `MulEquiv.isFoelnerSeq_map_iff`, `MulEquiv.hasScalingEntropyGap_map_iff`,
  `MulEquiv.hasScalingEntropyGapGroup_iff`: invariance of discrete Følner sequences and the scaling
  entropy growth gap under group isomorphisms `G ≃* H`.
- `Equiv.finitaryCongr`, `Equiv.coe_finitaryCongr_apply`, `Equiv.finitaryCongr_symm`,
  `Equiv.finitaryCongr_refl`, `Equiv.finitaryCongr_trans`: group isomorphism
  `Equiv.Perm.finitary α ≃* Equiv.Perm.finitary β` induced by conjugation along `e : α ≃ β`.
- `MeasureTheory.exists_measurable_coloring_of_orderOf`,
  `MeasureTheory.exists_measurable_coloring_of_isEssentiallyFree`: measurable equal-measure
  `p`-coloring on a standard Borel probability space whose fibers are shifted almost everywhere by a
  free element of order `p ≥ 2`.
- `MeasureTheory.finitarySymFolnerSeq`, `MeasureTheory.card_finitarySymFolnerSeq`,
  `MeasureTheory.isFoelnerSeq_finitarySymFolnerSeq`: the exhausting finite-symmetric-group Følner
  sequence $S_{m_{p^{k+1}}}$ inside `Equiv.Perm.finitary ℕ`.
- `MeasureTheory.exists_orbit_epsEntropy_le_epsEntropy_finPerm`,
  `MeasureTheory.log_log_card_le_scalingEntropyFun_finitarySymFolnerSeq`,
  `MeasureTheory.finitary_sym_scalingEntropy_ge_log_log`: orbit-level $\varepsilon$-entropy
  reduction from $(X, \mu)$ to $S_{m_q}$ and the asymptotic scaling entropy lower bound
  $\mathcal{H}(\alpha, \lambda) \succsim \log \log \lvert S_{m_{p^{k+1}}} \rvert$.
- `MeasureTheory.tendsto_log_log_card_finitarySymFolnerSeq`,
  `MeasureTheory.hasScalingEntropyGap_finitarySymFolnerSeq`,
  `MeasureTheory.hasScalingEntropyGapGroup_finitary_nat`,
  `MeasureTheory.hasScalingEntropyGapGroup_finitary`,
  `MeasureTheory.hasScalingEntropyGapGroup_finitary_int`: divergence of the double-logarithmic
  rate and the scaling entropy growth gap for `Equiv.Perm.finitary ℕ`, `Equiv.Perm.finitary ι` on
  any countably infinite type `ι`, and `Equiv.Perm.finitary ℤ`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 1 (`lines 184–186`, `266`) and Section 2 (`line 359`):
  - Theorem 1: `MeasureTheory.hasScalingEntropyGapGroup_finitary_int`,
    `MeasureTheory.hasScalingEntropyGapGroup_finitary_nat`,
    `MeasureTheory.hasScalingEntropyGapGroup_finitary`, `Equiv.finitaryCongr`,
    `MulEquiv.hasScalingEntropyGapGroup_iff`.
- Section 2 (`lines 307–319`, `351–359`):
  - Equal-measure $p$-part measurable partition shifted by $\sigma^0$ (`line 307`):
    `MeasureTheory.exists_measurable_coloring_of_orderOf`,
    `MeasureTheory.exists_measurable_coloring_of_isEssentiallyFree`.
  - Orbit restriction to $S_{m_q} x$ and uniform measure $\varepsilon$-entropy comparison
    (`lines 309–318`): `MeasureTheory.finitarySymFolnerSeq`,
    `MeasureTheory.isFoelnerSeq_finitarySymFolnerSeq`,
    `MeasureTheory.exists_orbit_epsEntropy_le_epsEntropy_finPerm`,
    `MeasureTheory.log_log_card_le_scalingEntropyFun_finitarySymFolnerSeq`.
  - Equation (15) (`\label{eq_lowboundsym}`, `lines 355–358`):
    `MeasureTheory.finitary_sym_scalingEntropy_ge_log_log`,
    `MeasureTheory.hasScalingEntropyGap_finitarySymFolnerSeq`.

## Formalization Notes

None.
-/

public section

open Set Filter Function MeasureTheory
open scoped ENNReal Pointwise Topology symmDiff MatrixGroups

/-! ### 1. Group isomorphism transfer of scaling entropy growth gap and finitary permutations -/

namespace Papers.arxiv_2311_17580

section IsomorphismTransfer

variable {G H : Type*} [Group G] [Group H]

/-- Pushing a sequence `F : ℕ → Finset G` forward along a group isomorphism `e : G ≃* H` preserves
the discrete left Følner property `Group.IsFoelnerSeq`. -/
theorem isFoelnerSeq_map_iff (e : G ≃* H) {F : ℕ → Finset G} :
    Group.IsFoelnerSeq (fun n ↦ (F n).map e.toEmbedding) ↔ Group.IsFoelnerSeq F := by
  rw [Group.isFoelnerSeq_iff, Group.isFoelnerSeq_iff]
  refine and_congr (forall_congr' fun n ↦ Finset.map_nonempty) ?_
  have hcoe : (e.toEmbedding : G → H) = e := rfl
  have hratio : ∀ (g : G) (n : ℕ),
      ((((e g) • (((F n).map e.toEmbedding : Finset H) : Set H)) ∆
          (((F n).map e.toEmbedding : Finset H) : Set H)).ncard : ℝ) /
        ((F n).map e.toEmbedding).card =
      (((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / (F n).card := fun g n ↦ by
    have hsmul : (e g) • (e '' (F n : Set G)) = e '' (g • (F n : Set G)) := by
      ext y
      simp only [Set.mem_smul_set, Set.mem_image, smul_eq_mul]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨g * x, ⟨x, hx, rfl⟩, map_mul e g x⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, (map_mul e g x).symm⟩
    have hset : (((e g) • (((F n).map e.toEmbedding : Finset H) : Set H)) ∆
        (((F n).map e.toEmbedding : Finset H) : Set H)) =
        e '' ((g • (F n : Set G)) ∆ (F n : Set G)) := by
      rw [Finset.coe_map, hcoe, hsmul, ← Set.image_symmDiff e.injective]
    rw [hset, Set.ncard_image_of_injective _ e.injective, Finset.card_map]
  constructor
  · intro h g
    have hg := h (e g)
    simp_rw [hratio g] at hg
    exact hg
  · intro h y
    have hy := h (e.symm y)
    simp_rw [← hratio (e.symm y), e.apply_symm_apply] at hy
    exact hy

private lemma hasScalingEntropyGap_map_of_mulEquiv (e : G ≃* H) {F : ℕ → Finset G}
    (hgap : HasScalingEntropyGap G F) :
    HasScalingEntropyGap H (fun n ↦ (F n).map e.toEmbedding) := by
  rw [hasScalingEntropyGap_def] at hgap ⊢
  obtain ⟨hF, φ, hφ, hbound⟩ := hgap
  refine ⟨(isFoelnerSeq_map_iff e).mpr hF, φ, hφ, fun X _ _ μ _ _ _ _ _ ↦ ?_⟩
  let actG : MulAction G X := MulAction.compHom X e.toMonoidHom
  have hmeasG : @MeasurableConstSMul G X actG.toSMul _ :=
    { measurable_const_smul := fun g ↦ measurable_const_smul (e g) }
  have hinvG : @MeasureTheory.SMulInvariantMeasure G X actG.toSMul _ μ :=
    { measure_preimage_smul := fun g s _ ↦ MeasureTheory.measure_preimage_smul μ (e g) s }
  have hfreeG : @MulAction.IsEssentiallyFree G X _ _ actG μ := by
    rw [@MulAction.isEssentiallyFree_iff G X _ _ actG μ]
    have hstab_eq : {x : X | @MulAction.stabilizer G X _ actG x = ⊥} =
        {x : X | MulAction.stabilizer H x = ⊥} := by
      ext x
      simp only [Set.mem_ofPred_eq, Subgroup.eq_bot_iff_forall, MulAction.mem_stabilizer_iff]
      refine ⟨fun h y hy ↦ ?_, fun h g hg ↦ ?_⟩
      · have hg : @SMul.smul G X actG.toSMul (e.symm y) x = x := by
          change (e (e.symm y)) • x = x
          rwa [e.apply_symm_apply]
        simpa using congrArg e (h (e.symm y) hg)
      · exact (map_eq_one_iff e e.injective).mp (h (e g) hg)
    rw [hstab_eq]
    exact MulAction.IsEssentiallyFree.measure_compl_stabilizer_eq_zero
  have hent_eq : @scalingEntropy G X _ _ _ μ F actG =
      scalingEntropy H μ (fun n ↦ (F n).map e.toEmbedding) := by
    rw [@scalingEntropy_def G X _ _ _ μ F actG, scalingEntropy_def]
    congr 1
    ext n ε
    rw [@scalingEntropyFun_def G X _ actG.toSMul μ F, scalingEntropyFun_def]
    congr 1
    ext x y
    rw [@groupAvgSemimetric_def G X actG.toSMul (F n),
      groupAvgSemimetric_def, Finset.card_map, Finset.sum_map]
    rfl
  rw [← hent_eq]
  exact @hbound X _ _ μ _ actG hmeasG hinvG hfreeG

/-- Pushing a sequence `F : ℕ → Finset G` forward along `e : G ≃* H` preserves
`HasScalingEntropyGap`. -/
theorem hasScalingEntropyGap_map_iff (e : G ≃* H) {F : ℕ → Finset G} :
    HasScalingEntropyGap H (fun n ↦ (F n).map e.toEmbedding) ↔
      HasScalingEntropyGap G F := by
  refine ⟨fun h ↦ ?_, hasScalingEntropyGap_map_of_mulEquiv e⟩
  have h' := hasScalingEntropyGap_map_of_mulEquiv e.symm h
  have hmap : (fun n ↦ ((F n).map e.toEmbedding).map e.symm.toEmbedding) = F := by
    ext n x
    simp
  rwa [hmap] at h'

/-- Group isomorphisms preserve the scaling entropy growth gap property
`HasScalingEntropyGapGroup`. -/
theorem hasScalingEntropyGapGroup_iff_of_mulEquiv (e : G ≃* H) :
    HasScalingEntropyGapGroup G ↔ HasScalingEntropyGapGroup H := by
  rw [hasScalingEntropyGapGroup_iff, hasScalingEntropyGapGroup_iff]
  exact ⟨fun ⟨F, hF⟩ ↦ ⟨fun n ↦ (F n).map e.toEmbedding, (hasScalingEntropyGap_map_iff e).mpr hF⟩,
    fun ⟨W, hW⟩ ↦
      ⟨fun n ↦ (W n).map e.symm.toEmbedding, (hasScalingEntropyGap_map_iff e.symm).mpr hW⟩⟩

end IsomorphismTransfer

section FinitaryCongr

private lemma mem_finitary_permCongr {α β : Type*} (e : α ≃ β) {σ : Equiv.Perm α}
    (hσ : σ ∈ Equiv.Perm.finitary α) :
    e.permCongr σ ∈ Equiv.Perm.finitary β := by
  rw [Equiv.Perm.mem_finitary] at hσ ⊢
  refine (hσ.image e).subset fun b hb ↦ ?_
  refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
  intro hfix
  apply hb
  simp only [MulAction.mem_fixedBy, Equiv.Perm.smul_def, Equiv.permCongr_apply] at hfix ⊢
  rw [hfix, e.apply_symm_apply]

/-- Conjugating permutations by a bijection `e : α ≃ β` induces a group isomorphism between the
finitary symmetric groups `Equiv.Perm.finitary α` and `Equiv.Perm.finitary β`. -/
def finitaryCongr {α β : Type*} (e : α ≃ β) :
    Equiv.Perm.finitary α ≃* Equiv.Perm.finitary β where
  toFun σ := ⟨e.permCongr σ.1, mem_finitary_permCongr e σ.2⟩
  invFun τ := ⟨e.symm.permCongr τ.1, mem_finitary_permCongr e.symm τ.2⟩
  left_inv σ := Subtype.ext (by ext a; simp)
  right_inv τ := Subtype.ext (by ext b; simp)
  map_mul' σ₁ σ₂ := Subtype.ext (by ext b; simp [Equiv.Perm.mul_apply])

theorem finitaryCongr_def {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm.finitary α) :
    (finitaryCongr e σ : Equiv.Perm β) = e.permCongr (σ : Equiv.Perm α) := by rfl

@[simp, grind =]
theorem coe_finitaryCongr_apply {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm.finitary α) (b : β) :
    (finitaryCongr e σ : Equiv.Perm β) b = e ((σ : Equiv.Perm α) (e.symm b)) := by rfl

@[simp, grind =]
theorem finitaryCongr_symm {α β : Type*} (e : α ≃ β) :
    (finitaryCongr e).symm = finitaryCongr e.symm := by rfl

@[simp]
theorem finitaryCongr_refl (α : Type*) :
    finitaryCongr (Equiv.refl α) = MulEquiv.refl (Equiv.Perm.finitary α) := by
  ext σ a
  rfl

/-- Functoriality of `finitaryCongr` under composition of bijections. -/
theorem finitaryCongr_trans {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    finitaryCongr (e₁.trans e₂) = (finitaryCongr e₁).trans (finitaryCongr e₂) := by
  ext σ c
  rfl

end FinitaryCongr

/-! ### 2. Measurable equal-measure $p$-coloring for an aperiodic order-$p$ element -/

section PeriodicColoring

/-- Fundamental-domain partition of the aperiodic locus of an order-`p` element `g₀`: produces a
measurable full-measure set `X_free` and `p` pairwise disjoint measurable sets `D : Fin p → Set X`
covering `X_free`, each of measure `p⁻¹`, shifted cyclically by `g₀`. -/
private lemma exists_periodic_fundamental_partition {G X : Type*} [Group G]
    [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    {g₀ : G} {p : ℕ} (hord : orderOf g₀ = p) (hp : 2 ≤ p)
    (hfree : ∀ j : ℕ, 1 ≤ j → j < p → μ (MulAction.fixedBy X (g₀ ^ j)) = 0) :
    ∃ (X_free : Set X) (D : Fin p → Set X),
      MeasurableSet X_free ∧ μ X_freeᶜ = 0 ∧
      (∀ i : Fin p, MeasurableSet (D i)) ∧
      (∀ i : Fin p, μ (D i) = (p : ℝ≥0∞)⁻¹) ∧
      Pairwise (Disjoint on D) ∧
      (⋃ i : Fin p, D i) = X_free ∧
      (∀ (i : Fin p) {x : X}, x ∈ D i →
        g₀ • x ∈ D ⟨(i.1 + 1) % p, Nat.mod_lt _ (by omega)⟩) := by
  have hp_pos : 0 < p := by omega
  have hg₀_pow : g₀ ^ p = 1 := hord ▸ pow_orderOf_eq_one g₀
  let f : X → ℝ := embeddingReal X
  have hf_meas : Measurable f := measurable_embeddingReal X
  have hf_inj : Function.Injective f := (measurableEmbedding_embeddingReal X).injective
  have hfix_meas : ∀ j : ℕ, MeasurableSet (MulAction.fixedBy X (g₀ ^ j)) := fun j ↦ by
    have heq : MulAction.fixedBy X (g₀ ^ j) = {x : X | f ((g₀ ^ j) • x) = f x} := by
      ext x
      exact hf_inj.eq_iff.symm
    rw [heq]
    exact measurableSet_eq_fun (hf_meas.comp (measurable_const_smul (g₀ ^ j))) hf_meas
  let X_free : Set X := ⋂ j ∈ Finset.Ico 1 p, (MulAction.fixedBy X (g₀ ^ j))ᶜ
  have hX_free_meas : MeasurableSet X_free :=
    MeasurableSet.biInter (Finset.Ico 1 p).countable_toSet fun j _ ↦ (hfix_meas j).compl
  have hX_free_compl : μ X_freeᶜ = 0 := by
    have hcomp : X_freeᶜ = ⋃ j ∈ Finset.Ico 1 p, MulAction.fixedBy X (g₀ ^ j) := by
      simp [X_free]
    rw [hcomp]
    exact (measure_biUnion_null_iff (Finset.Ico 1 p).countable_toSet).mpr fun j hj ↦
      hfree j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  have hX_free_comm : ∀ {h : G}, Commute h g₀ → ∀ x : X, h • x ∈ X_free ↔ x ∈ X_free := by
    intro h hcomm x
    simp only [X_free, Set.mem_iInter, Set.mem_compl_iff, MulAction.mem_fixedBy]
    refine forall₂_congr fun j _ ↦ not_congr ?_
    have hcj : (g₀ ^ j) • (h • x) = h • ((g₀ ^ j) • x) := by
      rw [← mul_smul, ← mul_smul, (hcomm.pow_right j).eq]
    rw [hcj]
    exact (MulAction.injective h).eq_iff
  let D₀ : Set X := X_free ∩ ⋂ j ∈ Finset.Ico 1 p, {x : X | f x < f ((g₀ ^ j) • x)}
  have hD₀_meas : MeasurableSet D₀ :=
    hX_free_meas.inter <| MeasurableSet.biInter (Finset.Ico 1 p).countable_toSet fun j _ ↦
      measurableSet_lt hf_meas (hf_meas.comp (measurable_const_smul (g₀ ^ j)))
  let D : Fin p → Set X := fun i ↦ (((g₀⁻¹) ^ (i : ℕ)) • ·) ⁻¹' D₀
  have hD_meas : ∀ i : Fin p, MeasurableSet (D i) :=
    fun i ↦ hD₀_meas.preimage (measurable_const_smul _)
  have hD_meas_eq : ∀ i : Fin p, μ (D i) = μ D₀ :=
    fun i ↦ measure_preimage_smul μ ((g₀⁻¹) ^ (i : ℕ)) D₀
  have hD_sub : ∀ i : Fin p, D i ⊆ X_free := fun i x hx ↦
    (hX_free_comm ((Commute.refl g₀).inv_left.pow_left i.1) x).mp hx.1
  have hD_disj : Pairwise (Disjoint on D) := by
    have hlt_disj : ∀ {i j : Fin p}, i.1 < j.1 → Disjoint (D i) (D j) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      let y_i : X := ((g₀⁻¹) ^ i.1) • x
      let y_j : X := ((g₀⁻¹) ^ j.1) • x
      let r : ℕ := j.1 - i.1
      have hr_mem : r ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hpr_mem : p - r ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hy_rel : (g₀ ^ r) • y_j = y_i := by
        have hj_eq : j.1 = r + i.1 := by omega
        calc (g₀ ^ r) • (((g₀⁻¹) ^ j.1) • x)
            = (g₀ ^ r * (g₀⁻¹) ^ (r + i.1)) • x := by rw [hj_eq, mul_smul]
          _ = (g₀ ^ r * ((g₀ ^ r)⁻¹ * (g₀⁻¹) ^ i.1)) • x := by rw [pow_add, inv_pow]
          _ = y_i := by rw [mul_inv_cancel_left]
      have hy_rel2 : (g₀ ^ (p - r)) • y_i = y_j := by
        calc (g₀ ^ (p - r)) • y_i
            = (g₀ ^ (p - r)) • ((g₀ ^ r) • y_j) := by rw [← hy_rel]
          _ = (g₀ ^ (p - r + r)) • y_j := by rw [← mul_smul, ← pow_add]
          _ = (g₀ ^ p) • y_j := by rw [Nat.sub_add_cancel (by omega : r ≤ p)]
          _ = y_j := by rw [hg₀_pow, one_smul]
      have h1 : f y_j < f y_i := hy_rel ▸ (Set.mem_iInter₂.mp hxj.2 r hr_mem)
      have h2 : f y_i < f y_j := hy_rel2 ▸ (Set.mem_iInter₂.mp hxi.2 (p - r) hpr_mem)
      exact lt_asymm h1 h2
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact hlt_disj hlt
    · exact False.elim (hij (Fin.ext heq))
    · exact (hlt_disj hgt).symm
  have hD_union : (⋃ i : Fin p, D i) = X_free := by
    refine Set.Subset.antisymm (Set.iUnion_subset hD_sub) fun x hx ↦ ?_
    obtain ⟨i, _, hi_min⟩ := Finset.exists_min_image Finset.univ
      (fun k : Fin p ↦ f (((g₀⁻¹) ^ k.1) • x)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hp_pos⟩⟩)
    refine Set.mem_iUnion.mpr ⟨i, (hX_free_comm ((Commute.refl g₀).inv_left.pow_left i.1) x).mpr hx,
      Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjp⟩
    let y : X := ((g₀⁻¹) ^ i.1) • x
    have hy_free : y ∈ X_free :=
      (hX_free_comm ((Commute.refl g₀).inv_left.pow_left i.1) x).mpr hx
    have hne : f y ≠ f ((g₀ ^ j) • y) := fun heq ↦
      Set.mem_iInter₂.mp hy_free j hj (hf_inj heq.symm)
    have hle : f y ≤ f ((g₀ ^ j) • y) := by
      rcases le_or_gt j i.1 with hji | hij
      · let k : Fin p := ⟨i.1 - j, by omega⟩
        have hrel : (g₀ ^ j) • y = ((g₀⁻¹) ^ k.1) • x := by
          have hi_eq : i.1 = j + k.1 := by dsimp [k]; omega
          calc (g₀ ^ j) • (((g₀⁻¹) ^ i.1) • x)
              = (g₀ ^ j * ((g₀ ^ j)⁻¹ * (g₀⁻¹) ^ k.1)) • x := by
                rw [hi_eq, pow_add, inv_pow, ← mul_smul]
            _ = ((g₀⁻¹) ^ k.1) • x := by rw [mul_inv_cancel_left]
        rw [hrel]
        exact hi_min k (Finset.mem_univ k)
      · let k : Fin p := ⟨p + i.1 - j, by omega⟩
        have hrel : (g₀ ^ j) • y = ((g₀⁻¹) ^ k.1) • x := by
          have hk_eq : p + i.1 = j + k.1 := by dsimp [k]; omega
          have hy_eq : y = ((g₀⁻¹) ^ (p + i.1)) • x := by
            rw [pow_add, inv_pow, hg₀_pow, inv_one, one_mul]
          calc (g₀ ^ j) • y
              = (g₀ ^ j * ((g₀ ^ j)⁻¹ * (g₀⁻¹) ^ k.1)) • x := by
                rw [hy_eq, hk_eq, pow_add, inv_pow, ← mul_smul]
            _ = ((g₀⁻¹) ^ k.1) • x := by rw [mul_inv_cancel_left]
        rw [hrel]
        exact hi_min k (Finset.mem_univ k)
    exact lt_of_le_of_ne hle hne
  have hD_shift : ∀ (i : Fin p) {x : X}, x ∈ D i →
      g₀ • x ∈ D ⟨(i.1 + 1) % p, Nat.mod_lt _ hp_pos⟩ := by
    intro i x hx
    change ((g₀⁻¹) ^ ((i.1 + 1) % p)) • (g₀ • x) ∈ D₀
    rcases lt_or_eq_of_le (show i.1 + 1 ≤ p by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt, pow_succ, mul_smul, inv_smul_smul]
      exact hx
    · rw [heq, Nat.mod_self, pow_zero, one_smul]
      have hg_eq : g₀ = (g₀⁻¹) ^ i.1 := by
        have h1 : (g₀⁻¹) ^ i.1 * g₀⁻¹ = 1 := by
          rw [← pow_succ, heq, inv_pow, hg₀_pow, inv_one]
        calc g₀ = ((g₀⁻¹) ^ i.1 * g₀⁻¹) * g₀ := by rw [h1, one_mul]
          _ = (g₀⁻¹) ^ i.1 := by rw [mul_assoc, inv_mul_cancel, mul_one]
      rwa [hg_eq]
  have hμD₀ : μ D₀ = (p : ℝ≥0∞)⁻¹ := by
    have hμ_free : μ X_free = 1 := by
      have h := measure_compl hX_free_meas (measure_ne_top μ X_free)
      rw [hX_free_compl, measure_univ] at h
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h.symm)
    have hsum : μ X_free = (p : ℝ≥0∞) * μ D₀ := by
      rw [← hD_union, measure_iUnion hD_disj hD_meas, tsum_fintype]
      simp [hD_meas_eq]
    have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
    calc μ D₀ = (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) * μ D₀) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 hptop, one_mul]
      _ = (p : ℝ≥0∞)⁻¹ := by rw [← hsum, hμ_free, mul_one]
  exact ⟨X_free, D, hX_free_meas, hX_free_compl, hD_meas,
    fun i ↦ (hD_meas_eq i).trans hμD₀, hD_disj, hD_union, hD_shift⟩

/-- Given a standard Borel probability space `(X, μ)`, a measurable measure-preserving action of a
group `G`, and an element `g₀ : G` of finite order `p ≥ 2` whose nontrivial powers `g₀ ^ j`
(`1 ≤ j < p`) have `μ`-null fixed-point sets, there exists a measurable coloring `ξ : X → Fin p`
into `p` fibers of equal measure `p⁻¹` such that `ξ (g₀ • x) ≠ ξ x` for `μ`-almost every `x`. -/
theorem exists_measurable_coloring_of_orderOf {G X : Type*} [Group G]
    [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    {g₀ : G} {p : ℕ} (hord : orderOf g₀ = p) (hp : 2 ≤ p)
    (hfree : ∀ j : ℕ, 1 ≤ j → j < p → μ (MulAction.fixedBy X (g₀ ^ j)) = 0) :
    ∃ ξ : X → Fin p, Measurable ξ ∧
      (∀ i : Fin p, μ (ξ ⁻¹' {i}) = (p : ℝ≥0∞)⁻¹) ∧
      (∀ᵐ x ∂μ, ξ (g₀ • x) ≠ ξ x) := by
  classical
  have hp_pos : 0 < p := by omega
  obtain ⟨X_free, D, hX_free_meas, hX_free_compl, hD_meas, hD_μ, hD_disj, hD_union, hD_shift⟩ :=
    exists_periodic_fundamental_partition μ hord hp hfree
  have hD_sub : ∀ j : Fin p, D j ⊆ X_free := fun j ↦ hD_union ▸ Set.subset_iUnion D j
  let i₀ : Fin p := ⟨0, hp_pos⟩
  let ξ : X → Fin p := fun x ↦ if h : ∃ i : Fin p, x ∈ D i then Classical.choose h else i₀
  have hξ_mem_eq : ∀ {i : Fin p} {x : X}, x ∈ D i → ξ x = i := by
    intro i x hx
    have hex : ∃ j : Fin p, x ∈ D j := ⟨i, hx⟩
    have hchoose : x ∈ D (Classical.choose hex) := Classical.choose_spec hex
    dsimp only [ξ]
    rw [dite_eq_left hex]
    by_contra hne
    exact Set.disjoint_left.mp (hD_disj hne) hchoose hx
  have hξ_preimage : ∀ i : Fin p,
      ξ ⁻¹' {i} = if i = i₀ then D i₀ ∪ X_freeᶜ else D i := by
    intro i
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with hi0
    · subst hi0
      simp only [Set.mem_union, Set.mem_compl_iff]
      constructor
      · intro hxξ
        by_cases hx_free : x ∈ X_free
        · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hD_union.symm ▸ hx_free)
          exact Or.inl ((hξ_mem_eq hxj).symm.trans hxξ ▸ hxj)
        · exact Or.inr hx_free
      · rintro (hxD | hx_not_free)
        · exact hξ_mem_eq hxD
        · have hnot : ¬ ∃ j : Fin p, x ∈ D j := fun ⟨j, hxj⟩ ↦ hx_not_free (hD_sub j hxj)
          dsimp only [ξ]
          rw [dite_eq_right hnot]
    · constructor
      · intro hxξ
        by_cases hex : ∃ j : Fin p, x ∈ D j
        · obtain ⟨j, hxj⟩ := hex
          rwa [← hxξ, hξ_mem_eq hxj]
        · dsimp only [ξ] at hxξ
          rw [dite_eq_right hex] at hxξ
          exact False.elim (hi0 hxξ.symm)
      · exact hξ_mem_eq
  have hξ_singleton_meas : ∀ i : Fin p, MeasurableSet (ξ ⁻¹' {i}) := fun i ↦ by
    rw [hξ_preimage i]
    split_ifs
    · exact (hD_meas i₀).union hX_free_meas.compl
    · exact hD_meas i
  have hξ_meas : Measurable ξ := by
    intro s _
    have hs_eq : ξ ⁻¹' s = ⋃ i ∈ s, ξ ⁻¹' {i} := by
      ext x
      simp
    rw [hs_eq]
    exact MeasurableSet.biUnion (Set.to_countable s) fun i _ ↦ hξ_singleton_meas i
  refine ⟨ξ, hξ_meas, fun i ↦ ?_, ?_⟩
  · rw [hξ_preimage i]
    split_ifs
    · have hle1 : μ (D i₀ ∪ X_freeᶜ) ≤ μ (D i₀) :=
        (measure_union_le _ _).trans_eq (by rw [hX_free_compl, add_zero])
      have hle2 : μ (D i₀) ≤ μ (D i₀ ∪ X_freeᶜ) := measure_mono Set.subset_union_left
      rw [le_antisymm hle1 hle2, hD_μ]
    · exact hD_μ i
  · refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hX_free_compl)
    simp only [Set.mem_compl_iff, Classical.not_not] at hx ⊢
    intro hx_free
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hD_union.symm ▸ hx_free)
    have hξx : ξ x = i := hξ_mem_eq hxi
    have hξgx : ξ (g₀ • x) = ⟨(i.1 + 1) % p, Nat.mod_lt _ hp_pos⟩ := hξ_mem_eq (hD_shift i hxi)
    have hmod_ne : (i.1 + 1) % p ≠ i.1 := by
      rcases lt_or_eq_of_le (show i.1 + 1 ≤ p by omega) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [heq, Nat.mod_self]; omega
    exact hmod_ne (congrArg Fin.val (hξgx.symm.trans (hx.trans hξx)))

/-- Under an essentially free probability-measure-preserving action of `G` on a standard Borel
probability space `(X, μ)`, every element `g₀ : G` of order `p ≥ 2` admits a measurable
equal-measure `p`-coloring shifted almost everywhere by `g₀`. -/
theorem exists_measurable_coloring_of_isEssentiallyFree {G X : Type*} [Group G]
    [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    [MulAction.IsEssentiallyFree G X μ] {g₀ : G} {p : ℕ}
    (hord : orderOf g₀ = p) (hp : 2 ≤ p) :
    ∃ ξ : X → Fin p, Measurable ξ ∧
      (∀ i : Fin p, μ (ξ ⁻¹' {i}) = (p : ℝ≥0∞)⁻¹) ∧
      (∀ᵐ x ∂μ, ξ (g₀ • x) ≠ ξ x) := by
  refine exists_measurable_coloring_of_orderOf μ hord hp fun j hj1 hjp ↦ ?_
  have hpow_ne : g₀ ^ j ≠ 1 := by
    intro h1
    have hdvd : p ∣ j := hord ▸ orderOf_dvd_of_pow_eq_one h1
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hsub : MulAction.fixedBy X (g₀ ^ j) ⊆ {x : X | MulAction.stabilizer G x = ⊥}ᶜ := by
    intro x hx hbot
    have hmem : g₀ ^ j ∈ MulAction.stabilizer G x := hx
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hpow_ne hmem
  exact measure_mono_null hsub MulAction.IsEssentiallyFree.measure_compl_stabilizer_eq_zero

end PeriodicColoring

/-! ### 3. Exhausting symmetric Følner sequence and orbit $\varepsilon$-entropy reduction -/

section SymmetricGroupFolnerAndOrbit

/-- For a prime `p` and `k : ℕ`, `finitarySymFolnerSeq p k` is the finite subgroup
$S_{m_{p^{k+1}}} \le S_\infty$ inside `Equiv.Perm.finitary ℕ` consisting of all permutations of
`[0, m_{p^{k+1}})`, where $m_{p^{k+1}} = \lvert \mathrm{SL}(2, \mathbb{F}_{p^{k+1}}) \rvert$. -/
noncomputable def finitarySymFolnerSeq (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Finset (Equiv.Perm.finitary ℕ) :=
  Finset.univ.map
    ⟨finPermToFinitary (Nat.card SL(2, GaloisField p (k + 1))),
      finPermToFinitary_injective _⟩

theorem finitarySymFolnerSeq_def (p : ℕ) [Fact p.Prime] (k : ℕ) :
    finitarySymFolnerSeq p k =
      Finset.univ.map
        ⟨finPermToFinitary (Nat.card SL(2, GaloisField p (k + 1))),
          finPermToFinitary_injective _⟩ := by rfl

@[simp, grind =]
theorem card_finitarySymFolnerSeq (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (finitarySymFolnerSeq p k).card =
      (Nat.card SL(2, GaloisField p (k + 1))).factorial := by
  rw [finitarySymFolnerSeq_def, Finset.card_map, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

private lemma le_natCard_sl2_galoisField (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    p ^ (k + 1) ≤ Nat.card SL(2, GaloisField p (k + 1)) := by
  calc p ^ (k + 1)
      = Nat.card (GaloisField p (k + 1)) := (GaloisField.card p (k + 1) (Nat.succ_ne_zero k)).symm
    _ ≤ Nat.card SL(2, GaloisField p (k + 1)) :=
        natCard_le_natCard_sl2 (GaloisField p (k + 1))

private lemma exists_finPermToFinitary_eq {g : Equiv.Perm.finitary ℕ} {N m : ℕ} (hNm : N ≤ m)
    (hg : ∀ n : ℕ, N ≤ n → (g : Equiv.Perm ℕ) n = n)
    (hginv : ∀ n : ℕ, N ≤ n → ((g⁻¹ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) n = n) :
    ∃ σ : Equiv.Perm (Fin m), finPermToFinitary m σ = g := by
  have hlt_g : ∀ i : Fin m, (g : Equiv.Perm ℕ) i.1 < m := fun i ↦ by
    by_contra hge
    have hfix := hginv ((g : Equiv.Perm ℕ) i.1) (hNm.trans (not_lt.mp hge))
    have h1 : ((g⁻¹ * g : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) i.1 =
        ((g : Equiv.Perm ℕ) i.1) := hfix
    rw [inv_mul_cancel] at h1
    exact hge (h1 ▸ i.2)
  have hlt_ginv : ∀ i : Fin m, ((g⁻¹ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) i.1 < m := fun i ↦ by
    by_contra hge
    have hfix := hg (((g⁻¹ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) i.1)
      (hNm.trans (not_lt.mp hge))
    have h1 : ((g * g⁻¹ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) i.1 =
        (((g⁻¹ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) i.1) := hfix
    rw [mul_inv_cancel] at h1
    exact hge (h1 ▸ i.2)
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun i ↦ ⟨(g : Equiv.Perm ℕ) i.1, hlt_g i⟩
      invFun := fun i ↦ ⟨((g⁻¹ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) i.1, hlt_ginv i⟩
      left_inv := fun i ↦ Fin.ext <| by
        change ((g⁻¹ * g : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) i.1 = i.1
        rw [inv_mul_cancel]; rfl
      right_inv := fun i ↦ Fin.ext <| by
        change ((g * g⁻¹ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) i.1 = i.1
        rw [mul_inv_cancel]; rfl }
  refine ⟨σ, Subtype.ext <| Equiv.ext fun n ↦ ?_⟩
  rcases lt_or_ge n m with hnm | hnm
  · rw [finPermToFinitary_apply_lt σ hnm]
    rfl
  · rw [finPermToFinitary_apply_ge σ hnm, hg n (hNm.trans hnm)]

/-- For every prime `p`, the subgroup sequence `finitarySymFolnerSeq p` is a left Følner sequence in
`Equiv.Perm.finitary ℕ`: every finitary permutation lies inside `finitarySymFolnerSeq p k` for all
sufficiently large `k`, making the translation symmetric difference eventually empty. -/
theorem isFoelnerSeq_finitarySymFolnerSeq (p : ℕ) [Fact p.Prime] :
    Group.IsFoelnerSeq (finitarySymFolnerSeq p) := by
  have hp : p.Prime := Fact.out
  rw [Group.isFoelnerSeq_iff]
  refine ⟨fun k ↦ by rw [finitarySymFolnerSeq_def]; exact Finset.univ_nonempty.map, fun g ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ :=
    TauCeti.eventually_eq_self_of_finite_compl_fixedBy (Equiv.Perm.mem_finitary.mp g.2)
  obtain ⟨N₂, hN₂⟩ :=
    TauCeti.eventually_eq_self_of_finite_compl_fixedBy (Equiv.Perm.mem_finitary.mp g⁻¹.2)
  let N : ℕ := max N₁ N₂
  refine tendsto_const_nhds.congr' ?_
  refine (eventually_ge_atTop N).mono fun k hk ↦ ?_
  dsimp only
  set m : ℕ := Nat.card SL(2, GaloisField p (k + 1))
  have hNm : N ≤ m := by
    have hk_lt : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
    exact (hk.trans (Nat.le_succ k)).trans (hk_lt.le.trans (le_natCard_sl2_galoisField p k))
  obtain ⟨σ_g, hσ_g⟩ := exists_finPermToFinitary_eq hNm
    (fun n hn ↦ hN₁ n ((le_max_left N₁ N₂).trans hn))
    (fun n hn ↦ hN₂ n ((le_max_right N₁ N₂).trans hn))
  have hsmul_eq : g • (finitarySymFolnerSeq p k : Set (Equiv.Perm.finitary ℕ)) =
      (finitarySymFolnerSeq p k : Set (Equiv.Perm.finitary ℕ)) := by
    ext x
    simp only [finitarySymFolnerSeq_def, Finset.coe_map, Finset.coe_univ, Set.image_univ,
      Function.Embedding.coeFn_mk, Set.mem_smul_set, Set.mem_range, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
      exact ⟨σ_g * τ, by rw [map_mul, hσ_g]⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨finPermToFinitary m (σ_g⁻¹ * τ), ⟨σ_g⁻¹ * τ, rfl⟩,
        by rw [← hσ_g, ← map_mul, mul_inv_cancel_left]⟩
  symm
  rw [hsmul_eq, symmDiff_self, Set.bot_eq_empty, Set.ncard_empty, Nat.cast_zero, zero_div]

/-- **Orbit $\varepsilon$-entropy reduction to `Equiv.Perm (Fin m)`.**
Given a probability-measure-preserving action of `Equiv.Perm.finitary ℕ` on `(X, μ)` and a
measurable coloring `ξ : X → Fin p` (`0 < p ≤ m`) satisfying
`ξ (sigmaZeroFinitary p • x) ≠ ξ x` almost everywhere, for every `ε ∈ (0, 1)` there exists an
orbit basepoint `x₀ : X` whose induced coloring `c σ = ξ (finPermToFinitary m σ • x₀)` on
`S = Equiv.Perm (Fin m)` shifts every `σ` under `sigmaZeroPerm p m` and satisfies
`epsEntropy (uniformOn Set.univ) (univAvgSemimetric S (cutSemimetric c)) ε ≤
  epsEntropy μ (groupAvgSemimetric F_m (cutSemimetric ξ)) (ε ^ 2)` where `F_m` is the embedded
finite symmetric group `S_m` inside `Equiv.Perm.finitary ℕ`. -/
theorem exists_orbit_epsEntropy_le_epsEntropy_finPerm
    {p m : ℕ} (hp : 0 < p) (hpm : p ≤ m) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction (Equiv.Perm.finitary ℕ) X]
    [MeasurableConstSMul (Equiv.Perm.finitary ℕ) X]
    [SMulInvariantMeasure (Equiv.Perm.finitary ℕ) X μ]
    {ξ : X → Fin p} (hξ : Measurable ξ)
    (hξ_shift : ∀ᵐ x ∂μ, ξ (sigmaZeroFinitary p • x) ≠ ξ x)
    [MeasurableSpace (Equiv.Perm (Fin m))]
    [MeasurableSingletonClass (Equiv.Perm (Fin m))]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ x₀ : X,
      (∀ σ : Equiv.Perm (Fin m),
        ξ (finPermToFinitary m (sigmaZeroPerm p m * σ) • x₀) ≠
          ξ (finPermToFinitary m σ • x₀)) ∧
      epsEntropy (ProbabilityTheory.uniformOn Set.univ)
        (univAvgSemimetric (Equiv.Perm (Fin m))
          (cutSemimetric (fun σ ↦ ξ (finPermToFinitary m σ • x₀)))) ε ≤
        epsEntropy μ
          (groupAvgSemimetric
            (Finset.univ.map ⟨finPermToFinitary m,
              finPermToFinitary_injective m⟩)
            (cutSemimetric ξ))
          (ε ^ 2) := by
  classical
  let S := Equiv.Perm (Fin m)
  let ι := finPermToFinitary m
  let F_m : Finset (Equiv.Perm.finitary ℕ) :=
    Finset.univ.map ⟨ι, finPermToFinitary_injective m⟩
  have hS_disc : DiscreteMeasurableSpace S := inferInstance
  have _ : MeasurableConstSMul S S := ⟨fun _ ↦ measurable_of_countable _⟩
  have hadm_ρ : IsAdmissibleSemimetric μ (cutSemimetric ξ) :=
    isAdmissibleSemimetric_cutSemimetric μ hξ
  have hadm_avg : IsAdmissibleSemimetric μ (groupAvgSemimetric F_m (cutSemimetric ξ)) :=
    hadm_ρ.groupAvgSemimetric F_m
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε_sq_lt : ε ^ 2 < ε := by nlinarith
  have hex := hadm_avg.exists_isEpsEntropyCover hε_sq_pos
  set K_cov : ℕ := minEpsEntropyCover μ (groupAvgSemimetric F_m (cutSemimetric ξ)) (ε ^ 2)
  have hK_pos : 0 < K_cov := minEpsEntropyCover_pos hex
  obtain ⟨_, X₀, P, hX₀, _, huniv, hμX₀, hPdiam⟩ :=
    isEpsEntropyCover_iff.mp (isEpsEntropyCover_minEpsEntropyCover hex)
  let badShift : Set X := {x : X | ξ (sigmaZeroFinitary p • x) = ξ x}
  have hbad_null : μ badShift = 0 := by
    simpa [badShift] using ae_iff.mp hξ_shift
  let E_good : Set X := ⋂ σ : S, ((ι σ • ·) ⁻¹' badShift)ᶜ
  have hE_compl_null : μ E_goodᶜ = 0 := by
    have hcomp : E_goodᶜ = ⋃ σ : S, (ι σ • ·) ⁻¹' badShift := by simp [E_good]
    rw [hcomp]
    refine measure_iUnion_null fun σ ↦ ?_
    rw [measure_preimage_smul, hbad_null]
  let badCount : X → ℝ≥0∞ := fun x ↦ ∑ σ : S, X₀.indicator 1 (ι σ • x)
  have hlint : ∫⁻ x, badCount x ∂μ = μ X₀ * (Fintype.card S : ℝ≥0∞) := by
    calc ∫⁻ x, badCount x ∂μ
        = ∑ σ : S, ∫⁻ x, ((ι σ • ·) ⁻¹' X₀).indicator 1 x ∂μ := by
          refine lintegral_finsetSum Finset.univ fun σ _ ↦ ?_
          exact measurable_const.indicator (hX₀.preimage (measurable_const_smul (ι σ)))
      _ = ∑ σ : S, μ ((ι σ • ·) ⁻¹' X₀) :=
          Finset.sum_congr rfl fun σ _ ↦
            lintegral_indicator_one (hX₀.preimage (measurable_const_smul (ι σ)))
      _ = ∑ _σ : S, μ X₀ :=
          Finset.sum_congr rfl fun σ _ ↦ measure_preimage_smul μ (ι σ) X₀
      _ = μ X₀ * (Fintype.card S : ℝ≥0∞) := by simp [mul_comm]
  have hS_ne0 : (Fintype.card S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hS_top : (Fintype.card S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hμX₀_lt : μ X₀ < ENNReal.ofReal ε :=
    hμX₀.trans ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr hε_sq_lt)
  have hex_x₀ : ∃ x₀ ∈ E_good,
      badCount x₀ < ENNReal.ofReal ε * (Fintype.card S : ℝ≥0∞) := by
    by_contra hnone
    push Not at hnone
    have hae : ∀ᵐ x ∂μ, ENNReal.ofReal ε * (Fintype.card S : ℝ≥0∞) ≤ badCount x :=
      ae_iff.mpr <| measure_mono_null (fun x hx ↦ fun hxE ↦ hx (hnone x hxE)) hE_compl_null
    have hle := lintegral_mono_ae hae
    rw [lintegral_const, measure_univ, mul_one, hlint] at hle
    exact not_lt_of_ge hle (ENNReal.mul_lt_mul_left hS_ne0 hS_top hμX₀_lt)
  obtain ⟨x₀, hx₀E, hx₀_cnt⟩ := hex_x₀
  have hσ₀_eq : ι (sigmaZeroPerm p m) = sigmaZeroFinitary p :=
    finPermToFinitary_sigmaZeroPerm hp hpm
  refine ⟨x₀, fun σ ↦ ?_, ?_⟩
  · rw [map_mul, hσ₀_eq, mul_smul]
    exact Set.mem_iInter.mp hx₀E σ
  · let φ : S → X := fun σ ↦ ι σ • x₀
    let c : S → Fin p := fun σ ↦ ξ (φ σ)
    have hcut_eq : ∀ u v : S, cutSemimetric c u v = cutSemimetric ξ (ι u • x₀) (ι v • x₀) :=
      fun u v ↦ by
        by_cases huv : ξ (ι u • x₀) = ξ (ι v • x₀)
        · have huv' : c u = c v := huv
          rw [cutSemimetric_eq_zero_iff.mpr huv', cutSemimetric_eq_zero_iff.mpr huv]
        · have huv' : c u ≠ c v := huv
          rw [cutSemimetric_eq_one_iff.mpr huv', cutSemimetric_eq_one_iff.mpr huv]
    have havg_eq : univAvgSemimetric S (cutSemimetric c) =
        fun σ₁ σ₂ ↦ groupAvgSemimetric F_m (cutSemimetric ξ) (φ σ₁) (φ σ₂) := by
      ext σ₁ σ₂
      have horb := finset_avg_orbit_eq_univAvgSemimetric
        (finPermToFinitary_injective m) (cutSemimetric ξ) x₀ σ₁ σ₂
      have hfun : (fun u v : S ↦ cutSemimetric ξ (ι u • x₀) (ι v • x₀)) = cutSemimetric c := by
        ext u v
        exact (hcut_eq u v).symm
      rw [hfun] at horb
      rw [← horb, ← groupAvgSemimetric_def]
    have hcov_S : IsEpsEntropyCover (ProbabilityTheory.uniformOn Set.univ)
        (univAvgSemimetric S (cutSemimetric c)) ε K_cov := by
      refine isEpsEntropyCover_iff.mpr ⟨hK_pos, φ ⁻¹' X₀, fun i ↦ φ ⁻¹' P i,
        hS_disc.forall_measurableSet _, fun _ ↦ hS_disc.forall_measurableSet _, ?_, ?_, ?_⟩
      · rw [← Set.preimage_iUnion, ← Set.preimage_union, huniv, Set.preimage_univ]
      · rw [uniformOn_univ_apply_measurableSet (hS_disc.forall_measurableSet _),
          Nat.card_eq_fintype_card, ENNReal.div_lt_iff (Or.inl hS_ne0) (Or.inl hS_top)]
        have hncard_eq : ((φ ⁻¹' X₀).ncard : ℝ≥0∞) = badCount x₀ := by
          have hfin_eq : (φ ⁻¹' X₀).toFinset = Finset.univ.filter (fun σ : S ↦ φ σ ∈ X₀) := by
            ext σ
            simp
          rw [Set.ncard_eq_toFinset_card', hfin_eq, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          by_cases hσ : φ σ ∈ X₀ <;> simp [hσ, φ]
        rwa [hncard_eq]
      · intro i
        rw [havg_eq, semimetricDiam_comp]
        exact ((semimetricDiam_mono (Set.image_preimage_subset φ (P i))).trans_lt
          (hPdiam i)).trans_le (ENNReal.ofReal_le_ofReal hε_sq_lt.le)
    have hmeas_c : IsMeasurableSemimetric (cutSemimetric c) :=
      IsMeasurableSemimetric.of_discrete (cutSemimetric_nonneg c) (cutSemimetric_self c)
        (cutSemimetric_symm c) (cutSemimetric_triangle c)
    have hadm_S : IsAdmissibleSemimetric (ProbabilityTheory.uniformOn Set.univ)
        (univAvgSemimetric S (cutSemimetric c)) :=
      (isMeasurableSemimetric_univAvgSemimetric S hmeas_c).isAdmissibleSemimetric_of_finite _
    rw [epsEntropy_def μ (groupAvgSemimetric F_m (cutSemimetric ξ)) (ε ^ 2)]
    exact (epsEntropy_le_logb_iff hadm_S hε0 hK_pos).mpr hcov_S

/-- **Uniform $\varepsilon$-entropy lower bound along `finitarySymFolnerSeq`.**
For an odd prime `p`, any measurable `ξ : X → Fin p` shifted almost everywhere by
`sigmaZeroFinitary p` under a probability-measure-preserving action of `Equiv.Perm.finitary ℕ`, any
`k : ℕ`, and any `ε ∈ (0, (1 / (384 * p ^ 3)) ^ 4)`,
`symGroupEntropyConst * Real.log (Real.log ((finitarySymFolnerSeq p k).card : ℝ)) ≤
  scalingEntropyFun μ (finitarySymFolnerSeq p) (cutSemimetric ξ) k (ε ^ 2)`. -/
theorem log_log_card_le_scalingEntropyFun_finitarySymFolnerSeq
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction (Equiv.Perm.finitary ℕ) X]
    [MeasurableConstSMul (Equiv.Perm.finitary ℕ) X]
    [SMulInvariantMeasure (Equiv.Perm.finitary ℕ) X μ]
    {ξ : X → Fin p} (hξ : Measurable ξ)
    (hξ_shift : ∀ᵐ x ∂μ, ξ (sigmaZeroFinitary p • x) ≠ ξ x)
    (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε_ub : ε < (1 / (384 * (p : ℝ) ^ 3)) ^ 4) :
    symGroupEntropyConst * Real.log (Real.log ((finitarySymFolnerSeq p k).card : ℝ)) ≤
      scalingEntropyFun μ (finitarySymFolnerSeq p) (cutSemimetric ξ) k (ε ^ 2) := by
  have hp : p.Prime := Fact.out
  let S := Equiv.Perm (Fin (Nat.card SL(2, GaloisField p (k + 1))))
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := inferInstance
  have hp_r : (3 : ℝ) ≤ p := by
    have := hp.two_le
    exact_mod_cast (by omega : 3 ≤ p)
  have hε1 : ε < 1 := by
    have hgt1 : (1 : ℝ) < 384 * (p : ℝ) ^ 3 := by nlinarith [sq_nonneg (p : ℝ)]
    exact hε_ub.trans (pow_lt_one₀ (by positivity) ((div_lt_one (by linarith)).mpr hgt1)
      (by norm_num))
  have hpm : p ≤ Nat.card SL(2, GaloisField p (k + 1)) :=
    (Nat.le_self_pow (Nat.succ_ne_zero k) p).trans (le_natCard_sl2_galoisField p k)
  obtain ⟨x₀, hc_shift, horb_le⟩ :=
    exists_orbit_epsEntropy_le_epsEntropy_finPerm hp.pos hpm μ hξ hξ_shift hε0 hε1
  have hlin := log_log_card_perm_le_epsEntropy_groupAvg_cutSemimetric (k := GaloisField p (k + 1))
    hp hp2
    (fun σ ↦ ξ (finPermToFinitary (Nat.card SL(2, GaloisField p (k + 1))) σ • x₀))
    hc_shift hε0 hε_ub
  have hcard_eq : Fintype.card S = (finitarySymFolnerSeq p k).card := by
    rw [card_finitarySymFolnerSeq, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard_eq, scalingEntropyFun_def, finitarySymFolnerSeq_def]
  exact hlin.trans horb_le

/-- **Asymptotic double-logarithmic scaling entropy lower bound on `Equiv.Perm.finitary ℕ`.**
For every odd prime `p` and every essentially free probability-measure-preserving action of
`Equiv.Perm.finitary ℕ` on a standard Borel probability space `(X, μ)`, the scaling entropy along
`finitarySymFolnerSeq p` dominates `k ↦ log (log |(finitarySymFolnerSeq p k)|)`. -/
theorem finitary_sym_scalingEntropy_ge_log_log (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction (Equiv.Perm.finitary ℕ) X]
    [MeasurableConstSMul (Equiv.Perm.finitary ℕ) X]
    [SMulInvariantMeasure (Equiv.Perm.finitary ℕ) X μ]
    [MulAction.IsEssentiallyFree (Equiv.Perm.finitary ℕ) X μ] :
    scalingClassOf
        (fun k _ ↦ Real.log (Real.log ((finitarySymFolnerSeq p k).card : ℝ))) ≤
      scalingEntropy (Equiv.Perm.finitary ℕ) μ (finitarySymFolnerSeq p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨ξ, hξ_meas, _, hξ_shift⟩ := exists_measurable_coloring_of_isEssentiallyFree μ
    (orderOf_sigmaZeroFinitary hp) hp.two_le
  let ρ : X → X → ℝ := cutSemimetric ξ
  have hρ_sum : IsSummableSemimetric μ ρ := isSummableSemimetric_cutSemimetric μ hξ_meas
  have hρ_adm : IsAdmissibleSemimetric μ ρ := isAdmissibleSemimetric_cutSemimetric μ hξ_meas
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  let B : ℝ := (1 / (384 * (p : ℝ) ^ 3)) ^ 4
  have hB_pos : 0 < B := by positivity
  let ε₀ : ℝ := B / 2
  have hε₀_pos : 0 < ε₀ := half_pos hB_pos
  have hε₀_lt : ε₀ < B := half_lt_self hB_pos
  have hdom₁ : scalingDominates
      (fun k _ ↦ Real.log (Real.log ((finitarySymFolnerSeq p k).card : ℝ)))
      (scalingEntropyFun μ (finitarySymFolnerSeq p) ρ) := by
    rw [scalingDominates_iff]
    intro _ _
    refine ⟨ε₀ ^ 2, sq_pos_of_pos hε₀_pos, ?_⟩
    rw [seqDominates_iff]
    have hc_pos : 0 < symGroupEntropyConst := symGroupEntropyConst_pos
    refine ⟨symGroupEntropyConst⁻¹, inv_pos.mpr hc_pos, Eventually.of_forall fun k ↦ ?_⟩
    have hle := log_log_card_le_scalingEntropyFun_finitarySymFolnerSeq p hp2 μ hξ_meas hξ_shift k
      hε₀_pos hε₀_lt
    calc Real.log (Real.log ((finitarySymFolnerSeq p k).card : ℝ))
        = symGroupEntropyConst⁻¹ *
            (symGroupEntropyConst *
              Real.log (Real.log ((finitarySymFolnerSeq p k).card : ℝ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ symGroupEntropyConst⁻¹ *
            scalingEntropyFun μ (finitarySymFolnerSeq p) ρ k (ε₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)
  have hdom₂ : scalingDominates
      (scalingEntropyFun μ (finitarySymFolnerSeq p) ρ)
      (scalingEntropyFun μ (finitarySymFolnerSeq p) (stdBorelMetric X)) :=
    scalingDominates_scalingEntropyFun μ (isFoelnerSeq_finitarySymFolnerSeq p)
      hρ_sum hρ_adm (isAdmissibleSemimetric_stdBorelMetric μ)
      (isGeneratingSemimetric_stdBorelMetric (Equiv.Perm.finitary ℕ) μ)
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff]
  exact hdom₁.trans hdom₂

end SymmetricGroupFolnerAndOrbit

/-! ### 4. Divergence of the lower bound and scaling entropy growth gap for $S_\infty$ -/

section GrowthGapTheorem

/-- For every prime `p`, the double-logarithmic Følner cardinality sequence
`k ↦ Real.log (Real.log ((finitarySymFolnerSeq p k).card : ℝ))` tends to `+∞` as `k → ∞`. -/
theorem tendsto_log_log_card_finitarySymFolnerSeq (p : ℕ) [Fact p.Prime] :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log ((finitarySymFolnerSeq p k).card : ℝ)))
      atTop atTop := by
  have hp : p.Prime := Fact.out
  have hlin_tendsto : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * Real.log 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
      (Real.log_pos (by norm_num))
  have hlog_tendsto :
      Tendsto (fun k : ℕ ↦ Real.log ((finitarySymFolnerSeq p k).card : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hlin_tendsto
    have hpow_le : 2 ^ (k + 1) ≤ (finitarySymFolnerSeq p k).card := by
      rw [card_finitarySymFolnerSeq]
      exact (Nat.pow_le_pow_left hp.two_le (k + 1)).trans
        ((le_natCard_sl2_galoisField p k).trans (Nat.self_le_factorial _))
    calc ((k : ℝ) + 1) * Real.log 2
        = Real.log ((2 : ℝ) ^ (k + 1)) := by
          rw [Real.log_pow]; push_cast; rfl
      _ ≤ Real.log ((finitarySymFolnerSeq p k).card : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hpow_le)
  exact Real.tendsto_log_atTop.comp hlog_tendsto

/-- For every odd prime `p`, `Equiv.Perm.finitary ℕ` has a scaling entropy growth gap along the
Følner sequence `finitarySymFolnerSeq p`. -/
theorem hasScalingEntropyGap_finitarySymFolnerSeq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    HasScalingEntropyGap (Equiv.Perm.finitary ℕ) (finitarySymFolnerSeq p) := by
  rw [hasScalingEntropyGap_def]
  refine ⟨isFoelnerSeq_finitarySymFolnerSeq p,
    fun k ↦ Real.log (Real.log ((finitarySymFolnerSeq p k).card : ℝ)), ?_,
    fun X _ _ μ _ _ _ _ _ ↦ finitary_sym_scalingEntropy_ge_log_log p hp2 μ⟩
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ :=
    ((tendsto_log_log_card_finitarySymFolnerSeq p).eventually (eventually_gt_atTop B)).exists
  exact hk.not_ge (hB ⟨k, rfl⟩)

/-- The finitary symmetric group `Equiv.Perm.finitary ℕ` of all finitely supported permutations of
`ℕ` has a scaling entropy growth gap. -/
theorem hasScalingEntropyGapGroup_finitary_nat :
    HasScalingEntropyGapGroup (Equiv.Perm.finitary ℕ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨finitarySymFolnerSeq 3, hasScalingEntropyGap_finitarySymFolnerSeq 3 (by decide)⟩

/-- For every countably infinite index type `ι`, the finitary symmetric group
`Equiv.Perm.finitary ι` has a scaling entropy growth gap. -/
theorem hasScalingEntropyGapGroup_finitary {ι : Type*} [Countable ι] [Infinite ι] :
    HasScalingEntropyGapGroup (Equiv.Perm.finitary ι) := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  obtain ⟨e⟩ := Function.Embedding.antisymm ⟨f, hf⟩ (Infinite.natEmbedding ι)
  exact (hasScalingEntropyGapGroup_iff_of_mulEquiv (finitaryCongr e)).mpr
    hasScalingEntropyGapGroup_finitary_nat

/-- **Scaling entropy growth gap for the infinite symmetric group $S_\infty$ on $\mathbb{Z}$.**
The group `Equiv.Perm.finitary ℤ` of all finitely supported permutations of the integers has a
scaling entropy growth gap. -/
theorem hasScalingEntropyGapGroup_finitary_int :
    HasScalingEntropyGapGroup (Equiv.Perm.finitary ℤ) :=
  hasScalingEntropyGapGroup_finitary

end GrowthGapTheorem

end Papers.arxiv_2311_17580
