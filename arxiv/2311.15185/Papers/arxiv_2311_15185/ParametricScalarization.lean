module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bin Chen and Yu Han, "Contractibility of the solution sets for set optimization problems",
arXiv:2311.15185 (v1), https://arxiv.org/abs/2311.15185v1. Original paper copyright (c) 2023
Bin Chen and Yu Han, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2311_15185/README.md. -/

public import Papers.arxiv_2311_15185.ConvexFiberHomotopy
public import Papers.arxiv_2311_15185.Preliminaries

/-!
# Arcwise Connectedness and Contractibility of p-Minimal Solution Sets

Parametric linear scalarization for set optimization problems under `SetLeP` and `SetLtP`,
establishing the arcwise connectedness and contractibility of `pWeakMinimalSolSet` and
`pMinimalSolSet`:

1. **Scalarized solution sets**: `Papers.arxiv_2311_15185.pScalarSolSet` (`Q(f)`) defined via
   `EReal` extrema
   so empty or unbounded images cannot trigger totalized real defaults, `mem_pScalarSolSet_iff`,
   `mem_pScalarSolSet_iff_csSup_le_csInf`, and weak-star
   `Papers.arxiv_2311_15185.pWeakScalarSolSet`.
2. **Hahn–Banach scalarization over `B_e^*`**:
   `Papers.arxiv_2311_15185.mem_pWeakMinimalSolSet_iff_not_exists`,
   `Papers.arxiv_2311_15185.pWeakMinimalSolSet_eq_biUnion_dualBase`, and
   `Papers.arxiv_2311_15185.pWeakMinimalSolSet_eq_biUnion_weakDualBase`.
3. **Weak-star upper semicontinuity and singleton structure**:
   `Papers.arxiv_2311_15185.isSetUSCOn_pWeakScalarSolSet`,
   `Papers.arxiv_2311_15185.subsingleton_pScalarSolSet`,
   `Papers.arxiv_2311_15185.existsUnique_mem_pScalarSolSet_of_nonempty`,
   `Papers.arxiv_2311_15185.exists_eq_singleton_pScalarSolSet`, and counterexamples on `ℝ` showing
   `f ≠ 0` and
   `-C`-lower semicontinuity are essential.
4. **Equality, arcwise connectedness, and contractibility**:
   `Papers.arxiv_2311_15185.pWeakMinimalSolSet_eq_pMinimalSolSet`,
   `Papers.arxiv_2311_15185.isArcwiseConnectedSet_pWeakMinimalSolSet`,
   `Papers.arxiv_2311_15185.isArcwiseConnectedSet_pMinimalSolSet`,
   `Papers.arxiv_2311_15185.isContractibleSet_pWeakMinimalSolSet`, and
   `Papers.arxiv_2311_15185.isContractibleSet_pMinimalSolSet`.

## Main declarations

- `Papers.arxiv_2311_15185.pScalarSolSet`, `Papers.arxiv_2311_15185.pWeakScalarSolSet`,
  `Papers.arxiv_2311_15185.mem_pScalarSolSet_iff`,
  `Papers.arxiv_2311_15185.mem_pScalarSolSet_iff_csSup_le_csInf`.
- `Papers.arxiv_2311_15185.mem_pWeakMinimalSolSet_iff_not_exists`,
  `Papers.arxiv_2311_15185.pWeakMinimalSolSet_eq_biUnion_dualBase`,
  `Papers.arxiv_2311_15185.pWeakMinimalSolSet_eq_biUnion_weakDualBase`.
- `Papers.arxiv_2311_15185.isSetUSCOn_pWeakScalarSolSet`,
  `Papers.arxiv_2311_15185.subsingleton_pScalarSolSet`,
  `Papers.arxiv_2311_15185.existsUnique_mem_pScalarSolSet_of_nonempty`,
  `Papers.arxiv_2311_15185.exists_eq_singleton_pScalarSolSet`,
  `Papers.arxiv_2311_15185.pNonnegRayCone`.
- `Papers.arxiv_2311_15185.pWeakMinimalSolSet_eq_pMinimalSolSet`,
  `Papers.arxiv_2311_15185.isArcwiseConnectedSet_pWeakMinimalSolSet`,
  `Papers.arxiv_2311_15185.isArcwiseConnectedSet_pMinimalSolSet`,
  `Papers.arxiv_2311_15185.isContractibleSet_pWeakMinimalSolSet`,
  `Papers.arxiv_2311_15185.isContractibleSet_pMinimalSolSet`.

## Source correspondence

Corresponds to Section 5 of `main.tex` (`arXiv:2311.15185v1`):
- Lines 571–575: `Papers.arxiv_2311_15185.pScalarSolSet`,
  `Papers.arxiv_2311_15185.pScalarSolSet_def`,
  `Papers.arxiv_2311_15185.mem_pScalarSolSet_iff`,
  `Papers.arxiv_2311_15185.mem_pScalarSolSet_iff_csSup_le_csInf`,
  `Papers.arxiv_2311_15185.pWeakScalarSolSet`, `Papers.arxiv_2311_15185.pWeakScalarSolSet_def`,
  `Papers.arxiv_2311_15185.mem_pWeakScalarSolSet_iff`.
- : `Papers.arxiv_2311_15185.mem_pWeakMinimalSolSet_iff_not_exists`,
  `Papers.arxiv_2311_15185.pWeakMinimalSolSet_eq_biUnion_dualBase`,
  `Papers.arxiv_2311_15185.pWeakMinimalSolSet_eq_biUnion_weakDualBase`.
- : `Papers.arxiv_2311_15185.isSetUSCOn_pWeakScalarSolSet`.
- : `Papers.arxiv_2311_15185.subsingleton_pScalarSolSet`,
  `Papers.arxiv_2311_15185.existsUnique_mem_pScalarSolSet_of_nonempty`,
  `Papers.arxiv_2311_15185.exists_eq_singleton_pScalarSolSet`,
  `Papers.arxiv_2311_15185.pNonnegRayCone`,
  `Papers.arxiv_2311_15185.isRegular_pNonnegRayCone`,
  `Papers.arxiv_2311_15185.zero_mem_strongDual_pNonnegRayCone`,
  `Papers.arxiv_2311_15185.isStrictlyPConeConvexlikeOn_singleton_Icc`,
  `Papers.arxiv_2311_15185.isStrictlyQuasiPConeConvexlikeOn_singleton_Icc`,
  `Papers.arxiv_2311_15185.isConeLSCOn_singleton_Icc`,
  `Papers.arxiv_2311_15185.pScalarSolSet_zero_eq_Icc_counterexample`,
  `Papers.arxiv_2311_15185.not_exists_eq_singleton_pScalarSolSet_zero`,
  `Papers.arxiv_2311_15185.one_mem_interior_pNonnegRayCone`,
  `Papers.arxiv_2311_15185.id_mem_dualBase_pNonnegRayCone`,
  `Papers.arxiv_2311_15185.isStrictlyPConeConvexlikeOn_discontinuous_counterexample`,
  `Papers.arxiv_2311_15185.isStrictlyQuasiPConeConvexlikeOn_discontinuous_counterexample`,
  `Papers.arxiv_2311_15185.pScalarSolSet_discontinuous_eq_empty_counterexample`,
  `Papers.arxiv_2311_15185.not_exists_eq_singleton_pScalarSolSet_discontinuous`.
- : `Papers.arxiv_2311_15185.pWeakMinimalSolSet_eq_pMinimalSolSet`.
- : `Papers.arxiv_2311_15185.isArcwiseConnectedSet_pWeakMinimalSolSet`,
  `Papers.arxiv_2311_15185.isArcwiseConnectedSet_pMinimalSolSet`.
- : `Papers.arxiv_2311_15185.isContractibleSet_pWeakMinimalSolSet`,
  `Papers.arxiv_2311_15185.isContractibleSet_pMinimalSolSet`.

## Formalization Notes

- Statement discrepancy in  (`arXiv:2311.15185v1`, Section 5, lines 589–591):
  the statement asserts that `Q(f)` is a singleton whenever `f ∈ C^*` and `F` is strictly quasi
  `p`-`C`-convexlike on `K`, omitting both `f ≠ 0` and the topological/boundedness hypotheses
  needed for `Q(f)` to be nonempty. First, `0 ∈ C^*` yields `Q(0) = K`, which is not a singleton on
  `K = [0, 1] ⊆ ℝ` with `C = [0, ∞)` and `F(x) = {x}`
  (`Papers.arxiv_2311_15185.not_exists_eq_singleton_pScalarSolSet_zero`). Second, even for `f = id
  ∈ B_1^*` on
  `K = [0, 1] ⊆ ℝ` with `C = [0, ∞)`, the discontinuous objective `F(0) = {1}`, `F(x) = {x}`
  (`x ≠ 0`) is strictly `p`-`C`-convexlike (hence strictly quasi `p`-`C`-convexlike) with nonempty
  compact `-C`-convex values, yet `Q(f) = ∅`
  (`Papers.arxiv_2311_15185.pScalarSolSet_discontinuous_eq_empty_counterexample`,
  `Papers.arxiv_2311_15185.not_exists_eq_singleton_pScalarSolSet_discontinuous`). Uniqueness holds
  for all
  nonzero `f ∈ C^*` (`Papers.arxiv_2311_15185.subsingleton_pScalarSolSet`), and singleton
  existence and
  uniqueness hold when `K` is nonempty and compact and `F` is `-C`-lower semicontinuous on `K` with
  nonempty `-C`-bounded values (`Papers.arxiv_2311_15185.exists_eq_singleton_pScalarSolSet`); all
  of these
  hypotheses are present in  and , whose statements hold without
  modification.
- Proof notes for  and  (`arXiv:2311.15185v1`, Section 5, lines
  600–606): in , strict `p`-`C`-convexlikeness implies off-diagonal
  `p`-`C`-convexlikeness (`x₁ ≠ x₂`), which suffices for the Hahn–Banach scalarization because
  `coneUpperSection C (F y)` is already convex when `y₁ = y₂`. In , contractibility
  is established via `Papers.arxiv_2311_15185.contractibleSpace_of_convex_fibers` applied to the
  continuous
  convex-fiber surjection `weakDualBase C e → pWeakMinimalSolSet C F K` for any metric space `X`.-/

@[expose] public section

open scoped Pointwise Topology

namespace Papers.arxiv_2311_15185

/-! ### Scalarized solution sets $Q(f)$ -/

section ScalarSolSet
variable {X Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- Scalarized solution set `Q(f)` of `min_{x ∈ K} F(x)` for a continuous linear functional `f`,
defined via extended-real extrema in `EReal` so that empty or unbounded images are not distorted by
totalized real extrema. -/
def pScalarSolSet (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) (f : StrongDual ℝ Y) : Set X :=
  {x ∈ K | ∀ y ∈ K,
    sSup ((fun a : Y ↦ (f a : EReal)) '' F x) ≤
      sInf ((fun b : Y ↦ (f b : EReal)) '' coneUpperSection C (F y))}

lemma pScalarSolSet_def (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) (f : StrongDual ℝ Y) :
    pScalarSolSet C F K f =
      {x ∈ K | ∀ y ∈ K,
        sSup ((fun a : Y ↦ (f a : EReal)) '' F x) ≤
          sInf ((fun b : Y ↦ (f b : EReal)) '' coneUpperSection C (F y))} := rfl

@[simp, grind =] lemma mem_pScalarSolSet_iff {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {f : StrongDual ℝ Y} {x : X} :
    x ∈ pScalarSolSet C F K f ↔
      x ∈ K ∧ ∀ y ∈ K, ∀ a ∈ F x, ∀ b ∈ coneUpperSection C (F y), f a ≤ f b := by
  simp only [pScalarSolSet, Set.mem_ofPred_eq, sSup_le_iff, le_sInf_iff, Set.forall_mem_image,
    EReal.coe_le_coe_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h a ha b hb ↦ h hb ha, fun h b hb a ha ↦ h a ha b hb⟩

/-- Weak-star parameterized scalarized solution set `Q(f)` for `f : WeakDual ℝ Y`. -/
def pWeakScalarSolSet (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) (f : WeakDual ℝ Y) : Set X :=
  pScalarSolSet C F K (f : StrongDual ℝ Y)

lemma pWeakScalarSolSet_def (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) (f : WeakDual ℝ Y) :
    pWeakScalarSolSet C F K f = pScalarSolSet C F K (f : StrongDual ℝ Y) := rfl

@[simp, grind =] lemma mem_pWeakScalarSolSet_iff {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {f : WeakDual ℝ Y} {x : X} :
    x ∈ pWeakScalarSolSet C F K f ↔
      x ∈ K ∧ ∀ y ∈ K, ∀ a ∈ F x, ∀ b ∈ coneUpperSection C (F y), f a ≤ f b :=
  mem_pScalarSolSet_iff

end ScalarSolSet

section ScalarSolSetNormed
variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- When `C` is solid, `f ∈ C.strongDual`, and `F` has nonempty `negCone C`-bounded values on `K`,
membership in `pScalarSolSet C F K f` agrees with the conditionally complete real supremum-infimum
inequality `sSup (f '' F x) ≤ sInf (f '' coneUpperSection C (F y))`. -/
theorem mem_pScalarSolSet_iff_csSup_le_csInf {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {f : StrongDual ℝ Y} (hC : C.IsSolid) (hf : f ∈ C.strongDual)
    (hne : ∀ z ∈ K, (F z).Nonempty) (hbdd : ∀ z ∈ K, IsConeBounded (negCone C) (F z)) {x : X} :
    x ∈ pScalarSolSet C F K f ↔
      x ∈ K ∧ ∀ y ∈ K, sSup (f '' F x) ≤ sInf (f '' coneUpperSection C (F y)) := by
  rw [mem_pScalarSolSet_iff]
  refine and_congr_right fun hx ↦ forall₂_congr fun y hy ↦ ?_
  have hsec_x := coneUpperSection_nonempty_of_isConeBounded_neg hC (hbdd x hx)
  have hsec_y := coneUpperSection_nonempty_of_isConeBounded_neg hC (hbdd y hy)
  have hbdd_above : BddAbove (f '' F x) := by
    obtain ⟨b₀, hb₀⟩ := hsec_x
    refine ⟨f b₀, fun _ ⟨a, ha, hfa⟩ ↦ hfa ▸ ?_⟩
    have hba := ProperCone.mem_strongDual.mp hf (mem_coneUpperSection_iff.mp hb₀ a ha)
    rwa [map_sub, sub_nonneg] at hba
  have hbdd_below : BddBelow (f '' coneUpperSection C (F y)) := by
    obtain ⟨a₀, ha₀⟩ := hne y hy
    refine ⟨f a₀, fun _ ⟨b, hb, hfb⟩ ↦ hfb ▸ ?_⟩
    have hba := ProperCone.mem_strongDual.mp hf (mem_coneUpperSection_iff.mp hb a₀ ha₀)
    rwa [map_sub, sub_nonneg] at hba
  rw [csSup_le_iff hbdd_above ((hne x hx).image f)]
  exact ⟨fun h _ ⟨a, ha, hfa⟩ ↦ hfa ▸ le_csInf (hsec_y.image f) fun _ ⟨b, hb, hfb⟩ ↦
      hfb ▸ h a ha b hb,
    fun h a ha b hb ↦ (h (f a) ⟨a, ha, rfl⟩).trans (csInf_le hbdd_below ⟨b, hb, rfl⟩)⟩

end ScalarSolSetNormed

/-! ### Non-domination characterization and Hahn–Banach scalarization over $B_e^*$ -/

section WeakMinimalAndScalarization
variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma zero_notMem_interior_of_isSalient_aux [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsSalient) : (0 : Y) ∉ interior (C : Set Y) :=
  fun h0 ↦ zero_notMem_interior_of_isRegular
    (ProperCone.isRegular_iff.mpr ⟨hC, ProperCone.isSolid_iff.mpr ⟨0, h0⟩⟩) h0

private lemma setLtP_imp_setLeH {C : ProperCone ℝ Y} {A B : Set Y}
    (h : SetLtP C A B) : SetLeH C A B := by
  obtain ⟨z, hz_add, hzB⟩ := setLtP_iff.mp h
  rcases Set.mem_add.mp hz_add with ⟨u, hu, c, hc, rfl⟩
  refine setLeH_iff.mpr ⟨u + c, mem_coneUpperSection_iff.mpr fun a ha ↦ ?_, hzB⟩
  rw [show u + c - a = (u - a) + c by abel]
  exact C.add_mem (mem_coneUpperSection_iff.mp hu a ha) (interior_subset hc)

private lemma smul_mem_interior_of_pos {C : ProperCone ℝ Y} {t : ℝ} (ht : 0 < t)
    {e : Y} (he : e ∈ interior (C : Set Y)) : t • e ∈ interior (C : Set Y) := by
  let φ : Y ≃ₜ Y := Homeomorph.smulOfNeZero t ht.ne'
  refine interior_mono ?_ (by rw [← φ.image_interior]; exact ⟨e, he, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩; exact C.smul_mem hy ht.le

/-- If `C` is salient in a nontrivial real normed space and `x₀ ∈ K`, then
`x₀ ∈ pWeakMinimalSolSet C F K` if and only if no `y ∈ K` satisfies `SetLtP C (F y) (F x₀)`. -/
theorem mem_pWeakMinimalSolSet_iff_not_exists [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsSalient) {F : X → Set Y} {K : Set X} {x₀ : X} (hx₀ : x₀ ∈ K) :
    x₀ ∈ pWeakMinimalSolSet C F K ↔ ¬ ∃ y ∈ K, SetLtP C (F y) (F x₀) := by
  rw [mem_pWeakMinimalSolSet]
  refine ⟨fun ⟨_, hw⟩ ⟨y, hy, hlt₁⟩ ↦ ?_,
    fun hno ↦ ⟨hx₀, fun y hy hlt ↦ False.elim (hno ⟨y, hy, hlt⟩)⟩⟩
  obtain ⟨a₀, ha₀_add, ha₀F⟩ := setLtP_iff.mp hlt₁
  rcases Set.mem_add.mp ha₀_add with ⟨u, hu, c₁, hc₁, rfl⟩
  obtain ⟨b₀, hb₀_add, hb₀F⟩ := setLtP_iff.mp (hw y hy hlt₁)
  rcases Set.mem_add.mp hb₀_add with ⟨v, hv, c₂, hc₂, rfl⟩
  have hub := mem_coneUpperSection_iff.mp hu (v + c₂) hb₀F
  have hva := mem_coneUpperSection_iff.mp hv (u + c₁) ha₀F
  have hc₁₂ := interior_add_subset_interior (Set.add_mem_add hc₁ (interior_subset hc₂))
  have hsum := add_interior_subset_interior (Set.add_mem_add (C.add_mem hub hva) hc₁₂)
  have hcancel : (u - (v + c₂) + (v - (u + c₁))) + (c₁ + c₂) = 0 := by abel
  exact zero_notMem_interior_of_isSalient_aux hC (hcancel ▸ hsum)

private lemma pWeakMinimalSolSet_eq_biUnion_dualBase_aux [Nontrivial Y] {C : ProperCone ℝ Y}
    {e : Y} (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    (hKne : K.Nonempty)
    (hconv : ∀ y₁ ∈ K, ∀ y₂ ∈ K, y₁ ≠ y₂ → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ y₃ ∈ K, SetLeP C (F y₃) (t • F y₁ + (1 - t) • F y₂))
    (hFne : ∀ x ∈ K, (F x).Nonempty) (hFcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hFccomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    pWeakMinimalSolSet C F K = ⋃ f ∈ dualBase C e, pScalarSolSet C F K f := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x₀ hx₀w
    have hx₀ : x₀ ∈ K := (mem_pWeakMinimalSolSet.mp hx₀w).1
    have hno := (mem_pWeakMinimalSolSet_iff_not_exists hC.isSalient hx₀).mp hx₀w
    let UK : Set Y := ⋃ y ∈ K, coneUpperSection C (F y)
    let M : Set Y := (UK - F x₀) + interior (C : Set Y)
    have hM_open : IsOpen M := isOpen_interior.add_left
    have hM_ne : M.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hKne
      obtain ⟨u₀, hu₀⟩ :=
        coneUpperSection_nonempty_of_isConeBounded_neg hC.isSolid (hFccomp y₀ hy₀).isConeBounded
      obtain ⟨a₀, ha₀⟩ := hFne x₀ hx₀
      exact ⟨u₀ - a₀ + e, Set.add_mem_add
        (Set.sub_mem_sub (Set.mem_iUnion₂.mpr ⟨y₀, hy₀, hu₀⟩) ha₀) he⟩
    have hM_conv : Convex ℝ M := by
      intro m₁ hm₁ m₂ hm₂ t s ht hs hts
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [zero_add] at hts; subst hts; simpa
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [add_zero] at hts; subst hts; simpa
      have hs_eq : s = 1 - t := eq_sub_of_add_eq' hts; subst hs_eq
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, by linarith⟩
      rcases Set.mem_add.mp hm₁ with ⟨d₁, hd₁, c₁, hc₁, rfl⟩
      rcases Set.mem_sub.mp hd₁ with ⟨u₁, hu₁, a₁, ha₁, rfl⟩
      rcases Set.mem_iUnion₂.mp hu₁ with ⟨y₁, hy₁, hu₁y⟩
      rcases Set.mem_add.mp hm₂ with ⟨d₂, hd₂, c₂, hc₂, rfl⟩
      rcases Set.mem_sub.mp hd₂ with ⟨u₂, hu₂, a₂, ha₂, rfl⟩
      rcases Set.mem_iUnion₂.mp hu₂ with ⟨y₂, hy₂, hu₂y⟩
      have hu_comb : ∀ {b₁ b₂ : Y}, b₁ ∈ F y₁ → b₂ ∈ F y₂ →
          (t • u₁ + (1 - t) • u₂) - (t • b₁ + (1 - t) • b₂) ∈ C := by
        intro b₁ b₂ hb₁ hb₂
        rw [show (t • u₁ + (1 - t) • u₂) - (t • b₁ + (1 - t) • b₂) =
          t • (u₁ - b₁) + (1 - t) • (u₂ - b₂) by rw [smul_sub, smul_sub]; abel]
        exact C.add_mem (C.smul_mem (mem_coneUpperSection_iff.mp hu₁y b₁ hb₁) ht)
          (C.smul_mem (mem_coneUpperSection_iff.mp hu₂y b₂ hb₂) hs_pos.le)
      have hu_mem : t • u₁ + (1 - t) • u₂ ∈ UK := by
        rcases eq_or_ne y₁ y₂ with rfl | hy_ne
        · exact Set.mem_iUnion₂.mpr ⟨y₁, hy₁,
            convex_coneUpperSection C (F y₁) hu₁y hu₂y ht hs_pos.le hts⟩
        · obtain ⟨y₃, hy₃, hlep⟩ := hconv y₁ hy₁ y₂ hy₂ hy_ne t ht_mem
          refine Set.mem_iUnion₂.mpr ⟨y₃, hy₃, mem_coneUpperSection_iff.mpr fun z hz ↦ ?_⟩
          rcases setLeP_iff.mp hlep with heq | hleh
          · rw [heq] at hz
            rcases Set.mem_add.mp hz with ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩
            exact hu_comb hb₁ hb₂
          · obtain ⟨w, hw_sec, hw_comb⟩ := setLeH_iff.mp hleh
            rcases Set.mem_add.mp hw_comb with ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩
            simpa [sub_add_sub_cancel] using
              C.add_mem (hu_comb hb₁ hb₂) (mem_coneUpperSection_iff.mp hw_sec z hz)
      have ha_seg : t • a₁ + (1 - t) • a₂ ∈ F x₀ + (negCone C : Set Y) :=
        (isConeConvex_iff.mp (hFcconv x₀ hx₀))
          (Set.mem_add.mpr ⟨a₁, ha₁, 0, (negCone C).zero_mem, add_zero a₁⟩)
          (Set.mem_add.mpr ⟨a₂, ha₂, 0, (negCone C).zero_mem, add_zero a₂⟩) ht hs_pos.le hts
      rcases Set.mem_add.mp ha_seg with ⟨a₃, ha₃, d, hd, ha_eq⟩
      have hc_seg := C.convex.interior hc₁ hc₂ ht hs_pos.le hts
      refine Set.mem_add.mpr ⟨(t • u₁ + (1 - t) • u₂) - a₃, Set.sub_mem_sub hu_mem ha₃,
        -d + (t • c₁ + (1 - t) • c₂),
        add_interior_subset_interior (Set.add_mem_add (mem_negCone.mp hd) hc_seg), ?_⟩
      calc
        ((t • u₁ + (1 - t) • u₂) - a₃) + (-d + (t • c₁ + (1 - t) • c₂))
          = (t • u₁ + (1 - t) • u₂) - (a₃ + d) + (t • c₁ + (1 - t) • c₂) := by abel
        _ = (t • u₁ + (1 - t) • u₂) - (t • a₁ + (1 - t) • a₂) + (t • c₁ + (1 - t) • c₂) := by
          rw [ha_eq]
        _ = t • (u₁ - a₁ + c₁) + (1 - t) • (u₂ - a₂ + c₂) := by
          rw [smul_add, smul_add, smul_sub, smul_sub]; abel
    have h0_notMem : (0 : Y) ∉ M := by
      intro h0M
      rcases Set.mem_add.mp h0M with ⟨d, hd, c, hc, hdc⟩
      rcases Set.mem_sub.mp hd with ⟨u, hu, a, ha, rfl⟩
      rcases Set.mem_iUnion₂.mp hu with ⟨y, hy, huy⟩
      have ha_eq : a = u + c := by
        calc
          a = a + (u - a + c) := by rw [hdc, add_zero]
          _ = u + c := by abel
      exact hno ⟨y, hy, setLtP_iff.mpr ⟨a, ha_eq ▸ Set.add_mem_add huy hc, ha⟩⟩
    obtain ⟨f, hf_pos⟩ := geometric_hahn_banach_point_open hM_conv hM_open h0_notMem
    have hfM : ∀ m ∈ M, 0 < f m := fun m hm ↦ by simpa using hf_pos m hm
    obtain ⟨m₀, hm₀⟩ := hM_ne
    have hf0 : f ≠ 0 := fun h0 ↦ by have hpos := hfM m₀ hm₀; simp [h0] at hpos
    have hfC : f ∈ C.strongDual := ProperCone.mem_strongDual.mpr fun c hc ↦ by
      by_contra! hneg
      rcases Set.mem_add.mp hm₀ with ⟨d₀, hd₀, c₀, hc₀, rfl⟩
      let k : ℝ := (|f (d₀ + c₀)| + 1) / (-f c)
      have hk_pos : 0 < k := div_pos (by positivity) (neg_pos.mpr hneg)
      have hmem_k : (d₀ + c₀) + k • c ∈ M := by
        rw [add_assoc]
        exact Set.add_mem_add hd₀
          (interior_add_subset_interior (Set.add_mem_add hc₀ (C.smul_mem hc hk_pos.le)))
      have hfk : 0 < f ((d₀ + c₀) + k • c) := hfM _ hmem_k
      rw [map_add, map_smul, smul_eq_mul] at hfk
      have hk_mul : k * f c = -(|f (d₀ + c₀)| + 1) := by
        dsimp [k]
        rw [div_eq_mul_inv, mul_assoc, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne, mul_neg_one]
      linarith [le_abs_self (f (d₀ + c₀))]
    have hfe : 0 < f e := apply_pos_of_mem_strongDual_of_mem_interior hfC hf0 he
    let g : StrongDual ℝ Y := (f e)⁻¹ • f
    have hg_base : g ∈ dualBase C e := mem_dualBase_iff.mpr
      ⟨C.strongDual.smul_mem hfC (inv_nonneg.mpr hfe.le), by simp [g, inv_mul_cancel₀ hfe.ne']⟩
    refine Set.mem_iUnion₂.mpr
      ⟨g, hg_base, mem_pScalarSolSet_iff.mpr ⟨hx₀, fun y hy a ha b hb ↦ ?_⟩⟩
    by_contra! hgt
    let ε : ℝ := (g a - g b) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hgt)
    have hmem_ε : (b - a) + ε • e ∈ M :=
      Set.add_mem_add (Set.sub_mem_sub (Set.mem_iUnion₂.mpr ⟨y, hy, hb⟩) ha)
        (smul_mem_interior_of_pos hε he)
    have hg_pos : 0 < g ((b - a) + ε • e) := mul_pos (inv_pos.mpr hfe) (hfM _ hmem_ε)
    have hg_eval : g ((b - a) + ε • e) = g b - g a + ε := by
      rw [map_add, map_sub, map_smul, smul_eq_mul, hg_base.2, mul_one]
    have hε_def : 2 * ε = g a - g b := by dsimp [ε]; ring
    linarith
  · intro x₀ hx₀u
    rcases Set.mem_iUnion₂.mp hx₀u with ⟨f, hf_base, hx₀f⟩
    obtain ⟨hfC, hfe⟩ := mem_dualBase_iff.mp hf_base
    have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hfe
    obtain ⟨hx₀K, hle⟩ := mem_pScalarSolSet_iff.mp hx₀f
    rw [mem_pWeakMinimalSolSet_iff_not_exists hC.isSalient hx₀K]
    rintro ⟨y, hy, hlt⟩
    obtain ⟨_, ⟨b₀, hb₀, c, hc, rfl⟩, ha₀F⟩ := setLtP_iff.mp hlt
    have hab : f (b₀ + c) ≤ f b₀ := hle y hy (b₀ + c) ha₀F b₀ hb₀
    have hfc : 0 < f c := apply_pos_of_mem_strongDual_of_mem_interior hfC hf0 hc
    rw [map_add] at hab
    linarith

/-- Hahn–Banach linear scalarization of the weak `p`-minimal solution set over `dualBase C e`. -/
theorem pWeakMinimalSolSet_eq_biUnion_dualBase [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    (hKne : K.Nonempty) (hconv : IsPConeConvexlikeOn C F K)
    (hFne : ∀ x ∈ K, (F x).Nonempty) (hFcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hFccomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    pWeakMinimalSolSet C F K = ⋃ f ∈ dualBase C e, pScalarSolSet C F K f :=
  pWeakMinimalSolSet_eq_biUnion_dualBase_aux hC he hKne
    (fun y₁ hy₁ y₂ hy₂ _ t ht ↦ isPConeConvexlikeOn_iff.mp hconv y₁ hy₁ y₂ hy₂ t ht)
    hFne hFcconv hFccomp

/-- Hahn–Banach linear scalarization of the weak `p`-minimal solution set over
`weakDualBase C e`. -/
theorem pWeakMinimalSolSet_eq_biUnion_weakDualBase [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    (hKne : K.Nonempty) (hconv : IsPConeConvexlikeOn C F K)
    (hFne : ∀ x ∈ K, (F x).Nonempty) (hFcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hFccomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    pWeakMinimalSolSet C F K = ⋃ f ∈ weakDualBase C e, pWeakScalarSolSet C F K f := by
  rw [pWeakMinimalSolSet_eq_biUnion_dualBase hC he hKne hconv hFne hFcconv hFccomp]
  ext x
  simp only [Set.mem_iUnion, mem_weakDualBase_iff, pWeakScalarSolSet_def]
  exact ⟨fun ⟨g, hg, hxg⟩ ↦ ⟨StrongDual.toWeakDual g, hg, hxg⟩,
    fun ⟨f, hf, hxf⟩ ↦ ⟨(f : StrongDual ℝ Y), hf, hxf⟩⟩

end WeakMinimalAndScalarization

/-! ### Weak-star upper semicontinuity of the scalarized solution mapping -/

section UpperSemicontinuity
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `K` is compact, `e ∈ interior C`, and `F` is `negCone C`-lower semicontinuous on `K`, then
the
scalarized solution mapping `pWeakScalarSolSet C F K` is upper semicontinuous on `weakDualBase C e`
with respect to the weak-star topology. -/
theorem isSetUSCOn_pWeakScalarSolSet {C : ProperCone ℝ Y} {e : Y} (he : e ∈ interior (C : Set Y))
    {F : X → Set Y} {K : Set X} (hKcomp : IsCompact K) (hFlsc : IsConeLSCOn (negCone C) F K) :
    IsSetUSCOn (pWeakScalarSolSet C F K) (weakDualBase C e) := by
  rw [isSetUSCOn_iff]
  intro f₀ hf₀
  rw [isSetUSCWithinAt_iff]
  intro V hV
  obtain ⟨U, hU_open, hQf₀_sub, hUV⟩ := mem_nhdsSet_iff_exists.mp hV
  obtain ⟨M, hM_pos, hM_norm⟩ := exists_norm_le_of_mem_dualBase he
  have hL_comp : IsCompact (K \ U) := hKcomp.diff hU_open
  have hex : ∀ z : ↥(K \ U), ∃ (G : Set X) (O : Set (WeakDual ℝ Y)),
      IsOpen G ∧ z.1 ∈ G ∧ IsOpen O ∧ f₀ ∈ O ∧
      ∀ f ∈ O, f ∈ weakDualBase C e → ∀ x' ∈ G ∩ K, x' ∉ pWeakScalarSolSet C F K f := by
    rintro ⟨x, hxK, hxU⟩
    have hxnQ : x ∉ pWeakScalarSolSet C F K f₀ := fun hmem ↦ hxU (hQf₀_sub hmem)
    rw [mem_pWeakScalarSolSet_iff] at hxnQ
    have hnot : ¬ ∀ y ∈ K, ∀ a ∈ F x, ∀ b ∈ coneUpperSection C (F y), f₀ a ≤ f₀ b :=
      fun hall ↦ hxnQ ⟨hxK, hall⟩
    push Not at hnot
    obtain ⟨yx, hyxK, ax, hax, bx, hbx, hlt⟩ := hnot
    let η : ℝ := (f₀ ax - f₀ bx) / 4
    have hη_pos : 0 < η := by dsimp [η]; linarith
    let r : ℝ := η / M
    have hr_pos : 0 < r := div_pos hη_pos hM_pos
    obtain ⟨G, hG_open, hxG, hGK⟩ := mem_nhdsWithin.mp <|
      isConeLSCWithinAt_iff.mp (isConeLSCOn_iff.mp hFlsc x hxK)
        ax hax (Metric.ball ax r) (Metric.ball_mem_nhds ax hr_pos)
    let O : Set (WeakDual ℝ Y) :=
      {f : WeakDual ℝ Y | |f ax - f₀ ax| < η ∧ |f bx - f₀ bx| < η}
    have hO_open : IsOpen O :=
      (isOpen_lt ((WeakDual.eval_continuous ax).sub continuous_const).norm continuous_const).inter
        (isOpen_lt ((WeakDual.eval_continuous bx).sub continuous_const).norm continuous_const)
    refine ⟨G, O, hG_open, hxG, hO_open, by simp [O, hη_pos], fun f hfO hfB x' hx'GK hx'Q ↦ ?_⟩
    obtain ⟨_, ha'F, w, hw_ball, d, hd, rfl⟩ := hGK hx'GK
    have hfd : 0 ≤ f (-d) :=
      ProperCone.mem_strongDual.mp (mem_weakDualBase_iff.mp hfB).1 (mem_negCone.mp hd)
    have hfnorm : ‖f.toStrongDual‖ ≤ M := hM_norm f.toStrongDual (mem_weakDualBase_iff.mp hfB)
    have hw_norm : ‖w - ax‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
    have hfw : |f w - f ax| ≤ η := calc
      |f w - f ax| = ‖f.toStrongDual (w - ax)‖ := by rw [← Real.norm_eq_abs, ← map_sub]; rfl
      _ ≤ ‖f.toStrongDual‖ * ‖w - ax‖ := f.toStrongDual.le_opNorm (w - ax)
      _ ≤ M * r := mul_le_mul hfnorm hw_norm.le (norm_nonneg _) hM_pos.le
      _ = η := mul_div_cancel₀ η hM_pos.ne'
    have hwd : f (w - d) = f w + f (-d) := by
      rw [show w - d = w + -d from sub_eq_add_neg w d, map_add]
    have hle_Q : f (w - d) ≤ f bx :=
      (mem_pWeakScalarSolSet_iff.mp hx'Q).2 yx hyxK (w - d) ha'F bx hbx
    have hη_def : 4 * η = f₀ ax - f₀ bx := by dsimp [η]; ring
    linarith [(abs_le.mp hfw).1, (abs_lt.mp hfO.1).1, (abs_lt.mp hfO.2).2]
  choose G O hG_open hxG hO_open hf₀O hdisj using hex
  obtain ⟨s, hs_cov⟩ := hL_comp.elim_finite_subcover G hG_open fun x hxL ↦
    Set.mem_iUnion.mpr ⟨⟨x, hxL⟩, hxG ⟨x, hxL⟩⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(isOpen_biInter_finset fun z _ ↦ hO_open z).mem_nhds
    (Set.mem_iInter₂.mpr fun z _ ↦ hf₀O z)] with f hf_inter hfB x' hx'Q
  apply hUV
  by_contra hx'U
  have hx'K : x' ∈ K := (mem_pWeakScalarSolSet_iff.mp hx'Q).1
  rcases Set.mem_iUnion₂.mp (hs_cov ⟨hx'K, hx'U⟩) with ⟨z, hzs, hx'Gz⟩
  exact hdisj z f (Set.mem_iInter₂.mp hf_inter z hzs) hfB x' ⟨hx'Gz, hx'K⟩ hx'Q

end UpperSemicontinuity

/-! ### Singleton structure of $Q(f)$ and sharpness counterexamples -/

section ScalarImplication
variable {X Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- Every strictly `p`-`C`-convexlike set-valued map on `D` is strictly quasi `p`-`C`-convexlike on
`D`. -/
theorem IsStrictlyPConeConvexlikeOn.isStrictlyQuasiPConeConvexlikeOn {C : ProperCone ℝ Y}
    {Φ : X → Set Y} {D : Set X} (h : IsStrictlyPConeConvexlikeOn C Φ D) :
    IsStrictlyQuasiPConeConvexlikeOn C Φ D := by
  rw [isStrictlyQuasiPConeConvexlikeOn_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  obtain ⟨x₃, hx₃, hlt⟩ := isStrictlyPConeConvexlikeOn_iff.mp h x₁ hx₁ x₂ hx₂ hne
    (1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨x₃, hx₃, 1 / 2, ⟨by norm_num, by norm_num⟩, hlt⟩

end ScalarImplication

section ScalarUniqueness
variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- For any nonzero functional `f ∈ C.strongDual`, if `F` is strictly quasi `p`-`C`-convexlike on
`K`, then `pScalarSolSet C F K f` contains at most one element. -/
theorem subsingleton_pScalarSolSet {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {f : StrongDual ℝ Y} (hf : f ∈ C.strongDual) (hf0 : f ≠ 0)
    (hconv : IsStrictlyQuasiPConeConvexlikeOn C F K) :
    (pScalarSolSet C F K f).Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  by_contra hne
  obtain ⟨hx₁K, hle₁⟩ := mem_pScalarSolSet_iff.mp hx₁
  obtain ⟨hx₂K, hle₂⟩ := mem_pScalarSolSet_iff.mp hx₂
  obtain ⟨x₃, hx₃K, t₀, ht₀, hlt⟩ :=
    isStrictlyQuasiPConeConvexlikeOn_iff.mp hconv x₁ hx₁K x₂ hx₂K hne
  obtain ⟨z, hz_sec, hz_comb⟩ := setLtP_iff.mp hlt
  rcases Set.mem_add.mp hz_sec with ⟨b₃, hb₃, c, hc, rfl⟩
  rcases Set.mem_add.mp hz_comb with ⟨v₁, hv₁, v₂, hv₂, hcomb⟩
  rcases Set.mem_smul_set.mp hv₁ with ⟨a₁, ha₁, rfl⟩
  rcases Set.mem_smul_set.mp hv₂ with ⟨a₂, ha₂, rfl⟩
  have hfa₁ : f a₁ ≤ f b₃ := hle₁ x₃ hx₃K a₁ ha₁ b₃ hb₃
  have hfa₂ : f a₂ ≤ f b₃ := hle₂ x₃ hx₃K a₂ ha₂ b₃ hb₃
  have hfc : 0 < f c := apply_pos_of_mem_strongDual_of_mem_interior hf hf0 hc
  have hfz_le : f (t₀ • a₁ + (1 - t₀) • a₂) ≤ f b₃ := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; nlinarith [ht₀.1, ht₀.2]
  have hfz_eq : f (t₀ • a₁ + (1 - t₀) • a₂) = f b₃ + f c := by rw [hcomb, map_add]
  linarith

/-- If `f ∈ C.strongDual` is nonzero, `F` is strictly quasi `p`-`C`-convexlike on `K`, and
`pScalarSolSet C F K f` is nonempty, then `pScalarSolSet C F K f` has a unique member. -/
theorem existsUnique_mem_pScalarSolSet_of_nonempty {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {f : StrongDual ℝ Y} (hf : f ∈ C.strongDual) (hf0 : f ≠ 0)
    (hconv : IsStrictlyQuasiPConeConvexlikeOn C F K) (hne : (pScalarSolSet C F K f).Nonempty) :
    ∃! x, x ∈ pScalarSolSet C F K f := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, fun y hy ↦ subsingleton_pScalarSolSet hf hf0 hconv hy hx⟩

end ScalarUniqueness

section ScalarExistenceUnique
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma bddAbove_image_of_isConeBounded_neg {C : ProperCone ℝ Y} {A : Set Y}
    {f : StrongDual ℝ Y} (hf : f ∈ C.strongDual) (hA : IsConeBounded (negCone C) A) :
    BddAbove (f '' A) := by
  obtain ⟨t, ht, hAt⟩ := isConeBounded_iff.mp hA (Metric.ball (0 : Y) 1)
    (Metric.ball_mem_nhds 0 zero_lt_one)
  refine ⟨t * ‖f‖, fun _ ⟨a, ha, hfa⟩ ↦ hfa ▸ ?_⟩
  rcases Set.mem_add.mp (hAt ha) with ⟨_, ⟨u, hu, rfl⟩, d, hd, rfl⟩
  have hu_lt : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hfd_nonneg : 0 ≤ f (-d) := ProperCone.mem_strongDual.mp hf (mem_negCone.mp hd)
  rw [map_neg, neg_nonneg] at hfd_nonneg
  have hfu_le : f u ≤ ‖f‖ := (Real.le_norm_self (f u)).trans <| (f.le_opNorm u).trans
    ((mul_le_mul_of_nonneg_left hu_lt.le (norm_nonneg f)).trans_eq (mul_one _))
  rw [map_add, map_smul, smul_eq_mul]
  nlinarith

/-- If `K` is nonempty and compact, `F` is `negCone C`-lower semicontinuous on `K` with nonempty
`negCone C`-bounded values, `f ∈ C.strongDual` is nonzero, and `F` is strictly quasi
`p`-`C`-convexlike
on `K`, then `pScalarSolSet C F K f` is a singleton `{x₀}` with `x₀ ∈ K`. -/
theorem exists_eq_singleton_pScalarSolSet {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {f : StrongDual ℝ Y} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hFlsc : IsConeLSCOn (negCone C) F K) (hFne : ∀ x ∈ K, (F x).Nonempty)
    (hFbdd : ∀ x ∈ K, IsConeBounded (negCone C) (F x)) (hf : f ∈ C.strongDual) (hf0 : f ≠ 0)
    (hconv : IsStrictlyQuasiPConeConvexlikeOn C F K) :
    ∃ x₀ ∈ K, pScalarSolSet C F K f = {x₀} := by
  let φ : X → ℝ := fun x ↦ sSup (f '' F x)
  have hφ_lsc : LowerSemicontinuousOn φ K := by
    intro x hxK r hr
    have hbdd_x := bddAbove_image_of_isConeBounded_neg hf (hFbdd x hxK)
    obtain ⟨_, ⟨a₀, ha₀, rfl⟩, hra₀⟩ := (lt_csSup_iff hbdd_x ((hFne x hxK).image f)).mp hr
    have hlsc := isConeLSCWithinAt_iff.mp (isConeLSCOn_iff.mp hFlsc x hxK) a₀ ha₀
      {w : Y | r < f w} ((isOpen_lt continuous_const f.continuous).mem_nhds hra₀)
    rw [eventually_nhdsWithin_iff] at hlsc ⊢
    filter_upwards [hlsc] with x' hx' hx'K
    obtain ⟨_, ha'F, w, hwV, d, hd, rfl⟩ := hx' hx'K
    have hfd : 0 ≤ f (-d) := ProperCone.mem_strongDual.mp hf (mem_negCone.mp hd)
    have hwd : f (w - d) = f w + f (-d) := by
      rw [show w - d = w + -d from sub_eq_add_neg w d, map_add]
    have hfw : r < f w := hwV
    exact (by linarith : r < f (w - d)).trans_le
      (le_csSup (bddAbove_image_of_isConeBounded_neg hf (hFbdd x' hx'K)) ⟨w - d, ha'F, rfl⟩)
  obtain ⟨x₀, hx₀K, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hKne hKcomp hφ_lsc
  have hx₀Q : x₀ ∈ pScalarSolSet C F K f := by
    refine mem_pScalarSolSet_iff.mpr ⟨hx₀K, fun y hyK a ha b hb ↦ ?_⟩
    have h1 := le_csSup (bddAbove_image_of_isConeBounded_neg hf (hFbdd x₀ hx₀K)) ⟨a, ha, rfl⟩
    have h3 : φ y ≤ f b := csSup_le ((hFne y hyK).image f) fun _ ⟨a', ha', hfa'⟩ ↦ hfa' ▸ by
      have hba' := ProperCone.mem_strongDual.mp hf (mem_coneUpperSection_iff.mp hb a' ha')
      rwa [map_sub, sub_nonneg] at hba'
    exact (h1.trans (isMinOn_iff.mp hmin y hyK)).trans h3
  have hsub := subsingleton_pScalarSolSet hf hf0 hconv
  exact ⟨x₀, hx₀K, Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀Q, fun y hy ↦ hsub hy hx₀Q⟩⟩

end ScalarExistenceUnique

section ScalarCounterexamples

/-- The closed nonnegative ray `[0, ∞)` in `ℝ` as a proper cone. -/
def pNonnegRayCone : ProperCone ℝ ℝ where
  carrier := Set.Ici 0
  add_mem' ha hb := add_nonneg ha hb
  zero_mem' := le_rfl
  smul_mem' c _ ha := mul_nonneg c.2 ha
  isClosed' := isClosed_Ici

lemma pNonnegRayCone_def : (pNonnegRayCone : Set ℝ) = Set.Ici 0 := rfl

@[simp, grind =] lemma mem_pNonnegRayCone_iff {x : ℝ} : x ∈ pNonnegRayCone ↔ 0 ≤ x := .rfl

/-- The interior of `pNonnegRayCone` in `ℝ` is the open positive ray `(0, ∞)`. -/
theorem interior_pNonnegRayCone : interior (pNonnegRayCone : Set ℝ) = Set.Ioi 0 := by
  rw [pNonnegRayCone_def, interior_Ici]

/-- The nonnegative ray cone `pNonnegRayCone` in `ℝ` is regular (salient and solid). -/
theorem isRegular_pNonnegRayCone : pNonnegRayCone.IsRegular := by
  rw [ProperCone.isRegular_iff, ProperCone.isSalient_iff, ProperCone.isSolid_iff,
    interior_pNonnegRayCone]
  exact ⟨fun x hx hnx ↦ by simp at hx hnx; linarith, 1, zero_lt_one⟩

private lemma isConeCompact_singleton {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : ProperCone ℝ Y) (y : Y) : IsConeCompact C {y} := by
  rw [isConeCompact_iff]
  intro s _ hcov
  rcases Set.mem_iUnion₂.mp (hcov (Set.mem_singleton y)) with ⟨U, hUs, hyU⟩
  exact ⟨{U}, Finset.singleton_subset_set_iff.mpr hUs,
    Set.singleton_subset_iff.mpr (Set.mem_iUnion₂.mpr ⟨U, Finset.mem_singleton_self U, hyU⟩)⟩

private lemma isConeConvex_singleton {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [Module ℝ Y] (C : ProperCone ℝ Y) (y : Y) : IsConeConvex C {y} :=
  isConeConvex_iff.mpr ((convex_singleton y).add C.convex)

/-- Every singleton `{y}` in `ℝ` is nonempty, `(negCone pNonnegRayCone)`-convex, and
`(negCone pNonnegRayCone)`-compact. -/
theorem nonempty_and_coneConvex_and_coneCompact_singleton (y : ℝ) :
    ({y} : Set ℝ).Nonempty ∧ IsConeConvex (negCone pNonnegRayCone) {y} ∧
      IsConeCompact (negCone pNonnegRayCone) {y} :=
  ⟨Set.singleton_nonempty y, isConeConvex_singleton (negCone pNonnegRayCone) y,
   isConeCompact_singleton (negCone pNonnegRayCone) y⟩

/-- The zero functional belongs to `pNonnegRayCone.strongDual`. -/
theorem zero_mem_strongDual_pNonnegRayCone :
    (0 : StrongDual ℝ ℝ) ∈ pNonnegRayCone.strongDual :=
  pNonnegRayCone.strongDual.zero_mem

/-- The singleton-valued objective `x ↦ {x}` is strictly `p`-`pNonnegRayCone`-convexlike on
`[0, 1]`. -/
theorem isStrictlyPConeConvexlikeOn_singleton_Icc :
    IsStrictlyPConeConvexlikeOn pNonnegRayCone (fun x : ℝ ↦ {x}) (Set.Icc 0 1) := by
  rw [isStrictlyPConeConvexlikeOn_iff]
  intro x₁ hx₁ x₂ hx₂ hne t ht
  let x₃ : ℝ := min x₁ x₂
  have hx₃_mem : x₃ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hx₁.1 hx₂.1, (min_le_left x₁ x₂).trans hx₁.2⟩
  have hlt_comb : x₃ < t * x₁ + (1 - t) * x₂ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [show x₃ = x₁ from min_eq_left hlt.le]; nlinarith [ht.1, ht.2]
    · rw [show x₃ = x₂ from min_eq_right hgt.le]; nlinarith [ht.1, ht.2]
  refine ⟨x₃, hx₃_mem, setLtP_iff.mpr ⟨t • x₁ + (1 - t) • x₂, ?_,
    Set.add_mem_add (Set.smul_mem_smul_set (Set.mem_singleton x₁))
      (Set.smul_mem_smul_set (Set.mem_singleton x₂))⟩⟩
  refine Set.mem_add.mpr ⟨x₃, mem_coneUpperSection_iff.mpr fun a ha ↦ ?_,
    (t * x₁ + (1 - t) * x₂) - x₃, ?_, by simp [smul_eq_mul]⟩
  · rw [Set.mem_singleton_iff.mp ha, sub_self]; exact pNonnegRayCone.zero_mem
  · rw [interior_pNonnegRayCone, Set.mem_Ioi]; linarith

/-- The singleton-valued objective `x ↦ {x}` is strictly quasi `p`-`pNonnegRayCone`-convexlike on
`[0, 1]`. -/
theorem isStrictlyQuasiPConeConvexlikeOn_singleton_Icc :
    IsStrictlyQuasiPConeConvexlikeOn pNonnegRayCone (fun x : ℝ ↦ {x}) (Set.Icc 0 1) :=
  isStrictlyPConeConvexlikeOn_singleton_Icc.isStrictlyQuasiPConeConvexlikeOn

/-- The singleton-valued objective `x ↦ {x}` is `(negCone pNonnegRayCone)`-lower semicontinuous on
`[0, 1]`. -/
theorem isConeLSCOn_singleton_Icc :
    IsConeLSCOn (negCone pNonnegRayCone) (fun x : ℝ ↦ {x}) (Set.Icc 0 1) := by
  rw [isConeLSCOn_iff]
  intro x₀ _
  rw [isConeLSCWithinAt_iff]
  intro y hy V hV
  rw [Set.mem_singleton_iff.mp hy] at hV
  filter_upwards [nhdsWithin_le_nhds hV] with x hx
  exact ⟨x, Set.mem_singleton x,
    Set.mem_sub.mpr ⟨x, hx, 0, (negCone pNonnegRayCone).zero_mem, sub_zero x⟩⟩

/-- For the zero functional `0 ∈ pNonnegRayCone.strongDual`, the scalarized solution set of
`x ↦ {x}` on `[0, 1]` equals the entire interval `[0, 1]`. -/
theorem pScalarSolSet_zero_eq_Icc_counterexample :
    pScalarSolSet pNonnegRayCone (fun x : ℝ ↦ {x}) (Set.Icc 0 1) 0 = Set.Icc 0 1 := by
  ext x; simp

/-- Sharpness counterexample showing `f ≠ 0` is essential for uniqueness of `pScalarSolSet`: for
`0 ∈ pNonnegRayCone.strongDual` and the continuous strictly `p`-`pNonnegRayCone`-convexlike map
`x ↦ {x}` on `[0, 1]`, `pScalarSolSet` is not a singleton. -/
theorem not_exists_eq_singleton_pScalarSolSet_zero :
    ¬ ∃ x₀ : ℝ, pScalarSolSet pNonnegRayCone (fun x : ℝ ↦ {x}) (Set.Icc 0 1) 0 = {x₀} := by
  rw [pScalarSolSet_zero_eq_Icc_counterexample]
  rintro ⟨x₀, h⟩
  have h0 : (0 : ℝ) ∈ ({x₀} : Set ℝ) := h ▸ ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ ({x₀} : Set ℝ) := h ▸ ⟨zero_le_one, le_rfl⟩
  rw [Set.mem_singleton_iff] at h0 h1
  linarith

/-- The unit point `1 : ℝ` lies in `interior (pNonnegRayCone : Set ℝ)`. -/
theorem one_mem_interior_pNonnegRayCone : (1 : ℝ) ∈ interior (pNonnegRayCone : Set ℝ) := by
  rw [interior_pNonnegRayCone, Set.mem_Ioi]; exact zero_lt_one

/-- The identity functional `ContinuousLinearMap.id ℝ ℝ` belongs to `dualBase pNonnegRayCone 1`. -/
theorem id_mem_dualBase_pNonnegRayCone :
    ContinuousLinearMap.id ℝ ℝ ∈ dualBase pNonnegRayCone 1 :=
  mem_dualBase_iff.mpr ⟨ProperCone.mem_strongDual.mpr fun _ hx ↦ hx, rfl⟩

/-- Every value of `fun x : ℝ ↦ if x = 0 then {1} else {x}` is nonempty,
`(negCone pNonnegRayCone)`-convex, and `(negCone pNonnegRayCone)`-compact. -/
theorem nonempty_and_coneConvex_and_coneCompact_discontinuous_counterexample (x : ℝ) :
    ((if x = 0 then {(1 : ℝ)} else {x}) : Set ℝ).Nonempty ∧
      IsConeConvex (negCone pNonnegRayCone) (if x = 0 then {(1 : ℝ)} else {x}) ∧
      IsConeCompact (negCone pNonnegRayCone) (if x = 0 then {(1 : ℝ)} else {x}) := by
  by_cases hx : x = 0 <;> simp only [hx, ↓reduceIte]
  · exact nonempty_and_coneConvex_and_coneCompact_singleton 1
  · exact nonempty_and_coneConvex_and_coneCompact_singleton x

private lemma ite_zero_one_pos_and_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < (if x = 0 then (1 : ℝ) else x) ∧ (if x = 0 then (1 : ℝ) else x) ≤ 1 ∧
      (if x = 0 then (1 : ℝ) else x) ∈ ((if x = 0 then {(1 : ℝ)} else {x}) : Set ℝ) := by
  split_ifs with hx0
  · exact ⟨zero_lt_one, le_rfl, Set.mem_singleton 1⟩
  · exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2, Set.mem_singleton x⟩

/-- The discontinuous objective `fun x : ℝ ↦ if x = 0 then {1} else {x}` is strictly
`p`-`pNonnegRayCone`-convexlike on `[0, 1]`. -/
theorem isStrictlyPConeConvexlikeOn_discontinuous_counterexample :
    IsStrictlyPConeConvexlikeOn pNonnegRayCone
      (fun x : ℝ ↦ if x = 0 then {(1 : ℝ)} else {x}) (Set.Icc 0 1) := by
  rw [isStrictlyPConeConvexlikeOn_iff]
  intro x₁ hx₁ x₂ hx₂ _ t ht
  obtain ⟨hv₁_pos, hv₁_le, hv₁F⟩ := ite_zero_one_pos_and_mem hx₁
  obtain ⟨hv₂_pos, hv₂_le, hv₂F⟩ := ite_zero_one_pos_and_mem hx₂
  let m : ℝ := t * (if x₁ = 0 then 1 else x₁) + (1 - t) * (if x₂ = 0 then 1 else x₂)
  have hm_pos : 0 < m := by dsimp [m]; nlinarith [ht.1, ht.2]
  have hm_le : m ≤ 1 := by dsimp [m]; nlinarith [ht.1, ht.2]
  let x₃ : ℝ := m / 2
  have hx₃_pos : 0 < x₃ := half_pos hm_pos
  refine ⟨x₃, ⟨hx₃_pos.le, by dsimp [x₃]; linarith⟩, setLtP_iff.mpr
    ⟨t • (if x₁ = 0 then (1 : ℝ) else x₁) + (1 - t) • (if x₂ = 0 then (1 : ℝ) else x₂), ?_,
     Set.add_mem_add (Set.smul_mem_smul_set hv₁F) (Set.smul_mem_smul_set hv₂F)⟩⟩
  simp only [hx₃_pos.ne', ↓reduceIte]
  refine Set.mem_add.mpr ⟨x₃, mem_coneUpperSection_iff.mpr fun a ha ↦ ?_, m - x₃, ?_,
    by dsimp [m, x₃]; simp⟩
  · rw [Set.mem_singleton_iff.mp ha, sub_self]; exact pNonnegRayCone.zero_mem
  · rw [interior_pNonnegRayCone, Set.mem_Ioi]; dsimp [x₃]; linarith

/-- The discontinuous objective `fun x : ℝ ↦ if x = 0 then {1} else {x}` is strictly quasi
`p`-`pNonnegRayCone`-convexlike on `[0, 1]`. -/
theorem isStrictlyQuasiPConeConvexlikeOn_discontinuous_counterexample :
    IsStrictlyQuasiPConeConvexlikeOn pNonnegRayCone
      (fun x : ℝ ↦ if x = 0 then {(1 : ℝ)} else {x}) (Set.Icc 0 1) :=
  isStrictlyPConeConvexlikeOn_discontinuous_counterexample.isStrictlyQuasiPConeConvexlikeOn

/-- Sharpness counterexample showing `-C`-lower semicontinuity is essential for nonemptiness of
`pScalarSolSet`: for `f = ContinuousLinearMap.id ℝ ℝ ∈ dualBase pNonnegRayCone 1` and the
discontinuous strictly `p`-`pNonnegRayCone`-convexlike map `if x = 0 then {1} else {x}` on `[0, 1]`,
`pScalarSolSet` is empty. -/
theorem pScalarSolSet_discontinuous_eq_empty_counterexample :
    pScalarSolSet pNonnegRayCone (fun x : ℝ ↦ if x = 0 then {(1 : ℝ)} else {x})
      (Set.Icc 0 1) (ContinuousLinearMap.id ℝ ℝ) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hxQ ↦ ?_
  obtain ⟨hxK, hle⟩ := mem_pScalarSolSet_iff.mp hxQ
  obtain ⟨hv_pos, hv_le, hvF⟩ := ite_zero_one_pos_and_mem hxK
  let v : ℝ := if x = 0 then 1 else x
  let y : ℝ := v / 2
  have hy_pos : 0 < y := half_pos hv_pos
  have hyK : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy_pos.le, by dsimp [y, v]; linarith⟩
  have hy_sec : y ∈ coneUpperSection pNonnegRayCone (if y = 0 then {(1 : ℝ)} else {y}) := by
    simp only [hy_pos.ne', ↓reduceIte, mem_coneUpperSection_iff, Set.mem_singleton_iff, forall_eq,
      sub_self]
    exact pNonnegRayCone.zero_mem
  have hv_le_y : v ≤ y := hle y hyK v hvF y hy_sec
  dsimp [y] at hv_le_y
  linarith

/-- For `f = ContinuousLinearMap.id ℝ ℝ ∈ dualBase pNonnegRayCone 1` and the discontinuous objective
`fun x : ℝ ↦ if x = 0 then {1} else {x}` on `[0, 1]`, `pScalarSolSet` is not a singleton. -/
theorem not_exists_eq_singleton_pScalarSolSet_discontinuous :
    ¬ ∃ x₀ : ℝ, pScalarSolSet pNonnegRayCone
      (fun x : ℝ ↦ if x = 0 then {(1 : ℝ)} else {x})
      (Set.Icc 0 1) (ContinuousLinearMap.id ℝ ℝ) = {x₀} := by
  rw [pScalarSolSet_discontinuous_eq_empty_counterexample]
  rintro ⟨x₀, h⟩
  exact Set.singleton_ne_empty x₀ h.symm

end ScalarCounterexamples

/-! ### Equality of weak $p$-minimal and $p$-minimal solution sets -/

section WeakEqualsMinimal
variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `C` is salient in a nontrivial real normed space and `F` is strictly quasi
`p`-`C`-convexlike on `K` with `negCone C`-convex values, then the weak `p`-minimal solution set
equals
the `p`-minimal solution set. -/
theorem pWeakMinimalSolSet_eq_pMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsSalient) {F : X → Set Y} {K : Set X}
    (hconv : IsStrictlyQuasiPConeConvexlikeOn C F K)
    (hcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x)) :
    pWeakMinimalSolSet C F K = pMinimalSolSet C F K := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x₀ hx₀w
    have hx₀K : x₀ ∈ K := (mem_pWeakMinimalSolSet.mp hx₀w).1
    have hno := (mem_pWeakMinimalSolSet_iff_not_exists hC hx₀K).mp hx₀w
    refine mem_pMinimalSolSet.mpr ⟨hx₀K, fun y hyK hle ↦ ?_⟩
    rcases eq_or_ne y x₀ with rfl | hyx
    · exact SetLeP.refl (F y)
    · exfalso
      obtain ⟨z₀, hz₀K, t₀, ht₀, hlt⟩ :=
        isStrictlyQuasiPConeConvexlikeOn_iff.mp hconv y hyK x₀ hx₀K hyx
      obtain ⟨w, hw_sec, hz_comb⟩ := setLtP_iff.mp hlt
      rcases Set.mem_add.mp hw_sec with ⟨u, hu, c₀, hc₀, hwu⟩
      rcases Set.mem_add.mp hz_comb with ⟨_, ⟨b, hb, rfl⟩, _, ⟨a₁, ha₁, rfl⟩, rfl⟩
      have hb_sub : b ∈ F x₀ - (C : Set Y) := by
        rcases setLeP_iff.mp hle with heq | hleh
        · exact Set.mem_sub.mpr ⟨b, heq ▸ hb, 0, C.zero_mem, sub_zero b⟩
        · obtain ⟨a₀, ha₀_sec, ha₀F⟩ := setLeH_iff.mp hleh
          exact Set.mem_sub.mpr ⟨a₀, ha₀F, a₀ - b, mem_coneUpperSection_iff.mp ha₀_sec b hb,
            sub_sub_cancel a₀ b⟩
      rcases Set.mem_sub.mp hb_sub with ⟨a₀, ha₀, c₁, hc₁, rfl⟩
      have hseg : t₀ • a₀ + (1 - t₀) • a₁ ∈ F x₀ + (negCone C : Set Y) :=
        (isConeConvex_iff.mp (hcconv x₀ hx₀K))
          (Set.mem_add.mpr ⟨a₀, ha₀, 0, (negCone C).zero_mem, add_zero a₀⟩)
          (Set.mem_add.mpr ⟨a₁, ha₁, 0, (negCone C).zero_mem, add_zero a₁⟩)
          ht₀.1 (sub_nonneg.mpr ht₀.2) (add_sub_cancel t₀ 1)
      rcases Set.mem_add.mp hseg with ⟨a₂, ha₂, d, hd, hseg_eq⟩
      have ha₂_eq : a₂ = u + (c₀ + (t₀ • c₁ + -d)) := by
        calc
          a₂ = (t₀ • a₀ + (1 - t₀) • a₁) - d := by rw [← hseg_eq]; abel
          _ = (t₀ • (a₀ - c₁) + (1 - t₀) • a₁) + t₀ • c₁ - d := by rw [smul_sub]; abel
          _ = u + (c₀ + (t₀ • c₁ + -d)) := by rw [← hwu]; abel
      have hc_int := interior_add_subset_interior (Set.add_mem_add hc₀
        (C.add_mem (C.smul_mem hc₁ ht₀.1) (mem_negCone.mp hd)))
      exact hno ⟨z₀, hz₀K, setLtP_iff.mpr ⟨a₂, ha₂_eq ▸ Set.add_mem_add hu hc_int, ha₂⟩⟩
  · intro x₀ hx₀m
    obtain ⟨hx₀K, hmin⟩ := mem_pMinimalSolSet.mp hx₀m
    rw [mem_pWeakMinimalSolSet_iff_not_exists hC hx₀K]
    rintro ⟨y, hyK, hlt⟩
    have hlep := hmin y hyK (setLeP_iff.mpr (Or.inr (setLtP_imp_setLeH hlt)))
    obtain ⟨_, ⟨u, hu, c₁, hc₁, rfl⟩, ha₀F⟩ := setLtP_iff.mp hlt
    rcases setLeP_iff.mp hlep with heq | hleh
    · have hu_self := mem_coneUpperSection_iff.mp hu (u + c₁) (heq ▸ ha₀F)
      have hsum := add_interior_subset_interior (Set.add_mem_add hu_self hc₁)
      have hcancel : (u - (u + c₁)) + c₁ = 0 := by abel
      exact zero_notMem_interior_of_isSalient_aux hC (hcancel ▸ hsum)
    · obtain ⟨b₀, hb₀_sec, hb₀F⟩ := setLeH_iff.mp hleh
      have hub := mem_coneUpperSection_iff.mp hu b₀ hb₀F
      have hba := mem_coneUpperSection_iff.mp hb₀_sec (u + c₁) ha₀F
      have hsum := add_interior_subset_interior (Set.add_mem_add (C.add_mem hub hba) hc₁)
      have hcancel : (u - b₀ + (b₀ - (u + c₁))) + c₁ = 0 := by abel
      exact zero_notMem_interior_of_isSalient_aux hC (hcancel ▸ hsum)

end WeakEqualsMinimal

/-! ### Arcwise connectedness and contractibility of $W_p(F, K)$ and $E_p(F, K)$ -/

section ParametricSurjection
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma exists_continuous_convexFiber_surjection [Nontrivial Y] {C : ProperCone ℝ Y}
    {e : Y} (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hFlsc : IsConeLSCOn (negCone C) F K)
    (hFconv : IsStrictlyPConeConvexlikeOn C F K) (hFne : ∀ x ∈ K, (F x).Nonempty)
    (hFcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x)) (hFccomp : ∀ x ∈ K, IsConeCompact (negCone
    C) (F x)) :
    ∃ q : ↥(weakDualBase C e) → ↥(pWeakMinimalSolSet C F K),
      Continuous q ∧ Function.Surjective q ∧
      ∀ z : ↥(pWeakMinimalSolSet C F K), Convex ℝ (Subtype.val '' (q ⁻¹' {z})) := by
  have hconv_off : ∀ y₁ ∈ K, ∀ y₂ ∈ K, y₁ ≠ y₂ → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ y₃ ∈ K, SetLeP C (F y₃) (t • F y₁ + (1 - t) • F y₂) := fun y₁ hy₁ y₂ hy₂ hne t ht ↦
    let ⟨y₃, hy₃, hlt⟩ := isStrictlyPConeConvexlikeOn_iff.mp hFconv y₁ hy₁ y₂ hy₂ hne t ht
    ⟨y₃, hy₃, setLeP_iff.mpr (Or.inr (setLtP_imp_setLeH hlt))⟩
  have hWp_eq : pWeakMinimalSolSet C F K =
      ⋃ f ∈ weakDualBase C e, pWeakScalarSolSet C F K f := by
    rw [pWeakMinimalSolSet_eq_biUnion_dualBase_aux hC he hKne hconv_off hFne hFcconv hFccomp]
    ext x
    simp only [Set.mem_iUnion, mem_weakDualBase_iff, pWeakScalarSolSet_def]
    exact ⟨fun ⟨g, hg, hxg⟩ ↦ ⟨StrongDual.toWeakDual g, hg, hxg⟩,
      fun ⟨f, hf, hxf⟩ ↦ ⟨(f : StrongDual ℝ Y), hf, hxf⟩⟩
  have hFsq := hFconv.isStrictlyQuasiPConeConvexlikeOn
  have hFbdd : ∀ x ∈ K, IsConeBounded (negCone C) (F x) := fun x hx ↦ (hFccomp x hx).isConeBounded
  have hsing : ∀ f : ↥(weakDualBase C e), ∃ x₀ ∈ pWeakMinimalSolSet C F K,
      pWeakScalarSolSet C F K f.1 = {x₀} := by
    intro f
    obtain ⟨hfC, hfe⟩ := mem_dualBase_iff.mp (mem_weakDualBase_iff.mp f.2)
    have hf0 : f.1.toStrongDual ≠ 0 := fun h0 ↦ zero_ne_one (by
      have h : f.1.toStrongDual e = 1 := hfe; rwa [h0, zero_apply] at h)
    obtain ⟨x₀, _, hQeq⟩ :=
      exists_eq_singleton_pScalarSolSet hKne hKcomp hFlsc hFne hFbdd hfC hf0 hFsq
    refine ⟨x₀, ?_, pWeakScalarSolSet_def C F K f.1 ▸ hQeq⟩
    rw [hWp_eq]
    refine Set.mem_iUnion₂.mpr ⟨f.1, f.2, ?_⟩
    rw [pWeakScalarSolSet_def, hQeq]
    exact Set.mem_singleton x₀
  let q : ↥(weakDualBase C e) → ↥(pWeakMinimalSolSet C F K) :=
    fun f ↦ ⟨(hsing f).choose, (hsing f).choose_spec.1⟩
  have hq_spec : ∀ f : ↥(weakDualBase C e), pWeakScalarSolSet C F K f.1 = {(q f : X)} :=
    fun f ↦ (hsing f).choose_spec.2
  have husc := isSetUSCOn_pWeakScalarSolSet he hKcomp hFlsc
  have hq_val_cont : Continuous (fun f : ↥(weakDualBase C e) ↦ (q f : X)) := by
    refine continuous_iff_continuousAt.mpr fun f₀ U hU ↦ ?_
    have hU_set : U ∈ 𝓝ˢ (pWeakScalarSolSet C F K f₀.1) := by
      rw [hq_spec f₀, nhdsSet_singleton]; exact hU
    have hev := isSetUSCWithinAt_iff.mp (isSetUSCOn_iff.mp husc f₀.1 f₀.2) U hU_set
    rw [nhds_subtype_eq_comap]
    refine Filter.mem_comap.mpr ⟨{f : WeakDual ℝ Y | f ∈ weakDualBase C e →
        pWeakScalarSolSet C F K f ⊆ U}, by rwa [eventually_nhdsWithin_iff] at hev, fun f hf ↦ ?_⟩
    have hsub := hf f.2
    rwa [hq_spec f, Set.singleton_subset_iff] at hsub
  have hq_surj : Function.Surjective q := fun z ↦ by
    have hz : z.1 ∈ ⋃ f ∈ weakDualBase C e, pWeakScalarSolSet C F K f := hWp_eq ▸ z.2
    rcases Set.mem_iUnion₂.mp hz with ⟨f, hfB, hzf⟩
    rw [hq_spec ⟨f, hfB⟩, Set.mem_singleton_iff] at hzf
    exact ⟨⟨f, hfB⟩, Subtype.ext hzf.symm⟩
  have hq_fib : ∀ z : ↥(pWeakMinimalSolSet C F K), Convex ℝ (Subtype.val '' (q ⁻¹' {z})) := by
    intro z
    have hfib_eq : Subtype.val '' (q ⁻¹' {z}) =
        {f : WeakDual ℝ Y | f ∈ weakDualBase C e ∧ z.1 ∈ pWeakScalarSolSet C F K f} := by
      ext f
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists,
        exists_and_right, exists_eq_right, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hfB, hqf⟩ ↦ ⟨hfB, by
          rw [hq_spec ⟨f, hfB⟩, Set.mem_singleton_iff]; exact (congrArg Subtype.val hqf).symm⟩,
        fun ⟨hfB, hzf⟩ ↦ ⟨hfB, by
          rw [hq_spec ⟨f, hfB⟩, Set.mem_singleton_iff] at hzf; exact Subtype.ext hzf.symm⟩⟩
    rw [hfib_eq]
    intro f₁ ⟨hf₁B, hz₁⟩ f₂ ⟨hf₂B, hz₂⟩ a b ha hb hab
    refine ⟨convex_weakDualBase C e hf₁B hf₂B ha hb hab, ?_⟩
    obtain ⟨hzK, hle₁⟩ := mem_pWeakScalarSolSet_iff.mp hz₁
    obtain ⟨_, hle₂⟩ := mem_pWeakScalarSolSet_iff.mp hz₂
    refine mem_pWeakScalarSolSet_iff.mpr ⟨hzK, fun y hy u hu v hv ↦ ?_⟩
    change a * f₁ u + b * f₂ u ≤ a * f₁ v + b * f₂ v
    nlinarith [hle₁ y hy u hu v hv, hle₂ y hy u hu v hv]
  exact ⟨q, hq_val_cont.subtype_mk fun f ↦ (q f).2, hq_surj, hq_fib⟩

/-- If `C` is regular in a nontrivial real normed space, `K` is nonempty and compact, and `F` is
`negCone C`-lower semicontinuous and strictly `p`-`C`-convexlike on `K` with nonempty, `negCone
C`-convex,
and `negCone C`-compact values, then `pWeakMinimalSolSet C F K` is arcwise connected. -/
theorem isArcwiseConnectedSet_pWeakMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsRegular) {F : X → Set Y} {K : Set X} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hFlsc : IsConeLSCOn (negCone C) F K) (hFconv : IsStrictlyPConeConvexlikeOn C F K)
    (hFne : ∀ x ∈ K, (F x).Nonempty) (hFcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hFccomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    IsArcwiseConnectedSet (pWeakMinimalSolSet C F K) := by
  obtain ⟨e, he⟩ := hC.isSolid
  obtain ⟨q, hq_cont, hq_surj, _⟩ := exists_continuous_convexFiber_surjection
    hC he hKne hKcomp hFlsc hFconv hFne hFcconv hFccomp
  have hD_arc : IsArcwiseConnectedSet (weakDualBase C e) :=
    isArcwiseConnectedSet_iff_isPathConnected.mpr
      ((convex_weakDualBase C e).isPathConnected (nonempty_weakDualBase hC he))
  have hrange : Set.range (fun f : ↥(weakDualBase C e) ↦ (q f : X)) =
      pWeakMinimalSolSet C F K := Set.ext fun x ↦
    ⟨fun ⟨f, hf⟩ ↦ hf ▸ (q f).2,
     fun hx ↦ let ⟨f, hf⟩ := hq_surj ⟨x, hx⟩; ⟨f, congrArg Subtype.val hf⟩⟩
  rw [← hrange]
  exact hD_arc.image_subtype (continuous_subtype_val.comp hq_cont)

/-- If `C` is regular in a nontrivial real normed space, `K` is nonempty and compact, and `F` is
`negCone C`-lower semicontinuous and strictly `p`-`C`-convexlike on `K` with nonempty, `negCone
C`-convex,
and `negCone C`-compact values, then `pMinimalSolSet C F K` is arcwise connected. -/
theorem isArcwiseConnectedSet_pMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsRegular) {F : X → Set Y} {K : Set X} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hFlsc : IsConeLSCOn (negCone C) F K) (hFconv : IsStrictlyPConeConvexlikeOn C F K)
    (hFne : ∀ x ∈ K, (F x).Nonempty) (hFcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hFccomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    IsArcwiseConnectedSet (pMinimalSolSet C F K) := by
  rw [← pWeakMinimalSolSet_eq_pMinimalSolSet hC.isSalient
    hFconv.isStrictlyQuasiPConeConvexlikeOn hFcconv]
  exact isArcwiseConnectedSet_pWeakMinimalSolSet hC hKne hKcomp hFlsc hFconv hFne hFcconv hFccomp

end ParametricSurjection

section ParametricContractibility
variable {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- In any metric space `X`, if `C` is regular in a nontrivial real normed space `Y`, `K` is
nonempty and compact, and `F` is `negCone C`-lower semicontinuous and strictly `p`-`C`-convexlike on
`K` with nonempty, `negCone C`-convex, and `negCone C`-compact values, then `pWeakMinimalSolSet C F
K` is
contractible. -/
theorem isContractibleSet_pWeakMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsRegular) {F : X → Set Y} {K : Set X} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hFlsc : IsConeLSCOn (negCone C) F K) (hFconv : IsStrictlyPConeConvexlikeOn C F K)
    (hFne : ∀ x ∈ K, (F x).Nonempty) (hFcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hFccomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    IsContractibleSet (pWeakMinimalSolSet C F K) := by
  obtain ⟨e, he⟩ := hC.isSolid
  obtain ⟨q, hq_cont, hq_surj, hq_fib⟩ := exists_continuous_convexFiber_surjection
    hC he hKne hKcomp hFlsc hFconv hFne hFcconv hFccomp
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ Y) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing ℝ Y)
  rw [isContractibleSet_iff_contractibleSpace]
  exact contractibleSpace_of_convex_fibers (nonempty_weakDualBase hC he)
    (isCompact_weakDualBase he) (convex_weakDualBase C e) hq_cont hq_surj hq_fib

/-- In any metric space `X`, if `C` is regular in a nontrivial real normed space `Y`, `K` is
nonempty and compact, and `F` is `negCone C`-lower semicontinuous and strictly `p`-`C`-convexlike on
`K` with nonempty, `negCone C`-convex, and `negCone C`-compact values, then `pMinimalSolSet C F K`
is
contractible. -/
theorem isContractibleSet_pMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsRegular) {F : X → Set Y} {K : Set X} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hFlsc : IsConeLSCOn (negCone C) F K) (hFconv : IsStrictlyPConeConvexlikeOn C F K)
    (hFne : ∀ x ∈ K, (F x).Nonempty) (hFcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hFccomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    IsContractibleSet (pMinimalSolSet C F K) := by
  rw [← pWeakMinimalSolSet_eq_pMinimalSolSet hC.isSalient
    hFconv.isStrictlyQuasiPConeConvexlikeOn hFcconv]
  exact isContractibleSet_pWeakMinimalSolSet hC hKne hKcomp hFlsc hFconv hFne hFcconv hFccomp

end ParametricContractibility

end Papers.arxiv_2311_15185
