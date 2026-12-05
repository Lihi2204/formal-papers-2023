module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Hong Xie, Hai-Hua Lin, Piyu Li, "The
   quotient spaces of topological groups with a $q$-point", arXiv:2311.08814 (v1),
   https://arxiv.org/abs/2311.08814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08814.DoubleCosetMetrization
public import Papers.arxiv_2311_08814.PointSetMappings

/-!
# Relative Pseudocompactness and $G_\delta$-Points in Quotient Groups

Formalization of the precompactness and neutrality of relatively pseudocompact subgroups,
Theorem `\label{th4}` (Theorem 4.13), Corollary 4.15, and the $G_\delta$-point metrization
equivalences in Section 5 (Corollaries 5.3, `\label{CC}` / 5.4, and 5.5) of arXiv:2311.08814 (v1)
in Lean with standard Lean axioms, without assuming `T2Space` on the ambient topological group $G$.

## Main declarations

* `IsRelPseudocompact.totallyBounded_right`, `isNeutralSubgroup_of_totallyBounded`: right
  precompactness of relatively pseudocompact sets and neutrality of precompact subgroups.
* `isOpenRelPseudocompactPreimageOfMetrizable_quotientGroup_of_exists_isPseudocompactnessPoint`:
  Theorem 4.13, showing that $G / H$ is an open $r$-pseudocompact-pullback
  preimage of a metrizable space whenever $G$ has a pseudocompactness point and $H \le G$ is
  closed.
* `isPointwisePseudocompactSpace_iff_isOpenRelPseudocompactPreimageOfMetrizable`: Corollary 4.15,
  characterizing pointwise pseudocompact topological groups as open $r$-pseudocompact-pullback
  preimages of metrizable spaces.
* `metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_isPointwisePseudocompactSpace`,
  `metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_exists_isQPoint`,
  `metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_isFeatheredGroup`: Corollaries 5.3, 5.4,
  and 5.5, proving that $G / H$ is metrizable if and only if $G / H$ has a
  $G_\delta$-point for a closed neutral subgroup $H$ when $G$ is pointwise pseudocompact, has a
  $q$-point, or is feathered.
* `multiplicativeReal_zpowers_one_quotient_metrizable_and_hasGDeltaPoint`: non-vacuity check on
  $\mathbb{R}$ (in multiplicative notation) modulo $\mathbb{Z}$.

## Source correspondence

* `main.tex`, Section 4:
  - Precompactness and neutrality of $r$-pseudocompact subgroups (`[HST, Prop 2.1]`,
    `[AT1, Prop 6.10.2]`, `[LX, Lemma 2.8]`, line 534):
    `IsRelPseudocompact.totallyBounded_right`, `isNeutralSubgroup_of_totallyBounded`.
  - Theorem 4.13 (`\label{th4}`, lines 512–559):
    `isOpenRelPseudocompactPreimageOfMetrizable_quotientGroup_of_exists_isPseudocompactnessPoint`.
  - Corollary 4.15 (`[LX, Theorem 2.9]`, lines 571–573):
    `isPointwisePseudocompactSpace_iff_isOpenRelPseudocompactPreimageOfMetrizable`.
* `main.tex`, Section 5:
  - Corollary 5.3 (lines 595–597):
    `metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_isPointwisePseudocompactSpace`.
  - Corollary 5.4 (`\label{CC}`, lines 599–601):
    `metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_exists_isQPoint`.
  - Corollary 5.5 (lines 606–609):
    `metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_isFeatheredGroup`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2311_08814

universe u

/-! ### 1. Precompactness and neutrality of relatively pseudocompact subgroups -/

section PrecompactAndNeutral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def pickOutsideFinset {K W : Set G}
    (hnot : ∀ F : Finset G, (F : Set G) ⊆ K → ¬ (K ⊆ (F : Set G) * W))
    (F : Finset G) (hFK : (F : Set G) ⊆ K) : {x : G // x ∈ K ∧ x ∉ (F : Set G) * W} := by
  have hex : ∃ x ∈ K, x ∉ (F : Set G) * W := by
    by_contra hall
    push Not at hall
    exact hnot F hFK hall
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def separatedSeqStep {K W : Set G}
    (hnot : ∀ F : Finset G, (F : Set G) ⊆ K → ¬ (K ⊆ (F : Set G) * W))
    (n : ℕ) (prev : ∀ i < n, {x : G // x ∈ K}) : {x : G // x ∈ K} := by
  classical
  let F : Finset G := (Finset.univ : Finset (Fin n)).image fun i ↦ (prev i.1 i.2).1
  have hFK : (F : Set G) ⊆ K := by
    rintro _ hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (prev i.1 i.2).2
  let p := pickOutsideFinset hnot F hFK
  exact ⟨p.1, p.2.1⟩

private noncomputable def separatedSeqOfNotTotallyBounded {K W : Set G}
    (hnot : ∀ F : Finset G, (F : Set G) ⊆ K → ¬ (K ⊆ (F : Set G) * W)) :
    ℕ → {x : G // x ∈ K} :=
  WellFounded.fix Nat.lt_wfRel.wf (separatedSeqStep hnot)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma separatedSeqOfNotTotallyBounded_not_mem {K W : Set G}
    (hnot : ∀ F : Finset G, (F : Set G) ⊆ K → ¬ (K ⊆ (F : Set G) * W))
    {i n : ℕ} (hin : i < n) :
    (separatedSeqOfNotTotallyBounded hnot n).1 ∉
      ({(separatedSeqOfNotTotallyBounded hnot i).1} : Set G) * W := by
  classical
  let F : Finset G := (Finset.univ : Finset (Fin n)).image fun j ↦
    (separatedSeqOfNotTotallyBounded hnot j.1).1
  have hFK : (F : Set G) ⊆ K := by
    rintro _ hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact (separatedSeqOfNotTotallyBounded hnot j.1).2
  have hfix : (separatedSeqOfNotTotallyBounded hnot n).1 =
      (pickOutsideFinset hnot F hFK).1 := by
    have h1 := congrArg Subtype.val
      (WellFounded.fix_eq Nat.lt_wfRel.wf (separatedSeqStep hnot) n)
    simpa [separatedSeqOfNotTotallyBounded, separatedSeqStep, F] using h1
  intro hmem
  refine (pickOutsideFinset hnot F hFK).2.2 ?_
  rw [← hfix]
  obtain ⟨_, hu, w, hw, heq⟩ := hmem
  rw [Set.mem_singleton_iff.mp hu] at heq
  refine ⟨(separatedSeqOfNotTotallyBounded hnot i).1, ?_, w, hw, heq⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨i, hin⟩, Finset.mem_univ _, rfl⟩)

/-- Every relatively pseudocompact subset $K$ of a topological group $G$ is right precompact
(bounded): for every open neighborhood $W$ of $1$, there exists a finite subset $F \subseteq K$
such that $K \subseteq F W$. -/
theorem IsRelPseudocompact.totallyBounded_right {K : Set G} (hK : IsRelPseudocompact K)
    {W : Set G} (hWo : IsOpen W) (hW1 : (1 : G) ∈ W) :
    ∃ F : Finset G, (F : Set G) ⊆ K ∧ K ⊆ (F : Set G) * W := by
  by_contra hnot
  push Not at hnot
  obtain ⟨O₁, hO₁, hO₁W, -⟩ := exists_openSymmNhdsOne_mul_self_subset hWo hW1
  obtain ⟨O, hO, hOO₁, -⟩ := exists_openSymmNhdsOne_mul_self_subset hO₁.1 hO₁.2.1
  let s := separatedSeqOfNotTotallyBounded hnot
  let U : ℕ → Set G := fun n ↦ {(s n).1} * O
  obtain ⟨a, -, ha_acc⟩ := isRelPseudocompact_iff_seq.mp hK U fun n ↦
    ⟨hO.1.mul_left, ⟨(s n).1, ⟨(s n).1, rfl, 1, hO.2.1, mul_one _⟩, (s n).2⟩⟩
  have hfreq_O₁ : ∃ᶠ n in Filter.atTop, (s n).1 ∈ ({a} : Set G) * O₁ := by
    have hnhds : ({a} : Set G) * O ∈ 𝓝 a :=
      hO.1.mul_left.mem_nhds ⟨a, rfl, 1, hO.2.1, mul_one a⟩
    refine (ha_acc ({a} * O) hnhds).mono fun n ⟨y, hy₁, hy₂⟩ ↦ ?_
    obtain ⟨_, ha_eq, o₁, ho₁, hy₁_eq⟩ := hy₁
    obtain ⟨_, hsn_eq, o₂, ho₂, hy₂_eq⟩ := hy₂
    rw [Set.mem_singleton_iff.mp ha_eq] at hy₁_eq
    rw [Set.mem_singleton_iff.mp hsn_eq] at hy₂_eq
    have hy₁' : a * o₁ = y := hy₁_eq
    have hy₂' : (s n).1 * o₂ = y := hy₂_eq
    have hsn : (s n).1 = a * (o₁ * o₂⁻¹) := by
      calc (s n).1 = (s n).1 * o₂ * o₂⁻¹ := by simp
        _ = a * o₁ * o₂⁻¹ := by rw [hy₂', hy₁']
        _ = a * (o₁ * o₂⁻¹) := by simp [mul_assoc]
    exact ⟨a, rfl, o₁ * o₂⁻¹, hOO₁ ⟨o₁, ho₁, o₂⁻¹, inv_mem_of_mem_openSymmNhdsOne hO ho₂, rfl⟩,
      hsn.symm⟩
  obtain ⟨i, hi⟩ := hfreq_O₁.exists
  obtain ⟨j, hj_ge, hj⟩ := Filter.frequently_atTop.mp hfreq_O₁ (i + 1)
  have hij : i < j := Nat.lt_of_succ_le hj_ge
  obtain ⟨_, ha_i, u₁, hu₁, hsi⟩ := hi
  obtain ⟨_, ha_j, u₂, hu₂, hsj⟩ := hj
  rw [Set.mem_singleton_iff.mp ha_i] at hsi
  rw [Set.mem_singleton_iff.mp ha_j] at hsj
  have hstep : (s j).1 ∈ ({(s i).1} : Set G) * W := by
    refine ⟨(s i).1, rfl, u₁⁻¹ * u₂,
      hO₁W ⟨u₁⁻¹, inv_mem_of_mem_openSymmNhdsOne hO₁ hu₁, u₂, hu₂, rfl⟩, ?_⟩
    rw [← hsi, ← hsj]
    simp [mul_assoc]
  exact separatedSeqOfNotTotallyBounded_not_mem hnot hij hstep

/-- Every subgroup $K \le G$ whose underlying set is right precompact (bounded) is neutral in
$G$ (`[LX, Lemma 2.8]`). -/
theorem isNeutralSubgroup_of_totallyBounded {K : Subgroup G}
    (hK : ∀ W : Set G, IsOpen W → (1 : G) ∈ W →
      ∃ F : Finset G, (F : Set G) ⊆ K ∧ (K : Set G) ⊆ (F : Set G) * W) :
    IsNeutralSubgroup K := by
  intro U hUo hU1
  obtain ⟨W, hW, hWW, -⟩ := exists_openSymmNhdsOne_mul_self_subset hUo hU1
  obtain ⟨F, hFK, hKFW⟩ := hK W hW.1 hW.2.1
  let V : Set G := W ∩ ⋂ a ∈ F, (fun x : G ↦ a⁻¹ * x * a) ⁻¹' W
  have hVo : IsOpen V := hW.1.inter <| F.finite_toSet.isOpen_biInter fun a _ ↦
    hW.1.preimage ((continuous_const_mul a⁻¹).mul_const a)
  have hV1 : (1 : G) ∈ V := ⟨hW.2.1, Set.mem_iInter₂.mpr fun a _ ↦ by simpa using hW.2.1⟩
  refine ⟨V, hVo, hV1, ?_⟩
  rintro _ ⟨k, hk, v, hv, rfl⟩
  obtain ⟨a, haF, w, hw, hkinv⟩ := hKFW (K.inv_mem hk)
  have ha_mem : a ∈ (F : Set G) := Finset.mem_coe.mpr haF
  have hv_conj : a⁻¹ * v * a ∈ W := Set.mem_iInter₂.mp hv.2 a haF
  refine ⟨w⁻¹ * (a⁻¹ * v * a),
    hWW ⟨w⁻¹, inv_mem_of_mem_openSymmNhdsOne hW hw, a⁻¹ * v * a, hv_conj, rfl⟩,
    a⁻¹, K.inv_mem (hFK ha_mem), ?_⟩
  have hk_eq : k = w⁻¹ * a⁻¹ := by
    calc k = (k⁻¹)⁻¹ := (inv_inv k).symm
      _ = (a * w)⁻¹ := by rw [← hkinv]
      _ = w⁻¹ * a⁻¹ := mul_inv_rev a w
  rw [hk_eq]
  simp [mul_assoc]

end PrecompactAndNeutral

/-! ### 2. Constructing a closed neutral subgroup with first-countable quotient from `(pp)` -/

section PseudocompactSubgroupConstruction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def symmNhdsSeqOfPP {U A : ℕ → Set G}
    (hUo : ∀ n, IsOpen (U n)) (hU1 : ∀ n, (1 : G) ∈ U n)
    (hAo : ∀ n, IsOpen (A n)) (hA1 : ∀ n, (1 : G) ∈ A n) :
    ℕ → {V : Set G // V ∈ openSymmNhdsOne G}
  | 0 =>
    let hex := exists_openSymmNhdsOne_subset ((hUo 0).inter (hAo 0)) ⟨hU1 0, hA1 0⟩
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  | n + 1 =>
    let prev := symmNhdsSeqOfPP hUo hU1 hAo hA1 n
    let hex := exists_openSymmNhdsOne_mul_self_subset
      (prev.2.1.inter ((hUo (n + 1)).inter (hAo (n + 1))))
      ⟨prev.2.2.1, hU1 (n + 1), hA1 (n + 1)⟩
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

private lemma symmNhdsSeqOfPP_zero_subset {U A : ℕ → Set G}
    (hUo : ∀ n, IsOpen (U n)) (hU1 : ∀ n, (1 : G) ∈ U n)
    (hAo : ∀ n, IsOpen (A n)) (hA1 : ∀ n, (1 : G) ∈ A n) :
    (symmNhdsSeqOfPP hUo hU1 hAo hA1 0).1 ⊆ U 0 ∩ A 0 :=
  (Classical.choose_spec
    (exists_openSymmNhdsOne_subset ((hUo 0).inter (hAo 0)) ⟨hU1 0, hA1 0⟩)).2

private lemma symmNhdsSeqOfPP_succ_mul_subset {U A : ℕ → Set G}
    (hUo : ∀ n, IsOpen (U n)) (hU1 : ∀ n, (1 : G) ∈ U n)
    (hAo : ∀ n, IsOpen (A n)) (hA1 : ∀ n, (1 : G) ∈ A n) (n : ℕ) :
    (symmNhdsSeqOfPP hUo hU1 hAo hA1 (n + 1)).1 * (symmNhdsSeqOfPP hUo hU1 hAo hA1 (n + 1)).1 ⊆
      (symmNhdsSeqOfPP hUo hU1 hAo hA1 n).1 ∩ (U (n + 1) ∩ A (n + 1)) :=
  (Classical.choose_spec (exists_openSymmNhdsOne_mul_self_subset
    ((symmNhdsSeqOfPP hUo hU1 hAo hA1 n).2.1.inter ((hUo (n + 1)).inter (hAo (n + 1))))
    ⟨(symmNhdsSeqOfPP hUo hU1 hAo hA1 n).2.2.1, hU1 (n + 1), hA1 (n + 1)⟩)).2.1

private lemma symmNhdsSeqOfPP_succ_subset {U A : ℕ → Set G}
    (hUo : ∀ n, IsOpen (U n)) (hU1 : ∀ n, (1 : G) ∈ U n)
    (hAo : ∀ n, IsOpen (A n)) (hA1 : ∀ n, (1 : G) ∈ A n) (n : ℕ) :
    (symmNhdsSeqOfPP hUo hU1 hAo hA1 (n + 1)).1 ⊆
      (symmNhdsSeqOfPP hUo hU1 hAo hA1 n).1 ∩ (U (n + 1) ∩ A (n + 1)) :=
  (Classical.choose_spec (exists_openSymmNhdsOne_mul_self_subset
    ((symmNhdsSeqOfPP hUo hU1 hAo hA1 n).2.1.inter ((hUo (n + 1)).inter (hAo (n + 1))))
    ⟨(symmNhdsSeqOfPP hUo hU1 hAo hA1 n).2.2.1, hU1 (n + 1), hA1 (n + 1)⟩)).2.2

private lemma closure_subset_of_symm_mul_subset {V W : Set G}
    (hV : V ∈ openSymmNhdsOne G) (hVV : V * V ⊆ W) : closure V ⊆ W := by
  intro y hy
  have hnhds : ({y} : Set G) * V ∈ 𝓝 y := hV.1.mul_left.mem_nhds ⟨y, rfl, 1, hV.2.1, mul_one y⟩
  obtain ⟨z, ⟨_, hu, v₁, hv₁, hz_eq⟩, hv₂⟩ := mem_closure_iff_nhds.mp hy _ hnhds
  rw [Set.mem_singleton_iff.mp hu] at hz_eq
  have hz_eq' : y * v₁ = z := hz_eq
  have hv₂' : y * v₁ ∈ V := hz_eq' ▸ hv₂
  have hy_eq : y = (y * v₁) * v₁⁻¹ := by simp
  rw [hy_eq]
  exact hVV ⟨y * v₁, hv₂', v₁⁻¹, inv_mem_of_mem_openSymmNhdsOne hV hv₁, rfl⟩

private lemma exists_closed_neutral_subgroup_of_pp {U : ℕ → Set G}
    (hU : IsPseudocompactnessSeq U (1 : G))
    {A : ℕ → Set G} (hAo : ∀ n, IsOpen (A n)) (hA1 : ∀ n, (1 : G) ∈ A n) :
    ∃ (K : Subgroup G) (V : ℕ → Set G),
      IsClosed (K : Set G) ∧ IsNeutralSubgroup K ∧ FirstCountableTopology (RightCosetSpace K) ∧
      (∀ n, V n ∈ openSymmNhdsOne G) ∧ Antitone V ∧
      (∀ n, V n ⊆ U n) ∧ (∀ n, V n ⊆ A n) ∧
      (∀ n, V (n + 1) * V (n + 1) ⊆ V n) ∧
      (K : Set G) = ⋂ n, V n ∧ (K : Set G) = ⋂ n, closure (V n) := by
  let Vseq := symmNhdsSeqOfPP (fun n ↦ (hU.1 n).1) (fun n ↦ (hU.1 n).2) hAo hA1
  let V : ℕ → Set G := fun n ↦ (Vseq n).1
  have hV_symm : ∀ n, V n ∈ openSymmNhdsOne G := fun n ↦ (Vseq n).2
  have hV_mul_all : ∀ n, V (n + 1) * V (n + 1) ⊆ V n ∩ (U (n + 1) ∩ A (n + 1)) :=
    symmNhdsSeqOfPP_succ_mul_subset _ _ _ _
  have hV_succ_all : ∀ n, V (n + 1) ⊆ V n ∩ (U (n + 1) ∩ A (n + 1)) :=
    symmNhdsSeqOfPP_succ_subset _ _ _ _
  have hV_mul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n :=
    fun n ↦ (hV_mul_all n).trans Set.inter_subset_left
  have hV_anti : Antitone V :=
    antitone_nat_of_succ_le fun n ↦ (hV_succ_all n).trans Set.inter_subset_left
  have hVU : ∀ n, V n ⊆ U n
    | 0 => (symmNhdsSeqOfPP_zero_subset _ _ _ _).trans Set.inter_subset_left
    | n + 1 => (hV_succ_all n).trans (Set.inter_subset_right.trans Set.inter_subset_left)
  have hVA : ∀ n, V n ⊆ A n
    | 0 => (symmNhdsSeqOfPP_zero_subset _ _ _ _).trans Set.inter_subset_right
    | n + 1 => (hV_succ_all n).trans (Set.inter_subset_right.trans Set.inter_subset_right)
  have hV_cl_sub : ∀ n, closure (V (n + 1)) ⊆ V n :=
    fun n ↦ closure_subset_of_symm_mul_subset (hV_symm (n + 1)) (hV_mul n)
  have hinter_cl : (⋂ n, V n) = ⋂ n, closure (V n) :=
    Set.Subset.antisymm (Set.iInter_mono fun _ ↦ subset_closure)
      (Set.subset_iInter fun n ↦ (Set.iInter_subset (fun m ↦ closure (V m)) (n + 1)).trans
        (hV_cl_sub n))
  let K : Subgroup G :=
    { carrier := ⋂ n, V n
      one_mem' := Set.mem_iInter.mpr fun n ↦ (hV_symm n).2.1
      mul_mem' := fun {a b} ha hb ↦ Set.mem_iInter.mpr fun n ↦
        hV_mul n ⟨a, Set.mem_iInter.mp ha (n + 1), b, Set.mem_iInter.mp hb (n + 1), rfl⟩
      inv_mem' := fun {a} ha ↦ Set.mem_iInter.mpr fun n ↦
        inv_mem_of_mem_openSymmNhdsOne (hV_symm n) (Set.mem_iInter.mp ha n) }
  have hK_eq : (K : Set G) = ⋂ n, V n := rfl
  have hK_cl_eq : (K : Set G) = ⋂ n, closure (V n) := hK_eq.trans hinter_cl
  have hK_closed : IsClosed (K : Set G) := hK_cl_eq ▸ isClosed_iInter fun _ ↦ isClosed_closure
  have hacc_mem_K : ∀ {W : ℕ → Set G} {y : G}, (∀ n, W n ⊆ V n) → IsSetSeqAccPt y W → y ∈ K := by
    intro W y hWV hy
    rw [← SetLike.mem_coe, hK_cl_eq, Set.mem_iInter]
    intro m
    refine mem_closure_iff_nhds.mpr fun N hN ↦ ?_
    obtain ⟨n, ⟨z, hzN, hzW⟩, hn_ge⟩ :=
      ((hy N hN).and_eventually (Filter.eventually_ge_atTop m)).exists
    exact ⟨z, hzN, hV_anti hn_ge (hWV n hzW)⟩
  have hK_rel : IsRelPseudocompact (K : Set G) := by
    rw [isRelPseudocompact_iff_seq]
    intro O hO
    let W : ℕ → Set G := fun n ↦ O n ∩ V n
    obtain ⟨y, hy⟩ := hU.2 W fun n ↦ by
      obtain ⟨z, hzO, hzK⟩ := (hO n).2
      exact ⟨(hO n).1.inter (hV_symm n).1, ⟨z, hzO, Set.mem_iInter.mp hzK n⟩,
        Set.inter_subset_right.trans (hVU n)⟩
    exact ⟨y, hacc_mem_K (fun _ ↦ Set.inter_subset_right) hy,
      fun N hN ↦ (hy N hN).mono fun n ⟨z, hzN, hzW⟩ ↦ ⟨z, hzN, hzW.1⟩⟩
  have hK_neut : IsNeutralSubgroup K :=
    isNeutralSubgroup_of_totallyBounded fun W hWo hW1 ↦ hK_rel.totallyBounded_right hWo hW1
  have h_reg : RegularSpace (RightCosetSpace K) := by
    let u := uniformSpaceOfDiagUniformity (rightCosetLeftUniformity K)
      (isDiagUniformity_rightCosetLeftUniformity K)
    have htop : u.toTopologicalSpace = (inferInstance : TopologicalSpace (RightCosetSpace K)) :=
      (uniformSpaceOfDiagUniformity_toTopologicalSpace _).trans
        (inducedTopOfDiagUniformity_rightCosetLeftUniformity_eq K)
    convert @UniformSpace.to_regularSpace (RightCosetSpace K) u
    exact htop.symm
  have h_fc_one : (𝓝 (rightCosetMk K 1)).IsCountablyGenerated := by
    let B : ℕ → Set (RightCosetSpace K) := fun n ↦ rightCosetMk K '' V n
    have hbasis : (𝓝 (rightCosetMk K 1)).HasBasis (fun _ : ℕ ↦ True) B := by
      refine ⟨fun O ↦ ⟨fun hO ↦ ?_, ?_⟩⟩
      · obtain ⟨O₀, hO₀O, hO₀_open, h1O₀⟩ := mem_nhds_iff.mp hO
        obtain ⟨C, hC_nhds, hC_cl, hCO₀⟩ :=
          @exists_mem_nhds_isClosed_subset _ _ h_reg _ _ (hO₀_open.mem_nhds h1O₀)
        let O₁ := interior C
        have hO₁_open : IsOpen O₁ := isOpen_interior
        have h1O₁ : rightCosetMk K 1 ∈ O₁ := mem_interior_iff_mem_nhds.mpr hC_nhds
        have hclO₁ : closure O₁ ⊆ O :=
          (closure_mono interior_subset).trans (hC_cl.closure_eq.subset.trans (hCO₀.trans hO₀O))
        by_contra hnot
        push Not at hnot
        have hnot_cl : ∀ n, ¬ (B n ⊆ closure O₁) := fun n hsub ↦ hnot n trivial (hsub.trans hclO₁)
        let W : ℕ → Set G := fun n ↦ ((K : Set G) * V n) \ (rightCosetMk K ⁻¹' closure O₁)
        let D : ℕ → Set G := fun n ↦ W n ∩ V n
        obtain ⟨y₀, hy₀⟩ := hU.2 D fun n ↦ by
          have hWo : IsOpen (W n) :=
            (hV_symm n).1.mul_left.sdiff (isClosed_closure.preimage (continuous_rightCosetMk K))
          obtain ⟨z, hzB, hz_ncl⟩ := Set.not_subset.mp (hnot_cl n)
          obtain ⟨v₀, hv₀V, rfl⟩ := hzB
          have hv₀W : v₀ ∈ W n := ⟨⟨1, K.one_mem, v₀, hv₀V, one_mul v₀⟩, hz_ncl⟩
          obtain ⟨k, hk, v, hvV, hv₀_eq⟩ := hv₀W.1
          have hvW : v ∈ W n := by
            refine ⟨⟨1, K.one_mem, v, hvV, one_mul v⟩, fun hcl ↦ hv₀W.2 ?_⟩
            have hmk_eq : rightCosetMk K v₀ = rightCosetMk K v :=
              rightCosetMk_eq_iff.mpr ⟨k⁻¹, K.inv_mem hk, v₀, rfl, by simp [← hv₀_eq]⟩
            simpa [Set.mem_preimage, hmk_eq] using hcl
          exact ⟨hWo.inter (hV_symm n).1, ⟨v, hvW, hvV⟩, Set.inter_subset_right.trans (hVU n)⟩
        have hy₀K : y₀ ∈ K := hacc_mem_K (fun _ ↦ Set.inter_subset_right) hy₀
        have hy₀_eq : rightCosetMk K y₀ = rightCosetMk K 1 :=
          rightCosetMk_eq_iff.mpr ⟨y₀⁻¹, K.inv_mem hy₀K, y₀, rfl, inv_mul_cancel y₀⟩
        have hy₀_nhds : rightCosetMk K ⁻¹' O₁ ∈ 𝓝 y₀ :=
          (hO₁_open.preimage (continuous_rightCosetMk K)).mem_nhds (by simpa [hy₀_eq] using h1O₁)
        obtain ⟨n, z, hzO₁, hzD⟩ := (hy₀ _ hy₀_nhds).exists
        exact hzD.1.2 (subset_closure hzO₁)
      · rintro ⟨n, -, hnO⟩
        exact mem_of_superset
          ((isOpenMap_rightCosetMk K _ (hV_symm n).1).mem_nhds ⟨1, (hV_symm n).2.1, rfl⟩) hnO
    exact hbasis.isCountablyGenerated
  have h_fc : FirstCountableTopology (RightCosetSpace K) := ⟨fun z ↦ by
    obtain ⟨g, rfl⟩ := rightCosetMk_surjective K z
    let e := rightCosetMulRightHomeomorph K g
    have he : e (rightCosetMk K 1) = rightCosetMk K g := by simp [e]
    rw [← he, ← e.map_nhds_eq]
    let hbasis := (Filter.isCountablyGenerated_iff_exists_antitone_basis.mp h_fc_one).choose_spec
    exact Filter.HasCountableBasis.isCountablyGenerated
      ⟨hbasis.toHasBasis.map e, Set.to_countable _⟩⟩
  exact ⟨K, V, hK_closed, hK_neut, h_fc, hV_symm, hV_anti, hVU, hVA, hV_mul, hK_eq, hK_cl_eq⟩

end PseudocompactSubgroupConstruction

/-! ### 3. Theorem 4.13 and Corollary 4.15 -/

section Theorem413AndCorollary415

private def quotientBotHomeomorph (G : Type*) [Group G] [TopologicalSpace G] :
    G ⧸ (⊥ : Subgroup G) ≃ₜ G where
  toFun := Quotient.lift id fun x y h ↦ by
    change QuotientGroup.leftRel ⊥ x y at h
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_bot, inv_mul_eq_one] at h
    exact h
  invFun := QuotientGroup.mk
  left_inv := Quotient.ind' fun _ ↦ rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.quotient_lift _
  continuous_invFun := QuotientGroup.continuous_mk

private lemma isOpenRelPseudocompactPreimageOfMetrizable_quotientGroup_aux
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : ∃ x : G, IsPseudocompactnessPoint x) (H : Subgroup G)
    (hX_pm_of : ∀ {K : Subgroup G}, IsClosed (K : Set G) → IsNeutralSubgroup K →
      FirstCountableTopology (RightCosetSpace K) →
      TopologicalSpace.PseudoMetrizableSpace (DoubleCosetSpace K H)) :
    IsOpenRelPseudocompactPreimageOfMetrizable (G ⧸ H) := by
  obtain ⟨x₁, hx₁⟩ := hG
  have h1_pp : IsPseudocompactnessPoint (1 : G) := by
    have hmul := (Homeomorph.isPseudocompactnessPoint_iff (Homeomorph.mulLeft x₁⁻¹)).mpr hx₁
    simpa using hmul
  obtain ⟨U, hU⟩ := h1_pp
  obtain ⟨K, V, hK_cl, hK_neut, hK_fc, hV_symm, hV_anti, hVU, -, hV_mul, hK_eq, hK_cl_eq⟩ :=
    exists_closed_neutral_subgroup_of_pp hU (fun _ ↦ isOpen_univ) (fun _ ↦ trivial)
  let _ : FirstCountableTopology (RightCosetSpace K) := hK_fc
  let X : Type u := DoubleCosetSpace K H
  have hX_pm : TopologicalSpace.PseudoMetrizableSpace X := hX_pm_of hK_cl hK_neut hK_fc
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  let M : Type u := SeparationQuotient X
  let qK : G ⧸ H → X := quotientToDoubleCoset K H
  let π₁ : G → G ⧸ H := QuotientGroup.mk
  let p : G → X := doubleCosetMk K H
  let f : G ⧸ H → M := SeparationQuotient.mk ∘ qK
  refine ⟨M, inferInstance, inferInstance, f,
    SeparationQuotient.surjective_mk.comp (quotientToDoubleCoset_surjective K H),
    SeparationQuotient.continuous_mk.comp (continuous_quotientToDoubleCoset K H),
    (isOpenMap_separationQuotientMk X).comp (isOpenMap_quotientToDoubleCoset K H), ?_⟩
  intro F hF
  have hF₁ : IsRelPseudocompact (SeparationQuotient.mk ⁻¹' F) :=
    isRelPseudocompact_preimage_separationQuotientMk hF
  change IsRelPseudocompact (qK ⁻¹' (SeparationQuotient.mk ⁻¹' F))
  let F₁ : Set X := SeparationQuotient.mk ⁻¹' F
  rw [isRelPseudocompact_iff_seq]
  intro O hO
  obtain ⟨z₀, hz₀F₁, hz₀_acc⟩ := isRelPseudocompact_iff_seq.mp hF₁ (fun n ↦ qK '' O n) fun n ↦ by
    obtain ⟨y, hyO, hyF₁⟩ := (hO n).2
    exact ⟨isOpenMap_quotientToDoubleCoset K H _ (hO n).1, ⟨qK y, ⟨y, hyO, rfl⟩, hyF₁⟩⟩
  obtain ⟨x₀, rfl⟩ := doubleCosetMk_surjective K H z₀
  let B : ℕ → Set G := fun n ↦ (K : Set G) * V (n + 1) * {x₀}
  have hB_open : ∀ n, IsOpen (B n) := fun n ↦ (hV_symm (n + 1)).1.mul_left.mul_right
  have hB_sub_U : ∀ n, B n ⊆ U n * {x₀} := fun n ↦ by
    refine Set.mul_subset_mul_right ((Set.mul_subset_mul_right ?_).trans
      ((hV_mul n).trans (hVU n)))
    rw [hK_eq]
    exact Set.iInter_subset V (n + 1)
  have hB_sub_V : ∀ n, B n ⊆ V n * {x₀} := fun n ↦ by
    refine Set.mul_subset_mul_right ((Set.mul_subset_mul_right ?_).trans (hV_mul n))
    rw [hK_eq]
    exact Set.iInter_subset V (n + 1)
  have hq_pre_B : ∀ n, qK ⁻¹' (qK '' (π₁ '' B n)) = π₁ '' B n := fun n ↦ by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    intro y hy
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have hpg : p g ∈ p '' B n := by
      simpa [qK, π₁, p, ← Set.image_comp, quotientToDoubleCoset_comp_mk] using hy
    have hmem_double : g ∈ (K : Set G) * B n * (H : Set G) :=
      (preimage_doubleCosetMk_image K H (B n)) ▸ hpg
    obtain ⟨_, ⟨k₂, hk₂, b, hb, rfl⟩, h, hh, hg_eq⟩ := hmem_double
    obtain ⟨_, ⟨k₃, hk₃, v', hv', rfl⟩, u', hu', hb_eq⟩ := hb
    rw [Set.mem_singleton_iff.mp hu'] at hb_eq
    refine ⟨(k₂ * k₃) * v' * x₀,
      ⟨(k₂ * k₃) * v', ⟨k₂ * k₃, K.mul_mem hk₂ hk₃, v', hv', rfl⟩, x₀, rfl, rfl⟩, ?_⟩
    rw [← hg_eq, ← hb_eq]
    exact Quotient.sound' (by
      rw [QuotientGroup.leftRel_apply]
      simpa [mul_assoc] using H.inv_mem hh)
  have hfreq : ∀ n, ∃ᶠ m in Filter.atTop, (π₁ '' B n ∩ O m).Nonempty := fun n ↦ by
    have hnhds : qK '' (π₁ '' B n) ∈ 𝓝 (p x₀) := by
      refine (isOpenMap_quotientToDoubleCoset K H _
        (QuotientGroup.isOpenMap_coe _ (hB_open n))).mem_nhds ?_
      refine ⟨π₁ x₀, ⟨x₀, ⟨1 * 1, ⟨1, K.one_mem, 1, (hV_symm (n + 1)).2.1, rfl⟩,
        x₀, rfl, by simp⟩, rfl⟩, rfl⟩
    refine (hz₀_acc _ hnhds).mono fun m ⟨_, ⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂O, hq_eq⟩⟩ ↦ ?_
    have hy₂B : y₂ ∈ π₁ '' B n := by
      rw [← hq_pre_B n, Set.mem_preimage, hq_eq]
      exact ⟨y₁, hy₁, rfl⟩
    exact ⟨y₂, hy₂B, hy₂O⟩
  let φ : ℕ → ℕ := Nat.rec (hfreq 0).exists.choose fun n prev ↦
    ((hfreq (n + 1)).and_eventually (Filter.eventually_gt_atTop prev)).exists.choose
  have hφ_hit : ∀ n, (π₁ '' B n ∩ O (φ n)).Nonempty
    | 0 => (hfreq 0).exists.choose_spec
    | n + 1 =>
      (((hfreq (n + 1)).and_eventually (Filter.eventually_gt_atTop (φ n))).exists.choose_spec).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    (((hfreq (n + 1)).and_eventually (Filter.eventually_gt_atTop (φ n))).exists.choose_spec).2
  let W : ℕ → Set G := fun n ↦ B n ∩ π₁ ⁻¹' O (φ n)
  obtain ⟨y₀', hy₀'⟩ := hU.2 (fun n ↦ W n * {x₀⁻¹}) fun n ↦ by
    obtain ⟨_, ⟨g, hgB, rfl⟩, hgO⟩ := hφ_hit n
    exact ⟨((hB_open n).inter ((hO (φ n)).1.preimage QuotientGroup.continuous_mk)).mul_right,
      ⟨g * x₀⁻¹, ⟨g, ⟨hgB, hgO⟩, x₀⁻¹, rfl, rfl⟩⟩,
      fun _ ⟨w, hw, u, hu, h_eq⟩ ↦ by
        rw [Set.mem_singleton_iff.mp hu] at h_eq
        obtain ⟨u', hu', v, hv, hw_eq⟩ := hB_sub_U n hw.1
        rw [Set.mem_singleton_iff.mp hv] at hw_eq
        simpa [← h_eq, ← hw_eq] using hu'⟩
  let y₀ := y₀' * x₀
  have hy₀_acc : IsSetSeqAccPt y₀ W := fun N hN ↦ by
    let eR := Homeomorph.mulRight x₀
    have hN' : eR ⁻¹' N ∈ 𝓝 y₀' := eR.continuous.continuousAt.preimage_mem_nhds hN
    refine (hy₀' (eR ⁻¹' N) hN').mono fun n ⟨z, hzN, w, hwW, u, hu, hz_eq⟩ ↦ ?_
    rw [Set.mem_singleton_iff.mp hu] at hz_eq
    have hwN : w ∈ N := by
      have : eR z ∈ N := hzN
      simpa [eR, ← hz_eq] using this
    exact ⟨w, hwN, hwW⟩
  have hy₀_mem_Kx₀ : y₀ ∈ (K : Set G) * {x₀} := by
    have hK_prod : (K : Set G) * {x₀} = ⋂ n, closure (V n) * {x₀} := by
      ext g
      simp only [hK_cl_eq, Set.mem_mul, Set.mem_singleton_iff, Set.mem_iInter]
      exact ⟨fun ⟨k, hk, _, rfl, hg⟩ n ↦ ⟨k, hk n, x₀, rfl, hg⟩,
        fun h ↦ ⟨g * x₀⁻¹, fun n ↦ by
          obtain ⟨k, hk, _, rfl, hkx⟩ := h n
          simpa [← hkx] using hk, x₀, rfl, inv_mul_cancel_right g x₀⟩⟩
    rw [hK_prod, Set.mem_iInter]
    intro m
    let eR := Homeomorph.mulRight x₀
    have hcl_eq : closure (V m) * {x₀} = closure (V m * {x₀}) := by
      have himg : ∀ S : Set G, S * {x₀} = eR '' S := fun S ↦ by
        ext g
        simp only [eR, Homeomorph.coe_mulRight, Set.mem_mul, Set.mem_singleton_iff, Set.mem_image]
        exact ⟨fun ⟨s, hs, _, rfl, hg⟩ ↦ ⟨s, hs, hg⟩, fun ⟨s, hs, hg⟩ ↦ ⟨s, hs, x₀, rfl, hg⟩⟩
      rw [himg, himg, eR.image_closure]
    rw [hcl_eq, mem_closure_iff_nhds]
    intro N hN
    obtain ⟨n, ⟨z, hzN, hzW⟩, hn_ge⟩ :=
      ((hy₀_acc N hN).and_eventually (Filter.eventually_ge_atTop m)).exists
    obtain ⟨v, hvV, u, hu, hz_eq⟩ := hB_sub_V n hzW.1
    rw [Set.mem_singleton_iff.mp hu] at hz_eq
    exact ⟨z, hzN, v, hV_anti hn_ge hvV, x₀, rfl, hz_eq⟩
  obtain ⟨k₀, hk₀, _, hu₀, hy₀_eq⟩ := hy₀_mem_Kx₀
  rw [Set.mem_singleton_iff.mp hu₀] at hy₀_eq
  refine ⟨π₁ y₀, ?_, fun N hN ↦ ?_⟩
  · change qK (π₁ y₀) ∈ F₁
    have hq_eq : qK (π₁ y₀) = p x₀ := by
      dsimp only [qK, π₁, p]
      rw [quotientToDoubleCoset_mk, ← hy₀_eq]
      exact doubleCosetMk_eq_iff.mpr
        ⟨x₀, ⟨k₀⁻¹, K.inv_mem hk₀, k₀ * x₀, rfl, inv_mul_cancel_left k₀ x₀⟩,
          1, H.one_mem, mul_one x₀⟩
    rwa [hq_eq]
  · have hpreN : π₁ ⁻¹' N ∈ 𝓝 y₀ := QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hN
    have hfreq_φ : ∃ᶠ n in Filter.atTop, (N ∩ O (φ n)).Nonempty :=
      (hy₀_acc _ hpreN).mono fun n ⟨z, hzN, hzW⟩ ↦ ⟨π₁ z, hzN, hzW.2⟩
    rw [Filter.frequently_atTop] at hfreq_φ ⊢
    intro M₀
    obtain ⟨n, hn, hhit⟩ := hfreq_φ M₀
    exact ⟨φ n, le_trans hn (hφ_mono.id_le n), hhit⟩

/-- **Theorem 4.13**: If a topological group $G$ possesses a pseudocompactness
point and $H$ is a closed subgroup of $G$, then $G / H$ is a surjective continuous open
preimage of a metrizable space $M$ such that the preimage of every $r$-pseudocompact subset of
$M$ is $r$-pseudocompact in $G / H$. -/
theorem isOpenRelPseudocompactPreimageOfMetrizable_quotientGroup_of_exists_isPseudocompactnessPoint
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : ∃ x : G, IsPseudocompactnessPoint x) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsOpenRelPseudocompactPreimageOfMetrizable (G ⧸ H) :=
  isOpenRelPseudocompactPreimageOfMetrizable_quotientGroup_aux hG H fun _ hK_neut hK_fc ↦ by
    let _ : FirstCountableTopology (RightCosetSpace _) := hK_fc
    exact pseudoMetrizableSpace_doubleCosetSpace_of_neutral hH hK_neut

/-- **Corollary 4.15** (`[LX, Theorem 2.9]`): A topological group $G$ is pointwise pseudocompact
if and only if $G$ is a surjective continuous open preimage of a metrizable space $M$ such that
the preimage of every $r$-pseudocompact subset of $M$ is $r$-pseudocompact in $G$. -/
theorem isPointwisePseudocompactSpace_iff_isOpenRelPseudocompactPreimageOfMetrizable
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsPointwisePseudocompactSpace G ↔ IsOpenRelPseudocompactPreimageOfMetrizable G := by
  refine ⟨fun hG ↦ ?_, IsOpenRelPseudocompactPreimageOfMetrizable.isPointwisePseudocompactSpace⟩
  refine (Homeomorph.isOpenRelPseudocompactPreimageOfMetrizable_iff
    (quotientBotHomeomorph G)).mp ?_
  refine isOpenRelPseudocompactPreimageOfMetrizable_quotientGroup_aux ⟨1, hG 1⟩ ⊥
    fun hK_cl hK_neut hK_fc ↦ ?_
  let _ : FirstCountableTopology (RightCosetSpace _) := hK_fc
  let _ : TopologicalSpace.MetrizableSpace (RightCosetSpace _) :=
    metrizableSpace_rightCosetSpace_of_isNeutralSubgroup hK_cl hK_neut
  exact (doubleCosetBotRightHomeomorph _).isEmbedding.isInducing.pseudoMetrizableSpace

end Theorem413AndCorollary415

/-! ### 4. Section 5 $G_\delta$-point metrization equivalences -/

section Section5GDeltaMetrization

private def leftMulQuotientHomeomorph {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (a : G) : G ⧸ H ≃ₜ G ⧸ H where
  toFun := Quotient.map' (a * ·) fun x y h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mul_assoc] using h
  invFun := Quotient.map' (a⁻¹ * ·) fun x y h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mul_assoc] using h
  left_inv := Quotient.ind' fun x ↦ congr_arg QuotientGroup.mk (inv_mul_cancel_left a x)
  right_inv := Quotient.ind' fun x ↦ congr_arg QuotientGroup.mk (mul_inv_cancel_left a x)
  continuous_toFun := (continuous_const_mul a).quotient_map' _
  continuous_invFun := (continuous_const_mul a⁻¹).quotient_map' _

/-- **Corollary 5.3**: Let $H$ be a closed neutral subgroup of a pointwise pseudocompact
topological group $G$. Then $G / H$ is metrizable if and only if $G / H$ has a $G_\delta$-point.
-/
theorem metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_isPointwisePseudocompactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsPointwisePseudocompactSpace G) {H : Subgroup G}
    (hHcl : IsClosed (H : Set G)) (hHneut : IsNeutralSubgroup H) :
    TopologicalSpace.MetrizableSpace (G ⧸ H) ↔ HasGDeltaPoint (G ⧸ H) := by
  refine ⟨fun hM ↦ @MetrizableSpace.hasGDeltaPoint _ _ inferInstance hM, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q₀
  let e := leftMulQuotientHomeomorph H g₀⁻¹
  have h1_gdelta : IsGδ ({QuotientGroup.mk (1 : G)} : Set (G ⧸ H)) := by
    have hpre : e.symm ⁻¹' {QuotientGroup.mk g₀} = {QuotientGroup.mk (1 : G)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [e.symm_apply_eq]
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      have he_g₀ : e (QuotientGroup.mk g₀) = QuotientGroup.mk (1 : G) :=
        congr_arg QuotientGroup.mk (inv_mul_cancel g₀)
      rw [he_g₀]
    exact hpre ▸ hq₀.preimage e.symm.continuous
  obtain ⟨O, hO_open, hO_eq⟩ := isGδ_iff_eq_iInter_nat.mp h1_gdelta
  have h1_mem_O : ∀ n, (1 : G) ∈ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' O n := fun n ↦ by
    have hmem : QuotientGroup.mk (1 : G) ∈ ⋂ m, O m := hO_eq ▸ rfl
    exact Set.mem_iInter.mp hmem n
  obtain ⟨U, hU⟩ := hG (1 : G)
  obtain ⟨K, V, -, -, hK_fc, -, -, -, hVA, -, hK_eq, -⟩ :=
    exists_closed_neutral_subgroup_of_pp hU
      (fun n ↦ (hO_open n).preimage QuotientGroup.continuous_mk) h1_mem_O
  have hKH : K ≤ H := fun k hk ↦ by
    have hk_O : QuotientGroup.mk k ∈ ⋂ n, O n :=
      Set.mem_iInter.mpr fun n ↦ hVA n (Set.mem_iInter.mp (hK_eq ▸ hk) n)
    rw [← hO_eq, Set.mem_singleton_iff, QuotientGroup.eq] at hk_O
    simpa using H.inv_mem hk_O
  have _ : FirstCountableTopology (RightCosetSpace K) := hK_fc
  have _ : FirstCountableTopology (G ⧸ K) :=
    (rightCosetHomeomorphQuotientGroup K).symm.isEmbedding.isInducing.firstCountableTopology
  exact metrizableSpace_quotientGroup_of_isNeutralSubgroup hHcl hHneut hKH

private lemma isPointwisePseudocompactSpace_of_exists_isQPoint
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : ∃ x : G, IsQPoint x) : IsPointwisePseudocompactSpace G := by
  obtain ⟨x, hx⟩ := hG
  have hqspace : IsQSpace G := fun y ↦ by
    have h := (Homeomorph.isQPoint_iff (Homeomorph.mulLeft (y * x⁻¹))).mpr hx
    simpa using h
  exact hqspace.isPointwisePseudocompactSpace

/-- **Corollary 5.4**: Let $H$ be a closed neutral subgroup of a topological group
$G$ with a $q$-point. Then $G / H$ is metrizable if and only if $G / H$ has a $G_\delta$-point. -/
theorem metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_exists_isQPoint
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : ∃ x : G, IsQPoint x) {H : Subgroup G}
    (hHcl : IsClosed (H : Set G)) (hHneut : IsNeutralSubgroup H) :
    TopologicalSpace.MetrizableSpace (G ⧸ H) ↔ HasGDeltaPoint (G ⧸ H) :=
  metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_isPointwisePseudocompactSpace
    (isPointwisePseudocompactSpace_of_exists_isQPoint hG) hHcl hHneut

/-- **Corollary 5.5**: Let $H$ be a closed neutral subgroup of a feathered topological group $G$.
Then $G / H$ is metrizable if and only if $G / H$ has a $G_\delta$-point. -/
theorem metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_isFeatheredGroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFeatheredGroup G) {H : Subgroup G}
    (hHcl : IsClosed (H : Set G)) (hHneut : IsNeutralSubgroup H) :
    TopologicalSpace.MetrizableSpace (G ⧸ H) ↔ HasGDeltaPoint (G ⧸ H) :=
  metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_exists_isQPoint
    ⟨1, hG.isQSpace 1⟩ hHcl hHneut

end Section5GDeltaMetrization

/-! ### 5. Non-vacuity check on `Multiplicative ℝ` modulo `ℤ` -/

section NonVacuityExample

/-- Non-vacuity check instantiating Theorem 4.13 and Corollaries 4.15, 5.3, 5.4, and 5.5 on the
topological group `Multiplicative ℝ` with closed subgroup
`Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))`. -/
theorem multiplicativeReal_zpowers_one_quotient_metrizable_and_hasGDeltaPoint :
    let H : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
    IsClosed (H : Set (Multiplicative ℝ)) ∧
      IsNeutralSubgroup H ∧
      IsFeatheredGroup (Multiplicative ℝ) ∧
      IsOpenRelPseudocompactPreimageOfMetrizable (Multiplicative ℝ) ∧
      IsOpenRelPseudocompactPreimageOfMetrizable ((Multiplicative ℝ) ⧸ H) ∧
      HasGDeltaPoint ((Multiplicative ℝ) ⧸ H) ∧
      TopologicalSpace.MetrizableSpace ((Multiplicative ℝ) ⧸ H) := by
  let H : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  have hHcl : IsClosed (H : Set (Multiplicative ℝ)) := by
    have hrange : (H : Set (Multiplicative ℝ)) =
        Multiplicative.toAdd ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
      ext x
      rw [Subgroup.coe_zpowers]
      simp only [Set.mem_range, Set.mem_preimage]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨n, by simp⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, Multiplicative.toAdd.injective (by simpa using hn)⟩
    have hcont : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := by fun_prop
    rw [hrange]
    exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage hcont
  have hHneut : IsNeutralSubgroup H := fun U hUo hU1 ↦ ⟨U, hUo, hU1, by
    rintro _ ⟨h, hh, u, hu, rfl⟩
    exact ⟨u, hu, h, hh, mul_comm u h⟩⟩
  have hfeathered : IsFeatheredGroup (Multiplicative ℝ) := by
    obtain ⟨U, hU_mem, hU_basis⟩ :=
      (nhds_basis_opens (1 : Multiplicative ℝ)).exists_antitone_subbasis
    refine ⟨{(1 : Multiplicative ℝ)}, Set.singleton_nonempty _, isCompact_singleton, U,
      fun n ↦ ⟨(hU_mem n).2, Set.singleton_subset_iff.mpr (hU_mem n).1⟩, fun O hO h1O ↦ ?_⟩
    obtain ⟨n, -, hnO⟩ :=
      hU_basis.toHasBasis.mem_iff.mp (hO.mem_nhds (Set.singleton_subset_iff.mp h1O))
    exact ⟨n, hnO⟩
  have hpp : IsPointwisePseudocompactSpace (Multiplicative ℝ) :=
    (hfeathered.isQSpace).isPointwisePseudocompactSpace
  have hmet : TopologicalSpace.MetrizableSpace ((Multiplicative ℝ) ⧸ H) :=
    metrizableSpace_quotientGroup_of_firstCountable hHcl
  have hgdelta : HasGDeltaPoint ((Multiplicative ℝ) ⧸ H) :=
    (metrizableSpace_quotientGroup_iff_hasGDeltaPoint_of_isFeatheredGroup
      hfeathered hHcl hHneut).mp hmet
  exact ⟨hHcl, hHneut, hfeathered,
    (isPointwisePseudocompactSpace_iff_isOpenRelPseudocompactPreimageOfMetrizable
      (Multiplicative ℝ)).mp hpp,
    isOpenRelPseudocompactPreimageOfMetrizable_quotientGroup_of_exists_isPseudocompactnessPoint
      ⟨1, hpp 1⟩ hHcl,
    hgdelta, hmet⟩

end NonVacuityExample

end Papers.arxiv_2311_08814
