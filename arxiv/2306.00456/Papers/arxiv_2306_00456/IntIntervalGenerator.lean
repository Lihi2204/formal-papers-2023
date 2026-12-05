module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Caterina Consani,
   "Riemann-Roch for the ring $\mathbb Z$", arXiv:2306.00456, https://arxiv.org/abs/2306.00456,
   DOI: https://doi.org/10.5802/crmath.543. Original paper copyright (c) 2023 Alain Connes and
   Caterina Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2306_00456.TolerantSModule

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathbb{S}$-Generators and $\mathbb{S}$-Dimension of $(H\mathbb{Z})_{[-a, a]}$

Formalizes Section 3 (`\label{sgenerator}`, `\eqref{basicinequ}`) of
Connes and Consani, *Riemann--Roch for the ring $\mathbb{Z}$* (`arXiv:2306.00456`,
lines 253--293):

- **Lemma 3.1**: $\dim_{\mathbb{S}}((H\mathbb{Z})_{[-a, a]})$ is the
  minimal cardinality of a subset $G \subseteq [-a, a] \cap \mathbb{Z}$ such that every
  $j \in [-a, a] \cap \mathbb{Z}$ is a subset sum $\sum_{i \in Z} i$ ($Z \subseteq G$) whose
  intermediate subsums $\sum_{i \in Z'} i$ ($Z' \subseteq Z$) all remain in $[-a, a]$.
- **Inequality `\eqref{basicinequ}`**: $2a + 1 \le 2^{\#G}$ (whence $\#G \ge \log_2(2a + 1) >
  \log_2(2a)$), so $2^{n-1} \le a < 2^n$ ($n \ge 1$) forces
  $\dim_{\mathbb{S}}((H\mathbb{Z})_{[-a, a]}) \ge n + 1$.
- **Lemma 3.2**: for $2^{n-1} \le a < 2^n$ with $n > 4$, there exist
  $n$ distinct positive integers in $(0, a)$ summing to $a$ whose subset sums cover $[0, a]$; for
  all $n \ge 1$ and $2^{n-1} \le a < 2^n$ (including all small cases $1 \le a \le 15$),
  $\dim_{\mathbb{S}}((H\mathbb{Z})_{[-a, a]}) = n + 1$.

## Main declarations
- `Papers.arxiv_2306_00456.intIccSubSModule`, `Papers.arxiv_2306_00456.intIccSModule`,
  `Papers.arxiv_2306_00456.intIccSpace`, `Papers.arxiv_2306_00456.IsIntIccGeneratingFinset`,
  `Papers.arxiv_2306_00456.isSGeneratingSet_intIccSpace_iff`,
  `Papers.arxiv_2306_00456.sDim_intIccSpace_eq_coe_iff`,
  `Papers.arxiv_2306_00456.sDim_intIccSpace_eq_sInf`,
  `Papers.arxiv_2306_00456.sDim_intIccSpace_zero`.
- `Papers.arxiv_2306_00456.two_mul_add_one_le_two_pow_of_isIntIccGeneratingFinset`,
  `Papers.arxiv_2306_00456.real_logb_two_mul_lt_card`,
  `Papers.arxiv_2306_00456.succ_le_card_of_two_pow_le`,
  `Papers.arxiv_2306_00456.succ_le_sDim_intIccSpace`.
- `Papers.arxiv_2306_00456.exists_pos_finset_subset_sums_Icc`,
  `Papers.arxiv_2306_00456.sDim_intIccSpace_eq_succ`.

## Source correspondence
From `RRZ.tex` Section 3 (lines 253--293):
- Lemma 3.1 (`\label{sgenerator}`, lines 255--259).
- Inequality `\eqref{basicinequ}` and small-$m$ examples ($m = 1, 2, 3, 4$, lines 260--267).
- Lemma 3.2 (`\label{sequencebleft}`, lines 270--293).
-/

@[expose] public section

namespace Papers.arxiv_2306_00456

open CategoryTheory

/-! ### Section 1: Subset-Sum $\mathbb{S}$-Modules on $[-a, a] \cap \mathbb{Z}$ (Lemma 3.1) -/

section IntSymmetricInterval

/-- The sub-$\mathbb{S}$-module $(H\mathbb{Z})_{[-a, a]} \subseteq H\mathbb{Z}$ for $a \ge 0$. -/
abbrev intIccSubSModule (a : ℤ) (ha : 0 ≤ a) : SubSModule (emSModule ℤ) :=
  subsetSumSubSModule ℤ (Set.Icc (-a) a) (Set.mem_Icc.mpr ⟨neg_nonpos.mpr ha, ha⟩)

lemma intIccSubSModule_def (a : ℤ) (ha : 0 ≤ a) :
    intIccSubSModule a ha =
      subsetSumSubSModule ℤ (Set.Icc (-a) a) (Set.mem_Icc.mpr ⟨neg_nonpos.mpr ha, ha⟩) :=
  rfl

/-- The $\mathbb{S}$-module $(H\mathbb{Z})_{[-a, a]}$ for $a \ge 0$. -/
abbrev intIccSModule (a : ℤ) (ha : 0 ≤ a) : SModule.{0} :=
  subsetSumSModule ℤ (Set.Icc (-a) a) (Set.mem_Icc.mpr ⟨neg_nonpos.mpr ha, ha⟩)

lemma intIccSModule_def (a : ℤ) (ha : 0 ≤ a) :
    intIccSModule a ha =
      subsetSumSModule ℤ (Set.Icc (-a) a) (Set.mem_Icc.mpr ⟨neg_nonpos.mpr ha, ha⟩) := rfl

/-- The diagonally tolerant $\mathbb{S}$-module $\Delta((H\mathbb{Z})_{[-a, a]})$ for $a \ge 0$. -/
abbrev intIccSpace (a : ℤ) (ha : 0 ≤ a) : GammaTolerance.{0} :=
  diagGammaTolerance.obj (intIccSModule a ha)

lemma intIccSpace_def (a : ℤ) (ha : 0 ≤ a) :
    intIccSpace a ha = diagGammaTolerance.obj (intIccSModule a ha) := rfl

/-- Direct integer characterization of an $\mathbb{S}$-generating set $G \subseteq [-a, a]$
(Lemma 3.1): every $j \in [-a, a]$ is a subset sum $\sum_{i \in Z} i$
($Z \subseteq G$) whose sub-subset sums all lie in $[-a, a]$. -/
def IsIntIccGeneratingFinset (a : ℤ) (G : Finset ℤ) : Prop :=
  (∀ x ∈ G, x ∈ Set.Icc (-a) a) ∧
    ∀ j ∈ Set.Icc (-a) a, ∃ Z : Finset ℤ, Z ⊆ G ∧ ∑ i ∈ Z, i = j ∧
      ∀ Z' ⊆ Z, ∑ i ∈ Z', i ∈ Set.Icc (-a) a

lemma isIntIccGeneratingFinset_def (a : ℤ) (G : Finset ℤ) :
    IsIntIccGeneratingFinset a G ↔
      (∀ x ∈ G, x ∈ Set.Icc (-a) a) ∧
        ∀ j ∈ Set.Icc (-a) a, ∃ Z : Finset ℤ, Z ⊆ G ∧ ∑ i ∈ Z, i = j ∧
          ∀ Z' ⊆ Z, ∑ i ∈ Z', i ∈ Set.Icc (-a) a := Iff.rfl

/-- Canonical level-$1$ identification
$(H\mathbb{Z})_{[-a, a]}(1_+) \simeq [-a, a] \cap \mathbb{Z}$. -/
def intIccObjOneEquiv (a : ℤ) (ha : 0 ≤ a) :
    (intIccSModule a ha).obj 1 ≃ Set.Icc (-a) a :=
  subsetSumObjOneEquiv (Set.mem_Icc.mpr ⟨neg_nonpos.mpr ha, ha⟩)

@[simp, grind =] lemma intIccObjOneEquiv_apply (a : ℤ) (ha : 0 ≤ a)
    (x : (intIccSModule a ha).obj 1) :
    ((intIccObjOneEquiv a ha x : Set.Icc (-a) a) : ℤ) = (Subtype.val x : Fin 1 → ℤ) 0 := rfl

private lemma isSGeneratingFamily_intIccSpace_iff (a : ℤ) (ha : 0 ≤ a) {k : ℕ}
    (v : Fin k → (intIccSModule a ha).obj 1) :
    IsSGeneratingFamily (intIccSpace a ha) v ↔
      Function.Injective (fun i : Fin k ↦ ((intIccObjOneEquiv a ha (v i) : Set.Icc (-a) a) : ℤ)) ∧
        ∀ j ∈ Set.Icc (-a) a, ∃ Z : Finset (Fin k),
          (∑ i ∈ Z, ((intIccObjOneEquiv a ha (v i) : Set.Icc (-a) a) : ℤ)) = j ∧
            ∀ Z' ⊆ Z,
              (∑ i ∈ Z', ((intIccObjOneEquiv a ha (v i) : Set.Icc (-a) a) : ℤ)) ∈
                Set.Icc (-a) a := by
  classical
  refine (diag_isSGeneratingFamily_iff _ v).trans ?_
  constructor
  · rintro ⟨hinj, hcov⟩
    refine ⟨fun i j hij ↦ hinj ((intIccObjOneEquiv a ha).injective (Subtype.ext hij)),
      fun j hj ↦ ?_⟩
    let y : (intIccSModule a ha).obj 1 := (intIccObjOneEquiv a ha).symm ⟨j, hj⟩
    obtain ⟨α, hsum⟩ := hcov y
    obtain ⟨hy0, hsub⟩ :=
      (subsetSumSModule_isPartialSum_iff (Set.mem_Icc.mpr ⟨neg_nonpos.mpr ha, ha⟩) _ _).mp hsum
    let Z : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ α i = true)
    have hy_val : (Subtype.val y : Fin 1 → ℤ) 0 = j := by
      rw [← intIccObjOneEquiv_apply]
      dsimp only [y]
      rw [Equiv.apply_symm_apply]
    have hsumZ : (∑ i ∈ Z, ((intIccObjOneEquiv a ha (v i) : Set.Icc (-a) a) : ℤ)) = j := by
      rw [← hy_val, hy0, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : α i = true <;> simp [hi, intIccObjOneEquiv_apply]
    refine ⟨Z, hsumZ, fun Z' hZ' ↦ ?_⟩
    have hsub' := hsub Z'
    have heq : (∑ i ∈ Z',
        (Subtype.val (if α i then v i
          else (intIccSModule a ha).zero 1) : Fin 1 → ℤ) 0) =
        ∑ i ∈ Z', ((intIccObjOneEquiv a ha (v i) : Set.Icc (-a) a) : ℤ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hα : α i = true := (Finset.mem_filter.mp (hZ' hi)).2
      simp [hα]
    exact heq ▸ hsub'
  · rintro ⟨hinj, hcov⟩
    refine ⟨fun i j hij ↦ hinj (congrArg Subtype.val (congrArg (intIccObjOneEquiv a ha) hij)),
      fun y ↦ ?_⟩
    have hy0 : ((intIccObjOneEquiv a ha y : Set.Icc (-a) a) : ℤ) ∈ Set.Icc (-a) a :=
      (intIccObjOneEquiv a ha y).2
    obtain ⟨Z, hsumZ, hsubZ⟩ := hcov ((intIccObjOneEquiv a ha y : Set.Icc (-a) a) : ℤ) hy0
    let α : Fin k → Bool := fun i ↦ decide (i ∈ Z)
    refine ⟨α, (subsetSumSModule_isPartialSum_iff
      (Set.mem_Icc.mpr ⟨neg_nonpos.mpr ha, ha⟩) _ _).mpr ⟨?_, fun Z' ↦ ?_⟩⟩
    · rw [← intIccObjOneEquiv_apply, ← hsumZ, ← Finset.sum_subset (Finset.subset_univ Z)]
      · simp only [intIccObjOneEquiv_apply]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [α, hi]
      · intro i _ hnotZ
        simp [α, hnotZ]
    · have heq : (∑ i ∈ Z',
          (Subtype.val (if α i then v i
            else (intIccSModule a ha).zero 1) : Fin 1 → ℤ) 0) =
          ∑ i ∈ Z' ∩ Z, ((intIccObjOneEquiv a ha (v i) : Set.Icc (-a) a) : ℤ) := by
        rw [← Finset.sum_subset Finset.inter_subset_left]
        · simp only [intIccObjOneEquiv_apply]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hmem : i ∈ Z := (Finset.mem_inter.mp hi).2
          simp [α, hmem]
        · intro i _ hnotZ
          have hα : i ∉ Z := fun hmem ↦ hnotZ (Finset.mem_inter.mpr ⟨‹_›, hmem⟩)
          simp [α, hα]
      exact heq ▸ hsubZ (Z' ∩ Z) Finset.inter_subset_right

private lemma isPartialSum_reindex_intIcc {M : SModule.{0}} {k ℓ : ℕ} (σ : Fin k ≃ Fin ℓ)
    (x : Fin k → M.obj 1) (s : M.obj 1) :
    M.IsPartialSum x s ↔ M.IsPartialSum (fun j ↦ x (σ.symm j)) s := by
  let eOp : SegalGammaOp.mk k ≅ SegalGammaOp.mk ℓ := SegalGammaOp.isoOfNonzeroEquiv σ
  have hfold : eOp.hom ≫ SegalGammaOp.foldMap ℓ = SegalGammaOp.foldMap k := by
    ext i; cases i using Fin.cases <;> rfl
  have hproj : ∀ j : Fin ℓ,
      eOp.hom ≫ SegalGammaOp.coordProj ℓ j = SegalGammaOp.coordProj k (σ.symm j) := by
    intro j; ext i; cases i using Fin.cases with
    | zero => rfl
    | succ r =>
      dsimp only [eOp]
      simp [SegalGammaOp.coordProj_def, Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hx, hs⟩
    refine ⟨M.map eOp.hom z, fun j ↦ ?_, ?_⟩
    · rw [← M.map_comp, hproj j, hx (σ.symm j)]
    · rw [← M.map_comp, hfold, hs]
  · rintro ⟨w, hw, hs⟩
    refine ⟨M.map eOp.inv w, fun i ↦ ?_, ?_⟩
    · have h1 : M.map (SegalGammaOp.coordProj ℓ (σ i)) w = x i := by
        simpa using hw (σ i)
      have hp : eOp.hom ≫ SegalGammaOp.coordProj ℓ (σ i) = SegalGammaOp.coordProj k i := by
        simpa using hproj (σ i)
      rw [← M.map_comp, ← hp, Iso.inv_hom_id_assoc, h1]
    · rw [← M.map_comp, ← hfold, Iso.inv_hom_id_assoc, hs]

/-- **Lemma 3.1**: a finite subset $F \subseteq (H\mathbb{Z})_{[-a, a]}(1_+)$
is an $\mathbb{S}$-generating set of $\Delta((H\mathbb{Z})_{[-a, a]})$ if and only if its underlying
integer subset $G \subseteq [-a, a]$ satisfies `IsIntIccGeneratingFinset a G`. -/
theorem isSGeneratingSet_intIccSpace_iff (a : ℤ) (ha : 0 ≤ a)
    (F : Finset ((intIccSpace a ha).obj 1)) :
    IsSGeneratingSet (intIccSpace a ha) F ↔
      IsIntIccGeneratingFinset a
        (F.image fun x ↦ ((intIccObjOneEquiv a ha x : Set.Icc (-a) a) : ℤ)) := by
  classical
  let proj : (intIccSpace a ha).obj 1 → ℤ := fun x ↦
    ((intIccObjOneEquiv a ha x : Set.Icc (-a) a) : ℤ)
  have hproj_inj : Function.Injective proj := fun x y hxy ↦
    (intIccObjOneEquiv a ha).injective (Subtype.ext hxy)
  let e : F ≃ Fin F.card := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  constructor
  · intro hF
    have hv : IsSGeneratingFamily (intIccSpace a ha) (fun i : Fin F.card ↦ (e.symm i).1) := by
      rw [isSGeneratingFamily_def]
      obtain ⟨hsep, hcov⟩ := hF
      refine ⟨fun i j hij hrel ↦ hsep _ (e.symm i).2 _ (e.symm j).2
        (fun hval ↦ hij (e.symm.injective (Subtype.ext hval))) hrel, fun x ↦ ?_⟩
      obtain ⟨e', α, y, hsum, hrel⟩ := hcov x
      let σ : Fin F.card ≃ Fin F.card := e'.trans e
      have hre := (isPartialSum_reindex_intIcc σ
        (fun i ↦ if α (e' i) then (e' i).1 else (intIccSpace a ha).zero 1) y).mp hsum
      have hfun : (fun j : Fin F.card ↦
          if α (e' (σ.symm j)) then (e' (σ.symm j)).1 else (intIccSpace a ha).zero 1) =
          (fun j : Fin F.card ↦
            if α (e.symm j) then (e.symm j).1 else (intIccSpace a ha).zero 1) :=
        funext fun j ↦ by
          have hidx : e' (σ.symm j) = e.symm j := by
            simp only [σ, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
          simp only [hidx]
      exact ⟨fun i ↦ α (e.symm i), y, hfun ▸ hre, hrel⟩
    obtain ⟨_, hcov⟩ := (isSGeneratingFamily_intIccSpace_iff a ha _).mp hv
    refine ⟨fun x hx ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact (intIccObjOneEquiv a ha y).2
    · obtain ⟨Z, hsumZ, hsubZ⟩ := hcov j hj
      let ZG : Finset ℤ := Z.image (fun i : Fin F.card ↦ proj (e.symm i).1)
      have hinjZ : Function.Injective (fun i : Fin F.card ↦ proj (e.symm i).1) :=
        fun i₁ i₂ h ↦ e.symm.injective (Subtype.ext (hproj_inj h))
      refine ⟨ZG, fun x hx ↦ ?_, ?_, fun Z' hZ' ↦ ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨(e.symm i).1, (e.symm i).2, rfl⟩
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinjZ h)]
        exact hsumZ
      · let Z'₀ : Finset (Fin F.card) := Z.filter (fun i ↦ proj (e.symm i).1 ∈ Z')
        have hZ'eq : Z' = Z'₀.image (fun i ↦ proj (e.symm i).1) := by
          ext x; constructor
          · intro hx
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hZ' hx)
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hx⟩, rfl⟩
          · intro hx
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hi).2
        rw [hZ'eq, Finset.sum_image (fun _ _ _ _ h ↦ hinjZ h)]
        exact hsubZ Z'₀ (Finset.filter_subset _ Z)
  · rintro ⟨_, hG_cov⟩
    have hv : IsSGeneratingFamily (intIccSpace a ha) (fun i : Fin F.card ↦ (e.symm i).1) := by
      refine (isSGeneratingFamily_intIccSpace_iff a ha _).mpr ?_
      refine ⟨fun i₁ i₂ h ↦ e.symm.injective (Subtype.ext (hproj_inj h)), fun j hj ↦ ?_⟩
      obtain ⟨ZG, hZG_sub, hsumZG, hsubZG⟩ := hG_cov j hj
      let Z : Finset (Fin F.card) :=
        Finset.univ.filter (fun i : Fin F.card ↦ proj (e.symm i).1 ∈ ZG)
      have himg : Z.image (fun i : Fin F.card ↦ proj (e.symm i).1) = ZG := by
        ext x; constructor
        · intro hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hi).2
        · intro hx
          obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp (hZG_sub hx)
          refine Finset.mem_image.mpr
            ⟨e ⟨y, hyF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp only [proj, Equiv.symm_apply_apply]; exact hx
          · simp only [proj, Equiv.symm_apply_apply]
      have hinjZ : Function.Injective (fun i : Fin F.card ↦ proj (e.symm i).1) :=
        fun i₁ i₂ h ↦ e.symm.injective (Subtype.ext (hproj_inj h))
      refine ⟨Z, ?_, fun Z' hZ' ↦ ?_⟩
      · rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ hinjZ h)] at hsumZG
        exact hsumZG
      · have hsub' : Z'.image (fun i : Fin F.card ↦ proj (e.symm i).1) ⊆ ZG := by
          rw [← himg]
          exact Finset.image_subset_image hZ'
        have hsum_eq : ∑ i ∈ Z'.image (fun i : Fin F.card ↦ proj (e.symm i).1), i =
            ∑ i ∈ Z', ((intIccObjOneEquiv a ha (e.symm i).1 : Set.Icc (-a) a) : ℤ) :=
          Finset.sum_image (fun _ _ _ _ h ↦ hinjZ h)
        exact hsum_eq ▸ hsubZG _ hsub'
    refine ⟨fun x hx y hy hne hrel ↦ hne hrel, fun x ↦ ?_⟩
    obtain ⟨α₀, y, hsum, hrel⟩ := hv.2 x
    refine ⟨e.symm, fun b : F ↦ α₀ (e b), y, ?_, hrel⟩
    have hfun : (fun i : Fin F.card ↦
        if α₀ (e (e.symm i)) then (e.symm i).1 else (intIccSpace a ha).zero 1) =
        (fun i : Fin F.card ↦ if α₀ i then (e.symm i).1 else (intIccSpace a ha).zero 1) :=
      funext fun i ↦ by simp only [Equiv.apply_symm_apply]
    exact hfun ▸ hsum

/-- Equivalence between having a generating subset $F \subseteq (H\mathbb{Z})_{[-a, a]}(1_+)$ of
cardinality $k$ and having an integer subset $G \subseteq [-a, a]$ of cardinality $k$ satisfying
`IsIntIccGeneratingFinset a G`. -/
theorem hasSGeneratingDim_intIccSpace_iff (a : ℤ) (ha : 0 ≤ a) (k : ℕ) :
    HasSGeneratingDim (intIccSpace a ha) k ↔
      ∃ G : Finset ℤ, G.card = k ∧ IsIntIccGeneratingFinset a G := by
  classical
  rw [hasSGeneratingDim_iff_finset]
  let proj : (intIccSpace a ha).obj 1 → ℤ := fun x ↦
    ((intIccObjOneEquiv a ha x : Set.Icc (-a) a) : ℤ)
  have hproj_inj : Function.Injective proj := fun x y hxy ↦
    (intIccObjOneEquiv a ha).injective (Subtype.ext hxy)
  constructor
  · rintro ⟨F, hcard, hF⟩
    refine ⟨F.image proj, (Finset.card_image_of_injective F hproj_inj).trans hcard,
      (isSGeneratingSet_intIccSpace_iff a ha F).mp hF⟩
  · rintro ⟨G, hcard, hG⟩
    let lift : ∀ x : ℤ, x ∈ Set.Icc (-a) a → (intIccSpace a ha).obj 1 := fun x hx ↦
      (intIccObjOneEquiv a ha).symm ⟨x, hx⟩
    let F : Finset ((intIccSpace a ha).obj 1) :=
      G.attach.image fun x ↦ lift x.1 (hG.1 x.1 x.2)
    have hlift_inj : Function.Injective (fun x : G ↦ lift x.1 (hG.1 x.1 x.2)) :=
      fun x y hxy ↦ Subtype.ext (congrArg (fun u : Set.Icc (-a) a ↦ u.1)
        ((intIccObjOneEquiv a ha).symm.injective hxy))
    have hF_card : F.card = k := by
      rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_attach, hcard]
    have hF_img : F.image proj = G := by
      ext z; constructor
      · intro hz
        obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hyF
        have hcancel : proj (lift x.1 (hG.1 x.1 x.2)) = x.1 := by
          dsimp only [proj, lift]
          rw [Equiv.apply_symm_apply]
        rw [hcancel]
        exact x.2
      · intro hz
        have hcancel : proj (lift z (hG.1 z hz)) = z := by
          dsimp only [proj, lift]
          rw [Equiv.apply_symm_apply]
        refine Finset.mem_image.mpr ⟨lift z (hG.1 z hz),
          Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach G _, rfl⟩, hcancel⟩
    refine ⟨F, hF_card, (isSGeneratingSet_intIccSpace_iff a ha F).mpr ?_⟩
    exact hF_img ▸ hG

/-- Characterization of $\dim_{\mathbb{S}}((H\mathbb{Z})_{[-a, a]}) = k$ as the minimal
cardinality of an integer subset $G \subseteq [-a, a]$ satisfying `IsIntIccGeneratingFinset a G`. -/
theorem sDim_intIccSpace_eq_coe_iff (a : ℤ) (ha : 0 ≤ a) (k : ℕ) :
    sDim (intIccSpace a ha) = k ↔
      (∃ G : Finset ℤ, G.card = k ∧ IsIntIccGeneratingFinset a G) ∧
        ∀ m < k, ¬ ∃ G : Finset ℤ, G.card = m ∧ IsIntIccGeneratingFinset a G := by
  simp only [sDim_eq_coe_iff, hasSGeneratingDim_intIccSpace_iff]

/-- **Lemma 3.1**: $\dim_{\mathbb{S}}((H\mathbb{Z})_{[-a, a]})$ is the
minimal cardinality of a finite subset $G \subseteq [-a, a] \cap \mathbb{Z}$ satisfying
`IsIntIccGeneratingFinset a G`. -/
theorem sDim_intIccSpace_eq_sInf (a : ℤ) (ha : 0 ≤ a) :
    sDim (intIccSpace a ha) =
      sInf {n : ENat | ∃ G : Finset ℤ, n = G.card ∧ IsIntIccGeneratingFinset a G} := by
  rw [sDim_def]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, hasSGeneratingDim_intIccSpace_iff]
  constructor
  · rintro ⟨k, rfl, G, rfl, hG⟩
    exact ⟨G, rfl, hG⟩
  · rintro ⟨G, rfl, hG⟩
    exact ⟨G.card, rfl, G, rfl, hG⟩

end IntSymmetricInterval

/-! ### Section 2: Cardinality Lower Bound `\eqref{basicinequ}` -/

section LowerBound

/-- **Inequality `\eqref{basicinequ}` (first form)**: any $\mathbb{S}$-generating set
$G \subseteq [-a, a]$ ($a \ge 0$) satisfies $2a + 1 \le 2^{\#G}$. -/
theorem two_mul_add_one_le_two_pow_of_isIntIccGeneratingFinset {a : ℤ} (ha : 0 ≤ a)
    {G : Finset ℤ} (hG : IsIntIccGeneratingFinset a G) :
    2 * a.toNat + 1 ≤ 2 ^ G.card := by
  classical
  have hsurj : Set.SurjOn (fun Z : Finset ℤ ↦ ∑ i ∈ Z, i) (G.powerset : Set (Finset ℤ))
      (Finset.Icc (-a) a : Set ℤ) := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    obtain ⟨Z, hZG, hsum, _⟩ := hG.2 j hj
    exact ⟨Z, Finset.mem_coe.mpr (Finset.mem_powerset.mpr hZG), hsum⟩
  have hcard_le : (Finset.Icc (-a) a).card ≤ G.powerset.card :=
    Finset.card_le_card_of_surjOn _ hsurj
  rw [Finset.card_powerset, Int.card_Icc] at hcard_le
  have htoNat : (a + 1 - -a).toNat = 2 * a.toNat + 1 := by omega
  rwa [htoNat] at hcard_le

/-- **Inequality `\eqref{basicinequ}` (logarithmic form)**: for $m \ge 1$, any
$\mathbb{S}$-generating set $G$ of $(H\mathbb{Z})_{[-m, m]}$ satisfies
$\#G \ge \log_2(2m + 1) > \log_2(2m)$. -/
theorem real_logb_two_mul_lt_card {m : ℕ} (hm : 1 ≤ m) {G : Finset ℤ}
    (hG : IsIntIccGeneratingFinset (m : ℤ) G) :
    Real.logb 2 (2 * (m : ℝ)) < Real.logb 2 (2 * (m : ℝ) + 1) ∧
      Real.logb 2 (2 * (m : ℝ) + 1) ≤ (G.card : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hlt : Real.logb 2 (2 * (m : ℝ)) < Real.logb 2 (2 * (m : ℝ) + 1) := by
    rw [Real.logb, Real.logb, div_lt_div_iff_of_pos_right hlog2]
    exact Real.log_lt_log hm_pos (by linarith)
  have hpowN : 2 * m + 1 ≤ 2 ^ G.card := by
    simpa using two_mul_add_one_le_two_pow_of_isIntIccGeneratingFinset (by positivity) hG
  have hpowR : 2 * (m : ℝ) + 1 ≤ (2 : ℝ) ^ G.card := by exact_mod_cast hpowN
  have hle : Real.logb 2 (2 * (m : ℝ) + 1) ≤ (G.card : ℝ) := by
    rw [Real.logb, div_le_iff₀ hlog2]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1) hpowR
    rwa [Real.log_pow] at hlog
  exact ⟨hlt, hle⟩

/-- **Inequality `\eqref{basicinequ}` (integer form)**: if $2^{n-1} \le a$ ($a \ge 0$, $n \ge 1$)
and $G$ generates $(H\mathbb{Z})_{[-a, a]}$, then $n + 1 \le \#G$. -/
theorem succ_le_card_of_two_pow_le {n : ℕ} (hn : 1 ≤ n) {a : ℤ} (ha : (2 : ℤ) ^ (n - 1) ≤ a)
    {G : Finset ℤ} (hG : IsIntIccGeneratingFinset a G) :
    n + 1 ≤ G.card := by
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hpow := two_mul_add_one_le_two_pow_of_isIntIccGeneratingFinset ha0 hG
  have hnat_a : 2 ^ (n - 1) ≤ a.toNat := by
    have h1 : ((2 ^ (n - 1) : ℕ) : ℤ) ≤ a := by exact_mod_cast ha
    omega
  have hlt : 2 ^ n < 2 ^ G.card := by
    calc 2 ^ n = 2 ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
      _ = 2 * 2 ^ (n - 1) := by ring
      _ ≤ 2 * a.toNat := Nat.mul_le_mul_left 2 hnat_a
      _ < 2 * a.toNat + 1 := Nat.lt_succ_self _
      _ ≤ 2 ^ G.card := hpow
  exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt)

/-- Dimension lower bound: if $2^{n-1} \le a$ ($n \ge 1$), then
$n + 1 \le \dim_{\mathbb{S}}((H\mathbb{Z})_{[-a, a]})$. -/
theorem succ_le_sDim_intIccSpace {n : ℕ} (hn : 1 ≤ n) {a : ℤ} (ha0 : 0 ≤ a)
    (ha : (2 : ℤ) ^ (n - 1) ≤ a) :
    ((n + 1 : ℕ) : ENat) ≤ sDim (intIccSpace a ha0) := by
  rw [le_sDim_iff]
  intro k hk
  rw [hasSGeneratingDim_intIccSpace_iff] at hk
  obtain ⟨G, rfl, hG⟩ := hk
  exact_mod_cast succ_le_card_of_two_pow_le hn ha hG

/-- **Inequality `\eqref{basicinequ}` (second inequality)**: for every $m \ge 1$,
$\dim_{\mathbb{S}}((H\mathbb{Z})_{[-m, m]}) \ge \lceil \log_2(m) \rceil + 1 =
\lfloor \log_2(m) \rfloor + 2$. -/
theorem strictCeil_logb_two_add_one_le_sDim {m : ℕ} (hm : 1 ≤ m) :
    ((⌊Real.logb 2 m⌋ + 2).toNat : ENat) ≤ sDim (intIccSpace m (Nat.cast_nonneg m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_nonneg : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hm_ge_one
  set k : ℤ := ⌊Real.logb 2 (m : ℝ)⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr hlog_nonneg
  set n : ℕ := (k + 1).toNat
  have hn1 : 1 ≤ n := by omega
  have hnk : (n - 1 : ℕ) = k.toNat := by omega
  have hpow_R : ((2 : ℝ) ^ (n - 1 : ℕ)) ≤ (m : ℝ) := by
    have hfloor_le : ((n - 1 : ℕ) : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk0
      rw [hnk, hk_cast]
      exact Int.floor_le _
    calc ((2 : ℝ) ^ (n - 1 : ℕ)) = (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor_le
      _ = (m : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hm_pos
  have hpow_N : 2 ^ (n - 1) ≤ m := by exact_mod_cast hpow_R
  have hpow_Z : (2 : ℤ) ^ (n - 1) ≤ (m : ℤ) := by exact_mod_cast hpow_N
  have hdim := succ_le_sDim_intIccSpace hn1 (Nat.cast_nonneg m) hpow_Z
  have hidx : n + 1 = (⌊Real.logb 2 (m : ℝ)⌋ + 2).toNat := by
    change (k + 1).toNat + 1 = (k + 2).toNat
    omega
  rwa [hidx] at hdim

end LowerBound

/-! ### Section 3: Explicit Subset-Sum Generators for $n > 4$ and $n \le 4$ (Lemma 3.2) -/

section SubsetSumConstruction

private def binaryPowersFinset (k : ℕ) : Finset ℤ :=
  (Finset.range k).image (fun j : ℕ ↦ (2 : ℤ) ^ j)

private lemma mem_binaryPowersFinset_iff {k : ℕ} {x : ℤ} :
    x ∈ binaryPowersFinset k ↔ ∃ j < k, x = (2 : ℤ) ^ j := by
  simp [binaryPowersFinset, eq_comm]

private lemma card_binaryPowersFinset (k : ℕ) : (binaryPowersFinset k).card = k := by
  rw [binaryPowersFinset, Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  have hij' : ((2 ^ i : ℕ) : ℤ) = ((2 ^ j : ℕ) : ℤ) := by push_cast; exact hij
  exact Nat.pow_right_injective (by norm_num : 1 < 2) (Int.ofNat.inj hij')

private lemma sum_binaryPowersFinset (k : ℕ) :
    (∑ x ∈ binaryPowersFinset k, x) = (2 : ℤ) ^ k - 1 := by
  rw [binaryPowersFinset, Finset.sum_image]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  · intro i _ j _ hij
    have hij' : ((2 ^ i : ℕ) : ℤ) = ((2 ^ j : ℕ) : ℤ) := by push_cast; exact hij
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (Int.ofNat.inj hij')

private lemma binaryPowersFinset_pos {k : ℕ} {x : ℤ} (hx : x ∈ binaryPowersFinset k) : 0 < x := by
  obtain ⟨j, _, rfl⟩ := mem_binaryPowersFinset_iff.mp hx
  positivity

private lemma binaryPowersFinset_le {k : ℕ} {x : ℤ} (hx : x ∈ binaryPowersFinset k) :
    x ≤ (2 : ℤ) ^ (k - 1) := by
  obtain ⟨j, hj, rfl⟩ := mem_binaryPowersFinset_iff.mp hx
  have hjle : j ≤ k - 1 := Nat.le_pred_of_lt hj
  exact pow_le_pow_right₀ (by norm_num) hjle

private lemma insert_cover_Icc {F : Finset ℤ} {U b : ℤ}
    (hcov : ∀ z ∈ Set.Icc (0 : ℤ) U, ∃ Z : Finset ℤ, Z ⊆ F ∧ ∑ x ∈ Z, x = z)
    (hbF : b ∉ F) (hb_le : b ≤ U + 1) :
    ∀ z ∈ Set.Icc (0 : ℤ) (U + b), ∃ Z : Finset ℤ, Z ⊆ insert b F ∧ ∑ x ∈ Z, x = z := by
  intro z hz
  by_cases hzb : z ≤ U
  · obtain ⟨Z, hZF, hsum⟩ := hcov z ⟨hz.1, hzb⟩
    exact ⟨Z, hZF.trans (Finset.subset_insert b F), hsum⟩
  · push Not at hzb
    have hsub_mem : z - b ∈ Set.Icc (0 : ℤ) U := ⟨by linarith, by linarith [hz.2]⟩
    obtain ⟨Z, hZF, hsum⟩ := hcov (z - b) hsub_mem
    have hbZ : b ∉ Z := fun hbZ ↦ hbF (hZF hbZ)
    refine ⟨insert b Z, Finset.insert_subset_insert b hZF, ?_⟩
    rw [Finset.sum_insert hbZ, hsum]
    ring

private lemma binaryPowersFinset_cover_Icc (k : ℕ) :
    ∀ z ∈ Set.Icc (0 : ℤ) ((2 : ℤ) ^ k - 1),
      ∃ Z : Finset ℤ, Z ⊆ binaryPowersFinset k ∧ ∑ x ∈ Z, x = z := by
  induction k with
  | zero =>
    intro z hz
    simp only [pow_zero, sub_self, Set.Icc_self, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ k ih =>
    have heq : binaryPowersFinset (k + 1) = insert ((2 : ℤ) ^ k) (binaryPowersFinset k) := by
      simp [binaryPowersFinset, Finset.range_add_one]
    have hnot : (2 : ℤ) ^ k ∉ binaryPowersFinset k := by
      rw [mem_binaryPowersFinset_iff]
      rintro ⟨j, hj, hpow⟩
      have hpow' : ((2 ^ k : ℕ) : ℤ) = ((2 ^ j : ℕ) : ℤ) := by push_cast; exact hpow
      have hj_eq : k = j := Nat.pow_right_injective (by norm_num : 1 < 2) (Int.ofNat.inj hpow')
      omega
    have hbound : (2 : ℤ) ^ k ≤ ((2 : ℤ) ^ k - 1) + 1 := by ring_nf; exact le_rfl
    have hU : ((2 : ℤ) ^ k - 1) + (2 : ℤ) ^ k = (2 : ℤ) ^ (k + 1) - 1 := by
      rw [pow_succ]; ring
    rw [heq, ← hU]
    exact insert_cover_Icc ih hnot hbound

private lemma not_mem_binaryPowersFinset_of_odd {k : ℕ} {x : ℤ} (hx1 : 1 < x) (hodd : x % 2 = 1) :
    x ∉ binaryPowersFinset k := by
  rw [mem_binaryPowersFinset_iff]
  rintro ⟨j, _, rfl⟩
  cases j with
  | zero => simp at hx1
  | succ j =>
    rw [pow_succ] at hodd
    omega

/-- **Lemma 3.2(i)**: for every $n > 4$ and $2^{n-1} \le a < 2^n$, there
exists a finite subset $F \subseteq (0, a) \cap \mathbb{Z}$ of cardinality $n$ whose elements sum
to $a$ and whose subset sums cover $[0, a]$. -/
theorem exists_pos_finset_subset_sums_Icc {n : ℕ} (hn : 4 < n) {a : ℤ}
    (ha_low : (2 : ℤ) ^ (n - 1) ≤ a) (ha_high : a < (2 : ℤ) ^ n) :
    ∃ F : Finset ℤ, F.card = n ∧ (∀ x ∈ F, 0 < x ∧ x < a) ∧ (∑ x ∈ F, x) = a ∧
      ∀ z ∈ Set.Icc (0 : ℤ) a, ∃ Z : Finset ℤ, Z ⊆ F ∧ ∑ x ∈ Z, x = z := by
  have h8 : (8 : ℤ) ≤ (2 : ℤ) ^ (n - 2) :=
    calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
      _ ≤ (2 : ℤ) ^ (n - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ (n - 3) :=
    calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      _ ≤ (2 : ℤ) ^ (n - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_n2 : (2 : ℤ) ^ (n - 2) = 2 * (2 : ℤ) ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]; ring
  have hpow_n1 : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
  have hpow_n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]; ring
  let σ : ℤ := (2 : ℤ) ^ (n - 1) - 1
  by_cases ha_eq : a = (2 : ℤ) ^ (n - 1)
  · subst ha_eq
    let B := binaryPowersFinset (n - 2)
    let b₁ : ℤ := (2 : ℤ) ^ (n - 2) - 2
    let b₂ : ℤ := 3
    have hb₁_not : b₁ ∉ B := fun h ↦ by
      have hle := binaryPowersFinset_le h
      rw [show (n - 2) - 1 = n - 3 by omega] at hle
      linarith
    have hb₂_not : b₂ ∉ insert b₁ B := by
      simp only [Finset.mem_insert, b₂, b₁, not_or]
      refine ⟨by omega, not_mem_binaryPowersFinset_of_odd (by norm_num) (by norm_num)⟩
    let F : Finset ℤ := insert b₂ (insert b₁ B)
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hb₂_not, Finset.card_insert_of_notMem hb₁_not,
        card_binaryPowersFinset]
      omega
    · intro x hx
      simp only [F, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxB
      · exact ⟨by norm_num, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · have hle := binaryPowersFinset_le hxB
        rw [show (n - 2) - 1 = n - 3 by omega] at hle
        exact ⟨binaryPowersFinset_pos hxB, by linarith⟩
    · rw [Finset.sum_insert hb₂_not, Finset.sum_insert hb₁_not, sum_binaryPowersFinset]
      dsimp only [b₂, b₁]
      linarith
    · have hcov1 := insert_cover_Icc (binaryPowersFinset_cover_Icc (n - 2)) hb₁_not
        (by dsimp only [b₁]; linarith)
      have hU1 : ((2 : ℤ) ^ (n - 2) - 1) + b₁ = (2 : ℤ) ^ (n - 1) - 3 := by
        dsimp only [b₁]; linarith
      rw [hU1] at hcov1
      have hcov2 := insert_cover_Icc hcov1 hb₂_not (by dsimp only [b₂]; linarith)
      have hU2 : ((2 : ℤ) ^ (n - 1) - 3) + b₂ = (2 : ℤ) ^ (n - 1) := by
        dsimp only [b₂]; ring
      rwa [hU2] at hcov2
  · by_cases hmemT : a - σ ∈ binaryPowersFinset (n - 1)
    · let B := binaryPowersFinset (n - 2)
      let b₁ : ℤ := (2 : ℤ) ^ (n - 2) - 1
      let b₂ : ℤ := a - σ + 1
      have has_gt : (2 : ℤ) ^ (n - 1) + 1 ≤ a := by omega
      have hb₂_odd : b₂ % 2 = 1 := by
        dsimp only [b₂, σ]
        have hdiv2 : (2 : ℤ) ∣ (2 : ℤ) ^ (n - 1) := dvd_pow_self 2 (by omega)
        obtain ⟨m, hm⟩ := hdiv2
        obtain ⟨j, _, hpow⟩ := mem_binaryPowersFinset_iff.mp hmemT
        have hj_pos : 1 ≤ j := by
          by_contra hj0
          have hjz : j = 0 := by omega
          subst hjz; simp [σ] at hpow; omega
        have hdiv2' : (2 : ℤ) ∣ (2 : ℤ) ^ j := dvd_pow_self 2 (by omega)
        obtain ⟨r, hr⟩ := hdiv2'
        omega
      have hb₁_odd : b₁ % 2 = 1 := by
        dsimp only [b₁]
        have hdiv2 : (2 : ℤ) ∣ (2 : ℤ) ^ (n - 2) := dvd_pow_self 2 (by omega)
        obtain ⟨m, hm⟩ := hdiv2
        omega
      have hb₁_not : b₁ ∉ B := not_mem_binaryPowersFinset_of_odd (by dsimp only [b₁]; omega) hb₁_odd
      have hb₂_ne_b₁ : b₂ ≠ b₁ := by
        obtain ⟨j, hj, hpow⟩ := mem_binaryPowersFinset_iff.mp hmemT
        intro heq
        have hpow2 : (2 : ℤ) ^ j + 2 = (2 : ℤ) ^ (n - 2) := by
          dsimp only [b₂, b₁] at heq; omega
        have hdiv8 : (8 : ℤ) ∣ (2 : ℤ) ^ (n - 2) := by
          rw [show n - 2 = (n - 5) + 3 by omega, pow_add]
          exact dvd_mul_left _ _
        rcases Nat.lt_trichotomy j 2 with hj2 | rfl | hj2
        · interval_cases j <;> omega
        · omega
        · have hdiv4 : (4 : ℤ) ∣ (2 : ℤ) ^ j := by
            rw [show j = (j - 2) + 2 by omega, pow_add]
            exact dvd_mul_left _ _
          omega
      have hb₂_not : b₂ ∉ insert b₁ B := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hb₂_ne_b₁, not_mem_binaryPowersFinset_of_odd (by dsimp only [b₂, σ]; omega) hb₂_odd⟩
      let F : Finset ℤ := insert b₂ (insert b₁ B)
      have has_le_T : a - σ ≤ (2 : ℤ) ^ (n - 2) := by
        have hle := binaryPowersFinset_le hmemT
        rw [show (n - 1) - 1 = n - 2 by omega] at hle
        exact hle
      refine ⟨F, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hb₂_not, Finset.card_insert_of_notMem hb₁_not,
          card_binaryPowersFinset]
        omega
      · intro x hx
        simp only [F, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxB
        · exact ⟨by dsimp only [b₂, σ]; omega, by dsimp only [b₂, σ]; omega⟩
        · exact ⟨by dsimp only [b₁]; omega, by dsimp only [b₁]; omega⟩
        · have hle := binaryPowersFinset_le hxB
          rw [show (n - 2) - 1 = n - 3 by omega] at hle
          exact ⟨binaryPowersFinset_pos hxB, by linarith⟩
      · rw [Finset.sum_insert hb₂_not, Finset.sum_insert hb₁_not, sum_binaryPowersFinset]
        dsimp only [b₂, b₁, σ]
        linarith
      · have hcov1 := insert_cover_Icc (binaryPowersFinset_cover_Icc (n - 2)) hb₁_not
          (by dsimp only [b₁]; linarith)
        have hU1 : ((2 : ℤ) ^ (n - 2) - 1) + b₁ = σ - 1 := by
          dsimp only [b₁, σ]; linarith
        rw [hU1] at hcov1
        have hcov2 := insert_cover_Icc hcov1 hb₂_not (by dsimp only [b₂]; linarith)
        have hU2 : (σ - 1) + b₂ = a := by
          dsimp only [b₂]; ring
        rwa [hU2] at hcov2
    · let T := binaryPowersFinset (n - 1)
      let b : ℤ := a - σ
      have hb_pos : 0 < b := by dsimp only [b, σ]; omega
      have hb_lt_a : b < a := by dsimp only [b, σ]; omega
      have hb_le : b ≤ σ + 1 := by dsimp only [b, σ]; linarith
      let F : Finset ℤ := insert b T
      refine ⟨F, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hmemT, card_binaryPowersFinset]
        omega
      · intro x hx
        simp only [F, Finset.mem_insert] at hx
        rcases hx with rfl | hxT
        · exact ⟨hb_pos, hb_lt_a⟩
        · have hle := binaryPowersFinset_le hxT
          rw [show (n - 1) - 1 = n - 2 by omega] at hle
          exact ⟨binaryPowersFinset_pos hxT, by linarith⟩
      · rw [Finset.sum_insert hmemT, sum_binaryPowersFinset]
        dsimp only [b, σ]
        ring
      · have hcov := insert_cover_Icc (binaryPowersFinset_cover_Icc (n - 1)) hmemT hb_le
        have hU : ((2 : ℤ) ^ (n - 1) - 1) + b = a := by
          dsimp only [b, σ]; ring
        rwa [hU] at hcov

private def checkIntIccGen (a : ℕ) (L : List ℤ) : Bool :=
  L.Nodup &&
    L.all (fun x ↦ decide (-(a : ℤ) ≤ x ∧ x ≤ a)) &&
    (List.range (2 * a + 1)).all fun i ↦
      let j : ℤ := (i : ℤ) - (a : ℤ)
      L.sublists.any fun Z ↦
        decide (Z.sum = j) &&
          Z.sublists.all fun Z' ↦ decide (-(a : ℤ) ≤ Z'.sum ∧ Z'.sum ≤ a)

private lemma isIntIccGeneratingFinset_of_checkIntIccGen {a : ℕ} {L : List ℤ}
    (h : checkIntIccGen a L = true) :
    ∃ G : Finset ℤ, G.card = L.length ∧ IsIntIccGeneratingFinset (a : ℤ) G := by
  classical
  simp only [checkIntIccGen, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, List.any_eq_true, List.mem_sublists] at h
  obtain ⟨⟨hnodup, hall_mem⟩, hcov⟩ := h
  refine ⟨L.toFinset, List.toFinset_card_of_nodup hnodup, fun x hx ↦ ?_, fun j hj ↦ ?_⟩
  · exact hall_mem x (List.mem_toFinset.mp hx)
  · obtain ⟨hj1, hj2⟩ := hj
    have hidx_lt : (j + (a : ℤ)).toNat < 2 * a + 1 := by omega
    have hidx_cast : (((j + (a : ℤ)).toNat : ℤ) - (a : ℤ)) = j := by omega
    obtain ⟨Z, hZ_sub, hZ_sum, hZ_sublists⟩ := hcov (j + (a : ℤ)).toNat hidx_lt
    rw [hidx_cast] at hZ_sum
    have hZ_nodup : Z.Nodup := hZ_sub.nodup hnodup
    refine ⟨Z.toFinset, fun x hx ↦ List.mem_toFinset.mpr (hZ_sub.subset (List.mem_toFinset.mp hx)),
      ?_, fun Z' hZ' ↦ ?_⟩
    · have hZ_toFinset : ∑ i ∈ Z.toFinset, i = Z.sum := by
        simpa using List.sum_toFinset id hZ_nodup
      exact hZ_toFinset.trans hZ_sum
    · let W : List ℤ := Z.filter (fun x ↦ decide (x ∈ Z'))
      have hW_sub : W.Sublist Z := List.filter_sublist
      have hW_nodup : W.Nodup := hW_sub.nodup hZ_nodup
      have hZ'_eq : Z' = W.toFinset := by
        ext x
        simp only [W, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun hx ↦ ⟨List.mem_toFinset.mp (hZ' hx), hx⟩, fun hx ↦ hx.2⟩
      have hW_toFinset : ∑ i ∈ W.toFinset, i = W.sum := by
        simpa using List.sum_toFinset id hW_nodup
      rw [hZ'_eq, hW_toFinset]
      exact hZ_sublists W hW_sub

private lemma exists_isIntIccGeneratingFinset_of_le_fifteen {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    {a : ℤ} (ha_low : (2 : ℤ) ^ (n - 1) ≤ a) (ha_high : a < (2 : ℤ) ^ n) :
    ∃ G : Finset ℤ, G.card = n + 1 ∧ IsIntIccGeneratingFinset a G := by
  interval_cases n
  · have ha1 : a = 1 := by norm_num at ha_low ha_high; omega
    subst ha1; exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 1) (L := [-1, 1]) (by decide)
  · norm_num at ha_low ha_high
    interval_cases a
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 2) (L := [-2, 1, 2]) (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 3) (L := [-3, 1, 2]) (by decide)
  · norm_num at ha_low ha_high
    interval_cases a
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 4) (L := [-3, -1, 1, 3]) (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 5) (L := [-4, -1, 2, 3]) (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 6) (L := [-6, 1, 2, 3]) (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 7) (L := [-7, 1, 2, 4]) (by decide)
  · norm_num at ha_low ha_high
    interval_cases a
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 8) (L := [-7, -1, 1, 2, 5])
        (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 9) (L := [-8, -1, 1, 3, 5])
        (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 10) (L := [-10, 1, 2, 3, 4])
        (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 11) (L := [-11, 1, 2, 3, 5])
        (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 12) (L := [-12, 1, 2, 3, 6])
        (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 13) (L := [-13, 1, 2, 3, 7])
        (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 14) (L := [-14, 1, 2, 4, 7])
        (by decide)
    · exact isIntIccGeneratingFinset_of_checkIntIccGen (a := 15) (L := [-15, 1, 2, 4, 8])
        (by decide)

/-- **Lemma 3.2(ii)**: for every $n \in \mathbb{N}$ and $a \in \mathbb{Z}$
with $2^{n-1} \le a < 2^n$, the minimal number of $\mathbb{S}$-generators of
$(H\mathbb{Z})_{[-a, a]}$ is $n + 1$. -/
theorem sDim_intIccSpace_eq_succ {n : ℕ} {a : ℤ} (ha0 : 0 ≤ a)
    (ha_low : (2 : ℤ) ^ (n - 1) ≤ a) (ha_high : a < (2 : ℤ) ^ n) :
    sDim (intIccSpace a ha0) = n + 1 := by
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have hnz : n = 0 := by omega
    subst hnz; norm_num at ha_low ha_high; omega
  refine le_antisymm ?_ (succ_le_sDim_intIccSpace hn1 ha0 ha_low)
  have hle : sDim (intIccSpace a ha0) ≤ ((n + 1 : ℕ) : ENat) := by
    rw [sDim_le_coe_iff]
    refine ⟨n + 1, le_rfl, (hasSGeneratingDim_intIccSpace_iff a ha0 (n + 1)).mpr ?_⟩
    by_cases hn4 : n ≤ 4
    · exact exists_isIntIccGeneratingFinset_of_le_fifteen hn1 hn4 ha_low ha_high
    · push Not at hn4
      obtain ⟨F, hcard, hF_bounds, hF_sum, hF_cov⟩ :=
        exists_pos_finset_subset_sums_Icc hn4 ha_low ha_high
      have hneg_not : -a ∉ F := fun h ↦ by linarith [(hF_bounds (-a) h).1]
      refine ⟨insert (-a) F, by rw [Finset.card_insert_of_notMem hneg_not, hcard], ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hxF
        · exact Set.left_mem_Icc.mpr (by linarith)
        · exact ⟨by linarith [(hF_bounds x hxF).1], (hF_bounds x hxF).2.le⟩
      · intro j hj
        by_cases hj0 : 0 ≤ j
        · obtain ⟨Z, hZF, hsum⟩ := hF_cov j ⟨hj0, hj.2⟩
          refine ⟨Z, hZF.trans (Finset.subset_insert (-a) F), hsum, fun Z' hZ' ↦ ?_⟩
          have hpos_sum : 0 ≤ ∑ i ∈ Z', i :=
            Finset.sum_nonneg fun i hi ↦ (hF_bounds i (hZF (hZ' hi))).1.le
          have hle_sum : (∑ i ∈ Z', i) ≤ a :=
            calc (∑ i ∈ Z', i) ≤ ∑ i ∈ F, i :=
                  Finset.sum_le_sum_of_subset_of_nonneg (hZ'.trans hZF)
                    fun i hi _ ↦ (hF_bounds i hi).1.le
              _ = a := hF_sum
          exact ⟨by linarith, hle_sum⟩
        · push Not at hj0
          have hja : j + a ∈ Set.Icc (0 : ℤ) a := ⟨by linarith [hj.1], by linarith⟩
          obtain ⟨Z, hZF, hsum⟩ := hF_cov (j + a) hja
          have hnegZ : -a ∉ Z := fun h ↦ hneg_not (hZF h)
          refine ⟨insert (-a) Z, Finset.insert_subset_insert (-a) hZF, ?_, fun Z' hZ' ↦ ?_⟩
          · rw [Finset.sum_insert hnegZ, hsum]; ring
          · by_cases hmem : -a ∈ Z'
            · have hsplit := Finset.add_sum_erase Z' id hmem
              have herase_sub : Z'.erase (-a) ⊆ Z := fun x hx ↦ by
                have hx' := hZ' (Finset.mem_of_mem_erase hx)
                simp only [Finset.mem_insert] at hx'
                rcases hx' with rfl | hxZ
                · exact absurd hx (Finset.notMem_erase _ _)
                · exact hxZ
              have hnonneg : 0 ≤ ∑ i ∈ Z'.erase (-a), i :=
                Finset.sum_nonneg fun i hi ↦ (hF_bounds i (hZF (herase_sub hi))).1.le
              have hle_a : (∑ i ∈ Z'.erase (-a), i) ≤ a :=
                calc (∑ i ∈ Z'.erase (-a), i) ≤ ∑ i ∈ F, i :=
                      Finset.sum_le_sum_of_subset_of_nonneg (herase_sub.trans hZF)
                        fun i hi _ ↦ (hF_bounds i hi).1.le
                  _ = a := hF_sum
              dsimp only [id] at hsplit
              exact ⟨by linarith, by linarith⟩
            · have hZ'sub : Z' ⊆ Z := fun x hx ↦ by
                have hx' := hZ' hx
                simp only [Finset.mem_insert] at hx'
                rcases hx' with rfl | hxZ
                · exact absurd hx hmem
                · exact hxZ
              have hnonneg : 0 ≤ ∑ i ∈ Z', i :=
                Finset.sum_nonneg fun i hi ↦ (hF_bounds i (hZF (hZ'sub hi))).1.le
              have hle_a : (∑ i ∈ Z', i) ≤ a :=
                calc (∑ i ∈ Z', i) ≤ ∑ i ∈ F, i :=
                      Finset.sum_le_sum_of_subset_of_nonneg (hZ'sub.trans hZF)
                        fun i hi _ ↦ (hF_bounds i hi).1.le
                  _ = a := hF_sum
              exact ⟨by linarith, hle_a⟩
  simpa using hle

/-- Small-$m$ witness ($m = 0$ case of $I_m = [-m, m] \cap \mathbb{Z}$):
$\dim_{\mathbb{S}}((H\mathbb{Z})_{[0, 0]}) = 0$. -/
theorem sDim_intIccSpace_zero : sDim (intIccSpace 0 le_rfl) = 0 := by
  rw [intIccSpace_def, sDim_diag_zero_iff]
  refine ⟨fun x y ↦ (intIccObjOneEquiv 0 le_rfl).injective (Subtype.ext ?_)⟩
  have hx := (intIccObjOneEquiv 0 le_rfl x).2
  have hy := (intIccObjOneEquiv 0 le_rfl y).2
  rw [Set.mem_Icc] at hx hy
  omega

/-- Small-$m$ witness (`RRZ.tex` line 265): $\dim_{\mathbb{S}}((H\mathbb{Z})_{[-1, 1]}) = 2$
(generated by $\{-1, 1\}$). -/
theorem sDim_intIccSpace_one : sDim (intIccSpace 1 (Nat.cast_nonneg 1)) = 2 :=
  (sDim_intIccSpace_eq_succ (n := 1) (Nat.cast_nonneg 1) (by norm_num) (by norm_num)).trans
    (by norm_num)

/-- Small-$m$ witness (`RRZ.tex` lines 265--266): $\dim_{\mathbb{S}}((H\mathbb{Z})_{[-2, 2]}) = 3$
(generated by $\{-2, 1, 2\}$). -/
theorem sDim_intIccSpace_two : sDim (intIccSpace 2 (Nat.cast_nonneg 2)) = 3 :=
  (sDim_intIccSpace_eq_succ (n := 2) (Nat.cast_nonneg 2) (by norm_num) (by norm_num)).trans
    (by norm_num)

/-- Small-$m$ witness (`RRZ.tex` lines 266--267): $\dim_{\mathbb{S}}((H\mathbb{Z})_{[-3, 3]}) = 3$
(generated by $\{-3, 1, 2\}$). -/
theorem sDim_intIccSpace_three : sDim (intIccSpace 3 (Nat.cast_nonneg 3)) = 3 :=
  (sDim_intIccSpace_eq_succ (n := 2) (Nat.cast_nonneg 3) (by norm_num) (by norm_num)).trans
    (by norm_num)

/-- Small-$m$ witness (`RRZ.tex` line 267): $\dim_{\mathbb{S}}((H\mathbb{Z})_{[-4, 4]}) = 4$
(generated by $\{-3, -1, 1, 3\}$). -/
theorem sDim_intIccSpace_four : sDim (intIccSpace 4 (Nat.cast_nonneg 4)) = 4 :=
  (sDim_intIccSpace_eq_succ (n := 3) (Nat.cast_nonneg 4) (by norm_num) (by norm_num)).trans
    (by norm_num)

/-- Negative witness (`RRZ.tex` line 265 & 292): no $2$-element subset generates
$(H\mathbb{Z})_{[-2, 2]}$. -/
theorem not_isIntIccGeneratingFinset_two_card_two (G : Finset ℤ) (hcard : G.card = 2) :
    ¬ IsIntIccGeneratingFinset 2 G := fun hG ↦ by
  have hpow := two_mul_add_one_le_two_pow_of_isIntIccGeneratingFinset (by norm_num) hG
  rw [hcard] at hpow
  norm_num at hpow

end SubsetSumConstruction

end Papers.arxiv_2306_00456
