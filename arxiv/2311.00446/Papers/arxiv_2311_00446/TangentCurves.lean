module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import Papers.arxiv_2311_00446.TangentBundle
public import Papers.arxiv_2311_00446.WeylGroupA

/-!
# Measurability, Tangent Curves, and Phase-Space Measure Preservation (`arXiv:2311.00446v1`)

Formalizes the remainder of Section 2.2 (measurability of $T\mathcal{Q}$ and the left-derivative
curve characterization of $T_X\mathcal{Q}$), together with measure preservation of shifts,
Weyl reflections, and shears and Lebesgue nullity of $\Pi$ and $\partial\mathcal{Q}$, for
Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `measurableSet_tableTangentBundle`, `measurableSet_orderedTableTangentBundle`,
  `measurableSet_hardSphereTangentBundle`: Borel measurability of $T\mathcal{Q}$,
  $T\mathcal{Q}_r$, and $T\mathcal{P}_r$.
* `IsLeftRightDiff`, `mem_tangentFiber_iff_exists_curve`, `exists_curve_of_mem_interior`:
  characterization of $T_X\mathcal{Q}$ via left derivatives of $\mathcal{Q}$-valued
  left- and right-differentiable curves.
* `measurePreserving_shiftMap`, `measurePreserving_permAction`, `measurePreserving_weylAction`,
  `measurePreserving_shear`: measure preservation of translations, permutations, Weyl reflections,
  and phase-space shear $(X, V) \mapsto (X + tV, V)$.
* `volume_wallHyperplane`, `volume_hyperplanePencil`, `volume_tableBoundary`: Lebesgue nullity
  of $\Pi_{i,j}$, $\Pi$, and $\partial\mathcal{Q}$.

## Source correspondence

* Section 2.2, Eqs. (19)--(20): `measurableSet_tableTangentBundle`, `IsLeftRightDiff`,
  `mem_tangentFiber_iff_exists_curve`, `exists_curve_of_mem_interior`.

## Formalization Notes

* None in this module.
-/

namespace Papers.arxiv_2311_00446

open MeasureTheory
open scoped Topology

public section

private noncomputable def shiftVec (N : ℕ) (r : ℝ) : ConfigSpace N :=
  WithLp.toLp 2 (fun i : Fin N => ((i : ℕ) + 1 : ℝ) * r)

private theorem shiftMap_eq_add (N : ℕ) (r : ℝ) :
    shiftMap N r = fun X => X + shiftVec N r := by
  funext X
  ext i
  simp [shiftMap_apply, shiftVec]

private theorem permAction_eq_weylAction {N : ℕ} (π : Equiv.Perm (Fin N)) :
    permAction π = weylAction N (permMulEquivWeylGroupA N π) := by
  funext X
  exact (weylAction_perm π X).symm

/-- The shift map $S_r : \mathbb{R}^N \to \mathbb{R}^N$ is continuous. -/
theorem continuous_shiftMap (N : ℕ) (r : ℝ) : Continuous (shiftMap N r) := by
  rw [shiftMap_eq_add]
  exact continuous_id.add continuous_const

/-- The permutation action $\pi : \mathbb{R}^N \to \mathbb{R}^N$ is continuous. -/
theorem continuous_permAction {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Continuous (permAction π : ConfigSpace N → ConfigSpace N) := by
  rw [permAction_eq_weylAction]
  exact (weylAction N (permMulEquivWeylGroupA N π)).continuous

/-- The fundamental table $\mathcal{Q}$ is Borel measurable. -/
theorem measurableSet_fundamentalTable (N : ℕ) : MeasurableSet (fundamentalTable N) :=
  (isClosed_fundamentalTable N).measurableSet

/-- The fundamental chamber $c = \mathcal{Q}^\circ$ is Borel measurable. -/
theorem measurableSet_fundamentalChamber (N : ℕ) : MeasurableSet (fundamentalChamber N) := by
  rw [fundamentalChamber_eq_interior]
  exact isOpen_interior.measurableSet

/-- The boundary $\partial\mathcal{Q}$ is Borel measurable. -/
theorem measurableSet_tableBoundary (N : ℕ) : MeasurableSet (tableBoundary N) := by
  rw [tableBoundary_def]
  exact (measurableSet_fundamentalTable N).diff isOpen_interior.measurableSet

/-- Each wall hyperplane $\Pi_{i,j}$ is closed and hence Borel measurable. -/
theorem isClosed_wallHyperplane (N : ℕ) (i j : Fin N) : IsClosed (wallHyperplane N i j) := by
  have heq : wallHyperplane N i j = {Y : ConfigSpace N | Y i = Y j} := by
    ext Y
    simp
  rw [heq]
  exact isClosed_eq (continuous_coord N i) (continuous_coord N j)

/-- The hyperplane pencil $\Pi$ is Borel measurable. -/
theorem measurableSet_hyperplanePencil (N : ℕ) : MeasurableSet (hyperplanePencil N) := by
  have heq : hyperplanePencil N =
      ⋃ (i : Fin N) (j : Fin N) (_ : i < j), wallHyperplane N i j := by
    ext Y
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => ?_
  exact (isClosed_wallHyperplane N i j).measurableSet

/-- The ordered hard sphere table $\mathcal{Q}_r$ is closed and Borel measurable. -/
theorem measurableSet_orderedHardSphereTable (N : ℕ) (r : ℝ) :
    MeasurableSet (orderedHardSphereTable N r) := by
  rw [← shiftMap_two_mul_image_fundamentalTable]
  have heq : shiftMap N (2 * r) '' fundamentalTable N =
      shiftMap N (-(2 * r)) ⁻¹' fundamentalTable N := by
    ext Y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨X, hX, rfl⟩
      simpa [shiftMap_neg_add_self] using hX
    · intro hY
      exact ⟨shiftMap N (-(2 * r)) Y, hY, shiftMap_add_neg_self N (2 * r) Y⟩
  rw [heq]
  exact (measurableSet_fundamentalTable N).preimage (continuous_shiftMap N _).measurable

/-- The hard sphere table $\mathcal{P}_r$ is closed and Borel measurable. -/
theorem measurableSet_hardSphereTable (N : ℕ) (r : ℝ) :
    MeasurableSet (hardSphereTable N r) := by
  have heq : hardSphereTable N r =
      ⋂ (i : Fin N) (j : Fin N) (_ : i ≠ j),
        {X : ConfigSpace N | 2 * r ≤ |X i - X j|} := by
    ext X
    simp [mem_hardSphereTable_iff]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_
  refine (isClosed_le continuous_const ?_).measurableSet
  exact ((continuous_coord N i).sub (continuous_coord N j)).abs

/-- The tangent bundle $T\mathcal{Q}$ is Borel measurable in $\mathbb{R}^{2N}$. -/
theorem measurableSet_tableTangentBundle (N : ℕ) :
    MeasurableSet (tableTangentBundle N) := by
  have heq : tableTangentBundle N =
      (fundamentalTable N ×ˢ Set.univ) ∩
        ⋂ (i : Fin N) (hi : i.1 + 1 < N),
          ({Z : ConfigSpace N × ConfigSpace N | Z.1 i ≠ Z.1 ⟨i.1 + 1, hi⟩} ∪
            {Z : ConfigSpace N × ConfigSpace N | 0 ≤ Z.2 i - Z.2 ⟨i.1 + 1, hi⟩}) := by
    ext ⟨X, V⟩
    simp only [mem_tableTangentBundle_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      and_true, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq, mem_tangentFiber_iff]
    constructor
    · rintro ⟨hX, _, hV⟩
      refine ⟨hX, fun i hi => ?_⟩
      by_cases heq : X i = X ⟨i.1 + 1, hi⟩
      · exact Or.inr (hV i hi heq)
      · exact Or.inl heq
    · rintro ⟨hX, h⟩
      refine ⟨hX, hX, fun i hi heq => ?_⟩
      rcases h i hi with hne | hnonneg
      · exact absurd heq hne
      · exact hnonneg
  rw [heq]
  refine ((measurableSet_fundamentalTable N).prod MeasurableSet.univ).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
  refine MeasurableSet.union ?_ ?_
  · exact (isClosed_eq ((continuous_coord N i).comp continuous_fst)
      ((continuous_coord N ⟨i.1 + 1, hi⟩).comp continuous_fst)).isOpen_compl.measurableSet
  · exact (isClosed_le continuous_const
      (((continuous_coord N i).comp continuous_snd).sub
        ((continuous_coord N ⟨i.1 + 1, hi⟩).comp continuous_snd))).measurableSet

/-- The ordered tangent bundle $T\mathcal{Q}_r$ is Borel measurable. -/
theorem measurableSet_orderedTableTangentBundle (N : ℕ) (r : ℝ) :
    MeasurableSet (orderedTableTangentBundle N r) := by
  have heq : orderedTableTangentBundle N r =
      (fun Z : ConfigSpace N × ConfigSpace N => (shiftMap N (-(2 * r)) Z.1, Z.2)) ⁻¹'
        tableTangentBundle N := by
    ext ⟨X, V⟩
    simp only [mem_orderedTableTangentBundle_iff, Set.mem_preimage, mem_tableTangentBundle_iff]
    constructor
    · rintro ⟨hX, hV⟩
      refine ⟨?_, hV⟩
      rw [← shiftMap_two_mul_mem_orderedHardSphereTable_iff (r := r), shiftMap_add_neg_self]
      exact hX
    · rintro ⟨hX, hV⟩
      refine ⟨?_, hV⟩
      rw [← shiftMap_add_neg_self N (2 * r) X,
        shiftMap_two_mul_mem_orderedHardSphereTable_iff (r := r)]
      exact hX
  rw [heq]
  exact (measurableSet_tableTangentBundle N).preimage
    (((continuous_shiftMap N _).comp continuous_fst).prodMk continuous_snd).measurable

/-- The hard sphere tangent bundle $T\mathcal{P}_r$ is Borel measurable. -/
theorem measurableSet_hardSphereTangentBundle (N : ℕ) (r : ℝ) :
    MeasurableSet (hardSphereTangentBundle N r) := by
  have heq : hardSphereTangentBundle N r =
      (hardSphereTable N r ×ˢ Set.univ) ∩
        ⋂ (i : Fin N) (j : Fin N) (_ : i ≠ j),
          ({Z : ConfigSpace N × ConfigSpace N | Z.1 i - Z.1 j ≠ 2 * r} ∪
            {Z : ConfigSpace N × ConfigSpace N | 0 ≤ Z.2 j - Z.2 i}) := by
    ext ⟨X, V⟩
    simp only [mem_hardSphereTangentBundle_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      and_true, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hX, hV⟩
      refine ⟨hX, fun i j hij => ?_⟩
      by_cases hgap : X i - X j = 2 * r
      · exact Or.inr (hV i j hij hgap)
      · exact Or.inl hgap
    · rintro ⟨hX, h⟩
      refine ⟨hX, fun i j hij hgap => ?_⟩
      rcases h i j hij with hne | hnonneg
      · exact absurd hgap hne
      · exact hnonneg
  rw [heq]
  refine ((measurableSet_hardSphereTable N r).prod MeasurableSet.univ).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_
  refine MeasurableSet.union ?_ ?_
  · exact (isClosed_eq
      (((continuous_coord N i).comp continuous_fst).sub
        ((continuous_coord N j).comp continuous_fst))
      continuous_const).isOpen_compl.measurableSet
  · exact (isClosed_le continuous_const
      (((continuous_coord N j).comp continuous_snd).sub
        ((continuous_coord N i).comp continuous_snd))).measurableSet

/-- A curve $\xi : \mathbb{R} \to \mathbb{R}^N$ lies in $C^1_\pm(\mathbb{R}, \mathbb{R}^N)$ if
both left and right derivatives exist at every $s \in \mathbb{R}$. -/
def IsLeftRightDiff {N : ℕ} (ξ : ℝ → ConfigSpace N) : Prop :=
  ∀ s : ℝ,
    (∃ vL : ConfigSpace N, HasDerivWithinAt ξ vL (Set.Iic s) s) ∧
      (∃ vR : ConfigSpace N, HasDerivWithinAt ξ vR (Set.Ici s) s)

theorem isLeftRightDiff_def {N : ℕ} (ξ : ℝ → ConfigSpace N) :
    IsLeftRightDiff ξ =
      (∀ s : ℝ,
        (∃ vL : ConfigSpace N, HasDerivWithinAt ξ vL (Set.Iic s) s) ∧
          (∃ vR : ConfigSpace N, HasDerivWithinAt ξ vR (Set.Ici s) s)) := by
  rfl

private theorem exists_pos_step_bound {N : ℕ} (X V : ConfigSpace N) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ i j : Fin N, i < j → X i < X j → δ * |V i - V j| ≤ X j - X i := by
  let S : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ X p.1 < X p.2
  by_cases hS : S.Nonempty
  · have hpos : ∀ p ∈ S, 0 < (X p.2 - X p.1) / (1 + |V p.1 - V p.2|) := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact div_pos (sub_pos.mpr hp.2) (by positivity)
    let δ : ℝ := S.inf' hS fun p => (X p.2 - X p.1) / (1 + |V p.1 - V p.2|)
    refine ⟨δ, (Finset.lt_inf'_iff hS).2 hpos, fun i j hij hXij => ?_⟩
    have hpS : (i, j) ∈ S := by simp [S, hij, hXij]
    have hle : δ ≤ (X j - X i) / (1 + |V i - V j|) := Finset.inf'_le _ hpS
    have hden : 0 < 1 + |V i - V j| := by positivity
    have hmul : δ * (1 + |V i - V j|) ≤ X j - X i := (le_div_iff₀ hden).mp hle
    have hδpos : 0 < δ := (Finset.lt_inf'_iff hS).2 hpos
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, one_pos, fun i j hij hXij => ?_⟩
    exfalso
    have hpS : (i, j) ∈ S := by simp [S, hij, hXij]
    rw [hS] at hpS
    exact Finset.notMem_empty _ hpS

private theorem monotone_diff_of_tangentFiber {N : ℕ} {X V : ConfigSpace N}
    (hV : V ∈ tangentFiber N X) {i j : Fin N} (hij : i ≤ j) (heq : X i = X j) :
    V j ≤ V i := by
  have hXmon : Monotone X := mem_fundamentalTable_iff.mp (mem_tangentFiber_iff.mp hV).1
  have hVadj := (mem_tangentFiber_iff.mp hV).2
  have hind : ∀ d : ℕ, ∀ a b : Fin N, (b : ℕ) = (a : ℕ) + d → X a = X b → V b ≤ V a := by
    intro d
    induction d with
    | zero =>
      intro a b hab _
      have : a = b := Fin.ext (by omega)
      subst this
      exact le_rfl
    | succ d ih =>
      intro a b hab heqab
      have hb : b.1 < N := b.2
      have hm_lt : a.1 + d < N := by omega
      let m : Fin N := ⟨a.1 + d, hm_lt⟩
      have hm1_lt : m.1 + 1 < N := by simp only [m]; omega
      have hmb : b = ⟨m.1 + 1, hm1_lt⟩ := Fin.ext (by simp [m, hab, Nat.add_assoc])
      have hle1 : a ≤ m := Fin.le_def.mpr (by simp [m])
      have hle2 : m ≤ b := Fin.le_def.mpr (by simp [m, hab])
      have hXa_m : X a ≤ X m := hXmon hle1
      have hXm_b : X m ≤ X b := hXmon hle2
      have heq_am : X a = X m := le_antisymm hXa_m (heqab ▸ hXm_b)
      have heq_mb : X m = X b := le_antisymm hXm_b (heqab ▸ hXa_m)
      rw [hmb] at heq_mb ⊢
      have h1 := hVadj m hm1_lt heq_mb
      have h2 := ih a m rfl heq_am
      linarith
  exact hind (j.1 - i.1) i j (by omega) heq

/-- Curve characterization of $T_X\mathcal{Q}$: $V \in T_X\mathcal{Q}$ iff $V$ is the left
derivative at $0$ of a left- and right-differentiable $\mathcal{Q}$-valued curve with
$\xi(0) = X$. -/
theorem mem_tangentFiber_iff_exists_curve {N : ℕ} {X V : ConfigSpace N}
    (hX : X ∈ fundamentalTable N) :
    V ∈ tangentFiber N X ↔
      ∃ ξ : ℝ → ConfigSpace N,
        (∀ s : ℝ, ξ s ∈ fundamentalTable N) ∧
          IsLeftRightDiff ξ ∧ ξ 0 = X ∧ HasDerivWithinAt ξ V (Set.Iic 0) 0 := by
  constructor
  · intro hV
    obtain ⟨δ, hδpos, hδ⟩ := exists_pos_step_bound X V
    let φ : ℝ → ℝ := fun s => δ * s / (δ - s)
    let ξ : ℝ → ConfigSpace N := fun s => if s ≤ 0 then X + φ s • V else X
    have hφ_deriv : ∀ s ≤ 0, HasDerivAt φ (δ ^ 2 / (δ - s) ^ 2) s := by
      intro s hs
      have hden : δ - s ≠ 0 := by linarith
      have hnum : HasDerivAt (fun t => δ * t) (δ * 1) s := (hasDerivAt_id s).const_mul δ
      have hden' : HasDerivAt (fun t => δ - t) (0 - 1) s :=
        (hasDerivAt_const s δ).fun_sub (hasDerivAt_id s)
      have hdiv := hnum.fun_div hden' hden
      have hval : (δ * 1 * (δ - s) - δ * s * (0 - 1)) / (δ - s) ^ 2 =
          δ ^ 2 / (δ - s) ^ 2 := by
        field_simp [hden]
        ring
      rw [hval] at hdiv
      exact hdiv
    have hleft_deriv : ∀ s ≤ 0,
        HasDerivAt (fun t => X + φ t • V) ((δ ^ 2 / (δ - s) ^ 2) • V) s := by
      intro s hs
      have hadd := (hasDerivAt_const s X).fun_add ((hφ_deriv s hs).smul_const V)
      simpa using hadd
    have hd0 : HasDerivWithinAt ξ V (Set.Iic 0) 0 := by
      have h0 : HasDerivAt (fun t => X + φ t • V) V 0 := by
        have h1 := hleft_deriv 0 le_rfl
        have hcoef : δ ^ 2 / (δ - 0) ^ 2 = 1 := by simp [ne_of_gt hδpos]
        rw [hcoef, one_smul] at h1
        exact h1
      refine h0.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [ξ, Set.mem_Iic.mp ht]
    refine ⟨ξ, ?_, ?_, ?_, hd0⟩
    · intro s
      by_cases hs : s ≤ 0
      · simp only [ξ, hs, ↓reduceIte, mem_fundamentalTable_iff]
        have hden : 0 < δ - s := by linarith
        have hφ_nonpos : φ s ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hδpos) hs)
            (le_of_lt hden)
        have hφ_gt : -δ < φ s := by
          have hsub : 0 < φ s + δ := by
            have : φ s + δ = δ ^ 2 / (δ - s) := by
              dsimp only [φ]
              field_simp [ne_of_gt hden]
              ring
            rw [this]
            exact div_pos (sq_pos_of_pos hδpos) hden
          linarith
        have hφ_abs : |φ s| ≤ δ := by
          rw [abs_of_nonpos hφ_nonpos]
          linarith
        intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hij_lt
        · exact le_rfl
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hXmon : X i ≤ X j := mem_fundamentalTable_iff.mp hX hij
          rcases eq_or_lt_of_le hXmon with heq | hlt
          · have hVji : V j ≤ V i := monotone_diff_of_tangentFiber hV hij heq
            have hmul : φ s * V i ≤ φ s * V j := mul_le_mul_of_nonpos_left hVji hφ_nonpos
            linarith
          · have hdiff : |φ s * (V i - V j)| ≤ X j - X i := by
              rw [abs_mul]
              exact (mul_le_mul_of_nonneg_right hφ_abs (abs_nonneg _)).trans (hδ i j hij_lt hlt)
            have hhi : φ s * V i - φ s * V j ≤ X j - X i := by
              have h2 := (abs_le.mp hdiff).2
              linarith
            linarith
      · simp only [ξ, hs, ↓reduceIte]
        exact hX
    · intro s
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · have hev : (fun t => X + φ t • V) =ᶠ[𝓝 s] ξ := by
          filter_upwards [Iio_mem_nhds hlt] with t ht
          simp [ξ, le_of_lt ht]
        have hd : HasDerivAt ξ ((δ ^ 2 / (δ - s) ^ 2) • V) s :=
          (hleft_deriv s (le_of_lt hlt)).congr_of_eventuallyEq hev.symm
        exact ⟨⟨_, hd.hasDerivWithinAt⟩, ⟨_, hd.hasDerivWithinAt⟩⟩
      · refine ⟨⟨V, hd0⟩, ⟨0, ?_⟩⟩
        rw [← hasDerivWithinAt_Ioi_iff_Ici]
        refine (hasDerivAt_const 0 X).hasDerivWithinAt.congr ?_ (by simp [ξ, φ])
        intro t ht
        have hnot : ¬ t ≤ 0 := not_le.mpr (Set.mem_Ioi.mp ht)
        simp [ξ, hnot]
      · have hev : (fun _ => X) =ᶠ[𝓝 s] ξ := by
          filter_upwards [Ioi_mem_nhds hgt] with t ht
          have hnot : ¬ t ≤ 0 := not_le.mpr (Set.mem_Ioi.mp ht)
          simp [ξ, hnot]
        have hd : HasDerivAt ξ 0 s := (hasDerivAt_const s X).congr_of_eventuallyEq hev.symm
        exact ⟨⟨_, hd.hasDerivWithinAt⟩, ⟨_, hd.hasDerivWithinAt⟩⟩
    · simp [ξ, φ]
  · rintro ⟨ξ, hξQ, _, hξ0, hd0⟩
    rw [mem_tangentFiber_iff]
    refine ⟨hX, fun i hi heq => ?_⟩
    have hcoord : ∀ k : Fin N, HasDerivWithinAt (fun s => ξ s k) (V k) (Set.Iic 0) 0 := by
      intro k
      have hk := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) k).hasFDerivAt.comp_hasDerivWithinAt
        0 hd0
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using hk
    have hsl : ∀ k : Fin N,
        Filter.Tendsto (slope (fun s => ξ s k) 0) (𝓝[Set.Iio 0] 0) (𝓝 (V k)) := by
      intro k
      have h := hasDerivWithinAt_iff_tendsto_slope.mp (hcoord k)
      simpa [Set.Iic_sdiff_right] using h
    have hdiff : Filter.Tendsto (fun s => slope (fun t => ξ t i) 0 s -
        slope (fun t => ξ t ⟨i.1 + 1, hi⟩) 0 s) (𝓝[Set.Iio 0] 0)
        (𝓝 (V i - V ⟨i.1 + 1, hi⟩)) := (hsl i).sub (hsl ⟨i.1 + 1, hi⟩)
    refine ge_of_tendsto hdiff ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_neg : s < 0 := Set.mem_Iio.mp hs
    have hmon := mem_fundamentalTable_iff.mp (hξQ s)
      (Fin.le_def.mpr (Nat.le_succ i.1) : i ≤ ⟨i.1 + 1, hi⟩)
    simp only [slope_def_field, sub_zero, hξ0, heq]
    have hpos : 0 ≤ (ξ s ⟨i.1 + 1, hi⟩ - ξ s i) / (-s) :=
      div_nonneg (sub_nonneg.mpr hmon) (by linarith)
    have heqdiv : (ξ s i - X ⟨i.1 + 1, hi⟩) / s -
        (ξ s ⟨i.1 + 1, hi⟩ - X ⟨i.1 + 1, hi⟩) / s =
        (ξ s ⟨i.1 + 1, hi⟩ - ξ s i) / (-s) := by
      field_simp [ne_of_lt hs_neg]
      ring
    linarith

/-- Interior consistency: for $X \in \mathcal{Q}^\circ$ and any $V \in \mathbb{R}^N$, there
exists a globally differentiable $\mathcal{Q}$-valued curve with $\xi(0) = X$ and
$\xi'(0) = V$. -/
theorem exists_curve_of_mem_interior {N : ℕ} {X : ConfigSpace N}
    (hX : X ∈ interior (fundamentalTable N)) (V : ConfigSpace N) :
    ∃ ξ : ℝ → ConfigSpace N,
      (∀ s : ℝ, ξ s ∈ fundamentalTable N) ∧
        (∀ s : ℝ, DifferentiableAt ℝ ξ s) ∧ ξ 0 = X ∧ HasDerivAt ξ V 0 := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_step_bound X V
  let φ : ℝ → ℝ := fun s => δ ^ 2 * s / (δ ^ 2 + s ^ 2)
  let ξ : ℝ → ConfigSpace N := fun s => X + φ s • V
  have hφ_deriv : ∀ s : ℝ,
      HasDerivAt φ ((δ ^ 2 * (δ ^ 2 - s ^ 2)) / (δ ^ 2 + s ^ 2) ^ 2) s := by
    intro s
    have hden : δ ^ 2 + s ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun t => δ ^ 2 * t) (δ ^ 2 * 1) s := (hasDerivAt_id s).const_mul (δ ^ 2)
    have hden' : HasDerivAt (fun t => δ ^ 2 + t ^ 2) (0 + (2 : ℕ) * s ^ (2 - 1)) s :=
      (hasDerivAt_const s (δ ^ 2)).fun_add (hasDerivAt_pow 2 s)
    have hdiv := hnum.fun_div hden' hden
    have hval : (δ ^ 2 * 1 * (δ ^ 2 + s ^ 2) - δ ^ 2 * s * (0 + (2 : ℕ) * s ^ (2 - 1))) /
        (δ ^ 2 + s ^ 2) ^ 2 = (δ ^ 2 * (δ ^ 2 - s ^ 2)) / (δ ^ 2 + s ^ 2) ^ 2 := by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [hden]
      ring
    rw [hval] at hdiv
    exact hdiv
  refine ⟨ξ, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [mem_fundamentalTable_iff]
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hXst : StrictMono X := by
        rwa [interior_fundamentalTable, Set.mem_ofPred_eq] at hX
      have hXlt : X i < X j := hXst hlt
      have hden_pos : 0 < δ ^ 2 + s ^ 2 := by positivity
      have hbound : |φ s| ≤ δ := by
        have h2 : 2 * (δ * |s|) ≤ δ ^ 2 + s ^ 2 := by
          have : 0 ≤ (δ - |s|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs s]
        rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hδpos)]
        nlinarith [abs_nonneg s]
      have hdiff : |φ s * (V i - V j)| ≤ X j - X i := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)).trans (hδ i j hlt hXlt)
      have hhi : φ s * V i - φ s * V j ≤ X j - X i := by
        have h2 := (abs_le.mp hdiff).2
        linarith
      simp only [ξ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  · intro s
    exact ((hasDerivAt_const s X).fun_add ((hφ_deriv s).smul_const V)).differentiableAt
  · simp [ξ, φ]
  · have h1 := (hasDerivAt_const 0 X).fun_add ((hφ_deriv 0).smul_const V)
    have hcoef : δ ^ 2 * (δ ^ 2 - (0 : ℝ) ^ 2) / (δ ^ 2 + (0 : ℝ) ^ 2) ^ 2 = 1 := by
      have hδne : δ ≠ 0 := ne_of_gt hδpos
      simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero]
      field_simp [hδne]
    rw [hcoef, one_smul, zero_add] at h1
    exact h1

/-- The shift map $S_r : \mathbb{R}^N \to \mathbb{R}^N$ preserves Lebesgue measure. -/
theorem measurePreserving_shiftMap (N : ℕ) (r : ℝ) :
    MeasurePreserving (shiftMap N r) volume volume := by
  rw [shiftMap_eq_add]
  exact measurePreserving_add_right volume (shiftVec N r)

/-- Each Weyl group action $g \in W$ preserves Lebesgue measure on $\mathbb{R}^N$. -/
theorem measurePreserving_weylAction (N : ℕ) (g : weylGroupA N) :
    MeasurePreserving (weylAction N g) volume volume :=
  (weylAction N g).measurePreserving

/-- Each permutation $\pi \in \mathfrak{s}(N)$ preserves Lebesgue measure on $\mathbb{R}^N$. -/
theorem measurePreserving_permAction {N : ℕ} (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (permAction π : ConfigSpace N → ConfigSpace N) volume volume := by
  rw [permAction_eq_weylAction]
  exact measurePreserving_weylAction N (permMulEquivWeylGroupA N π)

/-- The phase-space shear $(X, V) \mapsto (X + tV, V)$ preserves $2N$-dimensional Lebesgue
measure. -/
theorem measurePreserving_shear (N : ℕ) (t : ℝ) :
    MeasurePreserving (fun Z : ConfigSpace N × ConfigSpace N => (Z.1 + t • Z.2, Z.2))
      (volume.prod volume) (volume.prod volume) := by
  have hskew : MeasurePreserving
      (fun p : ConfigSpace N × ConfigSpace N => (p.1, p.2 + t • p.1))
      (volume.prod volume) (volume.prod volume) := by
    refine MeasurePreserving.skew_product
      (f := fun x : ConfigSpace N => x) (g := fun a b : ConfigSpace N => b + t • a)
      (MeasurePreserving.id (volume : Measure (ConfigSpace N))) ?_ ?_
    · exact (by fun_prop :
        Measurable (Function.uncurry fun a b : ConfigSpace N => b + t • a))
    · exact Filter.Eventually.of_forall fun V =>
        map_add_right_eq_self (volume : Measure (ConfigSpace N)) (t • V)
  have hswap : MeasurePreserving (Prod.swap : ConfigSpace N × ConfigSpace N →
      ConfigSpace N × ConfigSpace N) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hcomp := (hswap.comp hskew).comp hswap
  have heq : (fun Z : ConfigSpace N × ConfigSpace N => (Z.1 + t • Z.2, Z.2)) =
      (Prod.swap ∘ fun p : ConfigSpace N × ConfigSpace N => (p.1, p.2 + t • p.1)) ∘ Prod.swap := by
    funext ⟨X, V⟩
    rfl
  rw [heq]
  exact hcomp

/-- Each wall hyperplane $\Pi_{i,j}$ ($i \neq j$) has $N$-dimensional Lebesgue measure $0$. -/
theorem volume_wallHyperplane {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    volume (wallHyperplane N i j) = 0 := by
  have hofLp : MeasurePreserving (@WithLp.ofLp 2 (Fin N → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin N)
  let P : MvPolynomial (Fin N) ℝ := MvPolynomial.X i - MvPolynomial.X j
  have hP : P ≠ 0 := by
    intro h0
    have hev : MvPolynomial.eval (fun k : Fin N => if k = i then (1 : ℝ) else 0) P = 0 := by
      simp [h0]
    simp only [P, map_sub, MvPolynomial.eval_X, ↓reduceIte, hij.symm] at hev
    norm_num at hev
  have hpre : wallHyperplane N i j =
      (@WithLp.ofLp 2 (Fin N → ℝ)) ⁻¹' {x : Fin N → ℝ | MvPolynomial.eval x P = 0} := by
    ext X
    simp [P, sub_eq_zero]
  rw [hpre, hofLp.measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero P).nullMeasurableSet]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero P hP

/-- The hyperplane pencil $\Pi$ has $N$-dimensional Lebesgue measure $0$. -/
theorem volume_hyperplanePencil (N : ℕ) : volume (hyperplanePencil N) = 0 := by
  have heq : hyperplanePencil N =
      ⋃ (i : Fin N) (j : Fin N) (_ : i < j), wallHyperplane N i j := by
    ext Y
    simp
  rw [heq]
  refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => ?_
  exact volume_wallHyperplane (ne_of_lt hij)

/-- The boundary $\partial\mathcal{Q}$ has $N$-dimensional Lebesgue measure $0$. -/
theorem volume_tableBoundary (N : ℕ) : volume (tableBoundary N) = 0 := by
  have hsub : tableBoundary N ⊆ hyperplanePencil N := by
    intro X hX
    obtain ⟨_, i, hi, heq⟩ := mem_tableBoundary_iff_exists_adj.mp hX
    exact mem_hyperplanePencil_iff.mpr ⟨i, ⟨i.1 + 1, hi⟩, Nat.lt_succ_self i.1, heq⟩
  exact measure_mono_null hsub (volume_hyperplanePencil N)

end

end Papers.arxiv_2311_00446
