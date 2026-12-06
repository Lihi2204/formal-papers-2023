module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Deconinck, Karel Dekimpe,
   "Nielsen numbers of affine n-valued maps on nilmanifolds", arXiv:2304.04438,
   https://arxiv.org/abs/2304.04438. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.RegularValue
public import Papers.arxiv_2304_04438.AffineReidemeister

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Section 6: Nielsen Numbers of Affine $n$-Valued Maps on Nilmanifolds

Formalizes Section 6.0–6.2 (`main.tex`, lines 1226–1674) of
Charlotte Deconinck and Karel Dekimpe, *Nielsen numbers of affine $n$-valued maps on nilmanifolds*
(`arXiv:2304.04438v1`):

1. **Lemma 6.2 & Remark 6.3** (`irreducible_affine_common_endomorphism`): for an irreducible affine
   $n$-valued map, all lift-factors share a single Lie-group endomorphism $\varphi_1 = \dots =
   \varphi_n$.
2. **Lemma 6.4** (`bijective_mul_inv_of_det_one_sub_ne_zero`, `\label{psi bijective}`): if
   $\det(I - \varphi_*) \neq 0$, then $x \mapsto \varphi(x) x^{-1}$ is bijective on $G$.
3. **Lemma 6.5** (`exists_real_shift_ne_zero_on_intGrid`, `\label{epsilon}`), **Lemma 6.6**
   (`exists_lieExp_right_shift_no_fixedPoints`, `\label{alpha for eig 1}`), **Theorem 6.7**
   (`thm_nielsenNumber_eq_zero_of_det_eq_zero`, `\label{case 1}`), and **Remark 6.8**
   (`reidemeisterNumber_eq_top_and_index_zero_of_det_eq_zero`).
4. **Lemma 6.9** (`fixedPointClass_singleton_of_det_ne_zero`), **Lemma 6.10 & Remark 6.11**
   (`fixedPointClass_index_eq_sign_det_of_det_ne_zero`), and **Theorem 6.12**
   (`thm_nielsenNumber_irreducible_of_det_ne_zero`, `\label{case 2}`).
5. **Theorem 6.13** (`thm_main_affine_reidemeister_and_nielsen`, `\label{hoofdformule}`): for every
   affine $n$-valued map $f$ on $N \backslash G$ with basic lifting
   $\bar{f}^* = (g_1 \varphi_1, \dots, g_n \varphi_n)$,
   $$R(f) = \sum_{i=1}^n |\det(I - \varphi_{i*})|_\infty, \qquad
     N(f) = \sum_{i=1}^n |\det(I - \varphi_{i*})|,$$
   and $R(f) < \infty \implies R(f) = N(f)$.
-/

@[expose] public section

open ContinuousMap ENNReal Filter Function Manifold Metric Set TopologicalSpace Topology
  PaperLib.Topology
open CoveringOrbitConfigurationSpace
open scoped ContDiff Manifold Matrix Pointwise commutatorElement

namespace Papers.arxiv_2304_04438

/-! ### 1. Orbit Configuration Descent, Lemma 6.2, Remark 6.3, and Lemma 6.4 -/

section DescentAndPreliminaries

/-- Quotient descent of an orbit configuration map $L : G \to F_n(G, N)$ satisfying
$\forall \gamma \in N, \forall x \in G, (L(\gamma x)).\mathrm{proj} = (L(x)).\mathrm{proj}$ to a
continuous $n$-valued map $f : N \backslash G \to D_n(N \backslash G)$ with
$\mathrm{proj} \circ L = f \circ p$. -/
noncomputable def descendOrbitLift {G : Type*} [Group G] [TopologicalSpace G]
    (N : Subgroup G) {n : ℕ} (L : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hinv : ∀ (γ : N) (x : G), (L (γ.1 * x)).proj = (L x).proj) :
    nValuedMap (NilmanifoldSpace N) n where
  toFun := Quotient.lift (s := MulAction.orbitRel N G) (fun x ↦ (L x).proj)
    fun x y ⟨γ, hγ⟩ ↦ by dsimp only at hγ ⊢; rw [← hγ]; exact hinv γ y
  continuous_toFun := Continuous.quotient_lift ((continuous_proj continuous_quot_mk).comp
    L.continuous) _

@[simp] theorem descendOrbitLift_proj {G : Type*} [Group G] [TopologicalSpace G]
    (N : Subgroup G) {n : ℕ} (L : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hinv : ∀ (γ : N) (x : G), (L (γ.1 * x)).proj = (L x).proj) :
    proj ∘ L = descendOrbitLift N L hinv ∘ nilmanifoldProj N :=
  rfl

/-- Quotient descent of an $N$-equivariant homotopy $L : [0, 1] \times G \to F_n(G, N)$ to a
continuous map $[0, 1] \times (N \backslash G) \to D_n(N \backslash G)$. -/
noncomputable def descendOrbitHomotopy {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) {n : ℕ}
    (L : C(unitInterval × G, orbitConfigSpace (nilmanifoldProj N) n))
    (hinv : ∀ (t : unitInterval) (γ : N) (x : G), (L (t, γ.1 * x)).proj = (L (t, x)).proj) :
    C(unitInterval × NilmanifoldSpace N, unorderedConfigSpace (NilmanifoldSpace N) n) := by
  have hq : IsQuotientMap (Prod.map (id : unitInterval → unitInterval) (nilmanifoldProj N)) :=
    (IsOpenQuotientMap.id.prodMap (LieGroup.Nilmanifold.isOpenQuotientMap_mk N)).isQuotientMap
  refine ⟨fun q ↦ Quotient.liftOn q.2 (fun x ↦ (L (q.1, x)).proj)
      fun x y ⟨γ, hγ⟩ ↦ by dsimp only at hγ ⊢; rw [← hγ]; exact hinv q.1 γ y, ?_⟩
  rw [hq.continuous_iff]
  exact (continuous_proj continuous_quot_mk).comp L.continuous

section OrbitDecomposition

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [ConnectedSpace G] (N : Subgroup G) [DiscreteTopology N]

/-- **Lemma 6.2 & Remark 6.3** (`main.tex`, lines 1228–1255): if an affine $n$-valued map $f$ on a
nilmanifold $N \backslash G$ is irreducible, then there is a single $\sigma$-orbit (`orbitSize = n`)
and all affine lift-factors $\bar{f}^*_i = (g_i, \varphi_i)$ have the same Lie-group endomorphism
$\varphi_i = \varphi_j$. -/
theorem irreducible_affine_common_endomorphism {n : ℕ}
    {f : nValuedMap (NilmanifoldSpace N) n} (hf_irr : IsIrreducible f)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (g : Fin n → G) (φ : Fin n → (G →* G))
    (hF_aff : ∀ (i : Fin n) (x : G), F x i = g i * φ i x) :
    let hp := nilmanifoldCovering N
    Subsingleton (Quotient (permOrbitSetoid hp f F hF)) ∧ ∀ i j : Fin n, φ i = φ j := by
  let hp := nilmanifoldCovering N
  have _ : NeZero n := ⟨hf_irr.pos.ne'⟩
  have hsub : Subsingleton (Quotient (permOrbitSetoid hp f F hF)) := by
    refine ⟨fun O₁ O₂ ↦ by_contra fun hne ↦ ?_⟩
    have hsum := sum_orbitSize_eq hp f F hF
    classical
    have _ : Finite (Quotient (permOrbitSetoid hp f F hF)) := Quotient.finite _
    cases nonempty_fintype (Quotient (permOrbitSetoid hp f F hF))
    rw [finsum_eq_sum_of_fintype] at hsum
    have hlt : orbitSize hp f F hF O₁ < n := by
      have hpair : orbitSize hp f F hF O₁ + orbitSize hp f F hF O₂ ≤ n :=
        calc orbitSize hp f F hF O₁ + orbitSize hp f F hF O₂
          _ = ∑ x ∈ ({O₁, O₂} : Finset _), orbitSize hp f F hF x := (Finset.sum_pair hne).symm
          _ ≤ ∑ x, orbitSize hp f F hF x := Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
          _ = n := hsum
      have hpos₂ := pos_orbitSize hp f F hF O₂
      omega
    exact (isIrreducible_iff f).mp hf_irr (orbitSize hp f F hF O₁)
      (pos_orbitSize hp f F hF O₁) hlt (irreducibleSubmap hp f F hF O₁)
      (isSubmap_irreducibleSubmap hp f F hF O₁)
  refine ⟨hsub, fun i j ↦ affine_endomorphism_eq_of_permOrbit N f F hF (hF_aff i) (hF_aff j) ?_⟩
  exact Quotient.exact (Subsingleton.elim (Quotient.mk (permOrbitSetoid hp f F hF) i)
    (Quotient.mk (permOrbitSetoid hp f F hF) j))

/-- Canonical lifting of the Staecker irreducible component `irreducibleSubmap` showing that each
irreducible component of an affine $n$-valued map is itself an affine $n_O$-valued map whose
lift-factors all share the endomorphism $\varphi(O.\mathrm{out})$. -/
noncomputable def affineIrreducibleLift {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (O : Quotient (permOrbitSetoid (nilmanifoldCovering N) f F hF)) :
    C(G, orbitConfigSpace (nilmanifoldProj N) (orbitSize (nilmanifoldCovering N) f F hF O)) :=
  let hp := nilmanifoldCovering N
  let e := (Finite.equivFin (Dynamics.orbitIndex hp f F hF O)).symm
  ⟨fun x ↦ ⟨fun j ↦ F x (e j).1, fun _ _ hEq ↦ e.injective <| Subtype.ext <|
      (F x).injective_comp hEq⟩,
    CoveringOrbitConfigurationSpace.continuous_iff.mpr fun j ↦
      (CoveringOrbitConfigurationSpace.continuous_eval (e j).1).comp F.continuous⟩

theorem affineIrreducibleLift_proj {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (O : Quotient (permOrbitSetoid (nilmanifoldCovering N) f F hF)) :
    proj ∘ affineIrreducibleLift N f F hF O =
      irreducibleSubmap (nilmanifoldCovering N) f F hF O ∘ nilmanifoldProj N := by
  let hp := nilmanifoldCovering N
  let e := (Finite.equivFin (Dynamics.orbitIndex hp f F hF O)).symm
  funext x
  apply UnorderedConfigurationSpace.support_ext
  rw [Function.comp_apply, Function.comp_apply, support_irreducibleSubmap,
    Dynamics.support_orbitSubmap_comp, support_proj]
  exact (e.surjective.range_comp (fun i : Dynamics.orbitIndex hp f F hF O ↦
    nilmanifoldProj N (F x i.1)))

end OrbitDecomposition

/-- **Lemma 6.4** (`arXiv:2304.04438v1`, `\label{psi bijective}`, pp. 23–24): if $\varphi$ is a
continuous endomorphism of a connected, simply connected nilpotent Lie group $G$ whose differential
$\varphi_*$ does not have eigenvalue $1$ ($\det(I - \varphi_*) \neq 0$), then
$\psi : G \to G$, $x \mapsto \varphi(x) x^{-1}$ is bijective. -/
theorem bijective_mul_inv_of_det_one_sub_ne_zero {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (φ : G →* G) (hφ : Continuous φ)
    (hdet : LinearMap.det
      (LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap) ≠ 0) :
    Function.Bijective (fun x : G ↦ φ x * x⁻¹) :=
  PaperLib.LieGroup.bijective_mul_inv_of_det_one_sub_ne_zero_of_isNilpotent d G φ hφ hdet

end DescentAndPreliminaries

/-! ### 2. Section 6.1: Eigenvalue $1$ Case (`main.tex`, lines 1341–1574) -/

section EigenvalueOneCase

/-- **Lemma 6.5** (`arXiv:2304.04438v1`, `\label{epsilon}`, p. 24): for any finite collection of
maps $h_i : \mathbb{R}^K \to \mathbb{R}$ ($i \in \mathrm{Fin}\,l$), there exists $\epsilon \in
\mathbb{R}$ such that $h_i(z_1, \dots, z_K) + \epsilon \neq 0$ for all $i \in \mathrm{Fin}\,l$ and
all $z \in \mathbb{Z}^K$. -/
theorem exists_real_shift_ne_zero_on_intGrid {l K : ℕ}
    (h : Fin l → (Fin K → ℝ) → ℝ) :
    ∃ ε : ℝ, ∀ (i : Fin l) (z : Fin K → ℤ), h i (fun j ↦ (z j : ℝ)) + ε ≠ 0 := by
  let A : Set ℝ := ⋃ i : Fin l, Set.range (fun z : Fin K → ℤ ↦ h i (fun j ↦ (z j : ℝ)))
  have hA_cnt : A.Countable := Set.countable_iUnion fun _ ↦ Set.countable_range _
  have huniv_not_cnt : ¬ (Set.univ : Set ℝ).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_univ_real]
    exact not_le.mpr Cardinal.aleph0_lt_continuum
  have hex_r : ∃ r : ℝ, r ∉ A := by
    by_contra hall; push Not at hall
    exact huniv_not_cnt ((Set.eq_univ_of_forall hall) ▸ hA_cnt)
  obtain ⟨r, hrA⟩ := hex_r
  refine ⟨-r, fun i z hEq ↦ hrA ?_⟩
  have hr : h i (fun j ↦ (z j : ℝ)) = r := by linarith
  exact Set.mem_iUnion.mpr ⟨i, z, hr⟩

section MalcevPrefixHelpers

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
  [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
  {N : Subgroup G} (B : AdaptedMalcevData d G N)

private lemma exists_block_of_lt_cut {l : ℕ} {r : Fin d} (hr : r.1 < B.cut l) :
    ∃ p : ℕ, 1 ≤ p ∧ p < l ∧ B.cut p ≤ r.1 ∧ r.1 < B.cut (p + 1) := by
  have hl_gt1 : 1 < l := by
    by_contra hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (not_lt.mp hle) with rfl | rfl
    · simp [B.cut_zero] at hr
    · simp [B.cut_one] at hr
  let S := (Finset.Ico 1 l).filter (fun p ↦ B.cut p ≤ r.1)
  have h1 : 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨le_rfl, hl_gt1⟩, by rw [B.cut_one]; exact Nat.zero_le _⟩
  let p := S.max' ⟨1, h1⟩
  have hp_mem := Finset.max'_mem S ⟨1, h1⟩
  have hp_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1
  have hp_le : B.cut p ≤ r.1 := (Finset.mem_filter.mp hp_mem).2
  refine ⟨p, hp_Ico.1, hp_Ico.2, hp_le, ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp_Ico.2) with hEq | hlt
  · have hsucc : p + 1 = l := hEq
    rwa [hsucc]
  · by_contra hge
    exact absurd (Finset.le_max' S (p + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, not_lt.mp hge⟩)) (Nat.not_succ_le_self p)

private lemma coordPsi_mul_congr_lt_cut {l : ℕ} {x₁ x₂ y₁ y₂ : G}
    (hx : ∀ a : Fin d, a.1 < B.cut l → B.coordPsi x₁ a = B.coordPsi x₂ a)
    (hy : ∀ a : Fin d, a.1 < B.cut l → B.coordPsi y₁ a = B.coordPsi y₂ a)
    {r : Fin d} (hr : r.1 < B.cut l) :
    B.coordPsi (x₁ * y₁) r = B.coordPsi (x₂ * y₂) r := by
  obtain ⟨p, hp1, hpl, hpr, hrp1⟩ := exists_block_of_lt_cut B hr
  obtain ⟨pmul, -, hpmul⟩ := (thm_adaptedMalcevBasis_poly B).2.1 p hp1
  have hcut_le : B.cut p ≤ B.cut l := B.cut_mono hpl.le
  let rB : B.blockIdx p := ⟨r, hpr, hrp1⟩
  have h1 := hpmul (B.coordPsi x₁) (B.coordPsi y₁) rB
  have h2 := hpmul (B.coordPsi x₂) (B.coordPsi y₂) rB
  rw [B.malcevCoordInv_coordPsi, B.malcevCoordInv_coordPsi] at h1 h2
  change B.coordPsi (x₁ * y₁) rB.1 = B.coordPsi (x₂ * y₂) rB.1
  rw [h1, h2, hx r hr, hy r hr]
  congr 1; refine congrArg (fun f ↦ MvPolynomial.eval₂ (algebraMap ℚ ℝ) f (pmul rB)) (funext ?_)
  rintro (a | a) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
  · exact hx ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le p)⟩ (lt_of_lt_of_le a.2 hcut_le)
  · exact hy ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le p)⟩ (lt_of_lt_of_le a.2 hcut_le)

private lemma coordPsi_end_congr_lt_cut (φ : G →* G) (hφ : Continuous φ) {l : ℕ} {x₁ x₂ : G}
    (hx : ∀ a : Fin d, a.1 < B.cut l → B.coordPsi x₁ a = B.coordPsi x₂ a)
    {r : Fin d} (hr : r.1 < B.cut l) :
    B.coordPsi (φ x₁) r = B.coordPsi (φ x₂) r := by
  obtain ⟨p, hp1, hpl, hpr, hrp1⟩ := exists_block_of_lt_cut B hr
  obtain ⟨P, hP⟩ := ((thm_lieAlgebra_malcev_poly B).2.2.2 φ hφ p hp1).1
  have hcut_le : B.cut (p + 1) ≤ B.cut l := B.cut_mono hpl
  have hcut_p : B.cut p ≤ B.cut l := B.cut_mono hpl.le
  let rB : B.blockIdx p := ⟨r, hpr, hrp1⟩
  have h1 := hP (B.coordPsi x₁) rB
  have h2 := hP (B.coordPsi x₂) rB
  rw [B.malcevCoordInv_coordPsi] at h1 h2
  change B.coordPsi (φ x₁) rB.1 = B.coordPsi (φ x₂) rB.1
  rw [h1, h2]
  congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ congrArg _ (hx a.1 (lt_of_lt_of_le a.2.2 hcut_le))
  · refine congrArg (MvPolynomial.eval · (P rB)) (funext fun a ↦ ?_)
    exact hx ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le p)⟩ (lt_of_lt_of_le a.2 hcut_p)

private lemma coordPsi_leftMul_sub_of_eq_lt_cut {l : ℕ} (hl : 1 ≤ l) (u x₁ x₂ : G)
    (hx : ∀ a : Fin d, a.1 < B.cut l → B.coordPsi x₁ a = B.coordPsi x₂ a)
    (r : B.blockIdx l) :
    B.coordPsi (u * x₁) r.1 - B.coordPsi (u * x₂) r.1 =
      B.coordPsi x₁ r.1 - B.coordPsi x₂ r.1 := by
  obtain ⟨pmul, -, hpmul⟩ := (thm_adaptedMalcevBasis_poly B).2.1 l hl
  have h1 := hpmul (B.coordPsi u) (B.coordPsi x₁) r
  have h2 := hpmul (B.coordPsi u) (B.coordPsi x₂) r
  rw [B.malcevCoordInv_coordPsi, B.malcevCoordInv_coordPsi] at h1
  rw [B.malcevCoordInv_coordPsi, B.malcevCoordInv_coordPsi] at h2
  have hev : MvPolynomial.eval₂ (algebraMap ℚ ℝ)
      (Sum.elim (fun a : Fin (B.cut l) ↦ B.coordPsi u ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le l)⟩)
        (fun a : Fin (B.cut l) ↦ B.coordPsi x₁ ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le l)⟩)) (pmul r) =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ)
      (Sum.elim (fun a : Fin (B.cut l) ↦ B.coordPsi u ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le l)⟩)
        (fun a : Fin (B.cut l) ↦ B.coordPsi x₂ ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le l)⟩)) (pmul r) :=
    congrArg (fun f ↦ MvPolynomial.eval₂ (algebraMap ℚ ℝ) f (pmul r)) (funext fun s ↦ by
      rcases s with a | a
      · rfl
      · exact hx ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le l)⟩ a.2)
  rw [h1, h2, hev]; ring

private lemma coordPsi_affine_sub_of_eq_lt_cut {l : ℕ} (hl : 1 ≤ l)
    (u : G) (φ : G →* G) (hφ : Continuous φ) (x₁ x₂ : G)
    (hx : ∀ a : Fin d, a.1 < B.cut l → B.coordPsi x₁ a = B.coordPsi x₂ a)
    (r : B.blockIdx l) :
    B.coordPsi (u * φ x₁) r.1 - B.coordPsi (u * φ x₂) r.1 =
      ∑ a : B.blockIdx l,
        B.inducedBlockMatrix φ hφ l r a * (B.coordPsi x₁ a.1 - B.coordPsi x₂ a.1) := by
  have hφ_lt : ∀ a : Fin d, a.1 < B.cut l → B.coordPsi (φ x₁) a = B.coordPsi (φ x₂) a :=
    fun a ha ↦ coordPsi_end_congr_lt_cut B φ hφ hx ha
  rw [coordPsi_leftMul_sub_of_eq_lt_cut B hl u (φ x₁) (φ x₂) hφ_lt r]
  obtain ⟨P, hP⟩ := ((thm_lieAlgebra_malcev_poly B).2.2.2 φ hφ l hl).1
  have h1 := hP (B.coordPsi x₁) r
  have h2 := hP (B.coordPsi x₂) r
  rw [B.malcevCoordInv_coordPsi] at h1 h2
  have hev : MvPolynomial.eval
      (fun a : Fin (B.cut l) ↦ B.coordPsi x₁ ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le l)⟩) (P r) =
      MvPolynomial.eval
      (fun a : Fin (B.cut l) ↦ B.coordPsi x₂ ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le l)⟩) (P r) :=
    congrArg (MvPolynomial.eval · (P r)) (funext fun a ↦
      hx ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le l)⟩ a.2)
  rw [h1, h2, hev]
  simp only [mul_sub, Finset.sum_sub_distrib]; ring

end MalcevPrefixHelpers

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
  [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
  (N : Subgroup G) [N.IsUniformLattice]

/-- **Lemma 6.6** (`arXiv:2304.04438v1`, `\label{alpha for eig 1}`, pp. 24–26, in strong Lie-algebra
form): if $\varphi \in \mathrm{End}(G)$ is continuous with $\det(I - \varphi_*) = 0$ and
$g_1, \dots, g_n \in G$, then there exists $w \in \mathfrak{g}$ (hence $\alpha = \exp(w) \in G$ with
one-parameter subgroup $\alpha^t = \exp(t w)$) such that $g_k \varphi(x) \exp(w) \neq \gamma x$ for
all $x \in G$, $\gamma \in N$, and $k \in \mathrm{Fin}\,n$. -/
theorem exists_lieExp_right_shift_no_fixedPoints {n : ℕ}
    (φ : G →* G) (hφ : Continuous φ)
    (hdet0 : LinearMap.det
      (LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap) = 0)
    (g : Fin n → G) :
    ∃ w : LeftInvariantDerivation (𝓡 d) G,
      ∀ (x : G) (γ : N) (k : Fin n), g k * φ x * lieExp (I := 𝓡 d) w ≠ γ.1 * x := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | _hn_pos
  · exact ⟨0, fun _ _ k ↦ Fin.elim0 k⟩
  obtain ⟨B⟩ := exists_adaptedMalcevData d G N
  let c := posNilpotencyClass N
  have hc_pos : 1 ≤ c := le_max_left 1 _
  have hc_le : Group.nilpotencyClass N ≤ c := le_max_right 1 _
  have hprod0 : ∏ s : Fin c, Matrix.det (1 - B.inducedBlockMatrix φ hφ (s.1 + 1)) = 0 := by
    rw [← det_one_sub_differentialEnd_eq_prod_blocks B φ hφ hc_pos hc_le]
    exact hdet0
  obtain ⟨s₀, -, hs₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hex_l : ∃ l : ℕ, 1 ≤ l ∧ l ≤ c ∧ Matrix.det (1 - B.inducedBlockMatrix φ hφ l) = 0 :=
    ⟨s₀.1 + 1, Nat.succ_pos _, by omega, hs₀⟩
  let l₀ := Nat.find hex_l
  obtain ⟨hl₀_pos, _, hl₀_det⟩ := Nat.find_spec hex_l
  have hl₀_min : ∀ p : ℕ, 1 ≤ p → p < l₀ → Matrix.det (1 - B.inducedBlockMatrix φ hφ p) ≠ 0 :=
    fun p hp1 hlt hp0 ↦ Nat.find_min hex_l hlt ⟨hp1, le_trans hlt.le (Nat.find_spec hex_l).2.1, hp0⟩
  -- Step 1: Prefix uniqueness on coordinates `< B.cut l₀`
  have hprefix_uniq : ∀ (k : Fin n) (γ : G) (x₁ x₂ : G),
      (∀ r : Fin d, r.1 < B.cut l₀ → B.coordPsi (g k * φ x₁) r = B.coordPsi (γ * x₁) r) →
      (∀ r : Fin d, r.1 < B.cut l₀ → B.coordPsi (g k * φ x₂) r = B.coordPsi (γ * x₂) r) →
      ∀ r : Fin d, r.1 < B.cut l₀ → B.coordPsi x₁ r = B.coordPsi x₂ r := by
    intro k γ x₁ x₂ hx₁ hx₂
    have hstep : ∀ m : ℕ, m ≤ l₀ → ∀ r : Fin d, r.1 < B.cut m →
        B.coordPsi x₁ r = B.coordPsi x₂ r := by
      intro m; induction m with
      | zero => intro _ r hr; simp [B.cut_zero] at hr
      | succ m ih =>
        intro hm_le r hr
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
        · simp [B.cut_one] at hr
        have hm_lt : m < l₀ := lt_of_lt_of_le (Nat.lt_succ_self m) hm_le
        have hprev : ∀ a : Fin d, a.1 < B.cut m → B.coordPsi x₁ a = B.coordPsi x₂ a :=
          ih (le_trans (Nat.le_succ m) hm_le)
        by_cases hrm : r.1 < B.cut m
        · exact hprev r hrm
        let v : B.blockIdx m → ℝ := fun a ↦ B.coordPsi x₁ a.1 - B.coordPsi x₂ a.1
        have hmulVec0 : (1 - B.inducedBlockMatrix φ hφ m) *ᵥ v = 0 := by
          ext b
          have hb_lt : b.1.1 < B.cut l₀ := lt_of_lt_of_le b.2.2 (B.cut_mono hm_lt)
          have haff := coordPsi_affine_sub_of_eq_lt_cut B hm_pos (g k) φ hφ x₁ x₂ hprev b
          have hmul := coordPsi_leftMul_sub_of_eq_lt_cut B hm_pos γ x₁ x₂ hprev b
          have heq_b : B.coordPsi (g k * φ x₁) b.1 - B.coordPsi (g k * φ x₂) b.1 =
              B.coordPsi (γ * x₁) b.1 - B.coordPsi (γ * x₂) b.1 := by
            rw [hx₁ b.1 hb_lt, hx₂ b.1 hb_lt]
          rw [haff, hmul] at heq_b
          simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
            sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, v]
          linarith
        have hv0 : v = 0 := by
          let A_m := 1 - B.inducedBlockMatrix φ hφ m
          have hdet_u : IsUnit A_m.det := Ne.isUnit (hl₀_min m hm_pos hm_lt)
          calc v = (1 : Matrix (B.blockIdx m) (B.blockIdx m) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
            _ = (A_m⁻¹ * A_m) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hdet_u]
            _ = A_m⁻¹ *ᵥ (A_m *ᵥ v) := (Matrix.mulVec_mulVec v A_m⁻¹ A_m).symm
            _ = A_m⁻¹ *ᵥ 0 := by rw [hmulVec0]
            _ = 0 := Matrix.mulVec_zero A_m⁻¹
        have hrb := congrFun hv0 ⟨r, not_lt.mp hrm, hr⟩
        dsimp only [v, Pi.zero_apply] at hrb; linarith
    exact hstep l₀ le_rfl
  -- Step 2: Left kernel covector `ξ` on block `l₀`
  have hdetT : Matrix.det (1 - B.inducedBlockMatrix φ hφ l₀)ᵀ = 0 := by
    rw [Matrix.det_transpose]; exact hl₀_det
  obtain ⟨ξ, hξ_ne, hξ_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hex_r₁ : ∃ r₁ : B.blockIdx l₀, ξ r₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hξ_ne (funext hall)
  obtain ⟨r₁, hξ_r₁⟩ := hex_r₁
  -- Step 3: Prefix selector `x₀(k, γ)` and integer grid functions `h_k(z)`
  let gammaOf (z : Fin d → ℝ) : G := QuotientGroup.malcevCoordInv B.basis z
  let x₀ (k : Fin n) (z : Fin d → ℝ) : G :=
    if hex : ∃ x : G, ∀ r : Fin d, r.1 < B.cut l₀ →
        B.coordPsi (g k * φ x) r = B.coordPsi (gammaOf z * x) r
    then hex.choose else 1
  let h_grid : Fin n → (Fin d → ℝ) → ℝ := fun k z ↦
    (ξ r₁)⁻¹ * ∑ r : B.blockIdx l₀,
      ξ r * (B.coordPsi (g k * φ (x₀ k z)) r.1 - B.coordPsi (gammaOf z * x₀ k z) r.1)
  obtain ⟨ε, hε⟩ := exists_real_shift_ne_zero_on_intGrid h_grid
  let w : LeftInvariantDerivation (𝓡 d) G := ε • B.basis r₁.1
  let α : G := lieExp (I := 𝓡 d) w
  -- Coordinates of `α = lieExp (ε • B.basis r₁.1)` below `cut (l₀ + 1)`
  have hα_lcs : α ∈ lcsGroup G l₀ := by
    rw [← SetLike.mem_coe, ← lieExp_lieAlgebraLCS_eq_groupLCS d G l₀]
    refine ⟨w, ?_, rfl⟩
    change w ∈ (lieAlgebraLCS d G l₀).toSubmodule
    rw [B.adapt l₀]
    exact Submodule.smul_mem _ ε (QuotientGroup.basis_mem_malcevTailSpan B.basis r₁.2.1)
  have hα_lt : ∀ a : Fin d, a.1 < B.cut l₀ → B.coordPsi α a = 0 :=
    (B.mem_lcsGroup_iff_coordPsi l₀ α).mp hα_lcs
  have h1_coord : B.coordPsi (1 : G) = 0 := by
    rw [← QuotientGroup.malcevCoordInv_zero B.basis, B.coordPsi_malcevCoordInv]
  have hα_blk : ∀ r : B.blockIdx l₀,
      B.coordPsi α r.1 = if r = r₁ then ε else 0 := fun r ↦ by
    obtain ⟨rPoly, hrPoly⟩ := (thm_lieAlgebra_malcev_poly B).2.1 l₀ hl₀_pos
    let v_ε : Fin d → ℝ := Pi.single (M := fun _ : Fin d ↦ ℝ) r₁.1 ε
    have hw_sum : w = ∑ a : Fin d, v_ε a • B.lieGen a := by
      rw [Fintype.sum_eq_single r₁.1 fun a ha ↦ by simp [v_ε, Pi.single_eq_of_ne ha]]
      simp [w, v_ε, B.lieGen_def]
    have hα_eq := hrPoly v_ε r
    have h0_eq := hrPoly 0 r
    simp only [zero_smul, Finset.sum_const_zero, lieExp_zero, h1_coord, Pi.zero_apply,
      zero_add] at h0_eq
    have hev_eq : MvPolynomial.eval
        (fun a : Fin (B.cut l₀) ↦ v_ε ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le l₀)⟩)
        (rPoly r) =
        MvPolynomial.eval (fun _ : Fin (B.cut l₀) ↦ (0 : ℝ)) (rPoly r) :=
      congrArg (MvPolynomial.eval · (rPoly r)) (funext fun a ↦ by
        have hne : (⟨a.1, lt_of_lt_of_le a.2 (B.cut_le l₀)⟩ : Fin d) ≠ r₁.1 := fun hv ↦ by
          have hval : a.1 = r₁.1.1 := congrArg Fin.val hv
          exact absurd (hval ▸ a.2) (not_lt.mpr r₁.2.1)
        dsimp only [v_ε]; exact Pi.single_eq_of_ne (M := fun _ : Fin d ↦ ℝ) hne ε)
    change B.coordPsi (lieExp (I := 𝓡 d) w) r.1 = _
    rw [hw_sum, hα_eq, hev_eq, ← h0_eq, add_zero]
    dsimp only [v_ε]
    by_cases hrr₁ : r = r₁
    · subst hrr₁; simp
    · simp [hrr₁, show r.1 ≠ r₁.1 from fun hv ↦ hrr₁ (Subtype.ext hv)]
  -- Step 4: Contradiction from any hypothetical solution `g k * φ x * α = γ.1 * x`
  refine ⟨w, fun x γ k hEq ↦ ?_⟩
  have hγ_mem : γ.1 ∈ (N : Set G) := γ.2
  rw [B.lattice_eq] at hγ_mem
  obtain ⟨_, ⟨z, rfl⟩, hγ_eq⟩ := hγ_mem
  have hγ_gamma : γ.1 = gammaOf (fun j ↦ (z j : ℝ)) := hγ_eq.symm
  have hmul_α_lt : ∀ r : Fin d, r.1 < B.cut l₀ →
      B.coordPsi (g k * φ x * α) r = B.coordPsi (g k * φ x) r := fun r hr ↦ by
    have := coordPsi_mul_congr_lt_cut B (l := l₀) (x₁ := g k * φ x) (x₂ := g k * φ x)
      (y₁ := α) (y₂ := 1) (fun _ _ ↦ rfl)
      (fun a ha ↦ by rw [hα_lt a ha, h1_coord]; rfl) hr
    rwa [mul_one] at this
  have hx_pref : ∀ r : Fin d, r.1 < B.cut l₀ →
      B.coordPsi (g k * φ x) r = B.coordPsi (gammaOf (fun j ↦ (z j : ℝ)) * x) r := fun r hr ↦ by
    rw [← hmul_α_lt r hr, hEq, hγ_gamma]
  have hex_x₀ : ∃ y : G, ∀ r : Fin d, r.1 < B.cut l₀ →
      B.coordPsi (g k * φ y) r = B.coordPsi (gammaOf (fun j ↦ (z j : ℝ)) * y) r := ⟨x, hx_pref⟩
  have hx₀_pref : ∀ r : Fin d, r.1 < B.cut l₀ →
      B.coordPsi (g k * φ (x₀ k (fun j ↦ (z j : ℝ)))) r =
        B.coordPsi (gammaOf (fun j ↦ (z j : ℝ)) * x₀ k (fun j ↦ (z j : ℝ))) r := by
    dsimp only [x₀]; simp only [hex_x₀, ↓reduceDIte]; exact hex_x₀.choose_spec
  have hxx₀_lt : ∀ r : Fin d, r.1 < B.cut l₀ →
      B.coordPsi x r = B.coordPsi (x₀ k (fun j ↦ (z j : ℝ))) r :=
    hprefix_uniq k (gammaOf (fun j ↦ (z j : ℝ))) x (x₀ k (fun j ↦ (z j : ℝ))) hx_pref hx₀_pref
  have hmul_α_blk : ∀ r : B.blockIdx l₀,
      B.coordPsi (g k * φ x * α) r.1 =
        B.coordPsi (g k * φ x) r.1 + (if r = r₁ then ε else 0) := fun r ↦ by
    have hsub := coordPsi_leftMul_sub_of_eq_lt_cut B hl₀_pos (g k * φ x) α 1
      (fun a ha ↦ by rw [hα_lt a ha, h1_coord]; rfl) r
    rw [mul_one, hα_blk r, h1_coord, Pi.zero_apply, sub_zero] at hsub
    linarith
  have hcovec : ∀ v : B.blockIdx l₀ → ℝ,
      ∑ r : B.blockIdx l₀,
        ξ r * ((∑ a : B.blockIdx l₀, B.inducedBlockMatrix φ hφ l₀ r a * v a) - v r) = 0 := by
    intro v
    have hdot : ∑ a : B.blockIdx l₀, ((1 - B.inducedBlockMatrix φ hφ l₀)ᵀ *ᵥ ξ) a * v a = 0 := by
      rw [hξ_ker]; simp
    have hid : (∑ r : B.blockIdx l₀,
          ξ r * ((∑ a : B.blockIdx l₀, B.inducedBlockMatrix φ hφ l₀ r a * v a) - v r)) =
        -(∑ a : B.blockIdx l₀, ((1 - B.inducedBlockMatrix φ hφ l₀)ᵀ *ᵥ ξ) a * v a) := by
      have h1 : (∑ r : B.blockIdx l₀,
            ξ r * ((∑ a : B.blockIdx l₀, B.inducedBlockMatrix φ hφ l₀ r a * v a) - v r)) =
          (∑ a : B.blockIdx l₀, ∑ r : B.blockIdx l₀,
            ξ r * (B.inducedBlockMatrix φ hφ l₀ r a * v a)) -
            ∑ a : B.blockIdx l₀, ξ a * v a := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
      have h2 : (∑ a : B.blockIdx l₀, ((1 - B.inducedBlockMatrix φ hφ l₀)ᵀ *ᵥ ξ) a * v a) =
          (∑ a : B.blockIdx l₀, ξ a * v a) -
            ∑ a : B.blockIdx l₀, ∑ r : B.blockIdx l₀,
              ξ r * (B.inducedBlockMatrix φ hφ l₀ r a * v a) := by
        have hmv : ∀ a : B.blockIdx l₀, ((1 - B.inducedBlockMatrix φ hφ l₀)ᵀ *ᵥ ξ) a * v a =
            ξ a * v a - ∑ r : B.blockIdx l₀, ξ r * (B.inducedBlockMatrix φ hφ l₀ r a * v a) := by
          intro a
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
            Matrix.one_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
        simp_rw [hmv, Finset.sum_sub_distrib]
      rw [h1, h2]; ring
    rw [hid, hdot, neg_zero]
  let zR : Fin d → ℝ := fun j ↦ (z j : ℝ)
  have hsum_eq : ∑ r : B.blockIdx l₀,
      ξ r * (B.coordPsi (g k * φ x * α) r.1 - B.coordPsi (gammaOf zR * x) r.1) = 0 := by
    dsimp only [zR]; rw [hEq, hγ_gamma]; simp
  have hterm : ∀ r : B.blockIdx l₀,
      B.coordPsi (g k * φ x * α) r.1 - B.coordPsi (gammaOf zR * x) r.1 =
        (B.coordPsi (g k * φ (x₀ k zR)) r.1 - B.coordPsi (gammaOf zR * x₀ k zR) r.1) +
        (if r = r₁ then ε else 0) +
        ((∑ a : B.blockIdx l₀, B.inducedBlockMatrix φ hφ l₀ r a *
          (B.coordPsi x a.1 - B.coordPsi (x₀ k zR) a.1)) -
          (B.coordPsi x r.1 - B.coordPsi (x₀ k zR) r.1)) := fun r ↦ by
    have haff := coordPsi_affine_sub_of_eq_lt_cut B hl₀_pos (g k) φ hφ x (x₀ k zR) hxx₀_lt r
    have hmul := coordPsi_leftMul_sub_of_eq_lt_cut B hl₀_pos (gammaOf zR) x (x₀ k zR) hxx₀_lt r
    rw [hmul_α_blk r]; linear_combination haff - hmul
  simp_rw [hterm, mul_add, Finset.sum_add_distrib] at hsum_eq
  rw [hcovec (fun a ↦ B.coordPsi x a.1 - B.coordPsi (x₀ k zR) a.1), add_zero] at hsum_eq
  have hite_sum : (∑ r : B.blockIdx l₀, ξ r * (if r = r₁ then ε else 0)) = ξ r₁ * ε := by
    simp [mul_ite]
  rw [hite_sum] at hsum_eq
  refine hε k z ?_
  dsimp only [h_grid, zR]
  field_simp [hξ_r₁]
  linarith

end EigenvalueOneCase

/-- Right-translating all lift-factors of $f$ along a continuous curve $\beta : [0, 1] \to G$ with
$\beta(0) = 1$ yields a homotopy $f \simeq f_{\beta(1)}$ of $n$-valued maps on $N \backslash G$. -/
theorem homotopic_right_shift_lift {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G] (N : Subgroup G) [DiscreteTopology N]
    {n : ℕ} (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (β : C(unitInterval, G)) (hβ0 : β 0 = 1) :
    let L₁ : C(G, orbitConfigSpace (nilmanifoldProj N) n) :=
      ⟨fun x ↦ ⟨fun i ↦ F x i * β 1, fun _ _ hEq ↦ by
          obtain ⟨γ, hγ, hmul⟩ := LieGroup.Nilmanifold.mk_eq_mk_iff.mp hEq
          exact (F x).injective_comp (LieGroup.Nilmanifold.mk_eq_mk_iff.mpr
            ⟨γ, hγ, mul_right_cancel (hmul.trans (mul_assoc _ _ _).symm)⟩)⟩,
        CoveringOrbitConfigurationSpace.continuous_iff.mpr fun i ↦
          ((CoveringOrbitConfigurationSpace.continuous_eval i).comp F.continuous).mul
            continuous_const⟩
    ∃ hinv₁ : ∀ (γ : N) (x : G), (L₁ (γ.1 * x)).proj = (L₁ x).proj,
      f.Homotopic (descendOrbitLift N L₁ hinv₁) := by
  let hp := nilmanifoldCovering N
  let L : C(unitInterval × G, orbitConfigSpace (nilmanifoldProj N) n) :=
    ⟨fun tx ↦ ⟨fun i ↦ F tx.2 i * β tx.1, fun _ _ hEq ↦ by
        obtain ⟨γ, hγ, hmul⟩ := LieGroup.Nilmanifold.mk_eq_mk_iff.mp hEq
        exact (F tx.2).injective_comp (LieGroup.Nilmanifold.mk_eq_mk_iff.mpr
          ⟨γ, hγ, mul_right_cancel (hmul.trans (mul_assoc _ _ _).symm)⟩)⟩,
      CoveringOrbitConfigurationSpace.continuous_iff.mpr fun i ↦
        ((CoveringOrbitConfigurationSpace.continuous_eval i).comp
          (F.continuous.comp continuous_snd)).mul (β.continuous.comp continuous_fst)⟩
  have hinv : ∀ (t : unitInterval) (γ : N) (x : G),
      (L (t, γ.1 * x)).proj = (L (t, x)).proj := fun t γ x ↦ by
    apply UnorderedConfigurationSpace.support_ext
    rw [support_proj, support_proj]
    have hpt : ∀ i : Fin n, nilmanifoldProj N (L (t, γ.1 * x) i) =
        nilmanifoldProj N (L (t, x) ((deckPermHom hp f F hF γ)⁻¹ i)) := fun i ↦ by
      have hd := liftFactor_comp_deck hp f F hF i γ x
      simp only [liftFactorMap_apply, one_smul] at hd
      change F (γ.1 * x) i = (deckFactorMap hp f F hF i γ).1 *
        F x ((deckPermHom hp f F hF γ)⁻¹ i) at hd
      change nilmanifoldProj N (F (γ.1 * x) i * β t) = _
      rw [hd, mul_assoc]
      exact LieGroup.Nilmanifold.mk_smul N (deckFactorMap hp f F hF i γ) _
    ext y; simp only [Set.mem_range, Function.comp_apply, hpt]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(deckPermHom hp f F hF γ)⁻¹ i, hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨deckPermHom hp f F hF γ j, by simpa using hj⟩⟩
  refine ⟨fun γ x ↦ hinv 1 γ x, ⟨{
    toContinuousMap := descendOrbitHomotopy N L hinv
    map_zero_left := fun y ↦ by
      obtain ⟨x, rfl⟩ := LieGroup.Nilmanifold.mk_surjective N y
      change (L (0, x)).proj = f (nilmanifoldProj N x)
      rw [← Function.comp_apply (f := f), ← hF, Function.comp_apply]
      congr 1; ext i; change F x i * β 0 = F x i; rw [hβ0, mul_one]
    map_one_left := fun y ↦ by
      obtain ⟨x, rfl⟩ := LieGroup.Nilmanifold.mk_surjective N y; rfl }⟩⟩

section EigenvalueOneTheorems

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
  [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
  (N : Subgroup G) [N.IsUniformLattice]

/-- **Theorem 6.7** (`arXiv:2304.04438v1`, `\label{case 1}`, p. 26): if $f$ is an affine $n$-valued
map on $N \backslash G$ with basic lifting $\bar{f}^* = (g_1 \varphi, \dots, g_n \varphi)$ whose
common endomorphism differential $\varphi_*$ has eigenvalue $1$ ($\det(I - \varphi_*) = 0$), then
$f$ is homotopic to a fixed-point-free $n$-valued map and therefore $N(f) = 0$. -/
theorem thm_nielsenNumber_eq_zero_of_det_eq_zero {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (g : Fin n → G) (φ : G →* G) (hφ : Continuous φ)
    (hF_aff : ∀ (i : Fin n) (x : G), F x i = g i * φ x)
    (hdet0 : LinearMap.det
      (LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap) = 0) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
    nielsenNumber (nilmanifoldCovering N) f = 0 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
  let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let hp := nilmanifoldCovering N
  obtain ⟨w, hw⟩ := exists_lieExp_right_shift_no_fixedPoints N φ hφ hdet0 g
  let β : C(unitInterval, G) :=
    ⟨fun t ↦ lieExp (I := 𝓡 d) ((t : ℝ) • w),
      (contMDiff_lieExp (I := 𝓡 d)).continuous.comp (continuous_subtype_val.smul continuous_const)⟩
  have hβ0 : β 0 = 1 := by change lieExp (I := 𝓡 d) ((0 : ℝ) • w) = 1; rw [zero_smul, lieExp_zero]
  obtain ⟨hinv₁, hhom⟩ := homotopic_right_shift_lift N f F hF β hβ0
  let L₁ : C(G, orbitConfigSpace (nilmanifoldProj N) n) :=
    ⟨fun x ↦ ⟨fun i ↦ F x i * β 1, fun _ _ hEq ↦ by
        obtain ⟨γ, hγ, hmul⟩ := LieGroup.Nilmanifold.mk_eq_mk_iff.mp hEq
        exact (F x).injective_comp (LieGroup.Nilmanifold.mk_eq_mk_iff.mpr
          ⟨γ, hγ, mul_right_cancel (hmul.trans (mul_assoc _ _ _).symm)⟩)⟩,
      CoveringOrbitConfigurationSpace.continuous_iff.mpr fun i ↦
        ((CoveringOrbitConfigurationSpace.continuous_eval i).comp F.continuous).mul
          continuous_const⟩
  let f₁ := descendOrbitLift N L₁ hinv₁
  have hfix_empty : UnorderedConfigurationSpace.fixedPoints f₁ = ∅ := by
    ext y; simp only [Set.mem_empty_iff_false, iff_false]
    obtain ⟨x, rfl⟩ := LieGroup.Nilmanifold.mk_surjective N y
    change ¬ nilmanifoldProj N x ∈ (f₁ (nilmanifoldProj N x)).support
    have hsupp : (f₁ (nilmanifoldProj N x)).support =
        Set.range (nilmanifoldProj N ∘ L₁ x) :=
      (congrArg UnorderedConfigurationSpace.support
        (congrFun (descendOrbitLift_proj N L₁ hinv₁) x).symm).trans (support_proj _)
    rw [hsupp]
    rintro ⟨k, hk⟩
    obtain ⟨γ, hγ, hmul⟩ := LieGroup.Nilmanifold.mk_eq_mk_iff.mp hk
    have hEq : g k * φ x * lieExp (I := 𝓡 d) w = (⟨γ, hγ⟩ : N).1 * x := by
      have hL1 : L₁ x k = g k * φ x * lieExp (I := 𝓡 d) w := by
        change F x k * lieExp (I := 𝓡 d) ((1 : ℝ) • w) = _
        rw [one_smul, hF_aff k x]
      rwa [← hL1]
    exact hw x ⟨γ, hγ⟩ k hEq
  dsimp only
  rw [nielsenNumber_eq_of_homotopy hp hhom, nielsenNumber_def,
    Dynamics.nielsenNumberOfCover_eq hp f₁ L₁ (descendOrbitLift_proj N L₁ hinv₁)]
  exact Dynamics.multivaluedNielsenNumber_eq_zero_of_fixedPoints_eq_empty hp f₁ L₁
    (descendOrbitLift_proj N L₁ hinv₁) hfix_empty

/-- **Remark 6.8** (`main.tex`, lines 1569–1573): when $n \ge 1$ and $\det(I - \varphi_*) = 0$ on an
affine $n$-valued map $f$ with common endomorphism $\varphi$, $R(f) = \infty$ and every fixed-point
class of $f$ has fixed-point index $0$. -/
theorem reidemeisterNumber_eq_top_and_index_zero_of_det_eq_zero {n : ℕ} [NeZero n]
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (g : Fin n → G) (φ : G →* G) (hφ : Continuous φ)
    (hF_aff : ∀ (i : Fin n) (x : G), F x i = g i * φ x)
    (hdet0 : LinearMap.det
      (LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap) = 0) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
    let hp := nilmanifoldCovering N
    reidemeisterNumber hp f = ⊤ ∧
      ∀ c : Quotient (liftFactorSetoid hp f F hF),
        Dynamics.multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) = 0 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
  let hp := nilmanifoldCovering N
  have hR_top : reidemeisterNumber hp f = ⊤ := by
    have hR := (thm_affine_reidemeisterNumber (d := d) N f F hF g (fun _ ↦ φ) (fun _ ↦ hφ) hF_aff).2
    simp only [hdet0, Group.ennrealAbsInf_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ENNReal.mul_top (Nat.cast_ne_zero.mpr (NeZero.ne n))] at hR
    exact ENat.toENNReal_eq_top.mp hR
  refine ⟨hR_top, fun c ↦ by_contra fun hne ↦ ?_⟩
  have hN0 : nielsenNumber hp f = 0 :=
    thm_nielsenNumber_eq_zero_of_det_eq_zero N f F hF g φ hφ hF_aff hdet0
  rw [nielsenNumber_eq_card_essentialFixedPointClass hp f F hF] at hN0
  have _ : Finite {c : Quotient (liftFactorSetoid hp f F hF) //
      Dynamics.multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0} :=
    Dynamics.finite_essentialFixedPointClass hp f F hF
  have hpos : 0 < Nat.card {c : Quotient (liftFactorSetoid hp f F hF) //
      Dynamics.multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0} :=
    @Nat.card_pos _ ⟨⟨c, hne⟩⟩ _
  omega

end EigenvalueOneTheorems

/-! ### 3. Section 6.2: The Case Where $\varphi_*$ Does Not Have Eigenvalue $1$ (lines 1575–1650) -/

section NonEigenvalueOneCase

private lemma anrFixedPointIndex_ball_eq_euclideanFixedPointIndex {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (eV : V ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {F_V : V → V} (hF_cont : Continuous F_V)
    {a : V} (hfix_uniq : ∀ z, F_V z = z ↔ z = a) {r : ℝ} (hr : 0 < r)
    (hcb : IsCompact (Metric.closedBall a (2 * r))) :
    Dynamics.IsCompactAdmissibleMapOn F_V (Metric.ball a (2 * r)) ∧
      Dynamics.anrFixedPointIndex F_V (Metric.ball a (2 * r)) =
        Dynamics.euclideanFixedPointIndex d (eV ∘ F_V ∘ eV.symm) (eV.symm ⁻¹' Metric.ball a r) := by
  let U : Set V := Metric.ball a (2 * r)
  let W : Set V := Metric.ball a r
  have hfix_U : {z ∈ U | F_V z = z} = {a} := Set.ext fun z ↦
    ⟨fun ⟨_, hz⟩ ↦ (hfix_uniq z).mp hz,
      fun hz ↦ ⟨hz.symm ▸ Metric.mem_ball_self (by linarith), (hfix_uniq z).mpr hz⟩⟩
  have hcl_sub : closure (F_V '' U) ⊆ F_V '' Metric.closedBall a (2 * r) :=
    closure_minimal (Set.image_mono Metric.ball_subset_closedBall)
      (hcb.image hF_cont).isClosed
  have hadm_map : Dynamics.IsCompactAdmissibleMapOn F_V U :=
    ⟨Metric.isOpen_ball, hF_cont.continuousOn,
      (hcb.image hF_cont).of_isClosed_subset isClosed_closure hcl_sub,
      hfix_U.symm ▸ isCompact_singleton⟩
  have hadm_ls : Dynamics.IsCompactAdmissibleOn F_V U :=
    ⟨hadm_map.1, hadm_map.2.1, hadm_map.2.2.1, hadm_map.2.2.2⟩
  refine ⟨hadm_map, ?_⟩
  rw [Dynamics.anrFixedPointIndex_eq_leraySchauderIndex_of_normedSpace hadm_map]
  have happrox : Dynamics.IsLeraySchauderApprox F_V U W (⊤ : Submodule ℝ V) F_V := by
    refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_, ?_, inferInstance,
      hF_cont.continuousOn, fun _ _ ↦ Submodule.mem_top, fun z hz ↦ ?_⟩
    · rw [hfix_U]; exact Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr)
    · exact closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
    · rw [sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
      intro hEq
      have hza : z = a := (hfix_uniq z).mp hEq.symm
      have hin : z ∈ interior W := by
        rw [(Metric.isOpen_ball (x := a) (ε := r)).interior_eq, hza]
        exact Metric.mem_ball_self hr
      exact hz.2 hin
  rw [Dynamics.leraySchauderIndex_eq_of_approx hadm_ls happrox]
  let eTopV : (⊤ : Submodule ℝ V) ≃L[ℝ] V :=
    { toLinearEquiv := Submodule.topEquiv
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let eTop : (⊤ : Submodule ℝ V) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := eTopV.trans eV
  have hfix_top : Dynamics.iterateFixedLocus 1 (Dynamics.restrictToSubmodule ⊤ F_V)
      ((Subtype.val : (⊤ : Submodule ℝ V) → V) ⁻¹' W) = {⟨a, Submodule.mem_top⟩} := by
    ext z; simp only [Dynamics.mem_iterateFixedLocus, Function.iterate_one, Set.mem_singleton_iff]
    refine ⟨fun ⟨hz_fix, _⟩ ↦ Subtype.ext <| (hfix_uniq z.1).mp ?_, fun hz ↦ ?_⟩
    · have h := congrArg Subtype.val hz_fix
      rwa [Dynamics.restrictToSubmodule_coe Submodule.mem_top] at h
    · rw [hz]
      refine ⟨Subtype.ext ?_, subset_closure (Metric.mem_ball_self hr)⟩
      rw [Dynamics.restrictToSubmodule_coe Submodule.mem_top]; exact (hfix_uniq a).mpr rfl
  have hadm_iter : Dynamics.IsIterateAdmissiblePair 1 (Dynamics.restrictToSubmodule ⊤ F_V)
      ((Subtype.val : (⊤ : Submodule ℝ V) → V) ⁻¹' W) := by
    refine ⟨Metric.isOpen_ball.preimage continuous_subtype_val, ?_, ?_,
      hfix_top.symm ▸ isCompact_singleton⟩
    · have hEq : Dynamics.restrictToSubmodule (⊤ : Submodule ℝ V) F_V =
          fun z ↦ ⟨F_V z.1, Submodule.mem_top⟩ :=
        funext fun z ↦ Subtype.ext (Dynamics.restrictToSubmodule_coe Submodule.mem_top)
      rw [hEq]; exact ((hF_cont.comp continuous_subtype_val).subtype_mk _).continuousOn
    · rw [hfix_top]; exact Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr)
  rw [Dynamics.finiteDimFixedPointIndex_eq_of_cle eTop hadm_iter]
  have hcomp_eq : (eTop ∘ Dynamics.restrictToSubmodule (⊤ : Submodule ℝ V) F_V ∘ eTop.symm) =
      eV ∘ F_V ∘ eV.symm := funext fun z ↦ by
    change eV (Subtype.val (Dynamics.restrictToSubmodule (⊤ : Submodule ℝ V) F_V
      ⟨eV.symm z, Submodule.mem_top⟩)) = eV (F_V (eV.symm z))
    rw [Dynamics.restrictToSubmodule_coe Submodule.mem_top]
  have hdom_eq : eTop.symm ⁻¹' ((Subtype.val : (⊤ : Submodule ℝ V) → V) ⁻¹' W) =
      eV.symm ⁻¹' W := rfl
  rw [hcomp_eq, hdom_eq]

/-- Bridge on `EuclideanSpace ℝ (Fin d)` from `anrFixedPointIndex` on an open ball around an
isolated fixed point to `brouwerDegree` of `displacementMap` at `0`. -/
private lemma anrFixedPointIndex_ball_eq_brouwerDegree_displacement {d : ℕ}
    {F_E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF_cont : Continuous F_E)
    {a : EuclideanSpace ℝ (Fin d)} (hfix_uniq : ∀ z, F_E z = z ↔ z = a) {r : ℝ} (hr : 0 < r) :
    Dynamics.IsCompactAdmissibleMapOn F_E (Metric.ball a (2 * r)) ∧
      Dynamics.anrFixedPointIndex F_E (Metric.ball a (2 * r)) =
        Dynamics.brouwerDegree (Dynamics.displacementMap F_E) (Metric.ball a r) 0 := by
  obtain ⟨hadm, heq⟩ := anrFixedPointIndex_ball_eq_euclideanFixedPointIndex
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) hF_cont hfix_uniq hr
    (isCompact_closedBall a (2 * r))
  refine ⟨hadm, heq.trans ?_⟩
  have hcomp : (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) ∘ F_E ∘
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))).symm) = F_E := rfl
  have hdom : (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))).symm ⁻¹'
      Metric.ball a r = Metric.ball a r := rfl
  rw [hcomp, hdom, Dynamics.brouwerDegree_euclideanSpace_eq,
    show Dynamics.affineShift (Dynamics.displacementMap F_E) 0 = Dynamics.displacementMap F_E from
      funext fun z ↦ sub_zero _,
    Dynamics.brouwerTopologicalDegree_euclideanSpace_apply, Dynamics.displacementMap_involutive]

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
  [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
  (N : Subgroup G) [N.IsUniformLattice]

/-- **Lemma 6.9** (`arXiv:2304.04438v1`, p. 27): if $\bar{f}^*_i(x) = g_i \varphi(x)$ with
$\det(I - \varphi_*) \neq 0$, then every lift-factor $\gamma \bar{f}^*_i$ has a unique fixed point
in $G$ and every fixed-point class of $f$ is a singleton. -/
theorem fixedPointClass_singleton_of_det_ne_zero {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (g : Fin n → G) (φ : G →* G) (hφ : Continuous φ)
    (hF_aff : ∀ (i : Fin n) (x : G), F x i = g i * φ x)
    (hdet : LinearMap.det
      (LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap) ≠ 0) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    let hp := nilmanifoldCovering N
    (∀ (γ : N) (i : Fin n), ∃ x₀ : G, {x : G | liftFactorMap F γ i x = x} = {x₀}) ∧
    (∀ c : Quotient (liftFactorSetoid hp f F hF), ∃ y₀ : NilmanifoldSpace N,
      fixedPointClass hp f F hF c = {y₀}) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have hbij := bijective_mul_inv_of_det_one_sub_ne_zero φ hφ hdet
  have hlift_sing : ∀ (γ : N) (i : Fin n),
      ∃ x₀ : G, {x : G | liftFactorMap F γ i x = x} = {x₀} := fun γ i ↦ by
    obtain ⟨x₀, hx₀⟩ := hbij.surjective ((γ.1 * g i)⁻¹)
    refine ⟨x₀, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, liftFactorMap_apply]
    change γ.1 * F x i = x ↔ x = x₀
    rw [hF_aff i x, ← mul_assoc]
    have hiff : (γ.1 * g i) * φ x = x ↔ φ x * x⁻¹ = (γ.1 * g i)⁻¹ := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · calc φ x * x⁻¹ = (γ.1 * g i)⁻¹ * ((γ.1 * g i) * φ x) * x⁻¹ := by group
          _ = (γ.1 * g i)⁻¹ * x * x⁻¹ := by rw [h]
          _ = (γ.1 * g i)⁻¹ := by group
      · calc (γ.1 * g i) * φ x = (γ.1 * g i) * (φ x * x⁻¹) * x := by group
          _ = (γ.1 * g i) * (γ.1 * g i)⁻¹ * x := by rw [h]
          _ = x := by group
    rw [hiff, ← hx₀]
    exact hbij.injective.eq_iff
  refine ⟨hlift_sing, fun c ↦ ?_⟩
  induction c using Quotient.inductionOn with | h ai => ?_
  obtain ⟨x₀, hx₀⟩ := hlift_sing ai.1 ai.2
  exact ⟨nilmanifoldProj N x₀, by rw [fixedPointClass_mk, hx₀, Set.image_singleton]⟩

/-- **Lemma 6.10 & Remark 6.11** (`arXiv:2304.04438v1`, pp. 27–28): if $\bar{f}^*_i(x) = g_i
\varphi(x)$ with $\det(I - \varphi_*) \neq 0$, then every fixed-point class of $f$ has fixed-point
index equal to $\mathrm{sign}(\det(I - \varphi_*)) \in \{1, -1\}$ (in particular, all fixed-point
classes have the same nonzero index $+1$ or $-1$). -/
theorem fixedPointClass_index_eq_sign_det_of_det_ne_zero {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (g : Fin n → G) (φ : G →* G) (hφ : Continuous φ)
    (hF_aff : ∀ (i : Fin n) (x : G), F x i = g i * φ x)
    (hdet : LinearMap.det
      (LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap) ≠ 0) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
    let hp := nilmanifoldCovering N
    let sgn : ℤ :=
      (SignType.sign (LinearMap.det
        (LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap)) : ℤ)
    (sgn = 1 ∨ sgn = -1) ∧
      ∀ c : Quotient (liftFactorSetoid hp f F hF),
        Dynamics.multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) = sgn := by
  classical
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
  let hp := nilmanifoldCovering N
  have hX_anr : IsAbsoluteNeighborhoodRetractForMetrizable (NilmanifoldSpace N) :=
    anr_nilmanifold d N
  have hE_anr : IsAbsoluteNeighborhoodRetractForMetrizable G :=
    Dynamics.isAbsoluteNeighborhoodRetractForMetrizable_of_isQuotientCoveringMap hp hX_anr
  let D_end := LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap
  have hsgn_pm : ((SignType.sign (LinearMap.det D_end) : ℤ) = 1 ∨
      (SignType.sign (LinearMap.det D_end) : ℤ) = -1) := by
    rcases lt_or_gt_of_ne hdet with hlt | hgt
    · right; rw [sign_neg hlt]; rfl
    · left; rw [sign_pos hgt]; rfl
  refine ⟨hsgn_pm, fun c ↦ ?_⟩
  induction c using Quotient.inductionOn with | h ai => ?_
  obtain ⟨γ, i⟩ := ai
  obtain ⟨x₀, hx₀_fix⟩ :=
    (fixedPointClass_singleton_of_det_ne_zero N f F hF g φ hφ hF_aff hdet).1 γ i
  obtain ⟨B⟩ := exists_adaptedMalcevData d G N
  let c_nil := posNilpotencyClass N
  have hc_pos : 1 ≤ c_nil := le_max_left 1 _
  have hc_le : Group.nilpotencyClass N ≤ c_nil := le_max_right 1 _
  let E := EuclideanSpace ℝ (Fin d)
  let cle : E ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let eHomeo : E ≃ₜ G :=
    { toFun := fun v ↦ QuotientGroup.malcevCoordInv B.basis (cle v)
      invFun := fun x ↦ cle.symm (B.coordPsi x)
      left_inv := fun v ↦ by dsimp only; rw [B.coordPsi_malcevCoordInv, cle.symm_apply_apply]
      right_inv := fun x ↦ by dsimp only; rw [cle.apply_symm_apply, B.malcevCoordInv_coordPsi]
      continuous_toFun := B.contMDiff_malcevCoordInv.continuous.comp cle.continuous
      continuous_invFun := cle.symm.continuous.comp B.contMDiff_coordPsi.continuous }
  let β_g : G := γ.1 * g i
  have hmap_eq : liftFactorMap F γ i = fun x : G ↦ β_g * φ x := funext fun x ↦ by
    change γ.1 * F x i = β_g * φ x; rw [hF_aff i x, mul_assoc]
  let F_raw : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun t ↦ B.coordPsi (β_g * φ (QuotientGroup.malcevCoordInv B.basis t))
  let F_E : E → E := eHomeo.symm ∘ liftFactorMap F γ i ∘ eHomeo
  have hFE_eq : F_E = cle.symm ∘ F_raw ∘ cle := funext fun v ↦ by
    change cle.symm (B.coordPsi (liftFactorMap F γ i
      (QuotientGroup.malcevCoordInv B.basis (cle v)))) = cle.symm (F_raw (cle v))
    rw [hmap_eq]
  -- Smoothness and directional derivatives of `F_raw`
  have hφ_smooth : ContMDiff (𝓡 d) (𝓡 d) ∞ φ := (contMDiff_iff_continuous_end d φ).mpr hφ
  have hFraw_smooth : ContDiff ℝ ∞ F_raw := contMDiff_iff_contDiff.mp <|
    B.contMDiff_coordPsi.comp (contMDiff_const.mul (hφ_smooth.comp B.contMDiff_malcevCoordInv))
  let a : E := eHomeo.symm x₀
  let a_raw : Fin d → ℝ := cle a
  have hFraw_fderiv : HasFDerivAt F_raw (fderiv ℝ F_raw a_raw) a_raw :=
    (hFraw_smooth.differentiable (by decide)).differentiableAt.hasFDerivAt
  let L_raw : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fderiv ℝ F_raw a_raw
  have hLraw_entry : ∀ (l : ℕ), 1 ≤ l → ∀ (col : B.blockIdx l),
      (∀ (r : Fin d), r.1 < B.cut l → L_raw (Pi.single col.1 1) r = 0) ∧
      (∀ (row : B.blockIdx l),
        L_raw (Pi.single col.1 1) row.1 = B.inducedBlockMatrix φ hφ l row col) := by
    intro l hl col
    let γ_lin : ℝ → (Fin d → ℝ) := fun s ↦ a_raw + s • Pi.single col.1 1
    have hγ_deriv : HasDerivAt γ_lin (Pi.single col.1 1) 0 := by
      simpa [γ_lin, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single (M := fun _ : Fin d ↦ ℝ) col.1 1)).const_add a_raw)
    have hlt_const : ∀ (s : ℝ) (k : Fin d), k.1 < B.cut l →
        B.coordPsi (QuotientGroup.malcevCoordInv B.basis (γ_lin s)) k =
          B.coordPsi (QuotientGroup.malcevCoordInv B.basis a_raw) k := fun s k hk ↦ by
      rw [B.coordPsi_malcevCoordInv, B.coordPsi_malcevCoordInv]
      have hne : k ≠ col.1 := fun hv ↦ absurd (hv ▸ hk) (not_lt.mpr col.2.1)
      simp [γ_lin, Pi.single_eq_of_ne hne]
    have hγ0 : γ_lin 0 = a_raw := by simp [γ_lin]
    refine ⟨fun r hr ↦ ?_, fun row ↦ ?_⟩
    · have hproj_d :
          HasDerivAt (fun s : ℝ ↦ F_raw (γ_lin s) r) (L_raw (Pi.single col.1 1) r) 0 := by
        have hf0 : HasFDerivAt F_raw L_raw (γ_lin 0) := hγ0.symm ▸ hFraw_fderiv
        have hp0 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r).hasFDerivAt
          (𝕜 := ℝ)).comp (γ_lin 0) hf0
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply] using hp0.comp_hasDerivAt 0 hγ_deriv
      have hconst_fn : (fun s : ℝ ↦ F_raw (γ_lin s) r) = fun _ ↦ F_raw a_raw r := funext fun s ↦ by
        dsimp only [F_raw]
        exact coordPsi_mul_congr_lt_cut B (fun _ _ ↦ rfl)
          (fun k hk ↦ coordPsi_end_congr_lt_cut B φ hφ (hlt_const s) hk) hr
      rw [hconst_fn] at hproj_d
      exact hproj_d.unique (hasDerivAt_const 0 (F_raw a_raw r))
    · have hproj_d : HasDerivAt (fun s : ℝ ↦ F_raw (γ_lin s) row.1)
          (L_raw (Pi.single col.1 1) row.1) 0 := by
        have hf0 : HasFDerivAt F_raw L_raw (γ_lin 0) := hγ0.symm ▸ hFraw_fderiv
        have hp0 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) row.1).hasFDerivAt
          (𝕜 := ℝ)).comp (γ_lin 0) hf0
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply] using hp0.comp_hasDerivAt 0 hγ_deriv
      have hlin_fn : (fun s : ℝ ↦ F_raw (γ_lin s) row.1) =
          fun s ↦ F_raw a_raw row.1 + B.inducedBlockMatrix φ hφ l row col * s := funext fun s ↦ by
        have hsub := coordPsi_affine_sub_of_eq_lt_cut B hl β_g φ hφ
          (QuotientGroup.malcevCoordInv B.basis (γ_lin s))
          (QuotientGroup.malcevCoordInv B.basis a_raw) (hlt_const s) row
        simp only [B.coordPsi_malcevCoordInv] at hsub
        have hsum_s : (∑ b : B.blockIdx l, B.inducedBlockMatrix φ hφ l row b *
            (γ_lin s b.1 - a_raw b.1)) = B.inducedBlockMatrix φ hφ l row col * s := by
          have hdiff : ∀ b : B.blockIdx l, γ_lin s b.1 - a_raw b.1 =
              if b = col then s else 0 := fun b ↦ by
            dsimp only [γ_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hb : b = col
            · subst hb; simp
            · simp [Pi.single_eq_of_ne (show b.1 ≠ col.1 from fun hv ↦ hb (Subtype.ext hv)), hb]
          simp [hdiff, mul_ite]
        rw [hsum_s] at hsub; dsimp only [F_raw] at *; linarith
      rw [hlin_fn] at hproj_d
      have hlin_d : HasDerivAt (fun s : ℝ ↦ F_raw a_raw row.1 +
          B.inducedBlockMatrix φ hφ l row col * s) (B.inducedBlockMatrix φ hφ l row col) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
          (B.inducedBlockMatrix φ hφ l row col)).const_add (F_raw a_raw row.1)
      exact hproj_d.unique hlin_d
  -- Determinant of `id - L_E` equals `det D_end`
  let L_E : E →L[ℝ] E := (cle.symm : (Fin d → ℝ) →L[ℝ] E).comp (L_raw.comp (cle : E →L[ℝ] _))
  have hFE_fderiv : HasFDerivAt F_E L_E a := by
    rw [hFE_eq]
    exact cle.symm.hasFDerivAt.comp a (hFraw_fderiv.comp a cle.hasFDerivAt)
  let disp_L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - L_E
  have hdisp_fderiv : HasFDerivAt (Dynamics.displacementMap F_E) disp_L a :=
    (hasFDerivAt_id a).sub hFE_fderiv
  have hdet_disp : LinearMap.det (disp_L : E →ₗ[ℝ] E) = LinearMap.det D_end := by
    have hconj : (disp_L : E →ₗ[ℝ] E) =
        cle.symm.toLinearEquiv.toLinearMap ∘ₗ (LinearMap.id - L_raw.toLinearMap) ∘ₗ
          cle.symm.toLinearEquiv.symm.toLinearMap := by
      ext v; simp [disp_L, L_E]
    rw [hconj, LinearMap.det_conj]
    let bStd := Pi.basisFun ℝ (Fin d)
    rw [← LinearMap.det_toMatrix bStd (LinearMap.id - L_raw.toLinearMap)]
    let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix bStd bStd
      (LinearMap.id - L_raw.toLinearMap)
    have hA_apply : ∀ r col : Fin d,
        A r col = (if r = col then (1 : ℝ) else 0) - L_raw (Pi.single col 1) r := fun r col ↦ by
      dsimp only [A]
      rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe, Pi.basisFun_apply, Pi.basisFun_repr, Pi.sub_apply]
      by_cases h : col = r
      · subst h; simp
      · simp [Ne.symm h]
    have hcut_top : B.cut (c_nil + 1) = d := B.cut_eq_dim_of_nilpotencyClass_le hc_le
    have hblk_ex : ∀ r : Fin d, ∃ s : Fin c_nil,
        B.cut (s.1 + 1) ≤ r.1 ∧ r.1 < B.cut (s.1 + 2) := fun r ↦ by
      let S := (Finset.Icc 1 c_nil).filter (fun l ↦ B.cut l ≤ r.1)
      have h1 : 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, hc_pos⟩, by rw [B.cut_one]; exact Nat.zero_le _⟩
      let l := S.max' ⟨1, h1⟩
      have hl_mem := Finset.max'_mem S ⟨1, h1⟩
      have hl_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl_mem).1
      have hl_le : B.cut l ≤ r.1 := (Finset.mem_filter.mp hl_mem).2
      have hlt_next : r.1 < B.cut (l + 1) := by
        rcases eq_or_lt_of_le hl_Icc.2 with heq_c | hlt_c
        · dsimp only [l]; rw [heq_c, hcut_top]; exact r.2
        · by_contra hge
          exact absurd (Finset.le_max' S (l + 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, not_lt.mp hge⟩)) (Nat.not_succ_le_self l)
      have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl_Icc.1
      have hl2 : l - 1 + 2 = l + 1 := by omega
      exact ⟨⟨l - 1, by omega⟩, by dsimp only; rwa [hl1], by dsimp only; rwa [hl2]⟩
    choose blk hblk using hblk_ex
    have hblk_uniq : ∀ (r : Fin d) (s : Fin c_nil),
        B.cut (s.1 + 1) ≤ r.1 ∧ r.1 < B.cut (s.1 + 2) → blk r = s := fun r s hs ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := B.cut_mono (show (blk r).1 + 2 ≤ s.1 + 1 by change (blk r).1 < s.1 at hlt; omega)
        have := (hblk r).2; have := hs.1; omega
      · have := B.cut_mono (show s.1 + 2 ≤ (blk r).1 + 1 by change s.1 < (blk r).1 at hgt; omega)
        have := hs.2; have := (hblk r).1; omega
    have hbt : Aᵀ.BlockTriangular blk := fun r col hrcol ↦ by
      rw [Matrix.transpose_apply, hA_apply]
      have hne : col ≠ r := fun h ↦ by subst h; exact lt_irrefl _ hrcol
      have hcol_lt : col.1 < B.cut ((blk r).1 + 1) :=
        lt_of_lt_of_le (hblk col).2 (B.cut_mono (by change (blk col).1 < (blk r).1 at hrcol; omega))
      have h0 := (hLraw_entry ((blk r).1 + 1) (Nat.succ_pos _) ⟨r, hblk r⟩).1 col hcol_lt
      simp [hne, h0]
    rw [← Matrix.det_transpose A, hbt.det_fintype,
      det_one_sub_differentialEnd_eq_prod_blocks B φ hφ hc_pos hc_le]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    let e_s : {r : Fin d // blk r = s} ≃ B.blockIdx (s.1 + 1) :=
      { toFun := fun r ↦ ⟨r.1, by have h := hblk r.1; rwa [r.2] at h⟩
        invFun := fun b ↦ ⟨b.1, hblk_uniq b.1 s b.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Matrix.det_transpose (1 - B.inducedBlockMatrix φ hφ (s.1 + 1)),
      ← Matrix.det_reindex_self e_s.symm]
    congr 1; ext r col
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.one_apply, hA_apply]
    have hd_diag : L_raw (Pi.single r.1 1) col.1 =
        B.inducedBlockMatrix φ hφ (s.1 + 1) (e_s col) (e_s r) :=
      (hLraw_entry (s.1 + 1) (Nat.succ_pos _) (e_s r)).2 (e_s col)
    rw [hd_diag]
    by_cases h : r = col
    · subst h; simp only [↓reduceIte]
    · have h1 : col.1 ≠ r.1 := fun hv ↦ h (Subtype.ext hv.symm)
      have h2 : e_s col ≠ e_s r := e_s.injective.ne (Ne.symm h)
      simp only [h1, h2, ↓reduceIte]
  -- Local Fréchet linearization via `exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_sign_det`
  have hfix_FE : ∀ z : E, F_E z = z ↔ z = a := fun z ↦ by
    have hx₀_iff : ∀ y : G, liftFactorMap F γ i y = y ↔ y = x₀ := fun y ↦ by
      simpa [Set.mem_ofPred_eq] using Set.ext_iff.mp hx₀_fix y
    dsimp only [F_E, a, Function.comp_apply]
    rw [Homeomorph.symm_apply_eq, hx₀_iff (eHomeo z), ← Homeomorph.eq_symm_apply]
  have hFE_cont : Continuous F_E :=
    eHomeo.symm.continuous.comp ((Dynamics.continuous_liftFactorMap F γ i).comp eHomeo.continuous)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Dynamics.exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_sign_det
    Filter.univ_mem (continuous_id.sub hFE_cont).continuousOn
    (sub_eq_zero.mpr ((hfix_FE a).mpr rfl).symm) hdisp_fderiv (hdet_disp.symm ▸ hdet)
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hr_mem : r ∈ Set.Ioo 0 r₀ := ⟨hr_pos, half_lt_self hr₀_pos⟩
  have hdeg := (hr₀ r hr_mem).2.2
  obtain ⟨hadm_FE, hanr_FE⟩ :=
    anrFixedPointIndex_ball_eq_brouwerDegree_displacement hFE_cont hfix_FE hr_pos
  let U_G : Set G := eHomeo.symm ⁻¹' Metric.ball a (2 * r)
  have hUG_open : IsOpen U_G := Metric.isOpen_ball.preimage eHomeo.symm.continuous
  have hx₀_UG : x₀ ∈ U_G := Metric.mem_ball_self (by linarith)
  have hconj_G := (Dynamics.anrFixedPointIndex_conj_homeomorph
    (isAbsoluteRetractForMetrizable_of_normedSpace E).isAbsoluteNeighborhoodRetractForMetrizable
    hE_anr eHomeo.symm (f := F_E) (U := Metric.ball a (2 * r)) hadm_FE).2
  have hfun_G : (eHomeo.symm.symm ∘ F_E ∘ eHomeo.symm) = liftFactorMap F γ i := funext fun x ↦ by
    dsimp only [F_E, Function.comp_apply, Homeomorph.symm_symm]
    rw [eHomeo.apply_symm_apply, eHomeo.apply_symm_apply]
  rw [hfun_G] at hconj_G
  exact (Dynamics.multivaluedFixedPointIndex_fixedPointClass_of_singleton hp hX_anr f F hF γ i
    hx₀_fix hUG_open hx₀_UG).trans (hconj_G.trans (hanr_FE.trans (hdeg.trans (by rw [hdet_disp]))))

/-- **Theorem 6.12** (`arXiv:2304.04438v1`, `\label{case 2}`, p. 28): if $f$ is an affine $n$-valued
map on $N \backslash G$ with basic lifting $\bar{f}^* = (g_1 \varphi, \dots, g_n \varphi)$ whose
common endomorphism differential $\varphi_*$ does not have eigenvalue $1$ ($\det(I - \varphi_*) \neq
0$), then $R(f) < \infty$, $N(f) = R(f)$, and
$N(f) = n \cdot |\det(I - \varphi_*)|$. -/
theorem thm_nielsenNumber_irreducible_of_det_ne_zero {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (g : Fin n → G) (φ : G →* G) (hφ : Continuous φ)
    (hF_aff : ∀ (i : Fin n) (x : G), F x i = g i * φ x)
    (hdet : LinearMap.det
      (LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap) ≠ 0) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
    let hp := nilmanifoldCovering N
    reidemeisterNumber hp f ≠ ⊤ ∧
      reidemeisterNumber hp f = (nielsenNumber hp f : ℕ∞) ∧
      (nielsenNumber hp f : ℝ) =
        (n : ℝ) * |LinearMap.det
          (LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap)| := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
  let hp := nilmanifoldCovering N
  have hR_fml :=
    (thm_affine_reidemeisterNumber (d := d) N f F hF g (fun _ ↦ φ) (fun _ ↦ hφ) hF_aff).2
  rw [Group.ennrealAbsInf_of_ne_zero hdet, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hR_fml
  have hR_ne_top : reidemeisterNumber hp f ≠ ⊤ := fun htop ↦ by
    rw [htop, ENat.toENNReal_top] at hR_fml
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top) hR_fml.symm
  obtain ⟨hsgn_pm, hidx⟩ :=
    fixedPointClass_index_eq_sign_det_of_det_ne_zero N f F hF g φ hφ hF_aff hdet
  have hall_ess : ∀ c : Quotient (liftFactorSetoid hp f F hF),
      Dynamics.multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0 := fun c ↦ by
    rw [hidx c]; rcases hsgn_pm with h1 | hm1 <;> omega
  have hRN : reidemeisterNumber hp f = (nielsenNumber hp f : ℕ∞) := by
    have _ : Finite {c : Quotient (liftFactorSetoid hp f F hF) //
        Dynamics.multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0} :=
      Dynamics.finite_essentialFixedPointClass hp f F hF
    rw [reidemeisterNumber_eq_card_liftFactorClasses hp f F hF,
      nielsenNumber_eq_card_essentialFixedPointClass hp f F hF,
      ← ENat.card_eq_coe_natCard]
    exact ENat.card_congr
      { toFun := fun c ↦ ⟨c, hall_ess c⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨hR_ne_top, hRN, ?_⟩
  rw [hRN, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hR_fml
  exact (ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _))).mp hR_fml

end NonEigenvalueOneCase

/-! ### 4. Section 6.3: Main Theorem 6.13 (`\label{hoofdformule}`, `main.tex`, lines 1653–1674) -/

section MainTheorem

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
  [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
  (N : Subgroup G) [N.IsUniformLattice]

/-- **Theorem 6.13** (`arXiv:2304.04438v1`, `\label{hoofdformule}`, p. 28): for any affine
$n$-valued map $f : N \backslash G \to D_n(N \backslash G)$ with basic lifting
$\bar{f}^* = (g_1 \varphi_1, \dots, g_n \varphi_n)$ ($g_i \in G$, $\varphi_i \in \mathrm{End}(G)$
continuous),
$$R(f) = \sum_{i=1}^n |\det(I - \varphi_{i*})|_\infty \qquad \text{and} \qquad
  N(f) = \sum_{i=1}^n |\det(I - \varphi_{i*})|,$$
and whenever $R(f) < \infty$, $R(f) = N(f)$. -/
theorem thm_main_affine_reidemeister_and_nielsen {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (g : Fin n → G) (φ : Fin n → (G →* G)) (hφ : ∀ i, Continuous (φ i))
    (hF_aff : ∀ (i : Fin n) (x : G), F x i = g i * φ i x) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
    let hp := nilmanifoldCovering N
    (reidemeisterNumber hp f).toENNReal =
      ∑ i : Fin n, Group.ennrealAbsInf (LinearMap.det
        (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap)) ∧
    (nielsenNumber hp f : ℝ) =
      ∑ i : Fin n, |LinearMap.det
        (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap)| ∧
    (reidemeisterNumber hp f ≠ ⊤ → reidemeisterNumber hp f = (nielsenNumber hp f : ℕ∞)) := by
  classical
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
  let hp := nilmanifoldCovering N
  have hR := (thm_affine_reidemeisterNumber (d := d) N f F hF g φ hφ hF_aff).2
  -- Compute `N(f)` by decomposing `f` into its Staecker irreducible components `f_O`
  let Q := Quotient (permOrbitSetoid hp f F hF)
  have _ : Finite Q := Quotient.finite _
  cases nonempty_fintype Q
  have hN_sum : nielsenNumber hp f =
      ∑ O : Q, nielsenNumber hp (irreducibleSubmap hp f F hF O) := by
    rw [nielsenNumber_eq_sum_irreducible hp f F hF, finsum_eq_sum_of_fintype]
  have hN_orbit : ∀ O : Q, (nielsenNumber hp (irreducibleSubmap hp f F hF O) : ℝ) =
      (orbitSize hp f F hF O : ℝ) * |LinearMap.det
        (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ O.out) (hφ O.out)).toLinearMap)| := by
    intro O
    let fO := irreducibleSubmap hp f F hF O
    let FO := affineIrreducibleLift N f F hF O
    have hFO := affineIrreducibleLift_proj N f F hF O
    let eO := (Finite.equivFin (Dynamics.orbitIndex hp f F hF O)).symm
    let gO : Fin (orbitSize hp f F hF O) → G := fun j ↦ g (eO j).1
    have hFO_aff : ∀ (j : Fin (orbitSize hp f F hF O)) (x : G), FO x j = gO j * φ O.out x := by
      intro j x
      have horb : (permOrbitSetoid hp f F hF).r (eO j).1 O.out :=
        Quotient.exact ((eO j).2.trans (Quotient.out_eq O).symm)
      have hφ_eq : φ (eO j).1 = φ O.out :=
        affine_endomorphism_eq_of_permOrbit N f F hF (hF_aff (eO j).1) (hF_aff O.out) horb
      change F x (eO j).1 = g (eO j).1 * φ O.out x
      rw [hF_aff (eO j).1 x, hφ_eq]
    by_cases hdetO : LinearMap.det
        (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ O.out) (hφ O.out)).toLinearMap) = 0
    · rw [thm_nielsenNumber_eq_zero_of_det_eq_zero N fO FO hFO gO (φ O.out) (hφ O.out)
        hFO_aff hdetO, hdetO, abs_zero, mul_zero, Nat.cast_zero]
    · exact (thm_nielsenNumber_irreducible_of_det_ne_zero N fO FO hFO gO (φ O.out) (hφ O.out)
        hFO_aff hdetO).2.2
  have hN : (nielsenNumber hp f : ℝ) =
      ∑ i : Fin n, |LinearMap.det
        (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap)| := by
    rw [hN_sum, Nat.cast_sum]
    simp_rw [hN_orbit]
    let term : Fin n → ℝ := fun i ↦ |LinearMap.det
      (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap)|
    have hpart : ∑ i : Fin n, term i =
        ∑ O : Q, ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ Quotient.mk _ j = O), term i := by
      symm
      refine (Finset.sum_biUnion ?_).symm.trans ?_
      · intro O₁ _ O₂ _ hne s hs₁ hs₂ j hj
        exact False.elim (hne ((Finset.mem_filter.mp (hs₁ hj)).2.symm.trans
          (Finset.mem_filter.mp (hs₂ hj)).2))
      · congr 1; ext j; simp
    rw [hpart]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    have hdiff_eq : ∀ (φ₁ φ₂ : G →* G) (h₁ : Continuous φ₁) (h₂ : Continuous φ₂),
        φ₁ = φ₂ →
          LieGroup.differentialEnd (d := d) φ₁ h₁ = LieGroup.differentialEnd (d := d) φ₂ h₂ :=
      fun _ _ _ _ h ↦ by subst h; rfl
    have hconst : ∀ j ∈ Finset.univ.filter
        (fun j : Fin n ↦ Quotient.mk (permOrbitSetoid hp f F hF) j = O),
        term j = term O.out := fun j hj ↦ by
      have hrel : (permOrbitSetoid hp f F hF).r j O.out :=
        Quotient.exact ((Finset.mem_filter.mp hj).2.trans (Quotient.out_eq O).symm)
      have hφ_eq := affine_endomorphism_eq_of_permOrbit N f F hF (hF_aff j) (hF_aff O.out) hrel
      dsimp only [term]
      rw [hdiff_eq (φ j) (φ O.out) (hφ j) (hφ O.out) hφ_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [orbitSize_eq_card_subtype, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨hR, hN, fun hR_fin ↦ ?_⟩
  have hall_ne0 : ∀ i : Fin n, LinearMap.det
      (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap) ≠ 0 := by
    intro i hi0
    have htop : (reidemeisterNumber hp f).toENNReal = ⊤ := by
      rw [hR]
      exact ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, by simp [hi0]⟩
    exact hR_fin (ENat.toENNReal_eq_top.mp htop)
  have hR_ofReal : (reidemeisterNumber hp f).toENNReal =
      ENNReal.ofReal (nielsenNumber hp f : ℝ) := by
    rw [hR, hN, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact Finset.sum_congr rfl fun i _ ↦ Group.ennrealAbsInf_of_ne_zero (hall_ne0 i)
  rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe] at hR_ofReal
  exact ENat.toENNReal_inj.mp hR_ofReal

/-- **Theorem 6.13** (`IsAffineNValuedMap` existential form): every affine $n$-valued map $f$ on a
nilmanifold $N \backslash G$ admits an affine basic lifting $(g_1 \varphi_1, \dots, g_n \varphi_n)$
for which the Reidemeister and Nielsen formulas hold. -/
theorem exists_lifting_reidemeister_and_nielsen_of_isAffineNValuedMap {n : ℕ}
    {f : nValuedMap (NilmanifoldSpace N) n} (hf : IsAffineNValuedMap d N f) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
    let hp := nilmanifoldCovering N
    ∃ (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
      (g : Fin n → G) (φ : Fin n → (G →* G)) (hφ : ∀ i, Continuous (φ i)),
      proj ∘ F = f ∘ nilmanifoldProj N ∧
      (∀ (i : Fin n) (x : G), F x i = g i * φ i x) ∧
      (reidemeisterNumber hp f).toENNReal =
        ∑ i : Fin n, Group.ennrealAbsInf (LinearMap.det
          (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap)) ∧
      (nielsenNumber hp f : ℝ) =
        ∑ i : Fin n, |LinearMap.det
          (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap)| ∧
      (reidemeisterNumber hp f ≠ ⊤ → reidemeisterNumber hp f = (nielsenNumber hp f : ℕ∞)) := by
  obtain ⟨F, hF, haff⟩ := hf
  choose g φ hφ_s hF_aff using haff
  have hφ : ∀ i, Continuous (φ i) := fun i ↦ (hφ_s i).continuous
  obtain ⟨hR, hN, hfin⟩ :=
    thm_main_affine_reidemeister_and_nielsen (d := d) N f F hF g φ hφ hF_aff
  exact ⟨F, g, φ, hφ, hF, hF_aff, hR, hN, hfin⟩

end MainTheorem

end Papers.arxiv_2304_04438
